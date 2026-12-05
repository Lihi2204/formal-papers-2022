module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_16716.EdgesAndP1
public import Papers.arxiv_2210_16716.SystemModel
public import Papers.arxiv_2210_16716.Vertices

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.SingularValues

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716 (v1), https://arxiv.org/abs/2210.16716. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Section V: Time-Switching Benchmark Scheme and Line-of-Sight Extremes

Formalizes the Section V time-switching benchmark scheme and the line-of-sight (`γ = 0` and
`γ = 1`) channel-geometry theorems for Yilong Chen, Haocheng Hua, and Jie Xu, *"Transmit
Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication, and
Powering"* (`arXiv:2210.16716v1`):

1. **Time-Switching Benchmark Scheme**: `timeSwitchingCov`, `timeSwitchingRate`,
   `timeSwitchingEnergy`, `timeSwitchingCrb`, feasibility (`posSemidef_timeSwitchingCov`,
   `trace_timeSwitchingCov_le`, `timeSwitchingCov_mem_p1Feasible`), linearity
   (`harvestedEnergy_timeSwitchingCov_eq`), concavity dominance
   (`timeSwitchingRate_le_achievableRate_timeSwitchingCov`), C-R-E achievability
   (`timeSwitchingTriple_mem_creRegion`), and upper bounds (`timeSwitchingRate_le_p1OptVal`,
   `timeSwitchingRate_le_p1OptVal_of_crb_le_energy_ge`).
2. **Line-of-Sight Identical-Channel Collapse (`γ = 0`)**: `emaxCov_rankOneSteering_eq_cminCov`,
   `rmaxCov_rankOneSteering_eq_cminCov`, `los_aligned_vertices_collapse`, and
   `los_aligned_pareto_boundary_singleton` show that aligned rank-one LoS channels force
   `rmaxCov`, `emaxCov`, `rmaxVertex`, and `emaxVertex` to collapse to `cminCov` and `cminVertex`,
   and reduce the entire Pareto boundary of `creRegion` to the singleton `{cminVertex}` when
   `M < N_S`.
3. **Line-of-Sight Orthogonal-Channel Competing Objectives (`γ = 1`)**:
   `star_dotProduct_transmitSteering_eq_zero_of_sin_sub`, `sin_arcsin_two_and_four_div`, and
   `los_orthogonal_competing_objectives` prove that for `4 ≤ M`, `θ = 0`, `sin θ_ID = 2 / M`,
   and `sin θ_EH = 4 / M`, the sensing, communication, and energy-harvesting steering vectors are
   pairwise orthogonal and optimizing any single metric drives the other two metrics to zero rate,
   zero harvested energy, or singular CRB Fisher information (zero target illumination).

## Main declarations

- `Papers.arxiv_2210_16716.timeSwitchingCov`, `Papers.arxiv_2210_16716.timeSwitchingRate`,
  `Papers.arxiv_2210_16716.timeSwitchingEnergy`, `Papers.arxiv_2210_16716.timeSwitchingCrb`,
  `Papers.arxiv_2210_16716.posSemidef_timeSwitchingCov`,
  `Papers.arxiv_2210_16716.trace_timeSwitchingCov_le`,
  `Papers.arxiv_2210_16716.harvestedEnergy_timeSwitchingCov_eq`,
  `Papers.arxiv_2210_16716.timeSwitchingRate_le_achievableRate_timeSwitchingCov`,
  `Papers.arxiv_2210_16716.timeSwitchingTriple_mem_creRegion`,
  `Papers.arxiv_2210_16716.timeSwitchingRate_le_p1OptVal`,
  `Papers.arxiv_2210_16716.timeSwitchingCov_mem_p1Feasible`,
  `Papers.arxiv_2210_16716.timeSwitchingRate_le_p1OptVal_of_crb_le_energy_ge`.
- `Papers.arxiv_2210_16716.emaxCov_rankOneSteering_eq_cminCov`,
  `Papers.arxiv_2210_16716.rmaxCov_rankOneSteering_eq_cminCov`,
  `Papers.arxiv_2210_16716.los_aligned_vertices_collapse`,
  `Papers.arxiv_2210_16716.los_aligned_pareto_boundary_singleton`.
- `Papers.arxiv_2210_16716.star_dotProduct_transmitSteering_eq_zero_of_sin_sub`,
  `Papers.arxiv_2210_16716.sin_arcsin_two_and_four_div`,
  `Papers.arxiv_2210_16716.los_orthogonal_competing_objectives`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`):
- Section V, lines 341–345 (`γ = 0` identical-channel LoS collapse):
  `los_aligned_vertices_collapse`, `los_aligned_pareto_boundary_singleton`.
- Section V, lines 344–346 (`γ = 1` orthogonal-channel competing objectives):
  `star_dotProduct_transmitSteering_eq_zero_of_sin_sub`, `sin_arcsin_two_and_four_div`,
  `los_orthogonal_competing_objectives`.
- Section V, lines 346–352 (Time-switching benchmark): `timeSwitchingCov`, `timeSwitchingRate`,
  `timeSwitchingEnergy`, `timeSwitchingCrb`, `timeSwitchingTriple_mem_creRegion`,
  `timeSwitchingCov_mem_p1Feasible`, `timeSwitchingRate_le_p1OptVal`,
  `timeSwitchingRate_le_p1OptVal_of_crb_le_energy_ge`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

/-! ### Section V: Time-Switching Benchmark Scheme -/

section TimeSwitchingBenchmark

/-- Time-switching transmit covariance `S_TS = t_ID S_ID + t_EH S_EH + t_S S_S`. -/
noncomputable def timeSwitchingCov {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta sigmaIDSq P t_ID t_EH t_S : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  t_ID • rmaxCov H_ID sigmaIDSq P + t_EH • emaxCov H_EH P + t_S • cminCov M theta P

lemma timeSwitchingCov_def {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta sigmaIDSq P t_ID t_EH t_S : ℝ) :
    timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S =
      t_ID • rmaxCov H_ID sigmaIDSq P + t_EH • emaxCov H_EH P + t_S • cminCov M theta P := rfl

/-- Time-switching achievable communication rate `R_TS = t_ID R(S_ID)`. -/
noncomputable def timeSwitchingRate {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq P t_ID : ℝ) : ℝ :=
  t_ID * achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P)

lemma timeSwitchingRate_def {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq P t_ID : ℝ) :
    timeSwitchingRate H_ID sigmaIDSq P t_ID =
      t_ID * achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P) := rfl

/-- Time-switching harvested energy `E_TS = t_ID E(S_ID) + t_EH E(S_EH) + t_S E(S_S)`. -/
noncomputable def timeSwitchingEnergy {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta sigmaIDSq P t_ID t_EH t_S : ℝ) : ℝ :=
  t_ID * harvestedEnergy H_EH (rmaxCov H_ID sigmaIDSq P) +
    t_EH * harvestedEnergy H_EH (emaxCov H_EH P) +
    t_S * harvestedEnergy H_EH (cminCov M theta P)

lemma timeSwitchingEnergy_def {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta sigmaIDSq P t_ID t_EH t_S : ℝ) :
    timeSwitchingEnergy H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S =
      t_ID * harvestedEnergy H_EH (rmaxCov H_ID sigmaIDSq P) +
        t_EH * harvestedEnergy H_EH (emaxCov H_EH P) +
        t_S * harvestedEnergy H_EH (cminCov M theta P) := rfl

/-- Time-switching estimation Cramér–Rao bound `CRB_TS = CRB(S_TS)`. -/
noncomputable def timeSwitchingCrb {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P t_ID t_EH t_S : ℝ) : ℝ :=
  crb NS M theta alpha L sigmaSSq (timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S)

lemma timeSwitchingCrb_def {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P t_ID t_EH t_S : ℝ) :
    timeSwitchingCrb NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P t_ID t_EH t_S =
      crb NS M theta alpha L sigmaSSq
        (timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S) := rfl

/-- Positive semidefiniteness of the time-switching transmit covariance `timeSwitchingCov`. -/
theorem posSemidef_timeSwitchingCov {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta sigmaIDSq : ℝ) {P t_ID t_EH t_S : ℝ}
    (ht_ID : 0 ≤ t_ID) (ht_EH : 0 ≤ t_EH) (ht_S : 0 ≤ t_S) (hP : 0 ≤ P) :
    (timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S).PosSemidef := by
  rw [timeSwitchingCov_def]
  exact (((posSemidef_rmaxCov H_ID sigmaIDSq P).smul ht_ID).add
    ((posSemidef_emaxCov H_EH hP).smul ht_EH)).add ((posSemidef_cminCov M theta hP).smul ht_S)

/-- Transmit power budget bound `Re tr(S_TS) ≤ P` for `timeSwitchingCov`. -/
theorem trace_timeSwitchingCov_le {NID NEH M : ℕ} (hM : 0 < M)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta sigmaIDSq : ℝ) {P t_ID t_EH t_S : ℝ}
    (ht_ID : 0 ≤ t_ID) (ht_EH : 0 ≤ t_EH) (ht_S : 0 ≤ t_S)
    (ht_sum : t_ID + t_EH + t_S = 1) (hP : 0 ≤ P) :
    ((timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S).trace).re ≤ P := by
  rw [timeSwitchingCov_def]
  have htr : ((t_ID • rmaxCov H_ID sigmaIDSq P + t_EH • emaxCov H_EH P +
      t_S • cminCov M theta P).trace).re = t_ID * ((rmaxCov H_ID sigmaIDSq P).trace).re +
      t_EH * ((emaxCov H_EH P).trace).re + t_S * ((cminCov M theta P).trace).re := by
    simp [Complex.real_smul]
  rw [htr]
  have h1 := mul_le_mul_of_nonneg_left (trace_rmaxCov_le H_ID sigmaIDSq hP) ht_ID
  have h2 := mul_le_mul_of_nonneg_left (trace_emaxCov_eq hM H_EH P).le ht_EH
  have h3 := mul_le_mul_of_nonneg_left (trace_cminCov_eq hM theta P).le ht_S
  calc t_ID * ((rmaxCov H_ID sigmaIDSq P).trace).re + t_EH * ((emaxCov H_EH P).trace).re +
          t_S * ((cminCov M theta P).trace).re
      ≤ t_ID * P + t_EH * P + t_S * P := add_le_add (add_le_add h1 h2) h3
    _ = (t_ID + t_EH + t_S) * P := by ring
    _ = P := by rw [ht_sum, one_mul]

/-- Exact equality between harvested energy of the time-averaged covariance and time-averaged
harvested energy: `E(S_TS) = E_TS`. -/
theorem harvestedEnergy_timeSwitchingCov_eq {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta sigmaIDSq P t_ID t_EH t_S : ℝ) :
    harvestedEnergy H_EH (timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S) =
      timeSwitchingEnergy H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S := by
  rw [timeSwitchingCov_def, timeSwitchingEnergy_def, harvestedEnergy_add, harvestedEnergy_add,
    harvestedEnergy_smul, harvestedEnergy_smul, harvestedEnergy_smul]

/-- By concavity and nonnegativity of `achievableRate`, the time-switching rate `R_TS` never
exceeds the single-covariance rate `R(S_TS)` achieved by `timeSwitchingCov`. -/
theorem timeSwitchingRate_le_achievableRate_timeSwitchingCov {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) {sigmaIDSq P t_ID t_EH t_S : ℝ}
    (hsigmaID : 0 < sigmaIDSq) (ht_ID : 0 ≤ t_ID) (ht_EH : 0 ≤ t_EH) (ht_S : 0 ≤ t_S)
    (ht_sum : t_ID + t_EH + t_S = 1) (hP : 0 ≤ P) :
    timeSwitchingRate H_ID sigmaIDSq P t_ID ≤
      achievableRate H_ID sigmaIDSq
        (timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S) := by
  rw [timeSwitchingRate_def, timeSwitchingCov_def]
  set u := t_EH + t_S; have hu_nn : 0 ≤ u := add_nonneg ht_EH ht_S
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · have htEH0 : t_EH = 0 := by linarith
    have htS0 : t_S = 0 := by linarith
    have htID1 : t_ID = 1 := by linarith
    subst htEH0 htS0 htID1; simp
  · let a := t_EH / u; let b := t_S / u
    have ha : 0 ≤ a := div_nonneg ht_EH hu_pos.le; have hb : 0 ≤ b := div_nonneg ht_S hu_pos.le
    have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, div_self hu_pos.ne']
    let S₂₃ := a • emaxCov H_EH P + b • cminCov M theta P
    have hS₂₃ : S₂₃.PosSemidef :=
      ((posSemidef_emaxCov H_EH hP).smul ha).add ((posSemidef_cminCov M theta hP).smul hb)
    have hcombo : t_ID • rmaxCov H_ID sigmaIDSq P + t_EH • emaxCov H_EH P +
        t_S • cminCov M theta P = t_ID • rmaxCov H_ID sigmaIDSq P + u • S₂₃ := by
      have hu_eq : u • S₂₃ = t_EH • emaxCov H_EH P + t_S • cminCov M theta P := by
        dsimp only [S₂₃, a, b]; rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hu_pos.ne', mul_div_cancel₀ _ hu_pos.ne']
      rw [add_assoc, hu_eq]
    rw [hcombo]
    have hconc := (concaveOn_achievableRate H_ID hsigmaID).2
      (posSemidef_rmaxCov H_ID sigmaIDSq P) hS₂₃ ht_ID hu_pos.le (by linarith)
    rw [smul_eq_mul, smul_eq_mul] at hconc
    have hr₂₃ : 0 ≤ u * achievableRate H_ID sigmaIDSq S₂₃ :=
      mul_nonneg hu_pos.le (achievableRate_nonneg H_ID hsigmaID hS₂₃)
    linarith

/-- Every time-switching triple `(CRB_TS, R_TS, E_TS)` with positive target illumination belongs
to the achievable C-R-E region `creRegion`. -/
theorem timeSwitchingTriple_mem_creRegion {NID NEH M : ℕ} (hM : 0 < M) (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P t_ID t_EH t_S : ℝ}
    (hsigmaID : 0 < sigmaIDSq) (ht_ID : 0 ≤ t_ID) (ht_EH : 0 ≤ t_EH) (ht_S : 0 ≤ t_S)
    (ht_sum : t_ID + t_EH + t_S = 1) (hP : 0 ≤ P)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S).trace).re) :
    (timeSwitchingCrb NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P t_ID t_EH t_S,
      timeSwitchingRate H_ID sigmaIDSq P t_ID,
      timeSwitchingEnergy H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S) ∈
      creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P := by
  rw [mem_creRegion_iff]
  exact ⟨timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S,
    posSemidef_timeSwitchingCov H_ID H_EH theta sigmaIDSq ht_ID ht_EH ht_S hP,
    trace_timeSwitchingCov_le hM H_ID H_EH theta sigmaIDSq ht_ID ht_EH ht_S ht_sum hP,
    hill, le_rfl, timeSwitchingRate_le_achievableRate_timeSwitchingCov H_ID H_EH theta hsigmaID
      ht_ID ht_EH ht_S ht_sum hP,
    (harvestedEnergy_timeSwitchingCov_eq H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S).ge⟩

/-- Whenever `timeSwitchingCov` is feasible for Problem `(P1)`, its time-switching rate `R_TS`
is bounded above by the Problem `(P1)` optimal value `p1OptVal`. -/
theorem timeSwitchingRate_le_p1OptVal {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq sigmaIDSq P GammaEH GammaS t_ID t_EH t_S : ℝ}
    (hsigmaID : 0 < sigmaIDSq) (hP : 0 ≤ P)
    (ht_ID : 0 ≤ t_ID) (ht_EH : 0 ≤ t_EH) (ht_S : 0 ≤ t_S) (ht_sum : t_ID + t_EH + t_S = 1)
    (hfeas : timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S ∈
      p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) :
    timeSwitchingRate H_ID sigmaIDSq P t_ID ≤
      p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS :=
  (timeSwitchingRate_le_achievableRate_timeSwitchingCov H_ID H_EH theta hsigmaID
    ht_ID ht_EH ht_S ht_sum hP).trans
    (le_csSup (bddAbove_achievableRate_p1Feasible NS H_ID H_EH theta alpha L hsigmaID hP GammaEH
      GammaS) ⟨timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S, hfeas, rfl⟩)

/-- Whenever `Γ_EH ≤ E_TS`, `CRB_TS ≤ Γ_S`, and `timeSwitchingCov` has positive target
illumination, `timeSwitchingCov` belongs to the Problem `(P1)` feasible set `p1Feasible`. -/
theorem timeSwitchingCov_mem_p1Feasible {NID NEH M : ℕ} (hM : 0 < M) (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq sigmaIDSq P GammaEH GammaS t_ID t_EH t_S : ℝ}
    (ht_ID : 0 ≤ t_ID) (ht_EH : 0 ≤ t_EH) (ht_S : 0 ≤ t_S)
    (ht_sum : t_ID + t_EH + t_S = 1) (hP : 0 ≤ P)
    (hE : GammaEH ≤ timeSwitchingEnergy H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S)
    (hcrb : timeSwitchingCrb NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P t_ID t_EH t_S ≤
      GammaS)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S).trace).re) :
    timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S ∈
      p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
  ⟨posSemidef_timeSwitchingCov H_ID H_EH theta sigmaIDSq ht_ID ht_EH ht_S hP,
    hE.trans_eq
      (harvestedEnergy_timeSwitchingCov_eq H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S).symm,
    hill, hcrb,
    trace_timeSwitchingCov_le hM H_ID H_EH theta sigmaIDSq ht_ID ht_EH ht_S ht_sum hP⟩

/-- Whenever `Γ_EH ≤ E_TS`, `CRB_TS ≤ Γ_S`, and `timeSwitchingCov` has positive target
illumination (with `0 < σ_ID²`), the time-switching rate `R_TS` is bounded above by `p1OptVal`. -/
theorem timeSwitchingRate_le_p1OptVal_of_crb_le_energy_ge {NID NEH M : ℕ} (hM : 0 < M) (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq sigmaIDSq P GammaEH GammaS t_ID t_EH t_S : ℝ}
    (ht_ID : 0 ≤ t_ID) (ht_EH : 0 ≤ t_EH) (ht_S : 0 ≤ t_S)
    (ht_sum : t_ID + t_EH + t_S = 1) (hP : 0 ≤ P)
    (hE : GammaEH ≤ timeSwitchingEnergy H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S)
    (hcrb : timeSwitchingCrb NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P t_ID t_EH t_S ≤
      GammaS)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      timeSwitchingCov H_ID H_EH theta sigmaIDSq P t_ID t_EH t_S).trace).re)
    (hsigmaID : 0 < sigmaIDSq) :
    timeSwitchingRate H_ID sigmaIDSq P t_ID ≤
      p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS :=
  timeSwitchingRate_le_p1OptVal NS H_ID H_EH theta alpha L hsigmaID hP ht_ID ht_EH ht_S ht_sum
    (timeSwitchingCov_mem_p1Feasible hM NS H_ID H_EH theta alpha L ht_ID ht_EH ht_S ht_sum hP
      hE hcrb hill)

end TimeSwitchingBenchmark

/-! ### Section V: Line-of-Sight Identical-Channel Vertex Collapse (`γ = 0`) -/

section LosCollapse

private lemma rankOneSteering_ne_zero {M : ℕ} (hM : 0 < M) (theta : ℝ) {c : ℂ} (hc : c ≠ 0) :
    Matrix.of (fun (_ : Fin 1) j ↦ c * transmitSteering M theta j) ≠ 0 := by
  intro h0; have hent := congrFun (congrFun h0 0) ⟨0, hM⟩
  simp only [Matrix.of_apply, Matrix.zero_apply, transmitSteering_apply, steeringVec_apply] at hent
  exact mul_ne_zero hc (Complex.exp_ne_zero _) hent

private lemma rankOneSteering_gram_mulVec {M : ℕ} (theta : ℝ) (c : ℂ) (v : Fin M → ℂ) :
    let H : Matrix (Fin 1) (Fin M) ℂ :=
      Matrix.of fun (_ : Fin 1) j ↦ c * transmitSteering M theta j
    (Hᴴ * H) *ᵥ v = ((Complex.normSq c : ℂ) * (transmitSteering M theta ⬝ᵥ v)) •
      star (transmitSteering M theta) := by
  intro H; ext i
  simp only [H, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fin.sum_univ_one, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : star c * c = (Complex.normSq c : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.normSq_eq_norm_sq]
  calc star (c * transmitSteering M theta i) * (c * transmitSteering M theta j) * v j
      = (star c * c) * (transmitSteering M theta j * v j) *
          star (transmitSteering M theta i) := by rw [star_mul]; ring
    _ = (Complex.normSq c : ℂ) * (transmitSteering M theta j * v j) *
          star (transmitSteering M theta i) := by rw [hc]

private lemma rankOneSteering_eigenvector_outer {M : ℕ} (theta : ℝ)
    {c : ℂ} {μ : ℝ} (hμ : 0 < μ) {H : Matrix (Fin 1) (Fin M) ℂ}
    (hH : H = Matrix.of (fun (_ : Fin 1) j ↦ c * transmitSteering M theta j))
    {v₀ : Fin M → ℂ} (hv_norm : star v₀ ⬝ᵥ v₀ = 1)
    (hv_eig : (Hᴴ * H) *ᵥ v₀ = (μ : ℂ) • v₀) (P : ℝ) :
    ((P : ℝ) : ℂ) • Matrix.vecMulVec v₀ (star v₀) = cminCov M theta P := by
  let a := transmitSteering M theta
  have hgram := rankOneSteering_gram_mulVec theta c v₀; dsimp only at hgram; rw [← hH] at hgram
  have heq : (μ : ℂ) • v₀ = ((Complex.normSq c : ℂ) * (a ⬝ᵥ v₀)) • star a :=
    hv_eig.symm.trans hgram
  let β : ℂ := ((1 / μ : ℝ) : ℂ) * ((Complex.normSq c : ℂ) * (a ⬝ᵥ v₀))
  have hv₀_eq : v₀ = β • star a := by
    calc v₀ = (1 : ℂ) • v₀ := (one_smul ℂ v₀).symm
      _ = (((1 / μ : ℝ) : ℂ) * (μ : ℂ)) • v₀ := by
          rw [← Complex.ofReal_mul, one_div_mul_cancel hμ.ne', Complex.ofReal_one]
      _ = ((1 / μ : ℝ) : ℂ) • ((μ : ℂ) • v₀) := mul_smul _ _ _
      _ = β • star a := by rw [heq, smul_smul]
  have ha_norm : star (star a) ⬝ᵥ star a = (M : ℂ) := by
    rw [star_star, dotProduct_comm]; dsimp only [a]
    rw [transmitSteering_def, star_dotProduct_steeringVec]
  have hβ_norm : β * star β = ((1 / (M : ℝ) : ℝ) : ℂ) := by
    have h1 : star v₀ ⬝ᵥ v₀ = 1 := hv_norm
    rw [hv₀_eq, star_smul, smul_dotProduct, dotProduct_smul, ha_norm, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 : (β * star β) * (M : ℂ) = 1 := by
      calc (β * star β) * (M : ℂ) = star β * (β * (M : ℂ)) := by ring
        _ = 1 := h1
    rw [eq_one_div_of_mul_eq_one_left h2, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_div]
  change ((P : ℝ) : ℂ) • Matrix.vecMulVec v₀ (star v₀) =
    ((P / (M : ℝ) : ℝ) : ℂ) • Matrix.vecMulVec (star a) a
  ext i j; rw [hv₀_eq]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
    star_smul, star_star, smul_eq_mul]
  calc (P : ℂ) * (β * star (a i) * (star β * a j))
      = (P : ℂ) * (β * star β) * (star (a i) * a j) := by ring
    _ = (P : ℂ) * ((1 / (M : ℝ) : ℝ) : ℂ) * (star (a i) * a j) := by rw [hβ_norm]
    _ = ((P / (M : ℝ) : ℝ) : ℂ) * (star (a i) * a j) := by rw [← Complex.ofReal_mul, mul_one_div]

private lemma dominantRightSingularVec_eigenvector {NEH M : ℕ} (hM : 0 < M)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) :
    (H_EHᴴ * H_EH) *ᵥ dominantRightSingularVec H_EH =
      (((Matrix.toEuclideanLin H_EH).singularValues 0 ^ 2 : ℝ) : ℂ) •
        dominantRightSingularVec H_EH := by
  let T := Matrix.toEuclideanLin H_EH
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin M))) :=
    ⟨0, by simpa [finrank_euclideanSpace_fin] using hM⟩
  let v₀ := T.rightSingularBasis idx
  have hv₀ : dominantRightSingularVec H_EH = v₀.ofLp := by
    change (if h : 0 < M then
      (T.rightSingularBasis ⟨0, by simpa [finrank_euclideanSpace_fin] using h⟩).ofLp
      else 0) = v₀.ofLp
    simp only [hM, ↓reduceDIte]; rfl
  have hadj := T.adjoint_comp_self_rightSingularBasis idx; rw [LinearMap.comp_apply] at hadj
  have hidx0 : (idx : ℕ) = 0 := rfl; rw [hv₀]; ext i
  let ei : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (Pi.single i (1 : ℂ))
  have hinner_eq : ∀ w : EuclideanSpace ℂ (Fin M), inner ℂ ei w = w.ofLp i := by
    intro w; simp only [ei, PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have h1 : ((LinearMap.adjoint T (T v₀)).ofLp) i = ((H_EHᴴ * H_EH) *ᵥ v₀.ofLp) i := by
    rw [← hinner_eq, LinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, T, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, ei,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.star_def]; ring
  rw [← h1, hadj]
  change (((T.singularValues (idx : ℕ) ^ 2 : ℝ) : ℂ) • v₀).ofLp i =
    (((T.singularValues 0 ^ 2 : ℝ) : ℂ) • v₀).ofLp i
  rw [hidx0]

private lemma singularValues_zero_pos_of_ne_zero {N M : ℕ}
    {H : Matrix (Fin N) (Fin M) ℂ} (hH : H ≠ 0) :
    0 < (Matrix.toEuclideanLin H).singularValues 0 := by
  let T := Matrix.toEuclideanLin H
  rcases eq_or_lt_of_le (T.singularValues_nonneg 0) with h0 | hpos
  · exfalso
    have hall0 : ∀ k : Fin M, T.singularValues (k : ℕ) = 0 := fun k ↦
      le_antisymm ((T.singularValues_antitone (Nat.zero_le k)).trans h0.symm.le)
        (T.singularValues_nonneg k)
    obtain ⟨U, V, hsvd⟩ := exists_unitary_rect_svd H
    have hD0 : (Matrix.of fun (j : Fin N) (i : Fin M) ↦
        if (j : ℕ) = (i : ℕ) then (T.singularValues (i : ℕ) : ℂ) else 0) = 0 := by
      ext j i; simp [hall0 i]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul] at hsvd; exact hH hsvd
  · exact hpos

/-- For any nonzero rank-one channel `H = c · a_t(φ)^T` (`c ≠ 0`), the E-max transmit covariance
`emaxCov H P` equals `cminCov M φ P`. -/
theorem emaxCov_rankOneSteering_eq_cminCov {M : ℕ} (hM : 0 < M) (phi : ℝ)
    {c : ℂ} (hc : c ≠ 0) (H : Matrix (Fin 1) (Fin M) ℂ)
    (hH : H = Matrix.of (fun (_ : Fin 1) j ↦ c * transmitSteering M phi j)) (P : ℝ) :
    emaxCov H P = cminCov M phi P := by
  have hH_ne : H ≠ 0 := hH ▸ rankOneSteering_ne_zero hM phi hc
  have hμ : 0 < (Matrix.toEuclideanLin H).singularValues 0 ^ 2 :=
    sq_pos_of_pos (singularValues_zero_pos_of_ne_zero hH_ne)
  exact rankOneSteering_eigenvector_outer phi hμ hH
    (star_dotProduct_dominantRightSingularVec hM H)
    (dominantRightSingularVec_eigenvector hM H) P

/-- For any nonzero rank-one channel `H = c · a_t(φ)^T` (`c ≠ 0`) with `0 < σ_ID²` and `0 < P`,
the R-max transmit covariance `rmaxCov H σ_ID² P` equals `cminCov M φ P`. -/
theorem rmaxCov_rankOneSteering_eq_cminCov {M : ℕ} (hM : 0 < M) (phi : ℝ)
    {sigmaIDSq P : ℝ} (hsigmaIDSq : 0 < sigmaIDSq) (hP : 0 < P)
    {c : ℂ} (hc : c ≠ 0) (H : Matrix (Fin 1) (Fin M) ℂ)
    (hH : H = Matrix.of (fun (_ : Fin 1) j ↦ c * transmitSteering M phi j)) :
    rmaxCov H sigmaIDSq P = cminCov M phi P := by
  have hH_ne : H ≠ 0 := hH ▸ rankOneSteering_ne_zero hM phi hc
  obtain ⟨U, V, lam, _, hsvd, hrmax_eq⟩ :=
    exists_svd_waterfilling_rmaxCov hH_ne hsigmaIDSq hP
  let k₀ : Fin M := ⟨0, hM⟩
  let σ : Fin M → ℝ := fun k ↦ (Matrix.toEuclideanLin H).singularValues k
  let p_real : Fin M → ℝ := fun k ↦
    if 0 < σ k then max 0 (1 / lam - sigmaIDSq / σ k ^ 2) else 0
  let p : Fin M → ℂ := fun k ↦
    if 0 < σ k then ((max 0 (1 / lam - sigmaIDSq / σ k ^ 2) : ℝ) : ℂ) else 0
  have hp_cast : ∀ k : Fin M, p k = (p_real k : ℂ) := fun k ↦ by
    by_cases hσk : 0 < σ k <;> simp [p, p_real, hσk]
  change rmaxCov H sigmaIDSq P =
    (V : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal p * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ
    at hrmax_eq
  have hσ_zero : ∀ k : Fin M, k ≠ k₀ → σ k = 0 := by
    intro k hk; have hk1 : 1 ≤ (k : ℕ) := by
      have hne : (k : ℕ) ≠ 0 := fun h0 ↦ hk (Fin.ext h0); omega
    apply (Matrix.toEuclideanLin H).singularValues_of_finrank_le_right
    simpa [finrank_euclideanSpace_fin] using hk1
  have hp_zero : ∀ k : Fin M, k ≠ k₀ → p k = 0 := fun k hk ↦ by simp [p, hσ_zero k hk]
  have hV_left : (V : Matrix (Fin M) (Fin M) ℂ)ᴴ * (V : Matrix (Fin M) (Fin M) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.property
  have htr_rmax : (rmaxCov H sigmaIDSq P).trace = p k₀ := by
    rw [hrmax_eq]
    calc ((V : Matrix _ _ ℂ) * Matrix.diagonal p * (V : Matrix _ _ ℂ)ᴴ).trace
        = (((V : Matrix _ _ ℂ)ᴴ * (V : Matrix _ _ ℂ)) * Matrix.diagonal p).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = ∑ k : Fin M, p k := by rw [hV_left, Matrix.one_mul, Matrix.trace_diagonal]
      _ = p k₀ := Finset.sum_eq_single k₀ (fun k _ hk ↦ hp_zero k hk)
            (fun hmem ↦ absurd (Finset.mem_univ k₀) hmem)
  have hpk₀ : p k₀ = (P : ℂ) := by
    have htr_re := trace_rmaxCov_eq_of_ne_zero hH_ne hsigmaIDSq hP
    rw [htr_rmax, hp_cast k₀, Complex.ofReal_re] at htr_re; rw [hp_cast k₀, htr_re]
  let v₀ : Fin M → ℂ := fun i ↦ (V : Matrix (Fin M) (Fin M) ℂ) i k₀
  have hv₀_norm : star v₀ ⬝ᵥ v₀ = 1 := by
    have hent := congrFun (congrFun hV_left k₀) k₀
    simpa [v₀, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using hent
  have hrmax_rank1 : rmaxCov H sigmaIDSq P =
      ((P : ℝ) : ℂ) • Matrix.vecMulVec v₀ (star v₀) := by
    rw [hrmax_eq]; ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, v₀]
    rw [Finset.sum_eq_single k₀ _ (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    · simp [hpk₀]; ring
    · intro k _ hk; rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk])
        (fun h ↦ absurd (Finset.mem_univ k) h)]; simp [hp_zero k hk]
  let D : Matrix (Fin 1) (Fin M) ℂ :=
    Matrix.of fun (j : Fin 1) (i : Fin M) ↦ if (j : ℕ) = (i : ℕ) then (σ i : ℂ) else 0
  have hU_left : (U : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * (U : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have hgram_svd : (Hᴴ * H) * (V : Matrix (Fin M) (Fin M) ℂ) =
      (V : Matrix (Fin M) (Fin M) ℂ) * (Dᴴ * D) := by
    have hH_eq : H = (U : Matrix (Fin 1) (Fin 1) ℂ) * D * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ :=
      hsvd
    calc (Hᴴ * H) * (V : Matrix (Fin M) (Fin M) ℂ)
        = (V : Matrix _ _ ℂ) * Dᴴ * ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * D *
            ((V : Matrix _ _ ℂ)ᴴ * (V : Matrix _ _ ℂ)) := by
          rw [hH_eq]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (V : Matrix (Fin M) (Fin M) ℂ) * (Dᴴ * D) := by
          rw [hU_left, hV_left, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDD : ∀ l : Fin M, (Dᴴ * D) l k₀ =
      if l = k₀ then ((σ k₀ ^ 2 : ℝ) : ℂ) else 0 := by
    intro l; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, Matrix.of_apply,
      Fin.sum_univ_one, Fin.val_zero, k₀]
    by_cases hl : l = ⟨0, hM⟩
    · subst hl; simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
    · have hl_ne : (0 : ℕ) ≠ (l : ℕ) := fun h0 ↦ hl (Fin.ext h0.symm); simp [hl, hl_ne]
  have hv₀_eig : (Hᴴ * H) *ᵥ v₀ = ((σ k₀ ^ 2 : ℝ) : ℂ) • v₀ := by
    ext i; have hent := congrFun (congrFun hgram_svd i) k₀
    have hcol : ((Hᴴ * H) * (V : Matrix (Fin M) (Fin M) ℂ)) i k₀ =
        ((Hᴴ * H) *ᵥ v₀) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v₀]
    rw [hcol] at hent; rw [hent]
    simp only [Matrix.mul_apply, hDD, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, v₀]; ring
  have hσk₀_pos : 0 < σ k₀ ^ 2 :=
    sq_pos_of_pos (singularValues_zero_pos_of_ne_zero hH_ne)
  rw [hrmax_rank1]
  exact rankOneSteering_eigenvector_outer phi hσk₀_pos hH hv₀_norm hv₀_eig P

/-- Line-of-sight identical-channel collapse (`γ = 0`): when `H_ID` and `H_EH` are nonzero LoS
channels aligned with `transmitSteering M theta`, the R-max, E-max, and C-min covariances and
Pareto vertices all collapse to `cminCov M theta P` and `cminVertex`. -/
theorem los_aligned_vertices_collapse {M : ℕ} (hM : 0 < M) (NS : ℕ)
    {theta : ℝ} (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P : ℝ}
    (hsigmaIDSq : 0 < sigmaIDSq) (hP : 0 < P)
    {alpha_ID alpha_EH : ℂ} (hID : alpha_ID ≠ 0) (hEH : alpha_EH ≠ 0)
    (H_ID : Matrix (Fin 1) (Fin M) ℂ)
    (hH_ID : H_ID = Matrix.of (fun (_ : Fin 1) j ↦ alpha_ID * transmitSteering M theta j))
    (H_EH : Matrix (Fin 1) (Fin M) ℂ)
    (hH_EH : H_EH = Matrix.of (fun (_ : Fin 1) j ↦ alpha_EH * transmitSteering M theta j)) :
    rmaxCov H_ID sigmaIDSq P = cminCov M theta P ∧
      emaxCov H_EH P = cminCov M theta P ∧
      rmaxVertex NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P =
        cminVertex NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P ∧
      emaxVertex NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P =
        cminVertex NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P := by
  have hrmax := rmaxCov_rankOneSteering_eq_cminCov hM theta hsigmaIDSq hP hID H_ID hH_ID
  have hemax := emaxCov_rankOneSteering_eq_cminCov hM theta hEH H_EH hH_EH P
  have hvertex_congr : ∀ {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ}, S₁ = S₂ →
      (crb NS M theta alpha L sigmaSSq S₁, achievableRate H_ID sigmaIDSq S₁,
        harvestedEnergy H_EH S₁) =
      (crb NS M theta alpha L sigmaSSq S₂, achievableRate H_ID sigmaIDSq S₂,
        harvestedEnergy H_EH S₂) := fun h ↦ by rw [h]
  exact ⟨hrmax, hemax, hvertex_congr hrmax, hvertex_congr hemax⟩

/-- Under aligned rank-one LoS channels (`γ = 0`) and `M < N_S`, `cminVertex` simultaneously
achieves the best CRB, highest rate, and highest energy across the entire `creRegion`, so the
Pareto boundary collapses to the singleton `{cminVertex}`. -/
theorem los_aligned_pareto_boundary_singleton {M NS L : ℕ} (hNM : M < NS) (hM : 0 < M)
    (hL : 0 < L) {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P : ℝ} (hsigmaSSq : 0 < sigmaSSq) (hsigmaIDSq : 0 < sigmaIDSq)
    (hP : 0 < P) {alpha_ID alpha_EH : ℂ} (hID : alpha_ID ≠ 0) (hEH : alpha_EH ≠ 0)
    (H_ID : Matrix (Fin 1) (Fin M) ℂ)
    (hH_ID : H_ID = Matrix.of (fun (_ : Fin 1) j ↦ alpha_ID * transmitSteering M theta j))
    (H_EH : Matrix (Fin 1) (Fin M) ℂ)
    (hH_EH : H_EH = Matrix.of (fun (_ : Fin 1) j ↦ alpha_EH * transmitSteering M theta j)) :
    let C := creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
    let pt₀ := cminVertex NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
    pt₀ ∈ C ∧
      (∀ pt ∈ C, pt₀.1 ≤ pt.1 ∧ pt.2.1 ≤ pt₀.2.1 ∧ pt.2.2 ≤ pt₀.2.2) ∧
      ∀ pt : ℝ × ℝ × ℝ, IsParetoOptimal C pt ↔ pt = pt₀ := by
  intro C pt₀
  have hNS_pos : 0 < NS := hM.trans hNM
  have hill₀ : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      cminCov M theta P).trace).re := by
    rw [re_trace_targetResponse_gram_mul_cminCov NS hM theta P]
    have hNS_r : (0 : ℝ) < (NS : ℝ) := by exact_mod_cast hNS_pos
    have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    positivity
  have hpt₀_mem : pt₀ ∈ C := by
    rw [mem_creRegion_iff]
    exact ⟨cminCov M theta P, posSemidef_cminCov M theta hP.le, (trace_cminCov_eq hM theta P).le,
      hill₀, le_rfl, le_rfl, le_rfl⟩
  have hrmax_cov := rmaxCov_rankOneSteering_eq_cminCov hM theta hsigmaIDSq hP hID H_ID hH_ID
  have hemax_cov := emaxCov_rankOneSteering_eq_cminCov hM theta hEH H_EH hH_EH P
  have hdom : ∀ pt ∈ C, pt₀.1 ≤ pt.1 ∧ pt.2.1 ≤ pt₀.2.1 ∧ pt.2.2 ≤ pt₀.2.2 := by
    intro pt hpt
    rw [mem_creRegion_iff] at hpt
    obtain ⟨S, hS_psd, htrS, hillS, hcrbS, hrS, heS⟩ := hpt
    refine ⟨?_, ?_, ?_⟩
    · exact (isMinOn_crb_cminCov hNM hM hL hcos halpha hsigmaSSq hP
        ⟨hS_psd, htrS, hillS⟩).trans hcrbS
    · have hrmax := isMaxOn_achievableRate_rmaxCov H_ID hsigmaIDSq hP.le ⟨hS_psd, htrS⟩
      change achievableRate H_ID sigmaIDSq S ≤
        achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P) at hrmax
      rw [hrmax_cov] at hrmax
      exact hrS.trans hrmax
    · have hemax := isMaxOn_harvestedEnergy_emaxCov H_EH P ⟨hS_psd, htrS⟩
      change harvestedEnergy H_EH S ≤ harvestedEnergy H_EH (emaxCov H_EH P) at hemax
      rw [hemax_cov] at hemax
      exact heS.trans hemax
  refine ⟨hpt₀_mem, hdom, fun pt ↦ ⟨fun hpareto ↦ ?_, ?_⟩⟩
  · have h := hdom pt hpareto.1
    exact (hpareto.2 pt₀ hpt₀_mem h.1 h.2.1 h.2.2).symm
  · rintro rfl
    refine ⟨hpt₀_mem, fun pt' hpt' hc hr he ↦ ?_⟩
    have h := hdom pt' hpt'
    rcases pt' with ⟨c', r', e'⟩
    ext <;> dsimp at hc hr he h ⊢ <;> linarith

end LosCollapse

/-! ### Section V: Line-of-Sight Orthogonal-Channel Competing Objectives (`γ = 1`) -/

section LosOrthogonal

/-- Two ULA transmit steering vectors `a_t(φ₁)` and `a_t(φ₂)` are orthogonal whenever
`sin φ₂ - sin φ₁ = 2 m / M` for an integer `m` not divisible by `M` (`0 < M`). -/
theorem star_dotProduct_transmitSteering_eq_zero_of_sin_sub {M : ℕ} (hM : 0 < M)
    {phi1 phi2 : ℝ} {m : ℤ} (hm : ¬ ((M : ℤ) ∣ m))
    (hsin : Real.sin phi2 - Real.sin phi1 = 2 * (m : ℝ) / (M : ℝ)) :
    star (transmitSteering M phi1) ⬝ᵥ transmitSteering M phi2 = 0 := by
  let c : ℂ := Complex.exp (Complex.I * ((-((M : ℝ) - 1) * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ))
  let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ))
  have hM_ne_r : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm : ∀ k : Fin M,
      star (transmitSteering M phi1 k) * transmitSteering M phi2 k = c * z ^ (k : ℕ) := by
    intro k
    rw [transmitSteering_apply, transmitSteering_apply, steeringVec_apply, steeringVec_apply,
      RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hdiff_r : -(steeringPhaseCoeff M k * Real.pi * Real.sin phi1) +
        steeringPhaseCoeff M k * Real.pi * Real.sin phi2 =
        -((M : ℝ) - 1) * Real.pi * (m : ℝ) / (M : ℝ) +
          ((k : ℕ) : ℝ) * (2 * Real.pi * (m : ℝ) / (M : ℝ)) := by
      calc -(steeringPhaseCoeff M k * Real.pi * Real.sin phi1) +
            steeringPhaseCoeff M k * Real.pi * Real.sin phi2
          = ((2 * (k : ℝ) - ((M : ℝ) - 1)) / 2 * Real.pi) *
              (Real.sin phi2 - Real.sin phi1) := by
            rw [steeringPhaseCoeff_def]; ring
        _ = ((2 * (k : ℝ) - ((M : ℝ) - 1)) / 2 * Real.pi) * (2 * (m : ℝ) / (M : ℝ)) := by
            rw [hsin]
        _ = -((M : ℝ) - 1) * Real.pi * (m : ℝ) / (M : ℝ) +
              ((k : ℕ) : ℝ) * (2 * Real.pi * (m : ℝ) / (M : ℝ)) := by ring
    have hdiff : -Complex.I * ((steeringPhaseCoeff M k * Real.pi * Real.sin phi1 : ℝ) : ℂ) +
        Complex.I * ((steeringPhaseCoeff M k * Real.pi * Real.sin phi2 : ℝ) : ℂ) =
        Complex.I * ((-((M : ℝ) - 1) * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) +
          ((k : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
      calc -Complex.I * ((steeringPhaseCoeff M k * Real.pi * Real.sin phi1 : ℝ) : ℂ) +
            Complex.I * ((steeringPhaseCoeff M k * Real.pi * Real.sin phi2 : ℝ) : ℂ)
          = Complex.I * ((-(steeringPhaseCoeff M k * Real.pi * Real.sin phi1) +
              steeringPhaseCoeff M k * Real.pi * Real.sin phi2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = Complex.I * ((-((M : ℝ) - 1) * Real.pi * (m : ℝ) / (M : ℝ) +
              ((k : ℕ) : ℝ) * (2 * Real.pi * (m : ℝ) / (M : ℝ)) : ℝ) : ℂ) := by rw [hdiff_r]
        _ = Complex.I * ((-((M : ℝ) - 1) * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) +
              ((k : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
            push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_nat_mul]
  have hsum : star (transmitSteering M phi1) ⬝ᵥ transmitSteering M phi2 =
      c * ∑ k ∈ Finset.range M, z ^ k := by
    simp only [dotProduct, Pi.star_apply, hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hzM : z ^ M = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    have hreal : (M : ℝ) * (2 * Real.pi * (m : ℝ) / (M : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      field_simp [hM_ne_r]
    have hexp : ((M : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
        ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((M : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ))
          = Complex.I * (((M : ℝ) * (2 * Real.pi * (m : ℝ) / (M : ℝ)) : ℝ) : ℂ) := by
            push_cast; ring
        _ = Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hreal]
        _ = ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz1
    have him := congrArg Complex.im hn
    have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_pos.ne'
    have him_eq : 2 * Real.pi * (m : ℝ) / (M : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        using him
    have hdiv : (m : ℝ) / (M : ℝ) = (n : ℝ) := by
      have h1 : (2 * Real.pi) * ((m : ℝ) / (M : ℝ)) = (2 * Real.pi) * (n : ℝ) := by
        calc (2 * Real.pi) * ((m : ℝ) / (M : ℝ))
            = 2 * Real.pi * (m : ℝ) / (M : ℝ) := by ring
          _ = (n : ℝ) * (2 * Real.pi) := him_eq
          _ = (2 * Real.pi) * (n : ℝ) := by ring
      exact mul_left_cancel₀ h2pi_ne h1
    have hcast : (m : ℝ) = ((n * (M : ℤ) : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast, ← hdiv]
      field_simp [hM_ne_r]
    have hm_eq : m = n * (M : ℤ) := Int.cast_injective hcast
    exact hm ⟨n, by rw [hm_eq, mul_comm]⟩
  have hgeom : ∑ k ∈ Finset.range M, z ^ k = 0 := by
    have hmul := geom_sum_mul z M
    rw [hzM, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz_ne1)
  rw [hsum, hgeom, mul_zero]

private lemma vecMulVec_mulVec_orth {M : ℕ} (u v w : Fin M → ℂ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_left_comm, mul_comm, Finset.mul_sum]

private lemma dotProduct_star_eq_zero_of_star_dotProduct {M : ℕ} {u v : Fin M → ℂ}
    (h : star u ⬝ᵥ v = 0) : u ⬝ᵥ star v = 0 := by
  have hs := congrArg star h
  rw [star_zero] at hs
  have heq : star (star u ⬝ᵥ v) = u ⬝ᵥ star v := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
  exact heq.symm.trans hs

private lemma rankOneSteering_mul_cminCov_mul_conjTranspose_eq_zero {M : ℕ}
    (psi phi : ℝ) (c : ℂ) (P : ℝ)
    (horth : star (transmitSteering M psi) ⬝ᵥ transmitSteering M phi = 0) :
    let H : Matrix (Fin 1) (Fin M) ℂ :=
      Matrix.of fun (_ : Fin 1) j ↦ c * transmitSteering M psi j
    H * cminCov M phi P * Hᴴ = 0 := by
  intro H
  have hdot : transmitSteering M psi ⬝ᵥ star (transmitSteering M phi) = 0 :=
    dotProduct_star_eq_zero_of_star_dotProduct horth
  change H * (((P / (M : ℝ) : ℝ) : ℂ) •
    Matrix.vecMulVec (star (transmitSteering M phi)) (transmitSteering M phi)) * Hᴴ = 0
  ext i j
  fin_cases i; fin_cases j
  simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply, smul_eq_mul, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hfac : (∑ k : Fin M, (c * transmitSteering M psi k) *
      (((P / (M : ℝ) : ℝ) : ℂ) * (star (transmitSteering M phi k) *
        transmitSteering M phi l))) =
      c * ((P / (M : ℝ) : ℝ) : ℂ) * transmitSteering M phi l *
        (transmitSteering M psi ⬝ᵥ star (transmitSteering M phi)) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfac, hdot, mul_zero, zero_mul]

private lemma rankOneSteering_mul_cminCov_mul_conjTranspose_self {M : ℕ} (hM : 0 < M)
    (phi : ℝ) (c : ℂ) (P : ℝ) :
    let H : Matrix (Fin 1) (Fin M) ℂ :=
      Matrix.of fun (_ : Fin 1) j ↦ c * transmitSteering M phi j
    H * cminCov M phi P * Hᴴ = Matrix.of ![![((P * (M : ℝ) * Complex.normSq c : ℝ) : ℂ)]] := by
  intro H
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have ha1 : transmitSteering M phi ⬝ᵥ star (transmitSteering M phi) = (M : ℂ) := by
    rw [dotProduct_comm, transmitSteering_def, star_dotProduct_steeringVec]
  have ha2 : star (transmitSteering M phi) ⬝ᵥ transmitSteering M phi = (M : ℂ) := by
    rw [transmitSteering_def, star_dotProduct_steeringVec]
  have hc : c * star c = (Complex.normSq c : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
  change H * (((P / (M : ℝ) : ℝ) : ℂ) •
    Matrix.vecMulVec (star (transmitSteering M phi)) (transmitSteering M phi)) * Hᴴ = _
  ext i j
  fin_cases i; fin_cases j
  simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply, smul_eq_mul, Matrix.cons_val_fin_one]
  have hinner : ∀ l : Fin M,
      (∑ k : Fin M, (c * transmitSteering M phi k) *
        (((P / (M : ℝ) : ℝ) : ℂ) * (star (transmitSteering M phi k) *
          transmitSteering M phi l))) =
        c * ((P / (M : ℝ) : ℝ) : ℂ) * (M : ℂ) * transmitSteering M phi l := by
    intro l
    have hfac : (∑ k : Fin M, (c * transmitSteering M phi k) *
        (((P / (M : ℝ) : ℝ) : ℂ) * (star (transmitSteering M phi k) *
          transmitSteering M phi l))) =
        c * ((P / (M : ℝ) : ℝ) : ℂ) *
          (transmitSteering M phi ⬝ᵥ star (transmitSteering M phi)) *
          transmitSteering M phi l := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfac, ha1]
  have hsum_eq : (∑ x : Fin M, (∑ x_1 : Fin M, (c * transmitSteering M phi x_1) *
      (((P / (M : ℝ) : ℝ) : ℂ) * (star (transmitSteering M phi x_1) *
        transmitSteering M phi x))) * star (c * transmitSteering M phi x)) =
      ∑ l : Fin M, c * ((P / (M : ℝ) : ℝ) : ℂ) * (M : ℂ) * transmitSteering M phi l *
        star (c * transmitSteering M phi l) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hinner l]
  rw [hsum_eq]
  have houter : (∑ l : Fin M, c * ((P / (M : ℝ) : ℝ) : ℂ) * (M : ℂ) * transmitSteering M phi l *
      star (c * transmitSteering M phi l)) =
      (c * star c) * ((P / (M : ℝ) : ℝ) : ℂ) * (M : ℂ) *
        (star (transmitSteering M phi) ⬝ᵥ transmitSteering M phi) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, star_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [houter, hc, ha2, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  field_simp [hM_ne]

private lemma crbIllum_and_denom_cminCov_eq_zero_of_orth (NS : ℕ) {M : ℕ}
    (theta phi : ℝ) (P : ℝ)
    (horth : star (transmitSteering M theta) ⬝ᵥ transmitSteering M phi = 0) :
    (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * cminCov M phi P).trace).re = 0 ∧
      crbDenom NS M theta (cminCov M phi P) = 0 := by
  have hdot : transmitSteering M phi ⬝ᵥ star (transmitSteering M theta) = 0 := by
    rw [dotProduct_comm]; exact horth
  have hmulVec : cminCov M phi P *ᵥ star (transmitSteering M theta) = 0 := by
    change (((P / (M : ℝ) : ℝ) : ℂ) •
      Matrix.vecMulVec (star (transmitSteering M phi)) (transmitSteering M phi)) *ᵥ
        star (transmitSteering M theta) = 0
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_orth, hdot, zero_smul, smul_zero]
  have hill0 : (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      cminCov M phi P).trace).re = 0 := by
    rw [re_trace_targetResponse_gram_mul, hmulVec, dotProduct_zero, Complex.zero_re, mul_zero]
  have hq12 : transmitSteering M theta ⬝ᵥ
      (cminCov M phi P *ᵥ star (steeringVecDeriv M theta)) = 0 := by
    change transmitSteering M theta ⬝ᵥ
      ((((P / (M : ℝ) : ℝ) : ℂ) •
        Matrix.vecMulVec (star (transmitSteering M phi)) (transmitSteering M phi)) *ᵥ
          star (steeringVecDeriv M theta)) = 0
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_orth, dotProduct_smul, dotProduct_smul]
    have hdot' : transmitSteering M theta ⬝ᵥ star (transmitSteering M phi) = 0 :=
      dotProduct_star_eq_zero_of_star_dotProduct horth
    rw [hdot', smul_zero, smul_zero]
  have hden0 : crbDenom NS M theta (cminCov M phi P) = 0 := by
    rw [crbDenom_eq_ula_decomp]
    simp only [hmulVec, dotProduct_zero, Complex.zero_re, star_star, hq12, Complex.normSq_zero,
      mul_zero, zero_mul, sub_zero, add_zero]
    ring
  exact ⟨hill0, hden0⟩

/-- Inhabitedness witness for the orthogonal LoS angle choice (`γ = 1`) whenever `4 ≤ M`:
`sin (arcsin (2 / M)) = 2 / M` and `sin (arcsin (4 / M)) = 4 / M`. -/
theorem sin_arcsin_two_and_four_div {M : ℕ} (hM : 4 ≤ M) :
    Real.sin (Real.arcsin (2 / (M : ℝ))) = 2 / (M : ℝ) ∧
      Real.sin (Real.arcsin (4 / (M : ℝ))) = 4 / (M : ℝ) := by
  have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  refine ⟨Real.sin_arcsin ?_ ?_, Real.sin_arcsin ?_ ?_⟩
  · linarith [div_nonneg zero_le_two hM_pos.le]
  · rw [div_le_one hM_pos]; linarith
  · linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM_pos.le]
  · rw [div_le_one hM_pos]; linarith

/-- Line-of-sight orthogonal-channel competing objectives (`γ = 1`): for `4 ≤ M`, `M < N_S`,
target angle `θ = 0`, and orthogonal LoS channels `H_ID = α_ID a_t(θ_ID)^T`,
`H_EH = α_EH a_t(θ_EH)^T` with `sin θ_ID = 2 / M` and `sin θ_EH = 4 / M`, the three steering
vectors are pairwise orthogonal and optimizing any one vertex yields zero rate, zero harvested
energy, or singular CRB Fisher information (zero target illumination) for the remaining two
metrics. -/
theorem los_orthogonal_competing_objectives {M NS L : ℕ} (hM : 4 ≤ M) (hNM : M < NS)
    (hL : 0 < L) {theta_ID theta_EH : ℝ}
    (hsinID : Real.sin theta_ID = 2 / (M : ℝ)) (hsinEH : Real.sin theta_EH = 4 / (M : ℝ))
    {alpha : ℂ} (halpha : alpha ≠ 0) {sigmaSSq sigmaIDSq P : ℝ}
    (hsigmaSSq : 0 < sigmaSSq) (hsigmaIDSq : 0 < sigmaIDSq) (hP : 0 < P)
    {alpha_ID alpha_EH : ℂ} (hID : alpha_ID ≠ 0) (hEH : alpha_EH ≠ 0)
    (H_ID : Matrix (Fin 1) (Fin M) ℂ)
    (hH_ID : H_ID = Matrix.of (fun (_ : Fin 1) j ↦ alpha_ID * transmitSteering M theta_ID j))
    (H_EH : Matrix (Fin 1) (Fin M) ℂ)
    (hH_EH : H_EH = Matrix.of (fun (_ : Fin 1) j ↦ alpha_EH * transmitSteering M theta_EH j)) :
    let S_EH := emaxCov H_EH P
    let S_ID := rmaxCov H_ID sigmaIDSq P
    let S_S := cminCov M 0 P
    star (transmitSteering M 0) ⬝ᵥ transmitSteering M theta_ID = 0 ∧
    star (transmitSteering M 0) ⬝ᵥ transmitSteering M theta_EH = 0 ∧
    star (transmitSteering M theta_ID) ⬝ᵥ transmitSteering M theta_EH = 0 ∧
    (harvestedEnergy H_EH S_EH = P * (M : ℝ) * Complex.normSq alpha_EH ∧
      achievableRate H_ID sigmaIDSq S_EH = 0 ∧
      (((targetResponse NS M 0)ᴴ * targetResponse NS M 0 * S_EH).trace).re = 0 ∧
      crbDenom NS M 0 S_EH = 0 ∧
      ∀ GammaEH GammaS, S_EH ∉ p1Feasible NS H_EH 0 alpha L sigmaSSq P GammaEH GammaS) ∧
    (achievableRate H_ID sigmaIDSq S_ID =
        Real.logb 2 (1 + P * (M : ℝ) * Complex.normSq alpha_ID / sigmaIDSq) ∧
      harvestedEnergy H_EH S_ID = 0 ∧
      (((targetResponse NS M 0)ᴴ * targetResponse NS M 0 * S_ID).trace).re = 0 ∧
      crbDenom NS M 0 S_ID = 0 ∧
      ∀ GammaEH GammaS, S_ID ∉ p1Feasible NS H_EH 0 alpha L sigmaSSq P GammaEH GammaS) ∧
    (IsMinOn (crb NS M 0 alpha L sigmaSSq)
        {S : Matrix (Fin M) (Fin M) ℂ |
          S.PosSemidef ∧ (S.trace).re ≤ P ∧
            0 < (((targetResponse NS M 0)ᴴ * targetResponse NS M 0 * S).trace).re}
        S_S ∧
      achievableRate H_ID sigmaIDSq S_S = 0 ∧
      harvestedEnergy H_EH S_S = 0) := by
  intro S_EH S_ID S_S
  have hM_pos : 0 < M := by omega
  have hndiv1 : ¬ ((M : ℤ) ∣ (1 : ℤ)) := fun hdiv ↦ by
    have hle : M ≤ 1 := by exact_mod_cast Int.le_of_dvd zero_lt_one hdiv
    omega
  have hndiv2 : ¬ ((M : ℤ) ∣ (2 : ℤ)) := fun hdiv ↦ by
    have hle : M ≤ 2 := by exact_mod_cast Int.le_of_dvd two_pos hdiv
    omega
  have h0_ID : star (transmitSteering M 0) ⬝ᵥ transmitSteering M theta_ID = 0 :=
    star_dotProduct_transmitSteering_eq_zero_of_sin_sub hM_pos (m := 1) hndiv1
      (by simp [hsinID])
  have h0_EH : star (transmitSteering M 0) ⬝ᵥ transmitSteering M theta_EH = 0 :=
    star_dotProduct_transmitSteering_eq_zero_of_sin_sub hM_pos (m := 2) hndiv2
      (by simp [hsinEH]; norm_num)
  have hID_EH : star (transmitSteering M theta_ID) ⬝ᵥ transmitSteering M theta_EH = 0 :=
    star_dotProduct_transmitSteering_eq_zero_of_sin_sub hM_pos (m := 1) hndiv1
      (by rw [hsinEH, hsinID]; ring)
  have hID_0 : star (transmitSteering M theta_ID) ⬝ᵥ transmitSteering M 0 = 0 :=
    star_dotProduct_transmitSteering_eq_zero_of_sin_sub hM_pos (m := -1)
      (fun hdiv ↦ hndiv1 (dvd_neg.mp hdiv)) (by simp [hsinID, neg_div])
  have hEH_0 : star (transmitSteering M theta_EH) ⬝ᵥ transmitSteering M 0 = 0 :=
    star_dotProduct_transmitSteering_eq_zero_of_sin_sub hM_pos (m := -2)
      (fun hdiv ↦ hndiv2 (dvd_neg.mp hdiv)) (by simp [hsinEH]; ring)
  have hEH_ID : star (transmitSteering M theta_EH) ⬝ᵥ transmitSteering M theta_ID = 0 :=
    star_dotProduct_transmitSteering_eq_zero_of_sin_sub hM_pos (m := -1)
      (fun hdiv ↦ hndiv1 (dvd_neg.mp hdiv)) (by rw [hsinID, hsinEH]; ring)
  have hSEH_eq : S_EH = cminCov M theta_EH P :=
    emaxCov_rankOneSteering_eq_cminCov hM_pos theta_EH hEH H_EH hH_EH P
  have hSID_eq : S_ID = cminCov M theta_ID P :=
    rmaxCov_rankOneSteering_eq_cminCov hM_pos theta_ID hsigmaIDSq hP hID H_ID hH_ID
  have hE_SEH : harvestedEnergy H_EH S_EH = P * (M : ℝ) * Complex.normSq alpha_EH := by
    rw [hSEH_eq, harvestedEnergy_def, hH_EH]
    have hmul := rankOneSteering_mul_cminCov_mul_conjTranspose_self hM_pos theta_EH alpha_EH P
    dsimp only at hmul
    rw [hmul]
    simp [Matrix.trace]
  have hR_SEH : achievableRate H_ID sigmaIDSq S_EH = 0 := by
    rw [hSEH_eq, achievableRate_def, idNoisePlusSignal_def, hH_ID]
    have h0 := rankOneSteering_mul_cminCov_mul_conjTranspose_eq_zero
      theta_ID theta_EH alpha_ID P hID_EH
    dsimp only at h0
    rw [h0, smul_zero, add_zero, Matrix.det_one, Complex.one_re, Real.logb_one]
  have hcrb_SEH := crbIllum_and_denom_cminCov_eq_zero_of_orth NS 0 theta_EH P h0_EH
  rw [← hSEH_eq] at hcrb_SEH
  have hnot_SEH : ∀ GammaEH GammaS,
      S_EH ∉ p1Feasible NS H_EH 0 alpha L sigmaSSq P GammaEH GammaS := by
    intro GammaEH GammaS hfeas
    have hill := hfeas.2.2.1
    rw [hcrb_SEH.1] at hill
    exact lt_irrefl 0 hill
  have hR_SID : achievableRate H_ID sigmaIDSq S_ID =
      Real.logb 2 (1 + P * (M : ℝ) * Complex.normSq alpha_ID / sigmaIDSq) := by
    rw [hSID_eq, achievableRate_def, idNoisePlusSignal_def, hH_ID]
    have hmul := rankOneSteering_mul_cminCov_mul_conjTranspose_self hM_pos theta_ID alpha_ID P
    dsimp only at hmul
    rw [hmul]
    have hdet : (1 + ((1 / sigmaIDSq : ℝ) : ℂ) •
        Matrix.of ![![((P * (M : ℝ) * Complex.normSq alpha_ID : ℝ) : ℂ)]]).det =
        ((1 + P * (M : ℝ) * Complex.normSq alpha_ID / sigmaIDSq : ℝ) : ℂ) := by
      rw [Matrix.det_fin_one]
      simp [div_eq_inv_mul]
    rw [hdet, Complex.ofReal_re]
  have hE_SID : harvestedEnergy H_EH S_ID = 0 := by
    rw [hSID_eq, harvestedEnergy_def, hH_EH]
    have h0 := rankOneSteering_mul_cminCov_mul_conjTranspose_eq_zero
      theta_EH theta_ID alpha_EH P hEH_ID
    dsimp only at h0
    rw [h0, Matrix.trace_zero, Complex.zero_re]
  have hcrb_SID := crbIllum_and_denom_cminCov_eq_zero_of_orth NS 0 theta_ID P h0_ID
  rw [← hSID_eq] at hcrb_SID
  have hnot_SID : ∀ GammaEH GammaS,
      S_ID ∉ p1Feasible NS H_EH 0 alpha L sigmaSSq P GammaEH GammaS := by
    intro GammaEH GammaS hfeas
    have hill := hfeas.2.2.1
    rw [hcrb_SID.1] at hill
    exact lt_irrefl 0 hill
  have hR_SS : achievableRate H_ID sigmaIDSq S_S = 0 := by
    dsimp only [S_S]
    rw [achievableRate_def, idNoisePlusSignal_def, hH_ID]
    have h0 := rankOneSteering_mul_cminCov_mul_conjTranspose_eq_zero
      theta_ID 0 alpha_ID P hID_0
    dsimp only at h0
    rw [h0, smul_zero, add_zero, Matrix.det_one, Complex.one_re, Real.logb_one]
  have hE_SS : harvestedEnergy H_EH S_S = 0 := by
    dsimp only [S_S]
    rw [harvestedEnergy_def, hH_EH]
    have h0 := rankOneSteering_mul_cminCov_mul_conjTranspose_eq_zero
      theta_EH 0 alpha_EH P hEH_0
    dsimp only at h0
    rw [h0, Matrix.trace_zero, Complex.zero_re]
  have hmin_SS := isMinOn_crb_cminCov hNM hM_pos hL (by simp : Real.cos 0 ≠ 0) halpha
    hsigmaSSq hP
  exact ⟨h0_ID, h0_EH, hID_EH,
    ⟨hE_SEH, hR_SEH, hcrb_SEH.1, hcrb_SEH.2, hnot_SEH⟩,
    ⟨hR_SID, hE_SID, hcrb_SID.1, hcrb_SID.2, hnot_SID⟩,
    ⟨hmin_SS, hR_SS, hE_SS⟩⟩

end LosOrthogonal

end Papers.arxiv_2210_16716
