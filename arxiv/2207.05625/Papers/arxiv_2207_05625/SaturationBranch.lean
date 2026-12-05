module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v1),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05625.CompositionalFlow
public import Papers.arxiv_2207_05625.HugoniotLocus

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Darcy Velocity Jump Ratio and Buckley–Leverett Saturation Branch

Formalization of the second part of Section 5 of A. C. Alvarez, J. Bruining, and
D. Marchesin, *Nonlinear wave interactions in geochemical modeling* (`arXiv:2207.05625v1`),
establishing the post-shock Darcy velocity elimination and ratio formula across Rankine–Hugoniot
discontinuities, the Buckley–Leverett saturation branch of the projected Hugoniot locus together
with its shock-speed characterization, and concrete `IsParamSShapedFlow` geochemical witnesses
and counterexamples at physical porosity `0 < φ < 1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_05625.rankineHugoniot_darcyVelocity_mul_eq`,
  `Papers.arxiv_2207_05625.rankineHugoniot_darcyVelocity_eq`,
  `Papers.arxiv_2207_05625.rankineHugoniot_darcyVelocity_div_eq`: division-free post-shock
  Darcy velocity balance, solved post-shock velocity `uR`, and velocity ratio formula `uR / uL`
  obtained by eliminating the shock speed `σ` between two species conservation jumps.
- `Papers.arxiv_2207_05625.saturationBranch_mem_hugoniotLocus`,
  `Papers.arxiv_2207_05625.rankineHugoniot_saturationBranch`,
  `Papers.arxiv_2207_05625.rankineHugoniot_saturationBranch_converse`,
  `Papers.arxiv_2207_05625.rankineHugoniotEq_saturationBranch_iff`: unconditional membership of
  the Buckley–Leverett saturation branch `(s, yL)` in `hugoniotLocus`, explicit Buckley–Leverett
  shock speed formula, and converse uniqueness of `uR = uL` and `σ` when two species have
  linearly independent phase-density pairs.
- `Papers.arxiv_2207_05625.exists_paper_rhVector_zero_mismatch`,
  `Papers.arxiv_2207_05625.exists_nontrivial_compositional_shock`,
  `Papers.arxiv_2207_05625.exists_not_mem_hugoniotLocus`: concrete `m = 1` (`Fin 3`)
  geochemical witnesses at porosity `φ = 1 / 2 ∈ (0, 1)` with compositional S-shaped fractional
  flow (`IsParamSShapedFlow`) refuting the unscaled typographical expression for `Φ_{i1}` and
  exhibiting both an active compositional shock (`yR ≠ yL`, `uR / uL = 2`, `1`-equation minor
  reduction) and an interior state `(sR, yR)` excluded from `hugoniotLocus` by a nonzero `3 × 3`
  determinant.

## Source correspondence

- Equation `\eqref{key1}` (`Surfacecomplexx1.tex`, lines 715–720):
  `rankineHugoniot_darcyVelocity_mul_eq`, `rankineHugoniot_darcyVelocity_eq`,
  `rankineHugoniot_darcyVelocity_div_eq`.
- Saturation branch Lemma (`Surfacecomplexx1.tex`, lines 724–728):
  `saturationBranch_mem_hugoniotLocus`, `rankineHugoniot_saturationBranch`,
  `rankineHugoniot_saturationBranch_converse`, `rankineHugoniotEq_saturationBranch_iff`.
- Equation `\eqref{rank1}` errata counterexample and Section 5 Hugoniot locus witnesses
  (`Surfacecomplexx1.tex`, lines 688–720): `exists_paper_rhVector_zero_mismatch`,
  `exists_nontrivial_compositional_shock`, `exists_not_mem_hugoniotLocus`.

## Formalization Notes

- In line 693 of `Surfacecomplexx1.tex` (`arXiv:2207.05625v1`), the displayed component formula
  `Φ_{i1} = s^+(ρ_{wi}^+ - ρ_{oi}^+) + ρ_{oi}^+ - (s^-(ρ_{wi}^- - ρ_{oi}^-) + ρ_{oi}^-) +
  (ρ_{ri}^+ - ρ_{ri}^+)` omits the porosity weights `φ` and `1 - φ` and writes `ρ_{ri}^+ -
  ρ_{ri}^+` (`= 0`) in place of `ρ_{ri}^+ - ρ_{ri}^-`. Theorem
  `exists_paper_rhVector_zero_mismatch` constructs an explicit `m = 1`, `φ = 1 / 2`
  Rankine–Hugoniot shock with `IsParamSShapedFlow`, `sL, sR ∈ (0, 1)`, and `uL, uR > 0` for
  which the literal line-693 vector has nonzero inner product with `![σ, uR, uL]`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2207_05625

open Matrix

/-! ### Darcy Velocity Ratio Formula Across Discontinuities -/

section DarcyVelocityFormula

variable {m : ℕ} {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
  {sL : ℝ} {yL : EuclideanSpace ℝ (Fin m)} {uL : ℝ}
  {sR : ℝ} {yR : EuclideanSpace ℝ (Fin m)} {uR : ℝ} {σ : ℝ}

/-- Division-free Darcy velocity balance obtained by eliminating the shock speed `σ` between
species `i` and `j`:
`uR * (F_i^+ [G_j] - F_j^+ [G_i]) = uL * (F_i^- [G_j] - F_j^- [G_i])`. -/
theorem rankineHugoniot_darcyVelocity_mul_eq
    (hrh : RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ)
    (i j : Fin (m + 2)) :
    uR * (fluxBaseMap rw ro f sR yR i * accJump φ rw ro rr sL yL sR yR j -
        fluxBaseMap rw ro f sR yR j * accJump φ rw ro rr sL yL sR yR i) =
      uL * (fluxBaseMap rw ro f sL yL i * accJump φ rw ro rr sL yL sR yR j -
        fluxBaseMap rw ro f sL yL j * accJump φ rw ro rr sL yL sR yR i) := by
  have hi := (rankineHugoniotEq_iff_accJump φ rw ro rr f sL yL uL sR yR uR σ).mp hrh i
  have hj := (rankineHugoniotEq_iff_accJump φ rw ro rr f sL yL uL sR yR uR σ).mp hrh j
  linear_combination accJump φ rw ro rr sL yL sR yR j * hi -
    accJump φ rw ro rr sL yL sR yR i * hj

/-- Explicit post-shock Darcy velocity `uR` in terms of `uL` and the base-flux /
accumulation-jump determinants whenever the denominator is nonzero. -/
theorem rankineHugoniot_darcyVelocity_eq
    (hrh : RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ)
    {i j : Fin (m + 2)}
    (hden : fluxBaseMap rw ro f sR yR i * accJump φ rw ro rr sL yL sR yR j -
      fluxBaseMap rw ro f sR yR j * accJump φ rw ro rr sL yL sR yR i ≠ 0) :
    uR =
      uL * (fluxBaseMap rw ro f sL yL i * accJump φ rw ro rr sL yL sR yR j -
          fluxBaseMap rw ro f sL yL j * accJump φ rw ro rr sL yL sR yR i) /
        (fluxBaseMap rw ro f sR yR i * accJump φ rw ro rr sL yL sR yR j -
          fluxBaseMap rw ro f sR yR j * accJump φ rw ro rr sL yL sR yR i) :=
  (eq_div_iff hden).mpr (rankineHugoniot_darcyVelocity_mul_eq hrh i j)

/-- Darcy velocity ratio formula
`uR / uL = (F_i^- [G_j] - F_j^- [G_i]) / (F_i^+ [G_j] - F_j^+ [G_i])` when `uL ≠ 0` and the
denominator is nonzero. -/
theorem rankineHugoniot_darcyVelocity_div_eq
    (hrh : RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ)
    (huL : uL ≠ 0) {i j : Fin (m + 2)}
    (hden : fluxBaseMap rw ro f sR yR i * accJump φ rw ro rr sL yL sR yR j -
      fluxBaseMap rw ro f sR yR j * accJump φ rw ro rr sL yL sR yR i ≠ 0) :
    uR / uL =
      (fluxBaseMap rw ro f sL yL i * accJump φ rw ro rr sL yL sR yR j -
          fluxBaseMap rw ro f sL yL j * accJump φ rw ro rr sL yL sR yR i) /
        (fluxBaseMap rw ro f sR yR i * accJump φ rw ro rr sL yL sR yR j -
          fluxBaseMap rw ro f sR yR j * accJump φ rw ro rr sL yL sR yR i) := by
  rw [rankineHugoniot_darcyVelocity_eq hrh hden, mul_div_assoc, mul_div_cancel_left₀ _ huL]

end DarcyVelocityFormula

/-! ### Buckley–Leverett / Saturation Branch -/

section SaturationBranch

variable {m : ℕ}

/-- Every state `(s, yL)` sharing the left chemical composition `yL` lies in
`hugoniotLocus φ rw ro rr f sL yL` unconditionally (the Buckley–Leverett or saturation branch). -/
theorem saturationBranch_mem_hugoniotLocus
    (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (sL s : ℝ) (yL : EuclideanSpace ℝ (Fin m)) :
    (s, yL) ∈ hugoniotLocus φ rw ro rr f sL yL := by
  rw [mem_hugoniotLocus_iff]
  by_cases hφs : φ * (s - sL) = 0
  · refine ⟨![1, 0, 0], fun h ↦ ?_, fun i ↦ ?_⟩
    · have h0 : (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) 0 = 0 := congrFun h 0
      norm_num at h0
    · rw [vec3_dotProduct, rhVector_zero_eq_expanded]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination rhoJump rw ro yL i * hφs
  · refine ⟨![f s yL - f sL yL, φ * (s - sL), φ * (s - sL)],
      fun h ↦ hφs (congrFun h 1), fun i ↦ ?_⟩
    rw [vec3_dotProduct, rhVector_zero_eq_expanded, rhVector_one, rhVector_two,
      fluxBaseMap_eq_mul_rhoJump_add, fluxBaseMap_eq_mul_rhoJump_add]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Along the Buckley–Leverett saturation branch (`yR = yL`, `uR = uL = u`), any saturation jump
`sR ≠ sL` with nonzero porosity `φ ≠ 0` satisfies `RankineHugoniotEq` at shock speed
`σ = u * (f sR yL - f sL yL) / (φ * (sR - sL))`. -/
theorem rankineHugoniot_saturationBranch
    {φ : ℝ} (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) {sL sR : ℝ} (yL : EuclideanSpace ℝ (Fin m)) (u : ℝ)
    (hφ : φ ≠ 0) (hs : sR ≠ sL) :
    RankineHugoniotEq φ rw ro rr f sL yL u sR yL u
      (u * (f sR yL - f sL yL) / (φ * (sR - sL))) := by
  rw [rankineHugoniotEq_iff_accJump]; intro i
  have hden : φ * (sR - sL) ≠ 0 := mul_ne_zero hφ (sub_ne_zero.mpr hs)
  rw [accJump_eq_expanded, fluxBaseMap_eq_mul_rhoJump_add, fluxBaseMap_eq_mul_rhoJump_add]
  field_simp [hden]; ring

/-- Converse along the saturation branch `yR = yL`: if two species `i₁, i₂` have linearly
independent `[ρ_i]` and `ρ_{oi}` values (`[ρ_{i₁}] ρ_{oi₂} - [ρ_{i₂}] ρ_{oi₁} ≠ 0`), then any
Rankine–Hugoniot shock with `yR = yL`, `φ ≠ 0`, and `sR ≠ sL` has constant Darcy velocity
`uR = uL` and Buckley–Leverett shock speed `σ = uL * (f sR yL - f sL yL) / (φ * (sR - sL))`. -/
theorem rankineHugoniot_saturationBranch_converse
    {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {sL uL sR uR σ : ℝ} {yL : EuclideanSpace ℝ (Fin m)} {i₁ i₂ : Fin (m + 2)}
    (hφ : φ ≠ 0) (hs : sR ≠ sL)
    (hind : rhoJump rw ro yL i₁ * ro yL i₂ - rhoJump rw ro yL i₂ * ro yL i₁ ≠ 0)
    (hrh : RankineHugoniotEq φ rw ro rr f sL yL uL sR yL uR σ) :
    uR = uL ∧ σ = uL * (f sR yL - f sL yL) / (φ * (sR - sL)) := by
  have hlin : ∀ i : Fin (m + 2),
      (uR * f sR yL - uL * f sL yL - σ * (φ * (sR - sL))) * rhoJump rw ro yL i +
        (uR - uL) * ro yL i = 0 := by
    intro i
    have hi := (rankineHugoniotEq_iff_accJump φ rw ro rr f sL yL uL sR yL uR σ).mp hrh i
    rw [accJump_eq_expanded, fluxBaseMap_eq_mul_rhoJump_add,
      fluxBaseMap_eq_mul_rhoJump_add] at hi
    linarith
  have h₁ := hlin i₁
  have h₂ := hlin i₂
  have hu_mul :
      (uR - uL) * (rhoJump rw ro yL i₁ * ro yL i₂ - rhoJump rw ro yL i₂ * ro yL i₁) = 0 := by
    linear_combination rhoJump rw ro yL i₁ * h₂ - rhoJump rw ro yL i₂ * h₁
  have hu : uR = uL := sub_eq_zero.mp ((mul_eq_zero.mp hu_mul).resolve_right hind)
  have hσ_mul :
      (uR * f sR yL - uL * f sL yL - σ * (φ * (sR - sL))) *
        (rhoJump rw ro yL i₁ * ro yL i₂ - rhoJump rw ro yL i₂ * ro yL i₁) = 0 := by
    linear_combination ro yL i₂ * h₁ - ro yL i₁ * h₂
  have hσ_lin : uR * f sR yL - uL * f sL yL - σ * (φ * (sR - sL)) = 0 :=
    (mul_eq_zero.mp hσ_mul).resolve_right hind
  have hden : φ * (sR - sL) ≠ 0 := mul_ne_zero hφ (sub_ne_zero.mpr hs)
  refine ⟨hu, (eq_div_iff hden).mpr ?_⟩
  rw [hu] at hσ_lin
  linarith

/-- Full characterization of Rankine–Hugoniot shocks with `yR = yL`, `φ ≠ 0`, and `sR ≠ sL` when
two species have independent `[ρ_i]` and `ρ_{oi}` values. -/
theorem rankineHugoniotEq_saturationBranch_iff
    {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {sL uL sR uR σ : ℝ} {yL : EuclideanSpace ℝ (Fin m)} {i₁ i₂ : Fin (m + 2)}
    (hφ : φ ≠ 0) (hs : sR ≠ sL)
    (hind : rhoJump rw ro yL i₁ * ro yL i₂ - rhoJump rw ro yL i₂ * ro yL i₁ ≠ 0) :
    RankineHugoniotEq φ rw ro rr f sL yL uL sR yL uR σ ↔
      uR = uL ∧ σ = uL * (f sR yL - f sL yL) / (φ * (sR - sL)) := by
  constructor
  · exact rankineHugoniot_saturationBranch_converse hφ hs hind
  · rintro ⟨hu, hσ⟩
    rw [hu, hσ]
    exact rankineHugoniot_saturationBranch rw ro rr f yL uL hφ hs

end SaturationBranch

/-! ### Counterexample for Errata and Nontrivial Geochemical Witnesses -/

section Witnesses

private def witnessRw (z : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  stateVec (6 - 4 * z.ofLp 0) (fun _ ↦ 0) 2

private def witnessRo : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
  fun _ ↦ stateVec 0 (fun _ ↦ 4) 0

private def witnessRr (z : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  stateVec 0 (fun _ ↦ 4 * z.ofLp 0) (2 * z.ofLp 0)

private def witnessFlow : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun t _ ↦ ConservationLaw.cubicBuckleyLeverett t

private def witnessYL : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
private def witnessYR : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)

private lemma witness_isParamSShapedFlow :
    IsParamSShapedFlow witnessFlow (fun _ ↦ 1 / 2) :=
  fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett

private lemma witness_rankineHugoniot :
    RankineHugoniotEq (1 / 2) witnessRw witnessRo witnessRr witnessFlow
      (1 / 2) witnessYL 1 (1 / 2) witnessYR 2 1 := by
  rw [rankineHugoniotEq_iff]; intro i; fin_cases i
  · simp only [Fin.zero_eta, fluxMap_mk, fluxBaseMap_def, accumulationMap_mk, witnessRw,
      witnessRo, witnessRr, witnessFlow, witnessYL, witnessYR, stateVec_zero,
      ConservationLaw.cubicBuckleyLeverett_half]
    norm_num
  · rw [Fin.mk_one, show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl]
    simp only [fluxMap_mk, fluxBaseMap_def, accumulationMap_mk, witnessRw, witnessRo, witnessRr,
      witnessFlow, witnessYL, witnessYR, stateVec_castSucc_succ,
      ConservationLaw.cubicBuckleyLeverett_half]
    norm_num
  · rw [show (⟨2, by decide⟩ : Fin 3) = Fin.last 2 from rfl]
    simp only [fluxMap_mk, fluxBaseMap_def, accumulationMap_mk, witnessRw, witnessRo, witnessRr,
      witnessFlow, witnessYL, witnessYR, stateVec_last,
      ConservationLaw.cubicBuckleyLeverett_half]
    norm_num

/-- Concrete `m = 1` (`Fin 3`) counterexample refuting the unscaled fluid-plus-zero-adsorption
expression `sR * [ρ_i^+] + ρ_{oi}^+ - (sL * [ρ_i^-] + ρ_{oi}^-) + (ρ_{ri}^+ - ρ_{ri}^+)` for a
compositional S-shaped fractional flow `f`: at interior saturations `sL, sR ∈ (0, 1)`, positive
Darcy velocities `uL, uR > 0`, and porosity `φ = 1 / 2` with surface complexation, an exact
Rankine–Hugoniot shock satisfies `rhVector ... ⬝ᵥ ![σ, uR, uL] = 0` while the unscaled
expression evaluates to a nonzero residual. -/
theorem exists_paper_rhVector_zero_mismatch :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sL : ℝ) (yL : EuclideanSpace ℝ (Fin 1)) (uL : ℝ)
      (sR : ℝ) (yR : EuclideanSpace ℝ (Fin 1)) (uR σ : ℝ) (i : Fin 3),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧
      sL ∈ Set.Ioo 0 1 ∧ sR ∈ Set.Ioo 0 1 ∧ 0 < uL ∧ 0 < uR ∧
      RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ ∧
      ![sR * rhoJump rw ro yR i + ro yR i - (sL * rhoJump rw ro yL i + ro yL i) +
          (rr yR i - rr yR i), -fluxBaseMap rw ro f sR yR i,
        fluxBaseMap rw ro f sL yL i] ⬝ᵥ ![σ, uR, uL] ≠ 0 := by
  refine ⟨1 / 2, witnessRw, witnessRo, witnessRr, witnessFlow, 1 / 2, witnessYL, 1, 1 / 2,
    witnessYR, 2, 1, 1, by norm_num, by norm_num, ⟨fun _ ↦ 1 / 2, witness_isParamSShapedFlow⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    witness_rankineHugoniot, ?_⟩
  rw [vec3_dotProduct, rhoJump_def, rhoJump_def, fluxBaseMap_def, fluxBaseMap_def]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, witnessRw, witnessRo,
    witnessRr, witnessFlow, witnessYL, witnessYR]
  rw [show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl,
    ConservationLaw.cubicBuckleyLeverett_half]
  simp only [stateVec_castSucc_succ]; norm_num

/-- Concrete `m = 1` (`Fin 3`) geochemical witness at physical porosity `0 < φ < 1` with a
compositional S-shaped fractional flow (`IsParamSShapedFlow`), interior saturations
`sL, sR ∈ (0, 1)`, and positive Darcy velocities `uL, uR > 0` exhibiting:
1. a nontrivial compositional shock (`yR ≠ yL`) satisfying `RankineHugoniotEq` with jumping
   Darcy velocity `uR ≠ uL` and nonzero shock speed `σ ≠ 0`;
2. active Darcy velocity ratio evaluation (`uR / uL = 2`) with nonzero denominator; and
3. active reduction of `(sR, yR) ∈ hugoniotLocus` via `mem_hugoniotLocus_iff_of_linearIndependent`
   from `3` species equations to the `m = 1` equation `k = 2`. -/
theorem exists_nontrivial_compositional_shock :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sL : ℝ) (yL : EuclideanSpace ℝ (Fin 1)) (uL : ℝ)
      (sR : ℝ) (yR : EuclideanSpace ℝ (Fin 1)) (uR σ : ℝ),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧
      sL ∈ Set.Ioo 0 1 ∧ sR ∈ Set.Ioo 0 1 ∧ 0 < uL ∧ 0 < uR ∧
      yR ≠ yL ∧ uR ≠ uL ∧ uR / uL = 2 ∧ σ ≠ 0 ∧
      RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ ∧
      fluxBaseMap rw ro f sR yR 0 * accJump φ rw ro rr sL yL sR yR 1 -
        fluxBaseMap rw ro f sR yR 1 * accJump φ rw ro rr sL yL sR yR 0 ≠ 0 ∧
      LinearIndependent ℝ ![rhVector φ rw ro rr f sL yL sR yR 0,
        rhVector φ rw ro rr f sL yL sR yR 1] ∧
      ((sR, yR) ∈ hugoniotLocus φ rw ro rr f sL yL ↔
        ∀ k : Fin 3, k ≠ 0 → k ≠ 1 →
          (Matrix.of ![rhVector φ rw ro rr f sL yL sR yR k,
            rhVector φ rw ro rr f sL yL sR yR 0,
            rhVector φ rw ro rr f sL yL sR yR 1]).det = 0) ∧
      (sR, yR) ∈ hugoniotLocus φ rw ro rr f sL yL := by
  have hy : witnessYR ≠ witnessYL := fun h ↦ by
    have h0 : witnessYR.ofLp 0 = witnessYL.ofLp 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [witnessYR, witnessYL] at h0
  have hli : LinearIndependent ℝ
      ![rhVector (1 / 2) witnessRw witnessRo witnessRr witnessFlow (1 / 2) witnessYL
          (1 / 2) witnessYR 0,
        rhVector (1 / 2) witnessRw witnessRo witnessRr witnessFlow (1 / 2) witnessYL
          (1 / 2) witnessYR 1] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent]; intro hzero
    have h0 := congrFun hzero 0
    rw [cross_apply] at h0; dsimp only [Matrix.cons_val_zero] at h0
    rw [rhVector_one, rhVector_two, rhVector_one, rhVector_two, fluxBaseMap_def, fluxBaseMap_def,
      fluxBaseMap_def, fluxBaseMap_def] at h0
    dsimp only [witnessRw, witnessRo, witnessFlow, witnessYL, witnessYR] at h0
    rw [show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl,
      ConservationLaw.cubicBuckleyLeverett_half] at h0
    simp only [stateVec_zero, stateVec_castSucc_succ] at h0; norm_num at h0
  refine ⟨1 / 2, witnessRw, witnessRo, witnessRr, witnessFlow, 1 / 2, witnessYL, 1, 1 / 2,
    witnessYR, 2, 1, by norm_num, by norm_num, ⟨fun _ ↦ 1 / 2, witness_isParamSShapedFlow⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    hy, by norm_num, by norm_num, by norm_num, witness_rankineHugoniot, ?_, hli,
    mem_hugoniotLocus_iff_of_linearIndependent (1 / 2) witnessRw witnessRo witnessRr witnessFlow
      (1 / 2) witnessYL hli, ?_⟩
  · rw [fluxBaseMap_def, fluxBaseMap_def, accJump_def, accJump_def, accumulationMap_mk,
      accumulationMap_mk, accumulationMap_mk, accumulationMap_mk]
    dsimp only [witnessRw, witnessRo, witnessRr, witnessFlow, witnessYL, witnessYR]
    rw [show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl,
      ConservationLaw.cubicBuckleyLeverett_half]
    simp only [stateVec_zero, stateVec_castSucc_succ]; norm_num
  · rw [mem_hugoniotLocus_iff_exists_rankineHugoniotEq]
    exact ⟨1, 2, 1, Or.inl (by norm_num), witness_rankineHugoniot⟩

/-- Concrete `m = 1` (`Fin 3`) negative witness at physical porosity `0 < φ < 1` with a
compositional S-shaped fractional flow (`IsParamSShapedFlow`) and interior saturations
`sL, sR ∈ (0, 1)` exhibiting a state `(sR, yR)` excluded from `hugoniotLocus` by a strictly
nonzero `3 × 3` determinant (`det = -9 ≠ 0`), hence admitting no Rankine–Hugoniot shock for any
nonzero `(σ, uR, uL)`. -/
theorem exists_not_mem_hugoniotLocus :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sL : ℝ) (yL : EuclideanSpace ℝ (Fin 1))
      (sR : ℝ) (yR : EuclideanSpace ℝ (Fin 1)),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧
      sL ∈ Set.Ioo 0 1 ∧ sR ∈ Set.Ioo 0 1 ∧
      (Matrix.of ![rhVector φ rw ro rr f sL yL sR yR 0, rhVector φ rw ro rr f sL yL sR yR 1,
        rhVector φ rw ro rr f sL yL sR yR 2]).det ≠ 0 ∧
      (sR, yR) ∉ hugoniotLocus φ rw ro rr f sL yL ∧
      ∀ σ uR uL : ℝ, (σ ≠ 0 ∨ uR ≠ 0 ∨ uL ≠ 0) →
        ¬ RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ := by
  have hdet :
      (Matrix.of ![rhVector (1 / 2) witnessRw witnessRo witnessRr witnessFlow
          (1 / 2) witnessYL (3 / 4) witnessYR 0,
        rhVector (1 / 2) witnessRw witnessRo witnessRr witnessFlow
          (1 / 2) witnessYL (3 / 4) witnessYR 1,
        rhVector (1 / 2) witnessRw witnessRo witnessRr witnessFlow
          (1 / 2) witnessYL (3 / 4) witnessYR 2]).det ≠ 0 := by
    rw [det_fin_three]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [rhVector_zero, rhVector_one, rhVector_two, accumulationMap_mk, fluxBaseMap_def,
      witnessRw, witnessRo, witnessRr, witnessFlow, witnessYL, witnessYR,
      ConservationLaw.cubicBuckleyLeverett_def]
    rw [show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl,
      show (2 : Fin 3) = Fin.last 2 from rfl]
    simp only [stateVec_zero, stateVec_castSucc_succ, stateVec_last]; norm_num
  have hnot_mem : (3 / 4, witnessYR) ∉
      hugoniotLocus (1 / 2) witnessRw witnessRo witnessRr witnessFlow (1 / 2) witnessYL := by
    rw [mem_hugoniotLocus_iff_det_eq_zero]; exact fun hall ↦ hdet (hall 0 1 2)
  refine ⟨1 / 2, witnessRw, witnessRo, witnessRr, witnessFlow, 1 / 2, witnessYL, 3 / 4,
    witnessYR, by norm_num, by norm_num, ⟨fun _ ↦ 1 / 2, witness_isParamSShapedFlow⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hdet, hnot_mem,
    fun σ uR uL hne hrh ↦ hnot_mem ?_⟩
  rw [mem_hugoniotLocus_iff_exists_rankineHugoniotEq]; exact ⟨σ, uR, uL, hne, hrh⟩

end Witnesses

end Papers.arxiv_2207_05625
