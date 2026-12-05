module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Timothy McNamara,
   Amritanshu Pandey, Larry Pileggi, "Actionable Three-Phase Infeasibility Optimization with
   Varying Slack Sources", arXiv:2212.03024, https://arxiv.org/abs/2212.03024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03024.SlackFormulations
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Equivalence of Three-Phase Infeasibility Optimization Formulations

Mathematical equivalence across the three-phase infeasibility analysis (TPIA) slack current
(TPIA-I), slack power (TPIA-PQ), and slack admittance (TPIA-GB) formulations—together with their
reactive-only counterparts (TPIA-Q, TPIA-B, and reactive-constrained TPIA-I), zero-slack AC power
flow feasibility characterizations, and a zero-voltage sharpness counterexample—proved under
standard Lean axioms.

This module establishes:
- Fiberwise real-linear equivalences `slackPowerEquivCurrent`, `slackAdmittanceEquivPower`, and
  `slackAdmittanceEquivCurrent` at any nonvanishing rectangular voltage profile `V`, preserving
  subset support `SupportedOn`, KCL slack current injections, nodal cost summands, `α`-scaled
  objectives, L1 dispatched apparent power, and pointwise (unbounded and voltage-bounded) TPIA
  feasibility.
- Global optimization equivalence across TPIA-I, TPIA-PQ, and TPIA-GB (including subset-supported
  placements on `S : Set (Fin n × Phase)`): equality of feasible voltage projections, equality of
  attainable objective value sets, `BddBelow` and `Nonempty` transfer, equality of `sInf` optimal
  values, and bijective `IsMinOn` global-minimizer correspondence.
- Reactive-only equivalence across TPIA-Q, TPIA-B, and active-power-constrained TPIA-I: fiberwise
  correspondence between `SlackPower.IsReactiveOnly`, `SlackAdmittance.IsSusceptanceOnly`, and
  `IsTpiaIReactiveOnly`, together with equality of feasible voltage projections, attainable
  objective sets, `sInf` optimal values, and global minimizers.
- Zero-slack characterizations of steady-state AC power flow feasibility (`0 < α`): existence of an
  (unbounded or voltage-bounded) AC power flow solution holds if and only if zero objective value
  is attainable across any of TPIA-I, TPIA-PQ, TPIA-GB, TPIA-Q, or TPIA-B; infeasibility forces
  strictly positive objective value and nonzero localized slack deficiency on every feasible pair;
  and global minimizers attain zero slack if and only if the network is AC power flow feasible.
- Zero-voltage sharpness (`zeroVoltage_tpiaI_vs_tpiaGB_sharpness`): a concrete `1`-bus network at
  `V = 0` demonstrating that `IsNonvanishingVoltage` cannot be dropped from TPIA-I vs. TPIA-GB
  equivalence.

## Main declarations

- Fiberwise linear equivalences: `Papers.arxiv_2212_03024.slackPowerEquivCurrent`,
  `Papers.arxiv_2212_03024.slackAdmittanceEquivPower`,
  `Papers.arxiv_2212_03024.slackAdmittanceEquivCurrent`,
  `Papers.arxiv_2212_03024.slackAdmittanceEquivCurrent_eq_trans`
- Feasible sets and global equivalence: `Papers.arxiv_2212_03024.tpiaIFeasibleSet`,
  `Papers.arxiv_2212_03024.tpiaPQFeasibleSet`, `Papers.arxiv_2212_03024.tpiaGBFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaIFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaPQFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaGBFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaIFeasibleSetOn`,
  `Papers.arxiv_2212_03024.boundedTpiaPQFeasibleSetOn`,
  `Papers.arxiv_2212_03024.boundedTpiaGBFeasibleSetOn`,
  `Papers.arxiv_2212_03024.sInf_boundedTpiaIObj_eq_tpiaPQObj`,
  `Papers.arxiv_2212_03024.sInf_boundedTpiaGBObj_eq_tpiaPQObj`
- Reactive-only equivalence: `Papers.arxiv_2212_03024.boundedTpiaQFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaBFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaIReactiveFeasibleSet`,
  `Papers.arxiv_2212_03024.isReactiveOnly_slackAdmittanceEquivPower_iff`,
  `Papers.arxiv_2212_03024.isTpiaIReactiveOnly_slackPowerEquivCurrent_iff`,
  `Papers.arxiv_2212_03024.sInf_boundedTpiaBObj_eq_tpiaQObj`,
  `Papers.arxiv_2212_03024.sInf_boundedTpiaIReactiveObj_eq_tpiaQObj`
- Zero-slack AC feasibility & sharpness:
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaIObj`,
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaPQObj`,
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaGBObj`,
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaQObj`,
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaBObj`,
  `Papers.arxiv_2212_03024.infeasible_imp_pos_tpiaIObj_and_nonzero_slack`,
  `Papers.arxiv_2212_03024.infeasible_imp_pos_tpiaPQObj_and_nonzero_slack`,
  `Papers.arxiv_2212_03024.infeasible_imp_pos_tpiaGBObj_and_nonzero_slack`,
  `Papers.arxiv_2212_03024.zeroVoltage_tpiaI_vs_tpiaGB_sharpness`

## Source correspondence

Corresponds to `conference_101719.tex` (`arXiv:2212.03024`):
- Section I, Section III, Section III-A, and Section V-B: zero-slack
  characterization of AC power flow feasibility and nonzero localized slack deficiency on infeasible
  networks (`exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaIObj`,
  `exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaPQObj`,
  `exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaGBObj`,
  `exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaQObj`,
  `exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaBObj`,
  `infeasible_imp_pos_tpiaIObj_and_nonzero_slack`,
  `infeasible_imp_pos_tpiaPQObj_and_nonzero_slack`,
  `infeasible_imp_pos_tpiaGBObj_and_nonzero_slack`,
  `isMinOn_boundedTpiaI_iff_zero_slack`, `isMinOn_boundedTpiaPQ_iff_zero_slack`,
  `isMinOn_boundedTpiaGB_iff_zero_slack`).
- Section III-B: mathematical equivalence across TPIA-I, TPIA-PQ, and TPIA-GB
  (`slackPowerEquivCurrent`, `slackAdmittanceEquivPower`, `slackAdmittanceEquivCurrent`,
  `sInf_boundedTpiaIObj_eq_tpiaPQObj`, `sInf_boundedTpiaGBObj_eq_tpiaPQObj`,
  `isMinOn_boundedTpiaI_slackPowerEquivCurrent_iff`,
  `isMinOn_boundedTpiaGB_slackAdmittanceEquivPower_iff`).
- Section III-C, Section III-D, and Section III-E: reactive-only equivalence across TPIA-Q,
  TPIA-B, and reactive-constrained
  TPIA-I (`isReactiveOnly_slackAdmittanceEquivPower_iff`,
  `isTpiaIReactiveOnly_slackPowerEquivCurrent_iff`, `sInf_boundedTpiaBObj_eq_tpiaQObj`,
  `sInf_boundedTpiaIReactiveObj_eq_tpiaQObj`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_03024

/-! ### Fiberwise linear equivalences on nonvanishing voltages -/

/-- Fiberwise real-linear equivalence at nonvanishing voltage `V` mapping slack power `s` to its
rectangular TPIA-PQ current injection `⟨tpiaPQCurrentRe V s, tpiaPQCurrentIm V s⟩`, with inverse
given by post-processed active and reactive power `⟨tpiaIActivePower V i, tpiaIReactivePower V i⟩`.
-/
noncomputable def slackPowerEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) : SlackPower n ≃ₗ[ℝ] SlackCurrent n where
  toFun s := ⟨tpiaPQCurrentRe V s, tpiaPQCurrentIm V s⟩
  map_add' s t := by
    ext m φ
    · exact nlCurrentRe_add_pq s.pSlack t.pSlack s.qSlack t.qSlack V m φ
    · exact nlCurrentIm_add_pq s.pSlack t.pSlack s.qSlack t.qSlack V m φ
  map_smul' c s := by
    ext m φ
    · exact nlCurrentRe_smul_pq c s.pSlack s.qSlack V m φ
    · exact nlCurrentIm_smul_pq c s.pSlack s.qSlack V m φ
  invFun i := ⟨tpiaIActivePower V i, tpiaIReactivePower V i⟩
  left_inv s := by
    have hV' := (isNonvanishingVoltage_iff V).mp hV
    ext m φ
    · exact re_mul_nlCurrentRe_add_im_mul_nlCurrentIm s.pSlack s.qSlack (hV' m φ)
    · exact im_mul_nlCurrentRe_sub_re_mul_nlCurrentIm s.pSlack s.qSlack (hV' m φ)
  right_inv i := by
    have hV' := (isNonvanishingVoltage_iff V).mp hV
    ext m φ
    · have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
      change (tpiaIActivePower V i m φ * V.re m φ + tpiaIReactivePower V i m φ * V.im m φ) /
        voltageMagSq V m φ = i.iRe m φ
      rw [tpiaIActivePower_def, tpiaIReactivePower_def]
      field_simp [hne]
      rw [voltageMagSq_def]
      ring
    · have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
      change (tpiaIActivePower V i m φ * V.im m φ - tpiaIReactivePower V i m φ * V.re m φ) /
        voltageMagSq V m φ = i.iIm m φ
      rw [tpiaIActivePower_def, tpiaIReactivePower_def]
      field_simp [hne]
      rw [voltageMagSq_def]
      ring

@[simp]
lemma slackPowerEquivCurrent_iRe {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    (slackPowerEquivCurrent V hV s).iRe = tpiaPQCurrentRe V s := rfl

@[simp]
lemma slackPowerEquivCurrent_iIm {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    (slackPowerEquivCurrent V hV s).iIm = tpiaPQCurrentIm V s := rfl

@[simp]
lemma slackPowerEquivCurrent_symm_pSlack {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) :
    ((slackPowerEquivCurrent V hV).symm i).pSlack = tpiaIActivePower V i := rfl

@[simp]
lemma slackPowerEquivCurrent_symm_qSlack {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) :
    ((slackPowerEquivCurrent V hV).symm i).qSlack = tpiaIReactivePower V i := rfl

/-- Fiberwise real-linear equivalence at nonvanishing voltage `V` mapping shunt slack admittance
`s` to its injected slack power `⟨-gSlack * |V|^2, bSlack * |V|^2⟩`, with inverse dividing by
`voltageMagSq V`. -/
noncomputable def slackAdmittanceEquivPower {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) : SlackAdmittance n ≃ₗ[ℝ] SlackPower n where
  toFun s :=
    { pSlack := fun m φ ↦ -s.gSlack m φ * voltageMagSq V m φ
      qSlack := fun m φ ↦ s.bSlack m φ * voltageMagSq V m φ }
  map_add' s t := by
    ext m φ <;> simp only [SlackAdmittance.add_gSlack, SlackAdmittance.add_bSlack,
      SlackPower.add_pSlack, SlackPower.add_qSlack, Pi.add_apply] <;> ring
  map_smul' c s := by
    ext m φ <;> simp only [SlackAdmittance.smul_gSlack, SlackAdmittance.smul_bSlack,
      SlackPower.smul_pSlack, SlackPower.smul_qSlack, RingHom.id_apply, Pi.smul_apply,
      smul_eq_mul] <;> ring
  invFun p :=
    { gSlack := fun m φ ↦ -p.pSlack m φ / voltageMagSq V m φ
      bSlack := fun m φ ↦ p.qSlack m φ / voltageMagSq V m φ }
  left_inv s := by
    have hV' := (isNonvanishingVoltage_iff V).mp hV
    ext m φ <;> dsimp only
    · have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
      field_simp [hne]
    · have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
      field_simp [hne]
  right_inv p := by
    have hV' := (isNonvanishingVoltage_iff V).mp hV
    ext m φ <;> dsimp only
    · have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
      field_simp [hne]
    · have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
      field_simp [hne]

@[simp]
lemma slackAdmittanceEquivPower_pSlack {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    (slackAdmittanceEquivPower V hV s).pSlack m φ =
      -s.gSlack m φ * voltageMagSq V m φ := rfl

@[simp]
lemma slackAdmittanceEquivPower_qSlack {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    (slackAdmittanceEquivPower V hV s).qSlack m φ =
      s.bSlack m φ * voltageMagSq V m φ := rfl

@[simp]
lemma slackAdmittanceEquivPower_symm_gSlack {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (p : SlackPower n) (m : Fin n) (φ : Phase) :
    ((slackAdmittanceEquivPower V hV).symm p).gSlack m φ =
      -p.pSlack m φ / voltageMagSq V m φ := rfl

@[simp]
lemma slackAdmittanceEquivPower_symm_bSlack {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (p : SlackPower n) (m : Fin n) (φ : Phase) :
    ((slackAdmittanceEquivPower V hV).symm p).bSlack m φ =
      p.qSlack m φ / voltageMagSq V m φ := rfl

/-- Real TPIA-PQ current of `slackAdmittanceEquivPower V hV s` equals `tpiaGBCurrentRe V s`. -/
@[simp]
theorem tpiaPQCurrentRe_slackAdmittanceEquivPower {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    tpiaPQCurrentRe V (slackAdmittanceEquivPower V hV s) = tpiaGBCurrentRe V s := by
  have hV' := (isNonvanishingVoltage_iff V).mp hV
  ext m φ
  have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
  rw [tpiaPQCurrentRe_def, nlCurrentRe_def, slackAdmittanceEquivPower_pSlack,
    slackAdmittanceEquivPower_qSlack, tpiaGBCurrentRe_def]
  field_simp [hne]

/-- Imaginary TPIA-PQ current of `slackAdmittanceEquivPower V hV s` equals `tpiaGBCurrentIm V s`. -/
@[simp]
theorem tpiaPQCurrentIm_slackAdmittanceEquivPower {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    tpiaPQCurrentIm V (slackAdmittanceEquivPower V hV s) = tpiaGBCurrentIm V s := by
  have hV' := (isNonvanishingVoltage_iff V).mp hV
  ext m φ
  have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
  rw [tpiaPQCurrentIm_def, nlCurrentIm_def, slackAdmittanceEquivPower_pSlack,
    slackAdmittanceEquivPower_qSlack, tpiaGBCurrentIm_def]
  field_simp [hne]

/-- Fiberwise real-linear equivalence at nonvanishing voltage `V` mapping shunt slack admittance
`s` directly to its TPIA-GB current injection `⟨tpiaGBCurrentRe V s, tpiaGBCurrentIm V s⟩`. -/
noncomputable def slackAdmittanceEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) : SlackAdmittance n ≃ₗ[ℝ] SlackCurrent n where
  toFun s := ⟨tpiaGBCurrentRe V s, tpiaGBCurrentIm V s⟩
  map_add' s t := by
    ext m φ <;> simp only [tpiaGBCurrentRe_def, tpiaGBCurrentIm_def,
      SlackAdmittance.add_gSlack, SlackAdmittance.add_bSlack, SlackCurrent.add_iRe,
      SlackCurrent.add_iIm, Pi.add_apply] <;> ring
  map_smul' c s := by
    ext m φ <;> simp only [tpiaGBCurrentRe_def, tpiaGBCurrentIm_def,
      SlackAdmittance.smul_gSlack, SlackAdmittance.smul_bSlack, SlackCurrent.smul_iRe,
      SlackCurrent.smul_iIm, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  invFun i := (slackAdmittanceEquivPower V hV).symm ((slackPowerEquivCurrent V hV).symm i)
  left_inv s := by
    dsimp only
    have hEq : (⟨tpiaGBCurrentRe V s, tpiaGBCurrentIm V s⟩ : SlackCurrent n) =
        slackPowerEquivCurrent V hV (slackAdmittanceEquivPower V hV s) := by
      ext m φ
      · rw [slackPowerEquivCurrent_iRe, tpiaPQCurrentRe_slackAdmittanceEquivPower]
      · rw [slackPowerEquivCurrent_iIm, tpiaPQCurrentIm_slackAdmittanceEquivPower]
    rw [hEq, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv i := by
    dsimp only
    set s := (slackAdmittanceEquivPower V hV).symm ((slackPowerEquivCurrent V hV).symm i)
    have hEq : (⟨tpiaGBCurrentRe V s, tpiaGBCurrentIm V s⟩ : SlackCurrent n) =
        slackPowerEquivCurrent V hV (slackAdmittanceEquivPower V hV s) := by
      ext m φ
      · rw [slackPowerEquivCurrent_iRe, tpiaPQCurrentRe_slackAdmittanceEquivPower]
      · rw [slackPowerEquivCurrent_iIm, tpiaPQCurrentIm_slackAdmittanceEquivPower]
    rw [hEq]
    simp [s]

@[simp]
lemma slackAdmittanceEquivCurrent_iRe {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    (slackAdmittanceEquivCurrent V hV s).iRe = tpiaGBCurrentRe V s := rfl

@[simp]
lemma slackAdmittanceEquivCurrent_iIm {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    (slackAdmittanceEquivCurrent V hV s).iIm = tpiaGBCurrentIm V s := rfl

@[simp]
lemma slackAdmittanceEquivCurrent_symm_gSlack {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) (m : Fin n) (φ : Phase) :
    ((slackAdmittanceEquivCurrent V hV).symm i).gSlack m φ =
      -tpiaIActivePower V i m φ / voltageMagSq V m φ := rfl

@[simp]
lemma slackAdmittanceEquivCurrent_symm_bSlack {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) (m : Fin n) (φ : Phase) :
    ((slackAdmittanceEquivCurrent V hV).symm i).bSlack m φ =
      tpiaIReactivePower V i m φ / voltageMagSq V m φ := rfl

/-- `slackAdmittanceEquivCurrent` factors as `slackAdmittanceEquivPower` followed by
`slackPowerEquivCurrent`. -/
theorem slackAdmittanceEquivCurrent_eq_trans {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) :
    slackAdmittanceEquivCurrent V hV =
      (slackAdmittanceEquivPower V hV).trans (slackPowerEquivCurrent V hV) := by
  ext s m φ
  · rw [slackAdmittanceEquivCurrent_iRe, LinearEquiv.trans_apply, slackPowerEquivCurrent_iRe,
      tpiaPQCurrentRe_slackAdmittanceEquivPower]
  · rw [slackAdmittanceEquivCurrent_iIm, LinearEquiv.trans_apply, slackPowerEquivCurrent_iIm,
      tpiaPQCurrentIm_slackAdmittanceEquivPower]

@[simp]
theorem tpiaICurrentRe_slackPowerEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    tpiaICurrentRe (slackPowerEquivCurrent V hV s) = tpiaPQCurrentRe V s := rfl

@[simp]
theorem tpiaICurrentIm_slackPowerEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    tpiaICurrentIm (slackPowerEquivCurrent V hV s) = tpiaPQCurrentIm V s := rfl

@[simp]
theorem tpiaICurrentRe_slackAdmittanceEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    tpiaICurrentRe (slackAdmittanceEquivCurrent V hV s) = tpiaGBCurrentRe V s := rfl

@[simp]
theorem tpiaICurrentIm_slackAdmittanceEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    tpiaICurrentIm (slackAdmittanceEquivCurrent V hV s) = tpiaGBCurrentIm V s := rfl

@[simp]
theorem tpiaIActivePower_slackPowerEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    tpiaIActivePower V (slackPowerEquivCurrent V hV s) = s.pSlack := by
  have h := (slackPowerEquivCurrent V hV).symm_apply_apply s
  exact congrArg SlackPower.pSlack h

@[simp]
theorem tpiaIReactivePower_slackPowerEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    tpiaIReactivePower V (slackPowerEquivCurrent V hV s) = s.qSlack := by
  have h := (slackPowerEquivCurrent V hV).symm_apply_apply s
  exact congrArg SlackPower.qSlack h

@[simp]
theorem tpiaIActivePower_slackAdmittanceEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    tpiaIActivePower V (slackAdmittanceEquivCurrent V hV s) m φ =
      -s.gSlack m φ * voltageMagSq V m φ := by
  rw [slackAdmittanceEquivCurrent_eq_trans, LinearEquiv.trans_apply,
    tpiaIActivePower_slackPowerEquivCurrent, slackAdmittanceEquivPower_pSlack]

@[simp]
theorem tpiaIReactivePower_slackAdmittanceEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    tpiaIReactivePower V (slackAdmittanceEquivCurrent V hV s) m φ =
      s.bSlack m φ * voltageMagSq V m φ := by
  rw [slackAdmittanceEquivCurrent_eq_trans, LinearEquiv.trans_apply,
    tpiaIReactivePower_slackPowerEquivCurrent, slackAdmittanceEquivPower_qSlack]

/-- `slackPowerEquivCurrent` preserves bus-phase support restrictions `SupportedOn S`. -/
theorem supportedOn_slackPowerEquivCurrent_iff {n : ℕ} (S : Set (Fin n × Phase))
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    (slackPowerEquivCurrent V hV s).SupportedOn S ↔ s.SupportedOn S := by
  rw [SlackCurrent.supportedOn_iff, SlackPower.supportedOn_iff]
  refine forall_congr' fun m ↦ forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨hRe, hIm⟩ ↦ ?_, fun ⟨hp, hq⟩ ↦ ?_⟩
  · rw [← tpiaIActivePower_slackPowerEquivCurrent V hV s,
      ← tpiaIReactivePower_slackPowerEquivCurrent V hV s,
      tpiaIActivePower_def, tpiaIReactivePower_def, hRe, hIm]
    simp
  · rw [slackPowerEquivCurrent_iRe, slackPowerEquivCurrent_iIm, tpiaPQCurrentRe_def,
      tpiaPQCurrentIm_def, nlCurrentRe_def, nlCurrentIm_def, hp, hq]
    simp

/-- `(slackPowerEquivCurrent V hV).symm` preserves `SupportedOn S`. -/
theorem supportedOn_slackPowerEquivCurrent_symm_iff {n : ℕ} (S : Set (Fin n × Phase))
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) :
    ((slackPowerEquivCurrent V hV).symm i).SupportedOn S ↔ i.SupportedOn S := by
  rw [← supportedOn_slackPowerEquivCurrent_iff S V hV, LinearEquiv.apply_symm_apply]

/-- `slackAdmittanceEquivPower` preserves bus-phase support restrictions `SupportedOn S`. -/
theorem supportedOn_slackAdmittanceEquivPower_iff {n : ℕ} (S : Set (Fin n × Phase))
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    (slackAdmittanceEquivPower V hV s).SupportedOn S ↔ s.SupportedOn S := by
  have hV' := (isNonvanishingVoltage_iff V).mp hV
  rw [SlackPower.supportedOn_iff, SlackAdmittance.supportedOn_iff]
  refine forall_congr' fun m ↦ forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
  have hne : voltageMagSq V m φ ≠ 0 := (hV' m φ).ne'
  rw [slackAdmittanceEquivPower_pSlack, slackAdmittanceEquivPower_qSlack,
    mul_eq_zero, mul_eq_zero, or_iff_left hne, or_iff_left hne, neg_eq_zero]

/-- `(slackAdmittanceEquivPower V hV).symm` preserves `SupportedOn S`. -/
theorem supportedOn_slackAdmittanceEquivPower_symm_iff {n : ℕ} (S : Set (Fin n × Phase))
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (p : SlackPower n) :
    ((slackAdmittanceEquivPower V hV).symm p).SupportedOn S ↔ p.SupportedOn S := by
  rw [← supportedOn_slackAdmittanceEquivPower_iff S V hV, LinearEquiv.apply_symm_apply]

/-- `slackAdmittanceEquivCurrent` preserves bus-phase support restrictions `SupportedOn S`. -/
theorem supportedOn_slackAdmittanceEquivCurrent_iff {n : ℕ} (S : Set (Fin n × Phase))
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    (slackAdmittanceEquivCurrent V hV s).SupportedOn S ↔ s.SupportedOn S := by
  rw [slackAdmittanceEquivCurrent_eq_trans, LinearEquiv.trans_apply,
    supportedOn_slackPowerEquivCurrent_iff, supportedOn_slackAdmittanceEquivPower_iff]

/-- `(slackAdmittanceEquivCurrent V hV).symm` preserves `SupportedOn S`. -/
theorem supportedOn_slackAdmittanceEquivCurrent_symm_iff {n : ℕ} (S : Set (Fin n × Phase))
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) :
    ((slackAdmittanceEquivCurrent V hV).symm i).SupportedOn S ↔ i.SupportedOn S := by
  rw [← supportedOn_slackAdmittanceEquivCurrent_iff S V hV, LinearEquiv.apply_symm_apply]

/-- `slackPowerEquivCurrent` preserves nodal cost summands (`tpiaICostSummand` vs.
`tpiaPQCostSummand`). -/
@[simp]
theorem tpiaICostSummand_slackPowerEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) (m : Fin n) (φ : Phase) :
    tpiaICostSummand V (slackPowerEquivCurrent V hV s) m φ = tpiaPQCostSummand s m φ := by
  rw [tpiaICostSummand_def, slackPowerEquivCurrent_iRe, slackPowerEquivCurrent_iIm]
  exact tpiaPQCurrent_sq_add_sq_mul_voltageMagSq s ((isNonvanishingVoltage_iff V).mp hV m φ)

@[simp]
theorem tpiaPQCostSummand_slackPowerEquivCurrent_symm {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) (m : Fin n) (φ : Phase) :
    tpiaPQCostSummand ((slackPowerEquivCurrent V hV).symm i) m φ = tpiaICostSummand V i m φ := by
  rw [← tpiaICostSummand_slackPowerEquivCurrent V hV, LinearEquiv.apply_symm_apply]

/-- `slackAdmittanceEquivPower` preserves nodal cost summands (`tpiaPQCostSummand` vs.
`tpiaGBCostSummand`). -/
@[simp]
theorem tpiaPQCostSummand_slackAdmittanceEquivPower {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    tpiaPQCostSummand (slackAdmittanceEquivPower V hV s) m φ = tpiaGBCostSummand V s m φ := by
  rw [tpiaPQCostSummand_def, slackAdmittanceEquivPower_pSlack, slackAdmittanceEquivPower_qSlack,
    tpiaGBCostSummand_def]
  ring

@[simp]
theorem tpiaGBCostSummand_slackAdmittanceEquivPower_symm {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (p : SlackPower n) (m : Fin n) (φ : Phase) :
    tpiaGBCostSummand V ((slackAdmittanceEquivPower V hV).symm p) m φ =
      tpiaPQCostSummand p m φ := by
  rw [← tpiaPQCostSummand_slackAdmittanceEquivPower V hV, LinearEquiv.apply_symm_apply]

/-- `slackAdmittanceEquivCurrent` preserves nodal cost summands (`tpiaICostSummand` vs.
`tpiaGBCostSummand`). -/
@[simp]
theorem tpiaICostSummand_slackAdmittanceEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    tpiaICostSummand V (slackAdmittanceEquivCurrent V hV s) m φ = tpiaGBCostSummand V s m φ := by
  rw [slackAdmittanceEquivCurrent_eq_trans, LinearEquiv.trans_apply,
    tpiaICostSummand_slackPowerEquivCurrent, tpiaPQCostSummand_slackAdmittanceEquivPower]

@[simp]
theorem tpiaGBCostSummand_slackAdmittanceEquivCurrent_symm {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) (m : Fin n) (φ : Phase) :
    tpiaGBCostSummand V ((slackAdmittanceEquivCurrent V hV).symm i) m φ =
      tpiaICostSummand V i m φ := by
  rw [← tpiaICostSummand_slackAdmittanceEquivCurrent V hV, LinearEquiv.apply_symm_apply]

/-- `slackPowerEquivCurrent` preserves the `α`-scaled objective (`tpiaIObj` vs. `tpiaPQObj`). -/
@[simp]
theorem tpiaIObj_slackPowerEquivCurrent {n : ℕ} (α : ℝ) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    tpiaIObj α V (slackPowerEquivCurrent V hV s) = tpiaPQObj α s := by
  rw [tpiaIObj_def, tpiaPQObj_def]
  congr 1
  ext m φ
  exact tpiaICostSummand_slackPowerEquivCurrent V hV s m φ

@[simp]
theorem tpiaPQObj_slackPowerEquivCurrent_symm {n : ℕ} (α : ℝ) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) :
    tpiaPQObj α ((slackPowerEquivCurrent V hV).symm i) = tpiaIObj α V i := by
  rw [← tpiaIObj_slackPowerEquivCurrent α V hV, LinearEquiv.apply_symm_apply]

/-- `slackAdmittanceEquivPower` preserves the `α`-scaled objective (`tpiaPQObj` vs.
`tpiaGBObj`). -/
@[simp]
theorem tpiaPQObj_slackAdmittanceEquivPower {n : ℕ} (α : ℝ) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    tpiaPQObj α (slackAdmittanceEquivPower V hV s) = tpiaGBObj α V s := by
  rw [tpiaPQObj_def, tpiaGBObj_def]
  congr 1
  ext m φ
  exact tpiaPQCostSummand_slackAdmittanceEquivPower V hV s m φ

@[simp]
theorem tpiaGBObj_slackAdmittanceEquivPower_symm {n : ℕ} (α : ℝ) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (p : SlackPower n) :
    tpiaGBObj α V ((slackAdmittanceEquivPower V hV).symm p) = tpiaPQObj α p := by
  rw [← tpiaPQObj_slackAdmittanceEquivPower α V hV, LinearEquiv.apply_symm_apply]

/-- `slackAdmittanceEquivCurrent` preserves the `α`-scaled objective (`tpiaIObj` vs.
`tpiaGBObj`). -/
@[simp]
theorem tpiaIObj_slackAdmittanceEquivCurrent {n : ℕ} (α : ℝ) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    tpiaIObj α V (slackAdmittanceEquivCurrent V hV s) = tpiaGBObj α V s := by
  rw [slackAdmittanceEquivCurrent_eq_trans, LinearEquiv.trans_apply,
    tpiaIObj_slackPowerEquivCurrent, tpiaPQObj_slackAdmittanceEquivPower]

@[simp]
theorem tpiaGBObj_slackAdmittanceEquivCurrent_symm {n : ℕ} (α : ℝ) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) :
    tpiaGBObj α V ((slackAdmittanceEquivCurrent V hV).symm i) = tpiaIObj α V i := by
  rw [← tpiaIObj_slackAdmittanceEquivCurrent α V hV, LinearEquiv.apply_symm_apply]

/-- `slackPowerEquivCurrent` preserves the L1 dispatched apparent power metric. -/
theorem dispatchedApparentPowerL1_slackPowerEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    dispatchedApparentPowerL1
        (tpiaIActivePower V (slackPowerEquivCurrent V hV s))
        (tpiaIReactivePower V (slackPowerEquivCurrent V hV s)) =
      dispatchedApparentPowerL1 s.pSlack s.qSlack := by
  rw [tpiaIActivePower_slackPowerEquivCurrent, tpiaIReactivePower_slackPowerEquivCurrent]

/-- `slackAdmittanceEquivPower` preserves the L1 dispatched apparent power metric relative to the
power injected by `s` at voltage `V`. -/
theorem dispatchedApparentPowerL1_slackAdmittanceEquivPower {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    dispatchedApparentPowerL1
        (slackAdmittanceEquivPower V hV s).pSlack
        (slackAdmittanceEquivPower V hV s).qSlack =
      ∑ m : Fin n, ∑ φ : Phase, √(tpiaGBCostSummand V s m φ) := by
  rw [dispatchedApparentPowerL1_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [← tpiaPQCostSummand_def, tpiaPQCostSummand_slackAdmittanceEquivPower]

/-- `slackAdmittanceEquivCurrent` preserves the L1 dispatched apparent power metric. -/
theorem dispatchedApparentPowerL1_slackAdmittanceEquivCurrent {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    dispatchedApparentPowerL1
        (tpiaIActivePower V (slackAdmittanceEquivCurrent V hV s))
        (tpiaIReactivePower V (slackAdmittanceEquivCurrent V hV s)) =
      dispatchedApparentPowerL1
        (slackAdmittanceEquivPower V hV s).pSlack
        (slackAdmittanceEquivPower V hV s).qSlack := by
  rw [slackAdmittanceEquivCurrent_eq_trans, LinearEquiv.trans_apply,
    dispatchedApparentPowerL1_slackPowerEquivCurrent]

/-- Pointwise unbounded feasibility equivalence between TPIA-I and TPIA-PQ via
`slackPowerEquivCurrent`. -/
theorem isTpiaIFeasible_slackPowerEquivCurrent_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    IsTpiaIFeasible net V (slackPowerEquivCurrent V hV s) ↔ IsTpiaPQFeasible net V s := by
  rw [isTpiaIFeasible_iff, isTpiaPQFeasible_iff, tpiaICurrentRe_slackPowerEquivCurrent,
    tpiaICurrentIm_slackPowerEquivCurrent]

/-- Pointwise voltage-bounded feasibility equivalence between TPIA-I and TPIA-PQ via
`slackPowerEquivCurrent`. -/
theorem isBoundedTpiaIFeasible_slackPowerEquivCurrent_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V)
    (s : SlackPower n) :
    IsBoundedTpiaIFeasible net bounds V (slackPowerEquivCurrent V hV s) ↔
      IsBoundedTpiaPQFeasible net bounds V s := by
  rw [isBoundedTpiaIFeasible_iff, isBoundedTpiaPQFeasible_iff,
    isTpiaIFeasible_slackPowerEquivCurrent_iff]

/-- Pointwise unbounded feasibility equivalence between TPIA-PQ and TPIA-GB via
`slackAdmittanceEquivPower`. -/
theorem isTpiaPQFeasible_slackAdmittanceEquivPower_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    IsTpiaPQFeasible net V (slackAdmittanceEquivPower V hV s) ↔ IsTpiaGBFeasible net V s := by
  rw [isTpiaPQFeasible_iff, isTpiaGBFeasible_iff, tpiaPQCurrentRe_slackAdmittanceEquivPower,
    tpiaPQCurrentIm_slackAdmittanceEquivPower]

/-- Pointwise voltage-bounded feasibility equivalence between TPIA-PQ and TPIA-GB via
`slackAdmittanceEquivPower`. -/
theorem isBoundedTpiaPQFeasible_slackAdmittanceEquivPower_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V)
    (s : SlackAdmittance n) :
    IsBoundedTpiaPQFeasible net bounds V (slackAdmittanceEquivPower V hV s) ↔
      IsBoundedTpiaGBFeasible net bounds V s := by
  rw [isBoundedTpiaPQFeasible_iff, isBoundedTpiaGBFeasible_iff,
    isTpiaPQFeasible_slackAdmittanceEquivPower_iff]

/-- Pointwise unbounded feasibility equivalence between TPIA-I and TPIA-GB via
`slackAdmittanceEquivCurrent`. -/
theorem isTpiaIFeasible_slackAdmittanceEquivCurrent_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    IsTpiaIFeasible net V (slackAdmittanceEquivCurrent V hV s) ↔ IsTpiaGBFeasible net V s := by
  rw [slackAdmittanceEquivCurrent_eq_trans, LinearEquiv.trans_apply,
    isTpiaIFeasible_slackPowerEquivCurrent_iff, isTpiaPQFeasible_slackAdmittanceEquivPower_iff]

/-- Pointwise voltage-bounded feasibility equivalence between TPIA-I and TPIA-GB via
`slackAdmittanceEquivCurrent`. -/
theorem isBoundedTpiaIFeasible_slackAdmittanceEquivCurrent_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V)
    (s : SlackAdmittance n) :
    IsBoundedTpiaIFeasible net bounds V (slackAdmittanceEquivCurrent V hV s) ↔
      IsBoundedTpiaGBFeasible net bounds V s := by
  rw [isBoundedTpiaIFeasible_iff, isBoundedTpiaGBFeasible_iff,
    isTpiaIFeasible_slackAdmittanceEquivCurrent_iff]

/-! ### Global optimization equivalence across TPIA-I, TPIA-PQ, and TPIA-GB -/

private lemma image_eq_of_subtype_equiv {X Y Z : Type*} {A : Set X} {B : Set Y}
    (f : X → Z) (g : Y → Z) (e : A ≃ B) (hfg : ∀ x : A, g (e x) = f x) :
    f '' A = g '' B := by
  ext z; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, hfg ⟨x, hx⟩⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, ?_⟩
    have h := hfg (e.symm ⟨y, hy⟩)
    rw [e.apply_symm_apply] at h; exact h.symm

private lemma nonempty_iff_of_subtype_equiv {X Y : Type*} {A : Set X} {B : Set Y} (e : A ≃ B) :
    A.Nonempty ↔ B.Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2⟩,
   fun ⟨y, hy⟩ ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2⟩⟩

private lemma isMinOn_iff_of_image_eq {X Y : Type*} {A : Set X} {B : Set Y}
    {f : X → ℝ} {g : Y → ℝ} {x : X} {y : Y}
    (him : f '' A = g '' B) (hxy : f x = g y) :
    IsMinOn f A x ↔ IsMinOn g B y := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hx b hb ↦ ?_, fun hy a ha ↦ ?_⟩
  · have hmem : g b ∈ f '' A := him.symm ▸ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := hmem
    exact hxy ▸ hab ▸ hx a ha
  · have hmem : f a ∈ g '' B := him ▸ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := hmem
    exact hxy.symm ▸ hab ▸ hy b hb

/-- Unbounded TPIA-I feasible state-slack pair set. -/
def tpiaIFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n) :
    Set (RectangularVoltage n × SlackCurrent n) := {p | IsTpiaIFeasible net p.1 p.2}
lemma tpiaIFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n) :
    tpiaIFeasibleSet net = {p | IsTpiaIFeasible net p.1 p.2} := rfl
@[simp, grind =] lemma mem_tpiaIFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (p : RectangularVoltage n × SlackCurrent n) :
    p ∈ tpiaIFeasibleSet net ↔ IsTpiaIFeasible net p.1 p.2 := Iff.rfl

/-- Unbounded TPIA-PQ feasible state-slack pair set. -/
def tpiaPQFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n) :
    Set (RectangularVoltage n × SlackPower n) := {p | IsTpiaPQFeasible net p.1 p.2}
lemma tpiaPQFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n) :
    tpiaPQFeasibleSet net = {p | IsTpiaPQFeasible net p.1 p.2} := rfl
@[simp, grind =] lemma mem_tpiaPQFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (p : RectangularVoltage n × SlackPower n) :
    p ∈ tpiaPQFeasibleSet net ↔ IsTpiaPQFeasible net p.1 p.2 := Iff.rfl

/-- Unbounded TPIA-GB feasible state-slack pair set. -/
def tpiaGBFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n) :
    Set (RectangularVoltage n × SlackAdmittance n) := {p | IsTpiaGBFeasible net p.1 p.2}
lemma tpiaGBFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n) :
    tpiaGBFeasibleSet net = {p | IsTpiaGBFeasible net p.1 p.2} := rfl
@[simp, grind =] lemma mem_tpiaGBFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (p : RectangularVoltage n × SlackAdmittance n) :
    p ∈ tpiaGBFeasibleSet net ↔ IsTpiaGBFeasible net p.1 p.2 := Iff.rfl

/-- Voltage-bounded TPIA-I feasible state-slack pair set. -/
def boundedTpiaIFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) :
    Set (RectangularVoltage n × SlackCurrent n) := {p | IsBoundedTpiaIFeasible net bounds p.1 p.2}
lemma boundedTpiaIFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) :
    boundedTpiaIFeasibleSet net bounds = {p | IsBoundedTpiaIFeasible net bounds p.1 p.2} := rfl
@[simp, grind =] lemma mem_boundedTpiaIFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (p : RectangularVoltage n × SlackCurrent n) :
    p ∈ boundedTpiaIFeasibleSet net bounds ↔ IsBoundedTpiaIFeasible net bounds p.1 p.2 := Iff.rfl

/-- Voltage-bounded TPIA-PQ feasible state-slack pair set. -/
def boundedTpiaPQFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) :
    Set (RectangularVoltage n × SlackPower n) := {p | IsBoundedTpiaPQFeasible net bounds p.1 p.2}
lemma boundedTpiaPQFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) :
    boundedTpiaPQFeasibleSet net bounds = {p | IsBoundedTpiaPQFeasible net bounds p.1 p.2} := rfl
@[simp, grind =] lemma mem_boundedTpiaPQFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (p : RectangularVoltage n × SlackPower n) :
    p ∈ boundedTpiaPQFeasibleSet net bounds ↔ IsBoundedTpiaPQFeasible net bounds p.1 p.2 := Iff.rfl

/-- Voltage-bounded TPIA-GB feasible state-slack pair set. -/
def boundedTpiaGBFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) :
    Set (RectangularVoltage n × SlackAdmittance n) :=
  {p | IsBoundedTpiaGBFeasible net bounds p.1 p.2}
lemma boundedTpiaGBFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) :
    boundedTpiaGBFeasibleSet net bounds = {p | IsBoundedTpiaGBFeasible net bounds p.1 p.2} := rfl
@[simp, grind =] lemma mem_boundedTpiaGBFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (p : RectangularVoltage n × SlackAdmittance n) :
    p ∈ boundedTpiaGBFeasibleSet net bounds ↔ IsBoundedTpiaGBFeasible net bounds p.1 p.2 := Iff.rfl

/-- Subset-supported voltage-bounded TPIA-I feasible state-slack pair set on `S`. -/
def boundedTpiaIFeasibleSetOn {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (S : Set (Fin n × Phase)) : Set (RectangularVoltage n × SlackCurrent n) :=
  {p | IsBoundedTpiaIFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S}
lemma boundedTpiaIFeasibleSetOn_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (S : Set (Fin n × Phase)) :
    boundedTpiaIFeasibleSetOn net bounds S =
      {p | IsBoundedTpiaIFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S} := rfl
@[simp, grind =] lemma mem_boundedTpiaIFeasibleSetOn_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : RectangularVoltage n × SlackCurrent n) :
    p ∈ boundedTpiaIFeasibleSetOn net bounds S ↔
      IsBoundedTpiaIFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S := Iff.rfl

/-- Subset-supported voltage-bounded TPIA-PQ feasible state-slack pair set on `S`. -/
def boundedTpiaPQFeasibleSetOn {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (S : Set (Fin n × Phase)) : Set (RectangularVoltage n × SlackPower n) :=
  {p | IsBoundedTpiaPQFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S}
lemma boundedTpiaPQFeasibleSetOn_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (S : Set (Fin n × Phase)) :
    boundedTpiaPQFeasibleSetOn net bounds S =
      {p | IsBoundedTpiaPQFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S} := rfl
@[simp, grind =] lemma mem_boundedTpiaPQFeasibleSetOn_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : RectangularVoltage n × SlackPower n) :
    p ∈ boundedTpiaPQFeasibleSetOn net bounds S ↔
      IsBoundedTpiaPQFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S := Iff.rfl

/-- Subset-supported voltage-bounded TPIA-GB feasible state-slack pair set on `S`. -/
def boundedTpiaGBFeasibleSetOn {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (S : Set (Fin n × Phase)) : Set (RectangularVoltage n × SlackAdmittance n) :=
  {p | IsBoundedTpiaGBFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S}
lemma boundedTpiaGBFeasibleSetOn_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (S : Set (Fin n × Phase)) :
    boundedTpiaGBFeasibleSetOn net bounds S =
      {p | IsBoundedTpiaGBFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S} := rfl
@[simp, grind =] lemma mem_boundedTpiaGBFeasibleSetOn_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : RectangularVoltage n × SlackAdmittance n) :
    p ∈ boundedTpiaGBFeasibleSetOn net bounds S ↔
      IsBoundedTpiaGBFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S := Iff.rfl

@[simp] lemma boundedTpiaIFeasibleSetOn_univ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaIFeasibleSetOn net bounds Set.univ = boundedTpiaIFeasibleSet net bounds := by
  ext p; simp [SlackCurrent.supportedOn_iff]

@[simp] lemma boundedTpiaPQFeasibleSetOn_univ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaPQFeasibleSetOn net bounds Set.univ = boundedTpiaPQFeasibleSet net bounds := by
  ext p; simp [SlackPower.supportedOn_iff]

@[simp] lemma boundedTpiaGBFeasibleSetOn_univ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaGBFeasibleSetOn net bounds Set.univ = boundedTpiaGBFeasibleSet net bounds := by
  ext p; simp [SlackAdmittance.supportedOn_iff]

/-- Bijection between unbounded TPIA-PQ and TPIA-I feasible sets. -/
noncomputable def tpiaPQFeasibleEquivI {n : ℕ} (net : ThreePhaseNetwork n) :
    tpiaPQFeasibleSet net ≃ tpiaIFeasibleSet net where
  toFun p := ⟨(p.1.1, slackPowerEquivCurrent p.1.1 ((isTpiaPQFeasible_iff _ _ _).mp p.2).1 p.1.2),
    (isTpiaIFeasible_slackPowerEquivCurrent_iff net p.1.1 _ p.1.2).mpr p.2⟩
  invFun q := ⟨(q.1.1, (slackPowerEquivCurrent q.1.1
      ((isTpiaIFeasible_iff _ _ _).mp q.2).1).symm q.1.2), by
    have hV := ((isTpiaIFeasible_iff _ _ _).mp q.2).1
    rw [mem_tpiaPQFeasibleSet_iff, ← isTpiaIFeasible_slackPowerEquivCurrent_iff net q.1.1 hV,
      LinearEquiv.apply_symm_apply]
    exact q.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (LinearEquiv.symm_apply_apply _ _))
  right_inv q := Subtype.ext (Prod.ext rfl (LinearEquiv.apply_symm_apply _ _))

@[simp]
lemma tpiaPQFeasibleEquivI_apply {n : ℕ} (net : ThreePhaseNetwork n)
    (p : tpiaPQFeasibleSet net) :
    ((tpiaPQFeasibleEquivI net p : tpiaIFeasibleSet net) :
        RectangularVoltage n × SlackCurrent n) =
      (p.1.1, slackPowerEquivCurrent p.1.1 ((isTpiaPQFeasible_iff _ _ _).mp p.2).1 p.1.2) := rfl

/-- Bijection between unbounded TPIA-GB and TPIA-PQ feasible sets. -/
noncomputable def tpiaGBFeasibleEquivPQ {n : ℕ} (net : ThreePhaseNetwork n) :
    tpiaGBFeasibleSet net ≃ tpiaPQFeasibleSet net where
  toFun p := ⟨(p.1.1,
      slackAdmittanceEquivPower p.1.1 ((isTpiaGBFeasible_iff _ _ _).mp p.2).1 p.1.2),
    (isTpiaPQFeasible_slackAdmittanceEquivPower_iff net p.1.1 _ p.1.2).mpr p.2⟩
  invFun q := ⟨(q.1.1, (slackAdmittanceEquivPower q.1.1
      ((isTpiaPQFeasible_iff _ _ _).mp q.2).1).symm q.1.2), by
    have hV := ((isTpiaPQFeasible_iff _ _ _).mp q.2).1
    rw [mem_tpiaGBFeasibleSet_iff,
      ← isTpiaPQFeasible_slackAdmittanceEquivPower_iff net q.1.1 hV,
      LinearEquiv.apply_symm_apply]
    exact q.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (LinearEquiv.symm_apply_apply _ _))
  right_inv q := Subtype.ext (Prod.ext rfl (LinearEquiv.apply_symm_apply _ _))

@[simp]
lemma tpiaGBFeasibleEquivPQ_apply {n : ℕ} (net : ThreePhaseNetwork n)
    (p : tpiaGBFeasibleSet net) :
    ((tpiaGBFeasibleEquivPQ net p : tpiaPQFeasibleSet net) :
        RectangularVoltage n × SlackPower n) =
      (p.1.1,
        slackAdmittanceEquivPower p.1.1 ((isTpiaGBFeasible_iff _ _ _).mp p.2).1 p.1.2) := rfl

/-- Bijection between subset-supported voltage-bounded TPIA-PQ and TPIA-I feasible sets. -/
noncomputable def boundedTpiaPQFeasibleEquivIOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    boundedTpiaPQFeasibleSetOn net bounds S ≃ boundedTpiaIFeasibleSetOn net bounds S where
  toFun p :=
    let hV := ((isTpiaPQFeasible_iff _ _ _).mp ((isBoundedTpiaPQFeasible_iff _ _ _ _).mp p.2.1).2).1
    ⟨(p.1.1, slackPowerEquivCurrent p.1.1 hV p.1.2),
      ⟨(isBoundedTpiaIFeasible_slackPowerEquivCurrent_iff net bounds p.1.1 hV p.1.2).mpr p.2.1,
       (supportedOn_slackPowerEquivCurrent_iff S p.1.1 hV p.1.2).mpr p.2.2⟩⟩
  invFun q :=
    let hV := ((isTpiaIFeasible_iff _ _ _).mp ((isBoundedTpiaIFeasible_iff _ _ _ _).mp q.2.1).2).1
    ⟨(q.1.1, (slackPowerEquivCurrent q.1.1 hV).symm q.1.2), by
      refine ⟨?_, (supportedOn_slackPowerEquivCurrent_symm_iff S q.1.1 hV q.1.2).mpr q.2.2⟩
      rw [← isBoundedTpiaIFeasible_slackPowerEquivCurrent_iff net bounds q.1.1 hV,
        LinearEquiv.apply_symm_apply]
      exact q.2.1⟩
  left_inv p := Subtype.ext (Prod.ext rfl (LinearEquiv.symm_apply_apply _ _))
  right_inv q := Subtype.ext (Prod.ext rfl (LinearEquiv.apply_symm_apply _ _))

@[simp]
lemma boundedTpiaPQFeasibleEquivIOn_apply {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : boundedTpiaPQFeasibleSetOn net bounds S) :
    ((boundedTpiaPQFeasibleEquivIOn net bounds S p : boundedTpiaIFeasibleSetOn net bounds S) :
        RectangularVoltage n × SlackCurrent n) =
      (p.1.1, slackPowerEquivCurrent p.1.1
        ((isTpiaPQFeasible_iff _ _ _).mp ((isBoundedTpiaPQFeasible_iff _ _ _ _).mp p.2.1).2).1
        p.1.2) := rfl

/-- Bijection between subset-supported voltage-bounded TPIA-GB and TPIA-PQ feasible sets. -/
noncomputable def boundedTpiaGBFeasibleEquivPQOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    boundedTpiaGBFeasibleSetOn net bounds S ≃ boundedTpiaPQFeasibleSetOn net bounds S where
  toFun p :=
    let hV := ((isTpiaGBFeasible_iff _ _ _).mp ((isBoundedTpiaGBFeasible_iff _ _ _ _).mp p.2.1).2).1
    ⟨(p.1.1, slackAdmittanceEquivPower p.1.1 hV p.1.2),
      ⟨(isBoundedTpiaPQFeasible_slackAdmittanceEquivPower_iff net bounds p.1.1 hV p.1.2).mpr p.2.1,
       (supportedOn_slackAdmittanceEquivPower_iff S p.1.1 hV p.1.2).mpr p.2.2⟩⟩
  invFun q :=
    let hV := ((isTpiaPQFeasible_iff _ _ _).mp ((isBoundedTpiaPQFeasible_iff _ _ _ _).mp q.2.1).2).1
    ⟨(q.1.1, (slackAdmittanceEquivPower q.1.1 hV).symm q.1.2), by
      refine ⟨?_, (supportedOn_slackAdmittanceEquivPower_symm_iff S q.1.1 hV q.1.2).mpr q.2.2⟩
      rw [← isBoundedTpiaPQFeasible_slackAdmittanceEquivPower_iff net bounds q.1.1 hV,
        LinearEquiv.apply_symm_apply]
      exact q.2.1⟩
  left_inv p := Subtype.ext (Prod.ext rfl (LinearEquiv.symm_apply_apply _ _))
  right_inv q := Subtype.ext (Prod.ext rfl (LinearEquiv.apply_symm_apply _ _))

@[simp]
lemma boundedTpiaGBFeasibleEquivPQOn_apply {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : boundedTpiaGBFeasibleSetOn net bounds S) :
    ((boundedTpiaGBFeasibleEquivPQOn net bounds S p : boundedTpiaPQFeasibleSetOn net bounds S) :
        RectangularVoltage n × SlackPower n) =
      (p.1.1, slackAdmittanceEquivPower p.1.1
        ((isTpiaGBFeasible_iff _ _ _).mp ((isBoundedTpiaGBFeasible_iff _ _ _ _).mp p.2.1).2).1
        p.1.2) := rfl

/-- Bijection between subset-supported voltage-bounded TPIA-GB and TPIA-I feasible sets. -/
noncomputable def boundedTpiaGBFeasibleEquivIOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    boundedTpiaGBFeasibleSetOn net bounds S ≃ boundedTpiaIFeasibleSetOn net bounds S :=
  (boundedTpiaGBFeasibleEquivPQOn net bounds S).trans (boundedTpiaPQFeasibleEquivIOn net bounds S)

/-- Bijection between voltage-bounded TPIA-PQ and TPIA-I feasible sets. -/
noncomputable def boundedTpiaPQFeasibleEquivI {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaPQFeasibleSet net bounds ≃ boundedTpiaIFeasibleSet net bounds := by
  rw [← boundedTpiaPQFeasibleSetOn_univ, ← boundedTpiaIFeasibleSetOn_univ]
  exact boundedTpiaPQFeasibleEquivIOn net bounds Set.univ

/-- Bijection between voltage-bounded TPIA-GB and TPIA-PQ feasible sets. -/
noncomputable def boundedTpiaGBFeasibleEquivPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaGBFeasibleSet net bounds ≃ boundedTpiaPQFeasibleSet net bounds := by
  rw [← boundedTpiaGBFeasibleSetOn_univ, ← boundedTpiaPQFeasibleSetOn_univ]
  exact boundedTpiaGBFeasibleEquivPQOn net bounds Set.univ

/-- Bijection between voltage-bounded TPIA-GB and TPIA-I feasible sets. -/
noncomputable def boundedTpiaGBFeasibleEquivI {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaGBFeasibleSet net bounds ≃ boundedTpiaIFeasibleSet net bounds :=
  (boundedTpiaGBFeasibleEquivPQ net bounds).trans (boundedTpiaPQFeasibleEquivI net bounds)

/-- Equality of unbounded feasible voltage projections between TPIA-I and TPIA-PQ (on `S`). -/
theorem tpiaI_feasibleVoltageSetOn_eq_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (S : Set (Fin n × Phase)) :
    {V | ∃ s : SlackCurrent n, IsTpiaIFeasible net V s ∧ s.SupportedOn S} =
      {V | ∃ s : SlackPower n, IsTpiaPQFeasible net V s ∧ s.SupportedOn S} := by
  ext V; refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hS⟩
    have hV := ((isTpiaIFeasible_iff _ _ _).mp hi).1
    refine ⟨(slackPowerEquivCurrent V hV).symm i, ?_,
      (supportedOn_slackPowerEquivCurrent_symm_iff S V hV i).mpr hS⟩
    rw [← isTpiaIFeasible_slackPowerEquivCurrent_iff net V hV, LinearEquiv.apply_symm_apply]
    exact hi
  · rintro ⟨p, hp, hS⟩
    have hV := ((isTpiaPQFeasible_iff _ _ _).mp hp).1
    exact ⟨slackPowerEquivCurrent V hV p,
      (isTpiaIFeasible_slackPowerEquivCurrent_iff net V hV p).mpr hp,
      (supportedOn_slackPowerEquivCurrent_iff S V hV p).mpr hS⟩

/-- Equality of unbounded feasible voltage projections between TPIA-GB and TPIA-PQ (on `S`). -/
theorem tpiaGB_feasibleVoltageSetOn_eq_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (S : Set (Fin n × Phase)) :
    {V | ∃ s : SlackAdmittance n, IsTpiaGBFeasible net V s ∧ s.SupportedOn S} =
      {V | ∃ s : SlackPower n, IsTpiaPQFeasible net V s ∧ s.SupportedOn S} := by
  ext V; refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, hS⟩
    have hV := ((isTpiaGBFeasible_iff _ _ _).mp hg).1
    exact ⟨slackAdmittanceEquivPower V hV g,
      (isTpiaPQFeasible_slackAdmittanceEquivPower_iff net V hV g).mpr hg,
      (supportedOn_slackAdmittanceEquivPower_iff S V hV g).mpr hS⟩
  · rintro ⟨p, hp, hS⟩
    have hV := ((isTpiaPQFeasible_iff _ _ _).mp hp).1
    refine ⟨(slackAdmittanceEquivPower V hV).symm p, ?_,
      (supportedOn_slackAdmittanceEquivPower_symm_iff S V hV p).mpr hS⟩
    rw [← isTpiaPQFeasible_slackAdmittanceEquivPower_iff net V hV, LinearEquiv.apply_symm_apply]
    exact hp

/-- Equality of unbounded feasible voltage projections between TPIA-I and TPIA-PQ. -/
theorem tpiaI_feasibleVoltageSet_eq_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n) :
    {V | ∃ s : SlackCurrent n, IsTpiaIFeasible net V s} =
      {V | ∃ s : SlackPower n, IsTpiaPQFeasible net V s} := by
  simpa [SlackCurrent.supportedOn_iff, SlackPower.supportedOn_iff] using
    tpiaI_feasibleVoltageSetOn_eq_tpiaPQ net Set.univ

/-- Equality of unbounded feasible voltage projections between TPIA-GB and TPIA-PQ. -/
theorem tpiaGB_feasibleVoltageSet_eq_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n) :
    {V | ∃ s : SlackAdmittance n, IsTpiaGBFeasible net V s} =
      {V | ∃ s : SlackPower n, IsTpiaPQFeasible net V s} := by
  simpa [SlackAdmittance.supportedOn_iff, SlackPower.supportedOn_iff] using
    tpiaGB_feasibleVoltageSetOn_eq_tpiaPQ net Set.univ

/-- Equality of subset-supported voltage-bounded feasible voltage projections between TPIA-I and
TPIA-PQ. -/
theorem boundedTpiaI_feasibleVoltageSetOn_eq_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    {V | ∃ s : SlackCurrent n, IsBoundedTpiaIFeasible net bounds V s ∧ s.SupportedOn S} =
      {V | ∃ s : SlackPower n, IsBoundedTpiaPQFeasible net bounds V s ∧ s.SupportedOn S} := by
  have h := image_eq_of_subtype_equiv Prod.fst Prod.fst
    (boundedTpiaPQFeasibleEquivIOn net bounds S) (fun _ ↦ rfl)
  ext V
  have hmem := Set.ext_iff.mp h.symm V
  simpa [Set.mem_image, Prod.exists] using hmem

/-- Equality of subset-supported voltage-bounded feasible voltage projections between TPIA-GB and
TPIA-PQ. -/
theorem boundedTpiaGB_feasibleVoltageSetOn_eq_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    {V | ∃ s : SlackAdmittance n, IsBoundedTpiaGBFeasible net bounds V s ∧ s.SupportedOn S} =
      {V | ∃ s : SlackPower n, IsBoundedTpiaPQFeasible net bounds V s ∧ s.SupportedOn S} := by
  have h := image_eq_of_subtype_equiv Prod.fst Prod.fst
    (boundedTpiaGBFeasibleEquivPQOn net bounds S) (fun _ ↦ rfl)
  ext V
  have hmem := Set.ext_iff.mp h V
  simpa [Set.mem_image, Prod.exists] using hmem

/-- Equality of voltage-bounded feasible voltage projections between TPIA-I and TPIA-PQ. -/
theorem boundedTpiaI_feasibleVoltageSet_eq_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    {V | ∃ s : SlackCurrent n, IsBoundedTpiaIFeasible net bounds V s} =
      {V | ∃ s : SlackPower n, IsBoundedTpiaPQFeasible net bounds V s} := by
  simpa [SlackCurrent.supportedOn_iff, SlackPower.supportedOn_iff] using
    boundedTpiaI_feasibleVoltageSetOn_eq_tpiaPQ net bounds Set.univ

/-- Equality of voltage-bounded feasible voltage projections between TPIA-GB and TPIA-PQ. -/
theorem boundedTpiaGB_feasibleVoltageSet_eq_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    {V | ∃ s : SlackAdmittance n, IsBoundedTpiaGBFeasible net bounds V s} =
      {V | ∃ s : SlackPower n, IsBoundedTpiaPQFeasible net bounds V s} := by
  simpa [SlackAdmittance.supportedOn_iff, SlackPower.supportedOn_iff] using
    boundedTpiaGB_feasibleVoltageSetOn_eq_tpiaPQ net bounds Set.univ

/-- Equality of attainable objective value sets for unbounded TPIA-I and TPIA-PQ. -/
theorem image_tpiaIObj_eq_tpiaPQObj {n : ℕ} (net : ThreePhaseNetwork n) (α : ℝ) :
    (fun p : RectangularVoltage n × SlackCurrent n ↦ tpiaIObj α p.1 p.2) '' tpiaIFeasibleSet net =
      (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2) '' tpiaPQFeasibleSet net :=
  (image_eq_of_subtype_equiv
    (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2)
    (fun p : RectangularVoltage n × SlackCurrent n ↦ tpiaIObj α p.1 p.2)
    (tpiaPQFeasibleEquivI net)
    (fun p ↦ by
      rw [tpiaPQFeasibleEquivI_apply]
      exact tpiaIObj_slackPowerEquivCurrent α p.1.1
        ((isTpiaPQFeasible_iff _ _ _).mp p.2).1 p.1.2)).symm

/-- Equality of attainable objective value sets for unbounded TPIA-GB and TPIA-PQ. -/
theorem image_tpiaGBObj_eq_tpiaPQObj {n : ℕ} (net : ThreePhaseNetwork n) (α : ℝ) :
    (fun p : RectangularVoltage n × SlackAdmittance n ↦ tpiaGBObj α p.1 p.2) ''
        tpiaGBFeasibleSet net =
      (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2) '' tpiaPQFeasibleSet net :=
  image_eq_of_subtype_equiv
    (fun p : RectangularVoltage n × SlackAdmittance n ↦ tpiaGBObj α p.1 p.2)
    (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2)
    (tpiaGBFeasibleEquivPQ net)
    (fun p ↦ by
      rw [tpiaGBFeasibleEquivPQ_apply]
      exact tpiaPQObj_slackAdmittanceEquivPower α p.1.1
        ((isTpiaGBFeasible_iff _ _ _).mp p.2).1 p.1.2)

/-- Equality of attainable objective value sets for subset-supported voltage-bounded TPIA-I and
TPIA-PQ. -/
theorem image_boundedTpiaIObjOn_eq_tpiaPQObjOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    (fun p : RectangularVoltage n × SlackCurrent n ↦ tpiaIObj α p.1 p.2) ''
        boundedTpiaIFeasibleSetOn net bounds S =
      (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2) ''
        boundedTpiaPQFeasibleSetOn net bounds S :=
  (image_eq_of_subtype_equiv
    (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2)
    (fun p : RectangularVoltage n × SlackCurrent n ↦ tpiaIObj α p.1 p.2)
    (boundedTpiaPQFeasibleEquivIOn net bounds S)
    (fun p ↦ by
      rw [boundedTpiaPQFeasibleEquivIOn_apply]
      exact tpiaIObj_slackPowerEquivCurrent α p.1.1
        ((isTpiaPQFeasible_iff _ _ _).mp ((isBoundedTpiaPQFeasible_iff _ _ _ _).mp p.2.1).2).1
        p.1.2)).symm

/-- Equality of attainable objective value sets for subset-supported voltage-bounded TPIA-GB and
TPIA-PQ. -/
theorem image_boundedTpiaGBObjOn_eq_tpiaPQObjOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    (fun p : RectangularVoltage n × SlackAdmittance n ↦ tpiaGBObj α p.1 p.2) ''
        boundedTpiaGBFeasibleSetOn net bounds S =
      (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2) ''
        boundedTpiaPQFeasibleSetOn net bounds S :=
  image_eq_of_subtype_equiv
    (fun p : RectangularVoltage n × SlackAdmittance n ↦ tpiaGBObj α p.1 p.2)
    (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2)
    (boundedTpiaGBFeasibleEquivPQOn net bounds S)
    (fun p ↦ by
      rw [boundedTpiaGBFeasibleEquivPQOn_apply]
      exact tpiaPQObj_slackAdmittanceEquivPower α p.1.1
        ((isTpiaGBFeasible_iff _ _ _).mp ((isBoundedTpiaGBFeasible_iff _ _ _ _).mp p.2.1).2).1
        p.1.2)

/-- Equality of attainable objective value sets for voltage-bounded TPIA-I and TPIA-PQ. -/
theorem image_boundedTpiaIObj_eq_tpiaPQObj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) :
    (fun p : RectangularVoltage n × SlackCurrent n ↦ tpiaIObj α p.1 p.2) ''
        boundedTpiaIFeasibleSet net bounds =
      (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2) ''
        boundedTpiaPQFeasibleSet net bounds := by
  rw [← boundedTpiaIFeasibleSetOn_univ, ← boundedTpiaPQFeasibleSetOn_univ]
  exact image_boundedTpiaIObjOn_eq_tpiaPQObjOn net bounds Set.univ α

/-- Equality of attainable objective value sets for voltage-bounded TPIA-GB and TPIA-PQ. -/
theorem image_boundedTpiaGBObj_eq_tpiaPQObj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) :
    (fun p : RectangularVoltage n × SlackAdmittance n ↦ tpiaGBObj α p.1 p.2) ''
        boundedTpiaGBFeasibleSet net bounds =
      (fun p : RectangularVoltage n × SlackPower n ↦ tpiaPQObj α p.2) ''
        boundedTpiaPQFeasibleSet net bounds := by
  rw [← boundedTpiaGBFeasibleSetOn_univ, ← boundedTpiaPQFeasibleSetOn_univ]
  exact image_boundedTpiaGBObjOn_eq_tpiaPQObjOn net bounds Set.univ α

/-- For `0 ≤ α`, the attainable objective values of TPIA-I on any set `A` are bounded below by `0`.
-/
theorem bddBelow_image_tpiaIObj {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Set (RectangularVoltage n × SlackCurrent n)) :
    BddBelow ((fun p ↦ tpiaIObj α p.1 p.2) '' A) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact tpiaIObj_nonneg hα p.1 p.2⟩

/-- For `0 ≤ α`, the attainable objective values of TPIA-PQ on any set `A` are bounded below by `0`.
-/
theorem bddBelow_image_tpiaPQObj {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Set (RectangularVoltage n × SlackPower n)) :
    BddBelow ((fun p ↦ tpiaPQObj α p.2) '' A) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact tpiaPQObj_nonneg hα p.2⟩

/-- For `0 ≤ α`, the attainable objective values of TPIA-GB on any set `A` are bounded below by `0`.
-/
theorem bddBelow_image_tpiaGBObj {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Set (RectangularVoltage n × SlackAdmittance n)) :
    BddBelow ((fun p ↦ tpiaGBObj α p.1 p.2) '' A) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact tpiaGBObj_nonneg hα p.1 p.2⟩

/-- Nonemptiness transfer between subset-supported voltage-bounded TPIA-I and TPIA-PQ. -/
theorem boundedTpiaIFeasibleSetOn_nonempty_iff_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    (boundedTpiaIFeasibleSetOn net bounds S).Nonempty ↔
      (boundedTpiaPQFeasibleSetOn net bounds S).Nonempty :=
  (nonempty_iff_of_subtype_equiv (boundedTpiaPQFeasibleEquivIOn net bounds S)).symm

/-- Nonemptiness transfer between subset-supported voltage-bounded TPIA-GB and TPIA-PQ. -/
theorem boundedTpiaGBFeasibleSetOn_nonempty_iff_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    (boundedTpiaGBFeasibleSetOn net bounds S).Nonempty ↔
      (boundedTpiaPQFeasibleSetOn net bounds S).Nonempty :=
  nonempty_iff_of_subtype_equiv (boundedTpiaGBFeasibleEquivPQOn net bounds S)

/-- Nonemptiness transfer between voltage-bounded TPIA-I and TPIA-PQ. -/
theorem boundedTpiaIFeasibleSet_nonempty_iff_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    (boundedTpiaIFeasibleSet net bounds).Nonempty ↔
      (boundedTpiaPQFeasibleSet net bounds).Nonempty :=
  (nonempty_iff_of_subtype_equiv (boundedTpiaPQFeasibleEquivI net bounds)).symm

/-- Nonemptiness transfer between voltage-bounded TPIA-GB and TPIA-PQ. -/
theorem boundedTpiaGBFeasibleSet_nonempty_iff_tpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    (boundedTpiaGBFeasibleSet net bounds).Nonempty ↔
      (boundedTpiaPQFeasibleSet net bounds).Nonempty :=
  nonempty_iff_of_subtype_equiv (boundedTpiaGBFeasibleEquivPQ net bounds)

/-- Equality and nonnegativity of `sInf` optimal values between subset-supported voltage-bounded
TPIA-I and TPIA-PQ when `0 ≤ α` and the feasible set is nonempty. -/
theorem sInf_boundedTpiaIObjOn_eq_tpiaPQObjOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) {α : ℝ} (hα : 0 ≤ α)
    (hNe : (boundedTpiaPQFeasibleSetOn net bounds S).Nonempty) :
    sInf ((fun p ↦ tpiaIObj α p.1 p.2) '' boundedTpiaIFeasibleSetOn net bounds S) =
      sInf ((fun p ↦ tpiaPQObj α p.2) '' boundedTpiaPQFeasibleSetOn net bounds S) ∧
    0 ≤ sInf ((fun p ↦ tpiaPQObj α p.2) '' boundedTpiaPQFeasibleSetOn net bounds S) := by
  refine ⟨congrArg sInf (image_boundedTpiaIObjOn_eq_tpiaPQObjOn net bounds S α), ?_⟩
  exact le_csInf (hNe.image _) (by rintro _ ⟨p, _, rfl⟩; exact tpiaPQObj_nonneg hα p.2)

/-- Equality and nonnegativity of `sInf` optimal values between subset-supported voltage-bounded
TPIA-GB and TPIA-PQ when `0 ≤ α` and the feasible set is nonempty. -/
theorem sInf_boundedTpiaGBObjOn_eq_tpiaPQObjOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) {α : ℝ} (hα : 0 ≤ α)
    (hNe : (boundedTpiaPQFeasibleSetOn net bounds S).Nonempty) :
    sInf ((fun p ↦ tpiaGBObj α p.1 p.2) '' boundedTpiaGBFeasibleSetOn net bounds S) =
      sInf ((fun p ↦ tpiaPQObj α p.2) '' boundedTpiaPQFeasibleSetOn net bounds S) ∧
    0 ≤ sInf ((fun p ↦ tpiaPQObj α p.2) '' boundedTpiaPQFeasibleSetOn net bounds S) := by
  refine ⟨congrArg sInf (image_boundedTpiaGBObjOn_eq_tpiaPQObjOn net bounds S α), ?_⟩
  exact le_csInf (hNe.image _) (by rintro _ ⟨p, _, rfl⟩; exact tpiaPQObj_nonneg hα p.2)

/-- Equality of `sInf` optimal values between voltage-bounded TPIA-I and TPIA-PQ when `0 ≤ α` and
the feasible set is nonempty. -/
theorem sInf_boundedTpiaIObj_eq_tpiaPQObj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) {α : ℝ} (hα : 0 ≤ α)
    (hNe : (boundedTpiaPQFeasibleSet net bounds).Nonempty) :
    sInf ((fun p ↦ tpiaIObj α p.1 p.2) '' boundedTpiaIFeasibleSet net bounds) =
      sInf ((fun p ↦ tpiaPQObj α p.2) '' boundedTpiaPQFeasibleSet net bounds) := by
  have hNe' : (boundedTpiaPQFeasibleSetOn net bounds Set.univ).Nonempty := by simpa using hNe
  rw [← boundedTpiaIFeasibleSetOn_univ, ← boundedTpiaPQFeasibleSetOn_univ]
  exact (sInf_boundedTpiaIObjOn_eq_tpiaPQObjOn net bounds Set.univ hα hNe').1

/-- Equality of `sInf` optimal values between voltage-bounded TPIA-GB and TPIA-PQ when `0 ≤ α` and
the feasible set is nonempty. -/
theorem sInf_boundedTpiaGBObj_eq_tpiaPQObj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) {α : ℝ} (hα : 0 ≤ α)
    (hNe : (boundedTpiaPQFeasibleSet net bounds).Nonempty) :
    sInf ((fun p ↦ tpiaGBObj α p.1 p.2) '' boundedTpiaGBFeasibleSet net bounds) =
      sInf ((fun p ↦ tpiaPQObj α p.2) '' boundedTpiaPQFeasibleSet net bounds) := by
  have hNe' : (boundedTpiaPQFeasibleSetOn net bounds Set.univ).Nonempty := by simpa using hNe
  rw [← boundedTpiaGBFeasibleSetOn_univ, ← boundedTpiaPQFeasibleSetOn_univ]
  exact (sInf_boundedTpiaGBObjOn_eq_tpiaPQObjOn net bounds Set.univ hα hNe').1

/-- Global-minimizer `IsMinOn` equivalence between subset-supported voltage-bounded TPIA-I and
TPIA-PQ. -/
theorem isMinOn_boundedTpiaIOn_slackPowerEquivCurrent_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    IsMinOn (fun p ↦ tpiaIObj α p.1 p.2) (boundedTpiaIFeasibleSetOn net bounds S)
        (V, slackPowerEquivCurrent V hV s) ↔
      IsMinOn (fun p ↦ tpiaPQObj α p.2) (boundedTpiaPQFeasibleSetOn net bounds S) (V, s) :=
  isMinOn_iff_of_image_eq (image_boundedTpiaIObjOn_eq_tpiaPQObjOn net bounds S α)
    (tpiaIObj_slackPowerEquivCurrent α V hV s)

/-- Global-minimizer `IsMinOn` equivalence between subset-supported voltage-bounded TPIA-PQ and
TPIA-GB. -/
theorem isMinOn_boundedTpiaGBOn_slackAdmittanceEquivPower_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    IsMinOn (fun p ↦ tpiaPQObj α p.2) (boundedTpiaPQFeasibleSetOn net bounds S)
        (V, slackAdmittanceEquivPower V hV s) ↔
      IsMinOn (fun p ↦ tpiaGBObj α p.1 p.2) (boundedTpiaGBFeasibleSetOn net bounds S) (V, s) :=
  (isMinOn_iff_of_image_eq
    (x := (V, s)) (y := (V, slackAdmittanceEquivPower V hV s))
    (image_boundedTpiaGBObjOn_eq_tpiaPQObjOn net bounds S α)
    (tpiaPQObj_slackAdmittanceEquivPower α V hV s).symm).symm

/-- Global-minimizer `IsMinOn` equivalence between voltage-bounded TPIA-I and TPIA-PQ. -/
theorem isMinOn_boundedTpiaI_slackPowerEquivCurrent_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V)
    (s : SlackPower n) :
    IsMinOn (fun p ↦ tpiaIObj α p.1 p.2) (boundedTpiaIFeasibleSet net bounds)
        (V, slackPowerEquivCurrent V hV s) ↔
      IsMinOn (fun p ↦ tpiaPQObj α p.2) (boundedTpiaPQFeasibleSet net bounds) (V, s) := by
  rw [← boundedTpiaIFeasibleSetOn_univ, ← boundedTpiaPQFeasibleSetOn_univ]
  exact isMinOn_boundedTpiaIOn_slackPowerEquivCurrent_iff net bounds Set.univ α V hV s

/-- Global-minimizer `IsMinOn` equivalence between voltage-bounded TPIA-PQ and TPIA-GB. -/
theorem isMinOn_boundedTpiaGB_slackAdmittanceEquivPower_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V)
    (s : SlackAdmittance n) :
    IsMinOn (fun p ↦ tpiaPQObj α p.2) (boundedTpiaPQFeasibleSet net bounds)
        (V, slackAdmittanceEquivPower V hV s) ↔
      IsMinOn (fun p ↦ tpiaGBObj α p.1 p.2) (boundedTpiaGBFeasibleSet net bounds) (V, s) := by
  rw [← boundedTpiaPQFeasibleSetOn_univ, ← boundedTpiaGBFeasibleSetOn_univ]
  exact isMinOn_boundedTpiaGBOn_slackAdmittanceEquivPower_iff net bounds Set.univ α V hV s

/-- Bijection between feasible global minimizers of subset-supported voltage-bounded TPIA-PQ and
TPIA-I. -/
noncomputable def boundedTpiaPQMinimizerEquivIOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    {p // p ∈ boundedTpiaPQFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaPQObj α q.2) (boundedTpiaPQFeasibleSetOn net bounds S) p} ≃
      {p // p ∈ boundedTpiaIFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaIObj α q.1 q.2) (boundedTpiaIFeasibleSetOn net bounds S) p} :=
  let e := boundedTpiaPQFeasibleEquivIOn net bounds S
  { toFun := fun p ↦ ⟨(e ⟨p.1, p.2.1⟩).1, (e ⟨p.1, p.2.1⟩).2, by
      have hp := ((mem_boundedTpiaPQFeasibleSetOn_iff net bounds S p.1).mp p.2.1).1
      have hV := ((isTpiaPQFeasible_iff _ _ _).mp
        ((isBoundedTpiaPQFeasible_iff _ _ _ _).mp hp).2).1
      exact (isMinOn_boundedTpiaIOn_slackPowerEquivCurrent_iff net bounds S α p.1.1 hV
        p.1.2).mpr p.2.2⟩
    invFun := fun q ↦ ⟨(e.symm ⟨q.1, q.2.1⟩).1, (e.symm ⟨q.1, q.2.1⟩).2, by
      have hq := ((mem_boundedTpiaIFeasibleSetOn_iff net bounds S q.1).mp q.2.1).1
      have hV := ((isTpiaIFeasible_iff _ _ _).mp
        ((isBoundedTpiaIFeasible_iff _ _ _ _).mp hq).2).1
      change IsMinOn (fun p ↦ tpiaPQObj α p.2) (boundedTpiaPQFeasibleSetOn net bounds S)
        (q.1.1, (slackPowerEquivCurrent q.1.1 hV).symm q.1.2)
      rw [← isMinOn_boundedTpiaIOn_slackPowerEquivCurrent_iff net bounds S α q.1.1 hV]
      simpa using q.2.2⟩
    left_inv := fun p ↦ Subtype.ext
      (congrArg (Subtype.val : boundedTpiaPQFeasibleSetOn net bounds S → _)
        (e.symm_apply_apply ⟨p.1, p.2.1⟩))
    right_inv := fun q ↦ Subtype.ext
      (congrArg (Subtype.val : boundedTpiaIFeasibleSetOn net bounds S → _)
        (e.apply_symm_apply ⟨q.1, q.2.1⟩)) }

/-- Bijection between feasible global minimizers of subset-supported voltage-bounded TPIA-GB and
TPIA-PQ. -/
noncomputable def boundedTpiaGBMinimizerEquivPQOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    {p // p ∈ boundedTpiaGBFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaGBObj α q.1 q.2) (boundedTpiaGBFeasibleSetOn net bounds S) p} ≃
      {p // p ∈ boundedTpiaPQFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaPQObj α q.2) (boundedTpiaPQFeasibleSetOn net bounds S) p} :=
  let e := boundedTpiaGBFeasibleEquivPQOn net bounds S
  { toFun := fun p ↦ ⟨(e ⟨p.1, p.2.1⟩).1, (e ⟨p.1, p.2.1⟩).2, by
      have hp := ((mem_boundedTpiaGBFeasibleSetOn_iff net bounds S p.1).mp p.2.1).1
      have hV := ((isTpiaGBFeasible_iff _ _ _).mp
        ((isBoundedTpiaGBFeasible_iff _ _ _ _).mp hp).2).1
      exact (isMinOn_boundedTpiaGBOn_slackAdmittanceEquivPower_iff net bounds S α p.1.1 hV
        p.1.2).mpr p.2.2⟩
    invFun := fun q ↦ ⟨(e.symm ⟨q.1, q.2.1⟩).1, (e.symm ⟨q.1, q.2.1⟩).2, by
      have hq := ((mem_boundedTpiaPQFeasibleSetOn_iff net bounds S q.1).mp q.2.1).1
      have hV := ((isTpiaPQFeasible_iff _ _ _).mp
        ((isBoundedTpiaPQFeasible_iff _ _ _ _).mp hq).2).1
      change IsMinOn (fun p ↦ tpiaGBObj α p.1 p.2) (boundedTpiaGBFeasibleSetOn net bounds S)
        (q.1.1, (slackAdmittanceEquivPower q.1.1 hV).symm q.1.2)
      rw [← isMinOn_boundedTpiaGBOn_slackAdmittanceEquivPower_iff net bounds S α q.1.1 hV]
      simpa using q.2.2⟩
    left_inv := fun p ↦ Subtype.ext
      (congrArg (Subtype.val : boundedTpiaGBFeasibleSetOn net bounds S → _)
        (e.symm_apply_apply ⟨p.1, p.2.1⟩))
    right_inv := fun q ↦ Subtype.ext
      (congrArg (Subtype.val : boundedTpiaPQFeasibleSetOn net bounds S → _)
        (e.apply_symm_apply ⟨q.1, q.2.1⟩)) }

/-- Bijection between feasible global minimizers of subset-supported voltage-bounded TPIA-GB and
TPIA-I. -/
noncomputable def boundedTpiaGBMinimizerEquivIOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    {p // p ∈ boundedTpiaGBFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaGBObj α q.1 q.2) (boundedTpiaGBFeasibleSetOn net bounds S) p} ≃
      {p // p ∈ boundedTpiaIFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaIObj α q.1 q.2) (boundedTpiaIFeasibleSetOn net bounds S) p} :=
  (boundedTpiaGBMinimizerEquivPQOn net bounds S α).trans
    (boundedTpiaPQMinimizerEquivIOn net bounds S α)

end Papers.arxiv_2212_03024
