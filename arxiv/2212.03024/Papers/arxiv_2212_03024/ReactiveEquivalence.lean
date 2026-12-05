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

public import Papers.arxiv_2212_03024.Equivalence

/-!
# Reactive-Only TPIA Equivalence, Zero-Slack Feasibility, and Zero-Voltage Sharpness

Reactive-only three-phase infeasibility analysis (TPIA) equivalence across TPIA-Q, TPIA-B, and
active-power-constrained TPIA-I, zero-slack AC power-flow feasibility characterizations for
`0 < α`, and a concrete zero-voltage sharpness counterexample, proved under standard Lean axioms.

This module establishes:
- Fiberwise reactive-only equivalences at any nonvanishing rectangular voltage profile `V`:
  `isReactiveOnly_slackAdmittanceEquivPower_iff`, `isTpiaIReactiveOnly_slackPowerEquivCurrent_iff`,
  and `isTpiaIReactiveOnly_slackAdmittanceEquivCurrent_iff`.
- Global optimization equivalence across voltage-bounded TPIA-Q, TPIA-B, and
  reactive-constrained TPIA-I (both full and subset-supported `On S`), plus susceptance-rated
  TPIA-B feasibility (`IsSusceptanceBoundedTpiaBFeasible`,
  `isSusceptanceBoundedTpiaBFeasible_iff_isBoundedTpiaQFeasible`): explicit `Equiv` bijections
  `boundedTpiaBFeasibleEquivQ` and `boundedTpiaQFeasibleEquivIReactive`, equality of feasible
  voltage projections, equality of attainable objective value sets, equality of `sInf` optimal
  values, and `IsMinOn` global-minimizer equivalences and bijections.
- Zero-slack characterizations of voltage-bounded AC power-flow feasibility (`0 < α`): existence
  of a bounded AC power-flow solution holds if and only if zero objective value is attainable in
  any of TPIA-I, TPIA-PQ, TPIA-GB, TPIA-Q, or TPIA-B; infeasibility forces strictly positive
  objective value and nonzero localized slack on every feasible pair; and a global minimizer
  attains zero slack if and only if `IsBoundedPowerFlowSolution net bounds V`.
- Zero-voltage sharpness (`zeroVoltage_tpiaI_vs_tpiaGB_sharpness`): a concrete `1`-bus network at
  `V = 0` demonstrating that `IsNonvanishingVoltage` cannot be dropped from TPIA-I vs. TPIA-GB
  equivalence.

## Main declarations

- Fiberwise reactive-only characterizations:
  `Papers.arxiv_2212_03024.isReactiveOnly_slackAdmittanceEquivPower_iff`,
  `Papers.arxiv_2212_03024.isTpiaIReactiveOnly_slackPowerEquivCurrent_iff`,
  `Papers.arxiv_2212_03024.isTpiaIReactiveOnly_slackAdmittanceEquivCurrent_iff`
- Reactive-only feasible sets and global equivalence:
  `Papers.arxiv_2212_03024.IsTpiaIReactiveFeasible`,
  `Papers.arxiv_2212_03024.IsBoundedTpiaIReactiveFeasible`,
  `Papers.arxiv_2212_03024.IsSusceptanceBoundedTpiaBFeasible`,
  `Papers.arxiv_2212_03024.isSusceptanceBoundedTpiaBFeasible_iff_isBoundedTpiaQFeasible`,
  `Papers.arxiv_2212_03024.boundedTpiaQFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaBFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaIReactiveFeasibleSet`,
  `Papers.arxiv_2212_03024.boundedTpiaBFeasibleEquivQ`,
  `Papers.arxiv_2212_03024.boundedTpiaQFeasibleEquivIReactive`,
  `Papers.arxiv_2212_03024.boundedTpiaB_feasibleVoltageSet_eq_tpiaQ`,
  `Papers.arxiv_2212_03024.boundedTpiaIReactive_feasibleVoltageSet_eq_tpiaQ`,
  `Papers.arxiv_2212_03024.image_boundedTpiaBObj_eq_tpiaQObj`,
  `Papers.arxiv_2212_03024.image_boundedTpiaIReactiveObj_eq_tpiaQObj`,
  `Papers.arxiv_2212_03024.sInf_boundedTpiaBObj_eq_tpiaQObj`,
  `Papers.arxiv_2212_03024.sInf_boundedTpiaIReactiveObj_eq_tpiaQObj`,
  `Papers.arxiv_2212_03024.isMinOn_boundedTpiaB_iff_tpiaQ`,
  `Papers.arxiv_2212_03024.isMinOn_boundedTpiaIReactive_iff_tpiaQ`
- Zero-slack AC feasibility & sharpness:
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaIObj`,
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaPQObj`,
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaGBObj`,
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaQObj`,
  `Papers.arxiv_2212_03024.exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaBObj`,
  `Papers.arxiv_2212_03024.infeasible_imp_pos_tpiaIObj_and_nonzero_slack`,
  `Papers.arxiv_2212_03024.infeasible_imp_pos_tpiaPQObj_and_nonzero_slack`,
  `Papers.arxiv_2212_03024.infeasible_imp_pos_tpiaGBObj_and_nonzero_slack`,
  `Papers.arxiv_2212_03024.isMinOn_boundedTpiaI_iff_zero_slack`,
  `Papers.arxiv_2212_03024.isMinOn_boundedTpiaPQ_iff_zero_slack`,
  `Papers.arxiv_2212_03024.isMinOn_boundedTpiaGB_iff_zero_slack`,
  `Papers.arxiv_2212_03024.zeroVoltage_tpiaI_vs_tpiaGB_sharpness`

## Source correspondence

Corresponds to `conference_101719.tex` (`arXiv:2212.03024`):
- Section I, Section III, Section III-A, and Section V-B: zero-slack
  characterization of AC power-flow feasibility, strictly positive objective and nonzero slack on
  infeasible networks, and global minimizer zero-slack equivalence
  (`exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaIObj`,
  `exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaPQObj`,
  `exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaGBObj`,
  `exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaQObj`,
  `exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaBObj`,
  `infeasible_imp_pos_tpiaIObj_and_nonzero_slack`,
  `infeasible_imp_pos_tpiaPQObj_and_nonzero_slack`,
  `infeasible_imp_pos_tpiaGBObj_and_nonzero_slack`,
  `isMinOn_boundedTpiaI_iff_zero_slack`, `isMinOn_boundedTpiaPQ_iff_zero_slack`,
  `isMinOn_boundedTpiaGB_iff_zero_slack`).
- Section III, Section III-C, Section III-D, and Section III-E: reactive-only equivalence across
  TPIA-Q, TPIA-B, and reactive-constrained TPIA-I, together with susceptance-rated TPIA-B
  feasibility (`isReactiveOnly_slackAdmittanceEquivPower_iff`,
  `isTpiaIReactiveOnly_slackPowerEquivCurrent_iff`,
  `isTpiaIReactiveOnly_slackAdmittanceEquivCurrent_iff`,
  `IsSusceptanceBoundedTpiaBFeasible`,
  `isSusceptanceBoundedTpiaBFeasible_iff_isBoundedTpiaQFeasible`,
  `boundedTpiaBFeasibleEquivQ`, `boundedTpiaQFeasibleEquivIReactive`,
  `sInf_boundedTpiaBObj_eq_tpiaQObj`, `sInf_boundedTpiaIReactiveObj_eq_tpiaQObj`,
  `isMinOn_boundedTpiaB_iff_tpiaQ`, `isMinOn_boundedTpiaIReactive_iff_tpiaQ`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_03024

/-! ### Private set-projection and minimizer helpers -/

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

/-! ### Fiberwise reactive-only equivalences on nonvanishing voltages -/

/-- At nonvanishing voltage `V`, `slackAdmittanceEquivPower V hV s` is purely reactive if and only
if `s` is purely susceptive (`s.IsSusceptanceOnly`). -/
theorem isReactiveOnly_slackAdmittanceEquivPower_iff {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    (slackAdmittanceEquivPower V hV s).IsReactiveOnly ↔ s.IsSusceptanceOnly := by
  rw [SlackPower.isReactiveOnly_iff, SlackAdmittance.isSusceptanceOnly_iff, funext_iff, funext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [funext_iff, funext_iff]
  refine forall_congr' fun φ ↦ ?_
  have hne : voltageMagSq V m φ ≠ 0 := (hV m φ).ne'
  simp only [Pi.zero_apply, slackAdmittanceEquivPower_pSlack, mul_eq_zero, or_iff_left hne,
    neg_eq_zero]

/-- At nonvanishing voltage `V`, `(slackAdmittanceEquivPower V hV).symm p` is purely susceptive if
and only if `p` is purely reactive. -/
theorem isSusceptanceOnly_slackAdmittanceEquivPower_symm_iff {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (p : SlackPower n) :
    ((slackAdmittanceEquivPower V hV).symm p).IsSusceptanceOnly ↔ p.IsReactiveOnly := by
  rw [← isReactiveOnly_slackAdmittanceEquivPower_iff V hV, LinearEquiv.apply_symm_apply]

/-- At nonvanishing voltage `V`, `slackPowerEquivCurrent V hV s` satisfies the bilinear
reactive-only current constraint `IsTpiaIReactiveOnly V` if and only if `s` is purely reactive. -/
theorem isTpiaIReactiveOnly_slackPowerEquivCurrent_iff {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackPower n) :
    IsTpiaIReactiveOnly V (slackPowerEquivCurrent V hV s) ↔ s.IsReactiveOnly := by
  rw [isTpiaIReactiveOnly_iff, SlackPower.isReactiveOnly_iff, funext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun φ ↦ ?_
  simp only [Pi.zero_apply, tpiaIActivePower_slackPowerEquivCurrent]

/-- At nonvanishing voltage `V`, `(slackPowerEquivCurrent V hV).symm i` is purely reactive if and
only if `IsTpiaIReactiveOnly V i`. -/
theorem isReactiveOnly_slackPowerEquivCurrent_symm_iff {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) :
    ((slackPowerEquivCurrent V hV).symm i).IsReactiveOnly ↔ IsTpiaIReactiveOnly V i := by
  rw [← isTpiaIReactiveOnly_slackPowerEquivCurrent_iff V hV, LinearEquiv.apply_symm_apply]

/-- At nonvanishing voltage `V`, `slackAdmittanceEquivCurrent V hV s` satisfies
`IsTpiaIReactiveOnly V` if and only if `s` is purely susceptive. -/
theorem isTpiaIReactiveOnly_slackAdmittanceEquivCurrent_iff {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) :
    IsTpiaIReactiveOnly V (slackAdmittanceEquivCurrent V hV s) ↔ s.IsSusceptanceOnly := by
  rw [slackAdmittanceEquivCurrent_eq_trans, LinearEquiv.trans_apply,
    isTpiaIReactiveOnly_slackPowerEquivCurrent_iff, isReactiveOnly_slackAdmittanceEquivPower_iff]

/-- At nonvanishing voltage `V`, `(slackAdmittanceEquivCurrent V hV).symm i` is purely susceptive if
and only if `IsTpiaIReactiveOnly V i`. -/
theorem isSusceptanceOnly_slackAdmittanceEquivCurrent_symm_iff {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (i : SlackCurrent n) :
    ((slackAdmittanceEquivCurrent V hV).symm i).IsSusceptanceOnly ↔ IsTpiaIReactiveOnly V i := by
  rw [← isTpiaIReactiveOnly_slackAdmittanceEquivCurrent_iff V hV, LinearEquiv.apply_symm_apply]

/-- Support characterization of `SlackPower.ofReactive qSlack` on `S`. -/
theorem SlackPower.supportedOn_ofReactive_iff {n : ℕ} (S : Set (Fin n × Phase))
    (qSlack : Fin n → Phase → ℝ) :
    (SlackPower.ofReactive qSlack).SupportedOn S ↔ ∀ m φ, (m, φ) ∉ S → qSlack m φ = 0 := by
  rw [SlackPower.supportedOn_iff]
  refine forall_congr' fun m ↦ forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
  simp

/-- Support characterization of `SlackAdmittance.ofSusceptance bSlack` on `S`. -/
theorem SlackAdmittance.supportedOn_ofSusceptance_iff {n : ℕ} (S : Set (Fin n × Phase))
    (bSlack : Fin n → Phase → ℝ) :
    (SlackAdmittance.ofSusceptance bSlack).SupportedOn S ↔
      ∀ m φ, (m, φ) ∉ S → bSlack m φ = 0 := by
  rw [SlackAdmittance.supportedOn_iff]
  refine forall_congr' fun m ↦ forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
  simp

/-- Image of `SlackAdmittance.ofSusceptance bSlack` under `slackAdmittanceEquivPower V hV`. -/
@[simp]
theorem slackAdmittanceEquivPower_ofSusceptance {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (bSlack : Fin n → Phase → ℝ) :
    slackAdmittanceEquivPower V hV (SlackAdmittance.ofSusceptance bSlack) =
      SlackPower.ofReactive (fun m φ ↦ bSlack m φ * voltageMagSq V m φ) := by
  ext m φ <;> simp

/-- Inverse image of `SlackPower.ofReactive qSlack` under `slackAdmittanceEquivPower V hV`. -/
@[simp]
theorem slackAdmittanceEquivPower_symm_ofReactive {n : ℕ} (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (qSlack : Fin n → Phase → ℝ) :
    (slackAdmittanceEquivPower V hV).symm (SlackPower.ofReactive qSlack) =
      SlackAdmittance.ofSusceptance (fun m φ ↦ qSlack m φ / voltageMagSq V m φ) := by
  ext m φ <;> simp

/-! ### Reactive-only feasible sets and global optimization equivalence -/

/-- Unbounded reactive-constrained TPIA-I feasibility combining `IsTpiaIFeasible` with the
bilinear zero-active-power constraint `IsTpiaIReactiveOnly V i`. -/
@[expose] def IsTpiaIReactiveFeasible {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (i : SlackCurrent n) : Prop :=
  IsTpiaIFeasible net V i ∧ IsTpiaIReactiveOnly V i

/-- Explicit unfolding of `IsTpiaIReactiveFeasible`. -/
lemma isTpiaIReactiveFeasible_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (i : SlackCurrent n) :
    IsTpiaIReactiveFeasible net V i = (IsTpiaIFeasible net V i ∧ IsTpiaIReactiveOnly V i) := rfl

/-- Characterization of `IsTpiaIReactiveFeasible`. -/
@[simp, grind =]
lemma isTpiaIReactiveFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (i : SlackCurrent n) :
    IsTpiaIReactiveFeasible net V i ↔ IsTpiaIFeasible net V i ∧ IsTpiaIReactiveOnly V i := Iff.rfl

/-- Voltage-bounded reactive-constrained TPIA-I feasibility predicate. -/
@[expose] def IsBoundedTpiaIReactiveFeasible {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (i : SlackCurrent n) : Prop :=
  SatisfiesVoltageBounds bounds V ∧ IsTpiaIReactiveFeasible net V i

/-- Explicit unfolding of `IsBoundedTpiaIReactiveFeasible`. -/
lemma isBoundedTpiaIReactiveFeasible_def {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (i : SlackCurrent n) :
    IsBoundedTpiaIReactiveFeasible net bounds V i =
      (SatisfiesVoltageBounds bounds V ∧ IsTpiaIReactiveFeasible net V i) := rfl

/-- Characterization of `IsBoundedTpiaIReactiveFeasible`. -/
@[simp, grind =]
lemma isBoundedTpiaIReactiveFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (i : SlackCurrent n) :
    IsBoundedTpiaIReactiveFeasible net bounds V i ↔
      SatisfiesVoltageBounds bounds V ∧ IsTpiaIReactiveFeasible net V i := Iff.rfl

/-- Associative characterization of `IsBoundedTpiaIReactiveFeasible` in terms of
`IsBoundedTpiaIFeasible`. -/
theorem isBoundedTpiaIReactiveFeasible_iff_and_isTpiaIReactiveOnly {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (V : RectangularVoltage n)
    (i : SlackCurrent n) :
    IsBoundedTpiaIReactiveFeasible net bounds V i ↔
      IsBoundedTpiaIFeasible net bounds V i ∧ IsTpiaIReactiveOnly V i := by
  rw [isBoundedTpiaIReactiveFeasible_iff, isTpiaIReactiveFeasible_iff,
    isBoundedTpiaIFeasible_iff, and_assoc]

/-- Pointwise unbounded feasibility equivalence between TPIA-Q and reactive-constrained TPIA-I at
nonvanishing voltage `V`. -/
theorem isTpiaQFeasible_iff_isTpiaIReactiveFeasible {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (qSlack : Fin n → Phase → ℝ) :
    IsTpiaQFeasible net V qSlack ↔
      IsTpiaIReactiveFeasible net V
        (slackPowerEquivCurrent V hV (SlackPower.ofReactive qSlack)) := by
  rw [isTpiaQFeasible_def, isTpiaIReactiveFeasible_iff, isTpiaIFeasible_slackPowerEquivCurrent_iff,
    isTpiaIReactiveOnly_slackPowerEquivCurrent_iff]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

/-- Pointwise voltage-bounded feasibility equivalence between TPIA-Q and reactive-constrained
TPIA-I at nonvanishing voltage `V`. -/
theorem isBoundedTpiaQFeasible_iff_isBoundedTpiaIReactiveFeasible {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (V : RectangularVoltage n)
    (hV : IsNonvanishingVoltage V) (qSlack : Fin n → Phase → ℝ) :
    IsBoundedTpiaQFeasible net bounds V qSlack ↔
      IsBoundedTpiaIReactiveFeasible net bounds V
        (slackPowerEquivCurrent V hV (SlackPower.ofReactive qSlack)) := by
  rw [isBoundedTpiaQFeasible_iff, isBoundedTpiaIReactiveFeasible_iff,
    isTpiaQFeasible_iff_isTpiaIReactiveFeasible net V hV]

/-- Pointwise unbounded feasibility equivalence between TPIA-B and TPIA-Q at nonvanishing voltage
`V`. -/
theorem isTpiaBFeasible_iff_isTpiaQFeasible {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (bSlack : Fin n → Phase → ℝ) :
    IsTpiaBFeasible net V bSlack ↔
      IsTpiaQFeasible net V (fun m φ ↦ bSlack m φ * voltageMagSq V m φ) := by
  rw [isTpiaBFeasible_def, isTpiaQFeasible_def, ← slackAdmittanceEquivPower_ofSusceptance V hV,
    isTpiaPQFeasible_slackAdmittanceEquivPower_iff]

/-- Pointwise voltage-bounded feasibility equivalence between TPIA-B and TPIA-Q at nonvanishing
voltage `V`. -/
theorem isBoundedTpiaBFeasible_iff_isBoundedTpiaQFeasible {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V)
    (bSlack : Fin n → Phase → ℝ) :
    IsBoundedTpiaBFeasible net bounds V bSlack ↔
      IsBoundedTpiaQFeasible net bounds V (fun m φ ↦ bSlack m φ * voltageMagSq V m φ) := by
  rw [isBoundedTpiaBFeasible_iff, isBoundedTpiaQFeasible_iff,
    isTpiaBFeasible_iff_isTpiaQFeasible net V hV]

/-- Susceptance-rated voltage-bounded TPIA-B feasibility predicate requiring both
`IsBoundedTpiaBFeasible net bounds V bSlack` and `SatisfiesSusceptanceBounds sb bSlack`. -/
@[expose] def IsSusceptanceBoundedTpiaBFeasible {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (sb : SusceptanceBounds n) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) : Prop :=
  IsBoundedTpiaBFeasible net bounds V bSlack ∧ SatisfiesSusceptanceBounds sb bSlack

/-- Explicit unfolding of `IsSusceptanceBoundedTpiaBFeasible`. -/
lemma isSusceptanceBoundedTpiaBFeasible_def {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (sb : SusceptanceBounds n) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) :
    IsSusceptanceBoundedTpiaBFeasible net bounds sb V bSlack =
      (IsBoundedTpiaBFeasible net bounds V bSlack ∧ SatisfiesSusceptanceBounds sb bSlack) := rfl

/-- Characterization of `IsSusceptanceBoundedTpiaBFeasible`. -/
@[simp, grind =]
lemma isSusceptanceBoundedTpiaBFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (sb : SusceptanceBounds n) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) :
    IsSusceptanceBoundedTpiaBFeasible net bounds sb V bSlack ↔
      IsBoundedTpiaBFeasible net bounds V bSlack ∧ SatisfiesSusceptanceBounds sb bSlack := Iff.rfl

/-- Pointwise susceptance-rated TPIA-B feasibility equivalence with voltage-bounded TPIA-Q and
voltage-scaled reactive injection bounds at nonvanishing voltage `V`. -/
theorem isSusceptanceBoundedTpiaBFeasible_iff_isBoundedTpiaQFeasible {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (sb : SusceptanceBounds n)
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (bSlack : Fin n → Phase → ℝ) :
    IsSusceptanceBoundedTpiaBFeasible net bounds sb V bSlack ↔
      IsBoundedTpiaQFeasible net bounds V (fun m φ ↦ bSlack m φ * voltageMagSq V m φ) ∧
        ∀ (m : Fin n) (φ : Phase),
          sb.bLower m φ * voltageMagSq V m φ ≤ bSlack m φ * voltageMagSq V m φ ∧
            bSlack m φ * voltageMagSq V m φ ≤ sb.bUpper m φ * voltageMagSq V m φ := by
  rw [isSusceptanceBoundedTpiaBFeasible_iff,
    isBoundedTpiaBFeasible_iff_isBoundedTpiaQFeasible net bounds V hV,
    satisfiesSusceptanceBounds_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ forall_congr' fun φ ↦ ?_
  exact and_congr (mul_le_mul_iff_of_pos_right (hV m φ)).symm
    (mul_le_mul_iff_of_pos_right (hV m φ)).symm

/-- Voltage-bounded TPIA-Q feasible state-slack pair set. -/
@[expose] def boundedTpiaQFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) : Set (RectangularVoltage n × (Fin n → Phase → ℝ)) :=
  {p | IsBoundedTpiaQFeasible net bounds p.1 p.2}

/-- Explicit unfolding of `boundedTpiaQFeasibleSet`. -/
lemma boundedTpiaQFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) :
    boundedTpiaQFeasibleSet net bounds = {p | IsBoundedTpiaQFeasible net bounds p.1 p.2} := rfl

/-- Membership characterization for `boundedTpiaQFeasibleSet`. -/
@[simp, grind =]
lemma mem_boundedTpiaQFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (p : RectangularVoltage n × (Fin n → Phase → ℝ)) :
    p ∈ boundedTpiaQFeasibleSet net bounds ↔ IsBoundedTpiaQFeasible net bounds p.1 p.2 := Iff.rfl

/-- Voltage-bounded TPIA-B feasible state-slack pair set. -/
@[expose] def boundedTpiaBFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) : Set (RectangularVoltage n × (Fin n → Phase → ℝ)) :=
  {p | IsBoundedTpiaBFeasible net bounds p.1 p.2}

/-- Explicit unfolding of `boundedTpiaBFeasibleSet`. -/
lemma boundedTpiaBFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) :
    boundedTpiaBFeasibleSet net bounds = {p | IsBoundedTpiaBFeasible net bounds p.1 p.2} := rfl

/-- Membership characterization for `boundedTpiaBFeasibleSet`. -/
@[simp, grind =]
lemma mem_boundedTpiaBFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (p : RectangularVoltage n × (Fin n → Phase → ℝ)) :
    p ∈ boundedTpiaBFeasibleSet net bounds ↔ IsBoundedTpiaBFeasible net bounds p.1 p.2 := Iff.rfl

/-- Voltage-bounded reactive-constrained TPIA-I feasible state-slack pair set. -/
@[expose] def boundedTpiaIReactiveFeasibleSet {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) : Set (RectangularVoltage n × SlackCurrent n) :=
  {p | IsBoundedTpiaIReactiveFeasible net bounds p.1 p.2}

/-- Explicit unfolding of `boundedTpiaIReactiveFeasibleSet`. -/
lemma boundedTpiaIReactiveFeasibleSet_def {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaIReactiveFeasibleSet net bounds =
      {p | IsBoundedTpiaIReactiveFeasible net bounds p.1 p.2} := rfl

/-- Membership characterization for `boundedTpiaIReactiveFeasibleSet`. -/
@[simp, grind =]
lemma mem_boundedTpiaIReactiveFeasibleSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (p : RectangularVoltage n × SlackCurrent n) :
    p ∈ boundedTpiaIReactiveFeasibleSet net bounds ↔
      IsBoundedTpiaIReactiveFeasible net bounds p.1 p.2 := Iff.rfl

/-- Subset-supported voltage-bounded TPIA-Q feasible state-slack pair set on `S`. -/
@[expose] def boundedTpiaQFeasibleSetOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    Set (RectangularVoltage n × (Fin n → Phase → ℝ)) :=
  {p | IsBoundedTpiaQFeasible net bounds p.1 p.2 ∧ (SlackPower.ofReactive p.2).SupportedOn S}

/-- Explicit unfolding of `boundedTpiaQFeasibleSetOn`. -/
lemma boundedTpiaQFeasibleSetOn_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (S : Set (Fin n × Phase)) :
    boundedTpiaQFeasibleSetOn net bounds S =
      {p | IsBoundedTpiaQFeasible net bounds p.1 p.2 ∧
        (SlackPower.ofReactive p.2).SupportedOn S} := rfl

/-- Membership characterization for `boundedTpiaQFeasibleSetOn`. -/
@[simp, grind =]
lemma mem_boundedTpiaQFeasibleSetOn_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : RectangularVoltage n × (Fin n → Phase → ℝ)) :
    p ∈ boundedTpiaQFeasibleSetOn net bounds S ↔
      IsBoundedTpiaQFeasible net bounds p.1 p.2 ∧
        (SlackPower.ofReactive p.2).SupportedOn S := Iff.rfl

/-- Subset-supported voltage-bounded TPIA-B feasible state-slack pair set on `S`. -/
@[expose] def boundedTpiaBFeasibleSetOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    Set (RectangularVoltage n × (Fin n → Phase → ℝ)) :=
  {p | IsBoundedTpiaBFeasible net bounds p.1 p.2 ∧
    (SlackAdmittance.ofSusceptance p.2).SupportedOn S}

/-- Explicit unfolding of `boundedTpiaBFeasibleSetOn`. -/
lemma boundedTpiaBFeasibleSetOn_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (S : Set (Fin n × Phase)) :
    boundedTpiaBFeasibleSetOn net bounds S =
      {p | IsBoundedTpiaBFeasible net bounds p.1 p.2 ∧
        (SlackAdmittance.ofSusceptance p.2).SupportedOn S} := rfl

/-- Membership characterization for `boundedTpiaBFeasibleSetOn`. -/
@[simp, grind =]
lemma mem_boundedTpiaBFeasibleSetOn_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : RectangularVoltage n × (Fin n → Phase → ℝ)) :
    p ∈ boundedTpiaBFeasibleSetOn net bounds S ↔
      IsBoundedTpiaBFeasible net bounds p.1 p.2 ∧
        (SlackAdmittance.ofSusceptance p.2).SupportedOn S := Iff.rfl

/-- Subset-supported voltage-bounded reactive-constrained TPIA-I feasible state-slack pair set on
`S`. -/
@[expose] def boundedTpiaIReactiveFeasibleSetOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    Set (RectangularVoltage n × SlackCurrent n) :=
  {p | IsBoundedTpiaIReactiveFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S}

/-- Explicit unfolding of `boundedTpiaIReactiveFeasibleSetOn`. -/
lemma boundedTpiaIReactiveFeasibleSetOn_def {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    boundedTpiaIReactiveFeasibleSetOn net bounds S =
      {p | IsBoundedTpiaIReactiveFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S} := rfl

/-- Membership characterization for `boundedTpiaIReactiveFeasibleSetOn`. -/
@[simp, grind =]
lemma mem_boundedTpiaIReactiveFeasibleSetOn_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : RectangularVoltage n × SlackCurrent n) :
    p ∈ boundedTpiaIReactiveFeasibleSetOn net bounds S ↔
      IsBoundedTpiaIReactiveFeasible net bounds p.1 p.2 ∧ p.2.SupportedOn S := Iff.rfl

/-- `boundedTpiaQFeasibleSetOn` on `Set.univ` reduces to `boundedTpiaQFeasibleSet`. -/
@[simp]
lemma boundedTpiaQFeasibleSetOn_univ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaQFeasibleSetOn net bounds Set.univ = boundedTpiaQFeasibleSet net bounds := by
  ext p; simp [SlackPower.supportedOn_iff]

/-- `boundedTpiaBFeasibleSetOn` on `Set.univ` reduces to `boundedTpiaBFeasibleSet`. -/
@[simp]
lemma boundedTpiaBFeasibleSetOn_univ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaBFeasibleSetOn net bounds Set.univ = boundedTpiaBFeasibleSet net bounds := by
  ext p; simp [SlackAdmittance.supportedOn_iff]

/-- `boundedTpiaIReactiveFeasibleSetOn` on `Set.univ` reduces to
`boundedTpiaIReactiveFeasibleSet`. -/
@[simp]
lemma boundedTpiaIReactiveFeasibleSetOn_univ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaIReactiveFeasibleSetOn net bounds Set.univ =
      boundedTpiaIReactiveFeasibleSet net bounds := by
  ext p; simp [SlackCurrent.supportedOn_iff]

/-- Bijection between subset-supported voltage-bounded TPIA-B and TPIA-Q feasible sets. -/
noncomputable def boundedTpiaBFeasibleEquivQOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    boundedTpiaBFeasibleSetOn net bounds S ≃ boundedTpiaQFeasibleSetOn net bounds S where
  toFun p :=
    let hV := ((isTpiaBFeasible_iff _ _ _).mp ((isBoundedTpiaBFeasible_iff _ _ _ _).mp p.2.1).2).1
    ⟨(p.1.1, fun m φ ↦ p.1.2 m φ * voltageMagSq p.1.1 m φ), by
      refine ⟨(isBoundedTpiaBFeasible_iff_isBoundedTpiaQFeasible net bounds p.1.1 hV p.1.2).mp
          p.2.1, ?_⟩
      rw [← slackAdmittanceEquivPower_ofSusceptance p.1.1 hV,
        supportedOn_slackAdmittanceEquivPower_iff]
      exact p.2.2⟩
  invFun q :=
    let hV := ((isTpiaQFeasible_iff _ _ _).mp ((isBoundedTpiaQFeasible_iff _ _ _ _).mp q.2.1).2).1
    ⟨(q.1.1, fun m φ ↦ q.1.2 m φ / voltageMagSq q.1.1 m φ), by
      have hmul : (fun m φ ↦ (q.1.2 m φ / voltageMagSq q.1.1 m φ) * voltageMagSq q.1.1 m φ) =
          q.1.2 := by
        ext m φ; exact div_mul_cancel₀ _ (hV m φ).ne'
      refine ⟨?_, ?_⟩
      · rw [isBoundedTpiaBFeasible_iff_isBoundedTpiaQFeasible net bounds q.1.1 hV, hmul]
        exact q.2.1
      · rw [← slackAdmittanceEquivPower_symm_ofReactive q.1.1 hV,
          supportedOn_slackAdmittanceEquivPower_symm_iff]
        exact q.2.2⟩
  left_inv p := by
    have hV := ((isTpiaBFeasible_iff _ _ _).mp ((isBoundedTpiaBFeasible_iff _ _ _ _).mp p.2.1).2).1
    apply Subtype.ext
    refine Prod.ext rfl ?_
    ext m φ
    exact mul_div_cancel_right₀ _ (hV m φ).ne'
  right_inv q := by
    have hV := ((isTpiaQFeasible_iff _ _ _).mp ((isBoundedTpiaQFeasible_iff _ _ _ _).mp q.2.1).2).1
    apply Subtype.ext
    refine Prod.ext rfl ?_
    ext m φ
    exact div_mul_cancel₀ _ (hV m φ).ne'

/-- Forward evaluation of `boundedTpiaBFeasibleEquivQOn`. -/
@[simp]
lemma boundedTpiaBFeasibleEquivQOn_apply {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : boundedTpiaBFeasibleSetOn net bounds S) :
    ((boundedTpiaBFeasibleEquivQOn net bounds S p : boundedTpiaQFeasibleSetOn net bounds S) :
        RectangularVoltage n × (Fin n → Phase → ℝ)) =
      (p.1.1, fun m φ ↦ p.1.2 m φ * voltageMagSq p.1.1 m φ) := by
  simp [boundedTpiaBFeasibleEquivQOn]

/-- Bijection between voltage-bounded TPIA-B and TPIA-Q feasible sets. -/
noncomputable def boundedTpiaBFeasibleEquivQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaBFeasibleSet net bounds ≃ boundedTpiaQFeasibleSet net bounds := by
  rw [← boundedTpiaBFeasibleSetOn_univ, ← boundedTpiaQFeasibleSetOn_univ]
  exact boundedTpiaBFeasibleEquivQOn net bounds Set.univ

/-- Bijection between subset-supported voltage-bounded TPIA-Q and reactive-constrained TPIA-I
feasible sets. -/
noncomputable def boundedTpiaQFeasibleEquivIReactiveOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    boundedTpiaQFeasibleSetOn net bounds S ≃ boundedTpiaIReactiveFeasibleSetOn net bounds S where
  toFun p :=
    let hV := ((isTpiaQFeasible_iff _ _ _).mp ((isBoundedTpiaQFeasible_iff _ _ _ _).mp p.2.1).2).1
    ⟨(p.1.1, slackPowerEquivCurrent p.1.1 hV (SlackPower.ofReactive p.1.2)),
      ⟨(isBoundedTpiaQFeasible_iff_isBoundedTpiaIReactiveFeasible net bounds p.1.1 hV p.1.2).mp
          p.2.1,
       (supportedOn_slackPowerEquivCurrent_iff S p.1.1 hV _).mpr p.2.2⟩⟩
  invFun q :=
    let hV := ((isTpiaIFeasible_iff _ _ _).mp
      ((isBoundedTpiaIReactiveFeasible_iff _ _ _ _).mp q.2.1).2.1).1
    have hRe := ((isBoundedTpiaIReactiveFeasible_iff _ _ _ _).mp q.2.1).2.2
    have hEq : SlackPower.ofReactive (tpiaIReactivePower q.1.1 q.1.2) =
        (slackPowerEquivCurrent q.1.1 hV).symm q.1.2 := by
      ext m φ
      · exact (hRe m φ).symm
      · rfl
    ⟨(q.1.1, tpiaIReactivePower q.1.1 q.1.2), by
      refine ⟨?_, ?_⟩
      · rw [isBoundedTpiaQFeasible_iff_isBoundedTpiaIReactiveFeasible net bounds q.1.1 hV, hEq,
          LinearEquiv.apply_symm_apply]
        exact q.2.1
      · rw [hEq, supportedOn_slackPowerEquivCurrent_symm_iff]
        exact q.2.2⟩
  left_inv p := by
    have hV := ((isTpiaQFeasible_iff _ _ _).mp ((isBoundedTpiaQFeasible_iff _ _ _ _).mp p.2.1).2).1
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact tpiaIReactivePower_slackPowerEquivCurrent p.1.1 hV (SlackPower.ofReactive p.1.2)
  right_inv q := by
    have hV := ((isTpiaIFeasible_iff _ _ _).mp
      ((isBoundedTpiaIReactiveFeasible_iff _ _ _ _).mp q.2.1).2.1).1
    have hRe := ((isBoundedTpiaIReactiveFeasible_iff _ _ _ _).mp q.2.1).2.2
    have hEq : SlackPower.ofReactive (tpiaIReactivePower q.1.1 q.1.2) =
        (slackPowerEquivCurrent q.1.1 hV).symm q.1.2 := by
      ext m φ
      · exact (hRe m φ).symm
      · rfl
    have hApply : slackPowerEquivCurrent q.1.1 hV
        (SlackPower.ofReactive (tpiaIReactivePower q.1.1 q.1.2)) = q.1.2 := by
      rw [hEq, LinearEquiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext rfl hApply)

/-- Forward evaluation of `boundedTpiaQFeasibleEquivIReactiveOn`. -/
@[simp]
lemma boundedTpiaQFeasibleEquivIReactiveOn_apply {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase))
    (p : boundedTpiaQFeasibleSetOn net bounds S) :
    ((boundedTpiaQFeasibleEquivIReactiveOn net bounds S p :
        boundedTpiaIReactiveFeasibleSetOn net bounds S) :
        RectangularVoltage n × SlackCurrent n) =
      (p.1.1, slackPowerEquivCurrent p.1.1
        ((isTpiaQFeasible_iff _ _ _).mp ((isBoundedTpiaQFeasible_iff _ _ _ _).mp p.2.1).2).1
        (SlackPower.ofReactive p.1.2)) := by
  simp [boundedTpiaQFeasibleEquivIReactiveOn]

/-- Bijection between voltage-bounded TPIA-Q and reactive-constrained TPIA-I feasible sets. -/
noncomputable def boundedTpiaQFeasibleEquivIReactive {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaQFeasibleSet net bounds ≃ boundedTpiaIReactiveFeasibleSet net bounds := by
  rw [← boundedTpiaQFeasibleSetOn_univ, ← boundedTpiaIReactiveFeasibleSetOn_univ]
  exact boundedTpiaQFeasibleEquivIReactiveOn net bounds Set.univ

/-- Equality of subset-supported voltage-bounded feasible voltage projections between TPIA-B and
TPIA-Q. -/
theorem boundedTpiaB_feasibleVoltageSetOn_eq_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    {V | ∃ bSlack : Fin n → Phase → ℝ,
        IsBoundedTpiaBFeasible net bounds V bSlack ∧
          (SlackAdmittance.ofSusceptance bSlack).SupportedOn S} =
      {V | ∃ qSlack : Fin n → Phase → ℝ,
        IsBoundedTpiaQFeasible net bounds V qSlack ∧
          (SlackPower.ofReactive qSlack).SupportedOn S} := by
  have h := image_eq_of_subtype_equiv Prod.fst Prod.fst
    (boundedTpiaBFeasibleEquivQOn net bounds S) (fun _ ↦ rfl)
  ext V
  have hmem := Set.ext_iff.mp h V
  simpa [Set.mem_image, Prod.exists] using hmem

/-- Equality of voltage-bounded feasible voltage projections between TPIA-B and TPIA-Q. -/
theorem boundedTpiaB_feasibleVoltageSet_eq_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    {V | ∃ bSlack : Fin n → Phase → ℝ, IsBoundedTpiaBFeasible net bounds V bSlack} =
      {V | ∃ qSlack : Fin n → Phase → ℝ, IsBoundedTpiaQFeasible net bounds V qSlack} := by
  simpa [SlackAdmittance.supportedOn_iff, SlackPower.supportedOn_iff] using
    boundedTpiaB_feasibleVoltageSetOn_eq_tpiaQ net bounds Set.univ

/-- Equality of subset-supported voltage-bounded feasible voltage projections between
reactive-constrained TPIA-I and TPIA-Q. -/
theorem boundedTpiaIReactive_feasibleVoltageSetOn_eq_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    {V | ∃ i : SlackCurrent n,
        IsBoundedTpiaIReactiveFeasible net bounds V i ∧ i.SupportedOn S} =
      {V | ∃ qSlack : Fin n → Phase → ℝ,
        IsBoundedTpiaQFeasible net bounds V qSlack ∧
          (SlackPower.ofReactive qSlack).SupportedOn S} := by
  have h := image_eq_of_subtype_equiv Prod.fst Prod.fst
    (boundedTpiaQFeasibleEquivIReactiveOn net bounds S) (fun _ ↦ rfl)
  ext V
  have hmem := Set.ext_iff.mp h.symm V
  simpa [Set.mem_image, Prod.exists] using hmem

/-- Equality of voltage-bounded feasible voltage projections between reactive-constrained TPIA-I
and TPIA-Q. -/
theorem boundedTpiaIReactive_feasibleVoltageSet_eq_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    {V | ∃ i : SlackCurrent n, IsBoundedTpiaIReactiveFeasible net bounds V i} =
      {V | ∃ qSlack : Fin n → Phase → ℝ, IsBoundedTpiaQFeasible net bounds V qSlack} := by
  simpa [SlackCurrent.supportedOn_iff, SlackPower.supportedOn_iff] using
    boundedTpiaIReactive_feasibleVoltageSetOn_eq_tpiaQ net bounds Set.univ

/-- Pointwise objective equality between `tpiaBObj` and `tpiaQObj` under admittance-power scaling.
-/
theorem tpiaBObj_eq_tpiaQObj {n : ℕ} (α : ℝ) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) :
    tpiaBObj α V bSlack = tpiaQObj α (fun m φ ↦ bSlack m φ * voltageMagSq V m φ) := by
  rw [tpiaBObj_eq_tpiaTotalObj, tpiaQObj_eq_tpiaTotalObj_sq, tpiaTotalObj_def, tpiaTotalObj_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
  ring

/-- Equality of attainable objective value sets for subset-supported voltage-bounded TPIA-B and
TPIA-Q. -/
theorem image_boundedTpiaBObjOn_eq_tpiaQObjOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaBObj α p.1 p.2) ''
        boundedTpiaBFeasibleSetOn net bounds S =
      (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaQObj α p.2) ''
        boundedTpiaQFeasibleSetOn net bounds S :=
  image_eq_of_subtype_equiv
    (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaBObj α p.1 p.2)
    (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaQObj α p.2)
    (boundedTpiaBFeasibleEquivQOn net bounds S)
    (fun p ↦ by
      rw [boundedTpiaBFeasibleEquivQOn_apply]
      exact (tpiaBObj_eq_tpiaQObj α p.1.1 p.1.2).symm)

/-- Equality of attainable objective value sets for voltage-bounded TPIA-B and TPIA-Q. -/
theorem image_boundedTpiaBObj_eq_tpiaQObj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) :
    (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaBObj α p.1 p.2) ''
        boundedTpiaBFeasibleSet net bounds =
      (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaQObj α p.2) ''
        boundedTpiaQFeasibleSet net bounds := by
  rw [← boundedTpiaBFeasibleSetOn_univ, ← boundedTpiaQFeasibleSetOn_univ]
  exact image_boundedTpiaBObjOn_eq_tpiaQObjOn net bounds Set.univ α

/-- Equality of attainable objective value sets for subset-supported voltage-bounded
reactive-constrained TPIA-I and TPIA-Q. -/
theorem image_boundedTpiaIReactiveObjOn_eq_tpiaQObjOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    (fun p : RectangularVoltage n × SlackCurrent n ↦ tpiaIObj α p.1 p.2) ''
        boundedTpiaIReactiveFeasibleSetOn net bounds S =
      (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaQObj α p.2) ''
        boundedTpiaQFeasibleSetOn net bounds S :=
  (image_eq_of_subtype_equiv
    (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaQObj α p.2)
    (fun p : RectangularVoltage n × SlackCurrent n ↦ tpiaIObj α p.1 p.2)
    (boundedTpiaQFeasibleEquivIReactiveOn net bounds S)
    (fun p ↦ by
      rw [boundedTpiaQFeasibleEquivIReactiveOn_apply, tpiaQObj_def]
      exact tpiaIObj_slackPowerEquivCurrent α p.1.1
        ((isTpiaQFeasible_iff _ _ _).mp ((isBoundedTpiaQFeasible_iff _ _ _ _).mp p.2.1).2).1
        (SlackPower.ofReactive p.1.2))).symm

/-- Equality of attainable objective value sets for voltage-bounded reactive-constrained TPIA-I
and TPIA-Q. -/
theorem image_boundedTpiaIReactiveObj_eq_tpiaQObj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) :
    (fun p : RectangularVoltage n × SlackCurrent n ↦ tpiaIObj α p.1 p.2) ''
        boundedTpiaIReactiveFeasibleSet net bounds =
      (fun p : RectangularVoltage n × (Fin n → Phase → ℝ) ↦ tpiaQObj α p.2) ''
        boundedTpiaQFeasibleSet net bounds := by
  rw [← boundedTpiaIReactiveFeasibleSetOn_univ, ← boundedTpiaQFeasibleSetOn_univ]
  exact image_boundedTpiaIReactiveObjOn_eq_tpiaQObjOn net bounds Set.univ α

/-- Nonemptiness transfer between subset-supported voltage-bounded TPIA-B and TPIA-Q. -/
theorem boundedTpiaBFeasibleSetOn_nonempty_iff_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    (boundedTpiaBFeasibleSetOn net bounds S).Nonempty ↔
      (boundedTpiaQFeasibleSetOn net bounds S).Nonempty :=
  nonempty_iff_of_subtype_equiv (boundedTpiaBFeasibleEquivQOn net bounds S)

/-- Nonemptiness transfer between voltage-bounded TPIA-B and TPIA-Q. -/
theorem boundedTpiaBFeasibleSet_nonempty_iff_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    (boundedTpiaBFeasibleSet net bounds).Nonempty ↔
      (boundedTpiaQFeasibleSet net bounds).Nonempty :=
  nonempty_iff_of_subtype_equiv (boundedTpiaBFeasibleEquivQ net bounds)

/-- Nonemptiness transfer between subset-supported voltage-bounded reactive-constrained TPIA-I and
TPIA-Q. -/
theorem boundedTpiaIReactiveFeasibleSetOn_nonempty_iff_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) :
    (boundedTpiaIReactiveFeasibleSetOn net bounds S).Nonempty ↔
      (boundedTpiaQFeasibleSetOn net bounds S).Nonempty :=
  (nonempty_iff_of_subtype_equiv (boundedTpiaQFeasibleEquivIReactiveOn net bounds S)).symm

/-- Nonemptiness transfer between voltage-bounded reactive-constrained TPIA-I and TPIA-Q. -/
theorem boundedTpiaIReactiveFeasibleSet_nonempty_iff_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    (boundedTpiaIReactiveFeasibleSet net bounds).Nonempty ↔
      (boundedTpiaQFeasibleSet net bounds).Nonempty :=
  (nonempty_iff_of_subtype_equiv (boundedTpiaQFeasibleEquivIReactive net bounds)).symm

/-- Equality and nonnegativity of `sInf` optimal values between subset-supported voltage-bounded
TPIA-B and TPIA-Q when `0 ≤ α` and the feasible set is nonempty. -/
theorem sInf_boundedTpiaBObjOn_eq_tpiaQObjOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) {α : ℝ} (hα : 0 ≤ α)
    (hNe : (boundedTpiaQFeasibleSetOn net bounds S).Nonempty) :
    sInf ((fun p ↦ tpiaBObj α p.1 p.2) '' boundedTpiaBFeasibleSetOn net bounds S) =
      sInf ((fun p ↦ tpiaQObj α p.2) '' boundedTpiaQFeasibleSetOn net bounds S) ∧
    0 ≤ sInf ((fun p ↦ tpiaQObj α p.2) '' boundedTpiaQFeasibleSetOn net bounds S) := by
  refine ⟨congrArg sInf (image_boundedTpiaBObjOn_eq_tpiaQObjOn net bounds S α), ?_⟩
  exact le_csInf (hNe.image _) (by rintro _ ⟨p, _, rfl⟩; exact tpiaQObj_nonneg hα p.2)

/-- Equality of `sInf` optimal values between voltage-bounded TPIA-B and TPIA-Q when `0 ≤ α` and
the feasible set is nonempty. -/
theorem sInf_boundedTpiaBObj_eq_tpiaQObj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) {α : ℝ} (hα : 0 ≤ α)
    (hNe : (boundedTpiaQFeasibleSet net bounds).Nonempty) :
    sInf ((fun p ↦ tpiaBObj α p.1 p.2) '' boundedTpiaBFeasibleSet net bounds) =
      sInf ((fun p ↦ tpiaQObj α p.2) '' boundedTpiaQFeasibleSet net bounds) := by
  have hNe' : (boundedTpiaQFeasibleSetOn net bounds Set.univ).Nonempty := by simpa using hNe
  rw [← boundedTpiaBFeasibleSetOn_univ, ← boundedTpiaQFeasibleSetOn_univ]
  exact (sInf_boundedTpiaBObjOn_eq_tpiaQObjOn net bounds Set.univ hα hNe').1

/-- Equality and nonnegativity of `sInf` optimal values between subset-supported voltage-bounded
reactive-constrained TPIA-I and TPIA-Q when `0 ≤ α` and the feasible set is nonempty. -/
theorem sInf_boundedTpiaIReactiveObjOn_eq_tpiaQObjOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) {α : ℝ} (hα : 0 ≤ α)
    (hNe : (boundedTpiaQFeasibleSetOn net bounds S).Nonempty) :
    sInf ((fun p ↦ tpiaIObj α p.1 p.2) '' boundedTpiaIReactiveFeasibleSetOn net bounds S) =
      sInf ((fun p ↦ tpiaQObj α p.2) '' boundedTpiaQFeasibleSetOn net bounds S) ∧
    0 ≤ sInf ((fun p ↦ tpiaQObj α p.2) '' boundedTpiaQFeasibleSetOn net bounds S) := by
  refine ⟨congrArg sInf (image_boundedTpiaIReactiveObjOn_eq_tpiaQObjOn net bounds S α), ?_⟩
  exact le_csInf (hNe.image _) (by rintro _ ⟨p, _, rfl⟩; exact tpiaQObj_nonneg hα p.2)

/-- Equality of `sInf` optimal values between voltage-bounded reactive-constrained TPIA-I and
TPIA-Q when `0 ≤ α` and the feasible set is nonempty. -/
theorem sInf_boundedTpiaIReactiveObj_eq_tpiaQObj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) {α : ℝ} (hα : 0 ≤ α)
    (hNe : (boundedTpiaQFeasibleSet net bounds).Nonempty) :
    sInf ((fun p ↦ tpiaIObj α p.1 p.2) '' boundedTpiaIReactiveFeasibleSet net bounds) =
      sInf ((fun p ↦ tpiaQObj α p.2) '' boundedTpiaQFeasibleSet net bounds) := by
  have hNe' : (boundedTpiaQFeasibleSetOn net bounds Set.univ).Nonempty := by simpa using hNe
  rw [← boundedTpiaIReactiveFeasibleSetOn_univ, ← boundedTpiaQFeasibleSetOn_univ]
  exact (sInf_boundedTpiaIReactiveObjOn_eq_tpiaQObjOn net bounds Set.univ hα hNe').1

/-- Global-minimizer `IsMinOn` equivalence between subset-supported voltage-bounded TPIA-B and
TPIA-Q. -/
theorem isMinOn_boundedTpiaBOn_iff_tpiaQOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ)
    (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) :
    IsMinOn (fun p ↦ tpiaBObj α p.1 p.2) (boundedTpiaBFeasibleSetOn net bounds S)
        (V, bSlack) ↔
      IsMinOn (fun p ↦ tpiaQObj α p.2) (boundedTpiaQFeasibleSetOn net bounds S)
        (V, fun m φ ↦ bSlack m φ * voltageMagSq V m φ) :=
  isMinOn_iff_of_image_eq (image_boundedTpiaBObjOn_eq_tpiaQObjOn net bounds S α)
    (tpiaBObj_eq_tpiaQObj α V bSlack)

/-- Global-minimizer `IsMinOn` equivalence between voltage-bounded TPIA-B and TPIA-Q. -/
theorem isMinOn_boundedTpiaB_iff_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ)
    (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) :
    IsMinOn (fun p ↦ tpiaBObj α p.1 p.2) (boundedTpiaBFeasibleSet net bounds) (V, bSlack) ↔
      IsMinOn (fun p ↦ tpiaQObj α p.2) (boundedTpiaQFeasibleSet net bounds)
        (V, fun m φ ↦ bSlack m φ * voltageMagSq V m φ) := by
  rw [← boundedTpiaBFeasibleSetOn_univ, ← boundedTpiaQFeasibleSetOn_univ]
  exact isMinOn_boundedTpiaBOn_iff_tpiaQOn net bounds Set.univ α V bSlack

/-- Global-minimizer `IsMinOn` equivalence between subset-supported voltage-bounded
reactive-constrained TPIA-I and TPIA-Q. -/
theorem isMinOn_boundedTpiaIReactiveOn_iff_tpiaQOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ)
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (qSlack : Fin n → Phase → ℝ) :
    IsMinOn (fun p ↦ tpiaIObj α p.1 p.2) (boundedTpiaIReactiveFeasibleSetOn net bounds S)
        (V, slackPowerEquivCurrent V hV (SlackPower.ofReactive qSlack)) ↔
      IsMinOn (fun p ↦ tpiaQObj α p.2) (boundedTpiaQFeasibleSetOn net bounds S) (V, qSlack) :=
  isMinOn_iff_of_image_eq (image_boundedTpiaIReactiveObjOn_eq_tpiaQObjOn net bounds S α)
    (by rw [tpiaQObj_def]; exact tpiaIObj_slackPowerEquivCurrent α V hV _)

/-- Global-minimizer `IsMinOn` equivalence between voltage-bounded reactive-constrained TPIA-I
and TPIA-Q. -/
theorem isMinOn_boundedTpiaIReactive_iff_tpiaQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ)
    (V : RectangularVoltage n) (hV : IsNonvanishingVoltage V) (qSlack : Fin n → Phase → ℝ) :
    IsMinOn (fun p ↦ tpiaIObj α p.1 p.2) (boundedTpiaIReactiveFeasibleSet net bounds)
        (V, slackPowerEquivCurrent V hV (SlackPower.ofReactive qSlack)) ↔
      IsMinOn (fun p ↦ tpiaQObj α p.2) (boundedTpiaQFeasibleSet net bounds) (V, qSlack) := by
  rw [← boundedTpiaIReactiveFeasibleSetOn_univ, ← boundedTpiaQFeasibleSetOn_univ]
  exact isMinOn_boundedTpiaIReactiveOn_iff_tpiaQOn net bounds Set.univ α V hV qSlack

/-- Bijection between feasible global minimizers of subset-supported voltage-bounded TPIA-B and
TPIA-Q. -/
noncomputable def boundedTpiaBMinimizerEquivQOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    {p // p ∈ boundedTpiaBFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaBObj α q.1 q.2) (boundedTpiaBFeasibleSetOn net bounds S) p} ≃
      {p // p ∈ boundedTpiaQFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaQObj α q.2) (boundedTpiaQFeasibleSetOn net bounds S) p} :=
  let e := boundedTpiaBFeasibleEquivQOn net bounds S
  { toFun := fun p ↦ ⟨(e ⟨p.1, p.2.1⟩).1, (e ⟨p.1, p.2.1⟩).2,
      (isMinOn_boundedTpiaBOn_iff_tpiaQOn net bounds S α p.1.1 p.1.2).mp p.2.2⟩
    invFun := fun q ↦ ⟨(e.symm ⟨q.1, q.2.1⟩).1, (e.symm ⟨q.1, q.2.1⟩).2, by
      have hV := ((isTpiaQFeasible_iff _ _ _).mp
        ((isBoundedTpiaQFeasible_iff _ _ _ _).mp q.2.1.1).2).1
      have hmul : (fun m φ ↦ (q.1.2 m φ / voltageMagSq q.1.1 m φ) * voltageMagSq q.1.1 m φ) =
          q.1.2 := by
        ext m φ; exact div_mul_cancel₀ _ (hV m φ).ne'
      change IsMinOn (fun p ↦ tpiaBObj α p.1 p.2) (boundedTpiaBFeasibleSetOn net bounds S)
        (q.1.1, fun m φ ↦ q.1.2 m φ / voltageMagSq q.1.1 m φ)
      rw [isMinOn_boundedTpiaBOn_iff_tpiaQOn, hmul]
      exact q.2.2⟩
    left_inv := fun p ↦ Subtype.ext
      (congrArg (Subtype.val : boundedTpiaBFeasibleSetOn net bounds S → _)
        (e.symm_apply_apply ⟨p.1, p.2.1⟩))
    right_inv := fun q ↦ Subtype.ext
      (congrArg (Subtype.val : boundedTpiaQFeasibleSetOn net bounds S → _)
        (e.apply_symm_apply ⟨q.1, q.2.1⟩)) }

/-- Bijection between feasible global minimizers of voltage-bounded TPIA-B and TPIA-Q. -/
noncomputable def boundedTpiaBMinimizerEquivQ {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) :
    {p // p ∈ boundedTpiaBFeasibleSet net bounds ∧
        IsMinOn (fun q ↦ tpiaBObj α q.1 q.2) (boundedTpiaBFeasibleSet net bounds) p} ≃
      {p // p ∈ boundedTpiaQFeasibleSet net bounds ∧
        IsMinOn (fun q ↦ tpiaQObj α q.2) (boundedTpiaQFeasibleSet net bounds) p} := by
  rw [← boundedTpiaBFeasibleSetOn_univ, ← boundedTpiaQFeasibleSetOn_univ]
  exact boundedTpiaBMinimizerEquivQOn net bounds Set.univ α

/-- Bijection between feasible global minimizers of subset-supported voltage-bounded TPIA-Q and
reactive-constrained TPIA-I. -/
noncomputable def boundedTpiaQMinimizerEquivIReactiveOn {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (S : Set (Fin n × Phase)) (α : ℝ) :
    {p // p ∈ boundedTpiaQFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaQObj α q.2) (boundedTpiaQFeasibleSetOn net bounds S) p} ≃
      {p // p ∈ boundedTpiaIReactiveFeasibleSetOn net bounds S ∧
        IsMinOn (fun q ↦ tpiaIObj α q.1 q.2)
          (boundedTpiaIReactiveFeasibleSetOn net bounds S) p} :=
  let e := boundedTpiaQFeasibleEquivIReactiveOn net bounds S
  { toFun := fun p ↦ ⟨(e ⟨p.1, p.2.1⟩).1, (e ⟨p.1, p.2.1⟩).2, by
      have hV := ((isTpiaQFeasible_iff _ _ _).mp
        ((isBoundedTpiaQFeasible_iff _ _ _ _).mp p.2.1.1).2).1
      dsimp only [e]
      rw [boundedTpiaQFeasibleEquivIReactiveOn_apply]
      exact (isMinOn_boundedTpiaIReactiveOn_iff_tpiaQOn net bounds S α p.1.1 hV
        p.1.2).mpr p.2.2⟩
    invFun := fun q ↦ ⟨(e.symm ⟨q.1, q.2.1⟩).1, (e.symm ⟨q.1, q.2.1⟩).2, by
      have hV := ((isTpiaIFeasible_iff _ _ _).mp
        ((isBoundedTpiaIReactiveFeasible_iff _ _ _ _).mp q.2.1.1).2.1).1
      have hRe := ((isBoundedTpiaIReactiveFeasible_iff _ _ _ _).mp q.2.1.1).2.2
      have hEq : SlackPower.ofReactive (tpiaIReactivePower q.1.1 q.1.2) =
          (slackPowerEquivCurrent q.1.1 hV).symm q.1.2 := by
        ext m φ
        · exact (hRe m φ).symm
        · rfl
      have hSymm : ((e.symm ⟨q.1, q.2.1⟩ : boundedTpiaQFeasibleSetOn net bounds S) :
          RectangularVoltage n × (Fin n → Phase → ℝ)) =
          (q.1.1, tpiaIReactivePower q.1.1 q.1.2) := by
        simp [e, boundedTpiaQFeasibleEquivIReactiveOn]
      rw [hSymm, ← isMinOn_boundedTpiaIReactiveOn_iff_tpiaQOn net bounds S α q.1.1 hV, hEq,
        LinearEquiv.apply_symm_apply]
      exact q.2.2⟩
    left_inv := fun p ↦ Subtype.ext
      (congrArg (Subtype.val : boundedTpiaQFeasibleSetOn net bounds S → _)
        (e.symm_apply_apply ⟨p.1, p.2.1⟩))
    right_inv := fun q ↦ Subtype.ext
      (congrArg (Subtype.val : boundedTpiaIReactiveFeasibleSetOn net bounds S → _)
        (e.apply_symm_apply ⟨q.1, q.2.1⟩)) }

/-- Bijection between feasible global minimizers of voltage-bounded TPIA-Q and
reactive-constrained TPIA-I. -/
noncomputable def boundedTpiaQMinimizerEquivIReactive {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) :
    {p // p ∈ boundedTpiaQFeasibleSet net bounds ∧
        IsMinOn (fun q ↦ tpiaQObj α q.2) (boundedTpiaQFeasibleSet net bounds) p} ≃
      {p // p ∈ boundedTpiaIReactiveFeasibleSet net bounds ∧
        IsMinOn (fun q ↦ tpiaIObj α q.1 q.2)
          (boundedTpiaIReactiveFeasibleSet net bounds) p} := by
  rw [← boundedTpiaQFeasibleSetOn_univ, ← boundedTpiaIReactiveFeasibleSetOn_univ]
  exact boundedTpiaQMinimizerEquivIReactiveOn net bounds Set.univ α

/-! ### Zero-slack AC power-flow feasibility characterizations (`0 < α`) -/

/-- For `0 < α`, a voltage-bounded AC power-flow solution exists if and only if zero objective
value is attainable in voltage-bounded TPIA-I. -/
theorem exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaIObj {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α) :
    (∃ V : RectangularVoltage n, IsBoundedPowerFlowSolution net bounds V) ↔
      ∃ (V : RectangularVoltage n) (i : SlackCurrent n),
        IsBoundedTpiaIFeasible net bounds V i ∧ tpiaIObj α V i = 0 := by
  refine ⟨fun ⟨V, hPF⟩ ↦ ⟨V, 0,
      (isBoundedTpiaIFeasible_zero_iff_isBoundedPowerFlowSolution net bounds V).mpr hPF,
      tpiaIObj_zero_slack α V⟩, ?_⟩
  rintro ⟨V, i, hFeas, hObj⟩
  have hV : IsNonvanishingVoltage V :=
    ((isTpiaIFeasible_iff _ _ _).mp ((isBoundedTpiaIFeasible_iff _ _ _ _).mp hFeas).2).1
  have hi : i = 0 := (tpiaIObj_eq_zero_iff hα hV i).mp hObj
  rw [hi, isBoundedTpiaIFeasible_zero_iff_isBoundedPowerFlowSolution] at hFeas
  exact ⟨V, hFeas⟩

/-- For `0 < α`, a voltage-bounded AC power-flow solution exists if and only if zero objective
value is attainable in voltage-bounded TPIA-PQ. -/
theorem exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaPQObj {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α) :
    (∃ V : RectangularVoltage n, IsBoundedPowerFlowSolution net bounds V) ↔
      ∃ (V : RectangularVoltage n) (s : SlackPower n),
        IsBoundedTpiaPQFeasible net bounds V s ∧ tpiaPQObj α s = 0 := by
  refine ⟨fun ⟨V, hPF⟩ ↦ ⟨V, 0, ?_, tpiaPQObj_zero_slack α⟩, ?_⟩
  · rw [isBoundedTpiaPQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade,
      ThreePhaseNetwork.withPowerUpgrade_zero]
    exact hPF
  · rintro ⟨V, s, hFeas, hObj⟩
    have hs : s = 0 := (tpiaPQObj_eq_zero_iff hα s).mp hObj
    rw [hs, isBoundedTpiaPQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade,
      ThreePhaseNetwork.withPowerUpgrade_zero] at hFeas
    exact ⟨V, hFeas⟩

/-- For `0 < α`, a voltage-bounded AC power-flow solution exists if and only if zero objective
value is attainable in voltage-bounded TPIA-GB. -/
theorem exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaGBObj {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α) :
    (∃ V : RectangularVoltage n, IsBoundedPowerFlowSolution net bounds V) ↔
      ∃ (V : RectangularVoltage n) (s : SlackAdmittance n),
        IsBoundedTpiaGBFeasible net bounds V s ∧ tpiaGBObj α V s = 0 := by
  refine ⟨fun ⟨V, hPF⟩ ↦ ⟨V, 0, ?_, tpiaGBObj_zero_slack α V⟩, ?_⟩
  · rw [isBoundedTpiaGBFeasible_iff_isBoundedPowerFlowSolution_withShuntUpgrade,
      ThreePhaseNetwork.withShuntUpgrade_zero]
    exact hPF
  · rintro ⟨V, s, hFeas, hObj⟩
    have hV : IsNonvanishingVoltage V :=
      ((isTpiaGBFeasible_iff _ _ _).mp ((isBoundedTpiaGBFeasible_iff _ _ _ _).mp hFeas).2).1
    have hs : s = 0 := (tpiaGBObj_eq_zero_iff hα hV s).mp hObj
    rw [hs, isBoundedTpiaGBFeasible_iff_isBoundedPowerFlowSolution_withShuntUpgrade,
      ThreePhaseNetwork.withShuntUpgrade_zero] at hFeas
    exact ⟨V, hFeas⟩

/-- For `0 < α`, a voltage-bounded AC power-flow solution exists if and only if zero objective
value is attainable in voltage-bounded reactive-only TPIA-Q. -/
theorem exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaQObj {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α) :
    (∃ V : RectangularVoltage n, IsBoundedPowerFlowSolution net bounds V) ↔
      ∃ (V : RectangularVoltage n) (qSlack : Fin n → Phase → ℝ),
        IsBoundedTpiaQFeasible net bounds V qSlack ∧ tpiaQObj α qSlack = 0 := by
  refine ⟨fun ⟨V, hPF⟩ ↦ ⟨V, 0, ?_, tpiaQObj_zero_slack α⟩, ?_⟩
  · rw [isBoundedTpiaQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade,
      SlackPower.ofReactive_zero, ThreePhaseNetwork.withPowerUpgrade_zero]
    exact hPF
  · rintro ⟨V, qSlack, hFeas, hObj⟩
    have hq : qSlack = 0 := (tpiaQObj_eq_zero_iff hα qSlack).mp hObj
    rw [hq, isBoundedTpiaQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade,
      SlackPower.ofReactive_zero, ThreePhaseNetwork.withPowerUpgrade_zero] at hFeas
    exact ⟨V, hFeas⟩

/-- For `0 < α`, a voltage-bounded AC power-flow solution exists if and only if zero objective
value is attainable in voltage-bounded susceptance-only TPIA-B. -/
theorem exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaBObj {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α) :
    (∃ V : RectangularVoltage n, IsBoundedPowerFlowSolution net bounds V) ↔
      ∃ (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ),
        IsBoundedTpiaBFeasible net bounds V bSlack ∧ tpiaBObj α V bSlack = 0 := by
  refine ⟨fun ⟨V, hPF⟩ ↦ ⟨V, 0, ?_, tpiaBObj_zero_slack α V⟩, ?_⟩
  · rw [isBoundedTpiaBFeasible_iff_isBoundedPowerFlowSolution_withCapacitorUpgrade,
      ThreePhaseNetwork.withCapacitorUpgrade_def, SlackAdmittance.ofSusceptance_zero,
      ThreePhaseNetwork.withShuntUpgrade_zero]
    exact hPF
  · rintro ⟨V, bSlack, hFeas, hObj⟩
    have hV : IsNonvanishingVoltage V :=
      ((isTpiaBFeasible_iff _ _ _).mp ((isBoundedTpiaBFeasible_iff _ _ _ _).mp hFeas).2).1
    have hb : bSlack = 0 := (tpiaBObj_eq_zero_iff hα hV bSlack).mp hObj
    rw [hb, isBoundedTpiaBFeasible_iff_isBoundedPowerFlowSolution_withCapacitorUpgrade,
      ThreePhaseNetwork.withCapacitorUpgrade_def, SlackAdmittance.ofSusceptance_zero,
      ThreePhaseNetwork.withShuntUpgrade_zero] at hFeas
    exact ⟨V, hFeas⟩

/-- When no voltage-bounded AC power-flow solution exists and `0 < α`, every bounded TPIA-I
feasible pair has strictly positive objective and nonzero slack current. -/
theorem infeasible_imp_pos_tpiaIObj_and_nonzero_slack {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α)
    (hInfeas : ¬ ∃ V : RectangularVoltage n, IsBoundedPowerFlowSolution net bounds V)
    {V : RectangularVoltage n} {i : SlackCurrent n}
    (hFeas : IsBoundedTpiaIFeasible net bounds V i) :
    0 < tpiaIObj α V i ∧ i ≠ 0 := by
  have hneObj : tpiaIObj α V i ≠ 0 := fun h0 ↦ hInfeas
    ((exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaIObj net bounds hα).mpr
      ⟨V, i, hFeas, h0⟩)
  have hV : IsNonvanishingVoltage V :=
    ((isTpiaIFeasible_iff _ _ _).mp ((isBoundedTpiaIFeasible_iff _ _ _ _).mp hFeas).2).1
  exact ⟨lt_of_le_of_ne (tpiaIObj_nonneg hα.le V i) hneObj.symm,
    fun hi ↦ hneObj ((tpiaIObj_eq_zero_iff hα hV i).mpr hi)⟩

/-- When no voltage-bounded AC power-flow solution exists and `0 < α`, every bounded TPIA-PQ
feasible pair has strictly positive objective and nonzero slack power. -/
theorem infeasible_imp_pos_tpiaPQObj_and_nonzero_slack {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α)
    (hInfeas : ¬ ∃ V : RectangularVoltage n, IsBoundedPowerFlowSolution net bounds V)
    {V : RectangularVoltage n} {s : SlackPower n}
    (hFeas : IsBoundedTpiaPQFeasible net bounds V s) :
    0 < tpiaPQObj α s ∧ s ≠ 0 := by
  have hneObj : tpiaPQObj α s ≠ 0 := fun h0 ↦ hInfeas
    ((exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaPQObj net bounds hα).mpr
      ⟨V, s, hFeas, h0⟩)
  exact ⟨lt_of_le_of_ne (tpiaPQObj_nonneg hα.le s) hneObj.symm,
    fun hs ↦ hneObj ((tpiaPQObj_eq_zero_iff hα s).mpr hs)⟩

/-- When no voltage-bounded AC power-flow solution exists and `0 < α`, every bounded TPIA-GB
feasible pair has strictly positive objective and nonzero slack admittance. -/
theorem infeasible_imp_pos_tpiaGBObj_and_nonzero_slack {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α)
    (hInfeas : ¬ ∃ V : RectangularVoltage n, IsBoundedPowerFlowSolution net bounds V)
    {V : RectangularVoltage n} {s : SlackAdmittance n}
    (hFeas : IsBoundedTpiaGBFeasible net bounds V s) :
    0 < tpiaGBObj α V s ∧ s ≠ 0 := by
  have hneObj : tpiaGBObj α V s ≠ 0 := fun h0 ↦ hInfeas
    ((exists_isBoundedPowerFlowSolution_iff_exists_zero_tpiaGBObj net bounds hα).mpr
      ⟨V, s, hFeas, h0⟩)
  have hV : IsNonvanishingVoltage V :=
    ((isTpiaGBFeasible_iff _ _ _).mp ((isBoundedTpiaGBFeasible_iff _ _ _ _).mp hFeas).2).1
  exact ⟨lt_of_le_of_ne (tpiaGBObj_nonneg hα.le V s) hneObj.symm,
    fun hs ↦ hneObj ((tpiaGBObj_eq_zero_iff hα hV s).mpr hs)⟩

/-- For `0 < α`, a global minimizer `(V, i)` of voltage-bounded TPIA-I attains `i = 0` if and
only if `IsBoundedPowerFlowSolution net bounds V`. -/
theorem isMinOn_boundedTpiaI_iff_zero_slack {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α)
    {V : RectangularVoltage n} {i : SlackCurrent n}
    (hFeas : IsBoundedTpiaIFeasible net bounds V i)
    (hMin : IsMinOn (fun p ↦ tpiaIObj α p.1 p.2)
      (boundedTpiaIFeasibleSet net bounds) (V, i)) :
    i = 0 ↔ IsBoundedPowerFlowSolution net bounds V := by
  refine ⟨fun hi ↦ ?_, fun hPF ↦ ?_⟩
  · subst hi
    exact (isBoundedTpiaIFeasible_zero_iff_isBoundedPowerFlowSolution net bounds V).mp hFeas
  · have h0Mem : (V, (0 : SlackCurrent n)) ∈ boundedTpiaIFeasibleSet net bounds :=
      (isBoundedTpiaIFeasible_zero_iff_isBoundedPowerFlowSolution net bounds V).mpr hPF
    have hLe : tpiaIObj α V i ≤ 0 := by
      have h := isMinOn_iff.mp hMin (V, 0) h0Mem
      simpa using h
    have hObj0 : tpiaIObj α V i = 0 := le_antisymm hLe (tpiaIObj_nonneg hα.le V i)
    have hV : IsNonvanishingVoltage V :=
      ((isTpiaIFeasible_iff _ _ _).mp ((isBoundedTpiaIFeasible_iff _ _ _ _).mp hFeas).2).1
    exact (tpiaIObj_eq_zero_iff hα hV i).mp hObj0

/-- For `0 < α`, a global minimizer `(V, s)` of voltage-bounded TPIA-PQ attains `s = 0` if and
only if `IsBoundedPowerFlowSolution net bounds V`. -/
theorem isMinOn_boundedTpiaPQ_iff_zero_slack {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α)
    {V : RectangularVoltage n} {s : SlackPower n}
    (hFeas : IsBoundedTpiaPQFeasible net bounds V s)
    (hMin : IsMinOn (fun p ↦ tpiaPQObj α p.2)
      (boundedTpiaPQFeasibleSet net bounds) (V, s)) :
    s = 0 ↔ IsBoundedPowerFlowSolution net bounds V := by
  refine ⟨fun hs ↦ ?_, fun hPF ↦ ?_⟩
  · subst hs
    rwa [isBoundedTpiaPQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade,
      ThreePhaseNetwork.withPowerUpgrade_zero] at hFeas
  · have h0Mem : (V, (0 : SlackPower n)) ∈ boundedTpiaPQFeasibleSet net bounds := by
      rw [mem_boundedTpiaPQFeasibleSet_iff,
        isBoundedTpiaPQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade,
        ThreePhaseNetwork.withPowerUpgrade_zero]
      exact hPF
    have hLe : tpiaPQObj α s ≤ 0 := by
      have h := isMinOn_iff.mp hMin (V, 0) h0Mem
      simpa using h
    have hObj0 : tpiaPQObj α s = 0 := le_antisymm hLe (tpiaPQObj_nonneg hα.le s)
    exact (tpiaPQObj_eq_zero_iff hα s).mp hObj0

/-- For `0 < α`, a global minimizer `(V, s)` of voltage-bounded TPIA-GB attains `s = 0` if and
only if `IsBoundedPowerFlowSolution net bounds V`. -/
theorem isMinOn_boundedTpiaGB_iff_zero_slack {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) {α : ℝ} (hα : 0 < α)
    {V : RectangularVoltage n} {s : SlackAdmittance n}
    (hFeas : IsBoundedTpiaGBFeasible net bounds V s)
    (hMin : IsMinOn (fun p ↦ tpiaGBObj α p.1 p.2)
      (boundedTpiaGBFeasibleSet net bounds) (V, s)) :
    s = 0 ↔ IsBoundedPowerFlowSolution net bounds V := by
  refine ⟨fun hs ↦ ?_, fun hPF ↦ ?_⟩
  · subst hs
    rwa [isBoundedTpiaGBFeasible_iff_isBoundedPowerFlowSolution_withShuntUpgrade,
      ThreePhaseNetwork.withShuntUpgrade_zero] at hFeas
  · have h0Mem : (V, (0 : SlackAdmittance n)) ∈ boundedTpiaGBFeasibleSet net bounds := by
      rw [mem_boundedTpiaGBFeasibleSet_iff,
        isBoundedTpiaGBFeasible_iff_isBoundedPowerFlowSolution_withShuntUpgrade,
        ThreePhaseNetwork.withShuntUpgrade_zero]
      exact hPF
    have hLe : tpiaGBObj α V s ≤ 0 := by
      have h := isMinOn_iff.mp hMin (V, 0) h0Mem
      simpa using h
    have hObj0 : tpiaGBObj α V s = 0 := le_antisymm hLe (tpiaGBObj_nonneg hα.le V s)
    have hV : IsNonvanishingVoltage V :=
      ((isTpiaGBFeasible_iff _ _ _).mp ((isBoundedTpiaGBFeasible_iff _ _ _ _).mp hFeas).2).1
    exact (tpiaGBObj_eq_zero_iff hα hV s).mp hObj0

/-! ### Zero-voltage sharpness counterexample -/

/-- Concrete `1`-bus sharpness counterexample at `V = 0` (`¬ IsNonvanishingVoltage 0`) proving
that `IsNonvanishingVoltage` cannot be omitted from the equivalence between TPIA-I and TPIA-GB:
the nonzero shunt admittance `s` with `s.bSlack 0 phaseA = 1` satisfies the TPIA-GB KCL equations
at `V = 0` with zero injected current and zero objective, whereas TPIA-I KCL at `V = 0` holds
only for `i = 0`. -/
theorem zeroVoltage_tpiaI_vs_tpiaGB_sharpness :
    ∃ (net : ThreePhaseNetwork 1) (s : SlackAdmittance 1),
      ¬ IsNonvanishingVoltage (0 : RectangularVoltage 1) ∧
      s ≠ 0 ∧
      s.bSlack 0 phaseA = 1 ∧
      SatisfiesSlackKCL net 0 (tpiaGBCurrentRe 0 s) (tpiaGBCurrentIm 0 s) ∧
      ∀ i : SlackCurrent 1,
        SatisfiesSlackKCL net 0 (tpiaICurrentRe i) (tpiaICurrentIm i) ↔ i = 0 := by
  let net : ThreePhaseNetwork 1 := ⟨0, 0, 0, 0⟩
  let s : SlackAdmittance 1 :=
    SlackAdmittance.ofSusceptance (fun _ φ ↦ if φ = phaseA then 1 else 0)
  refine ⟨net, s, ?_, ?_, ?_, ?_, ?_⟩
  · intro hV
    have hpos := hV 0 phaseA
    simp at hpos
  · intro hs0
    have hb := congrArg (fun x : SlackAdmittance 1 ↦ x.bSlack 0 phaseA) hs0
    simp [s] at hb
  · simp [s]
  · rw [satisfiesSlackKCL_iff_eq]
    intro m φ
    have hkRe : kclMismatchRe net 0 m φ = 0 := by
      rw [kclMismatchRe_def, linCurrentRe_zero, zero_add]
      exact nlCurrentRe_zero_pq 0 m φ
    have hkIm : kclMismatchIm net 0 m φ = 0 := by
      rw [kclMismatchIm_def, linCurrentIm_zero, zero_add]
      exact nlCurrentIm_zero_pq 0 m φ
    have hgRe : tpiaGBCurrentRe 0 s m φ = 0 := by
      simp [tpiaGBCurrentRe_def]
    have hgIm : tpiaGBCurrentIm 0 s m φ = 0 := by
      simp [tpiaGBCurrentIm_def]
    exact ⟨hkRe.trans hgRe.symm, hkIm.trans hgIm.symm⟩
  · intro i
    rw [satisfiesSlackKCL_tpiaI_iff_eq_uniqueSlackCurrent]
    have hu : uniqueSlackCurrent net 0 = 0 := by
      ext m φ
      · rw [uniqueSlackCurrent_iRe, kclMismatchRe_def, linCurrentRe_zero, zero_add]
        exact nlCurrentRe_zero_pq 0 m φ
      · rw [uniqueSlackCurrent_iIm, kclMismatchIm_def, linCurrentIm_zero, zero_add]
        exact nlCurrentIm_zero_pq 0 m φ
    rw [hu]

end Papers.arxiv_2212_03024
