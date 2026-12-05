module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, "A simplified
   counterexample to the integral representation of the relaxation of double integrals",
   arXiv:2212.11200, https://arxiv.org/abs/2212.11200, DOI: https://doi.org/10.5802/crmath.558.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11200.Recovery

/-!
# Relaxation formulas, symmetric formulations, translation invariance, and nonlocality

This module combines the lower bound from `LowerBound.lean` with the cell-splitting recovery
sequence from `Recovery.lean` to establish exact equality between `braidesCharacFormula` and the
topological and sequential weak-$L^1$ and weak-$L^p$ (`1 ≤ p < ∞`) lower-semicontinuous envelopes of
`braidesEnergy`. It also derives the expanded (`\eqref{charac}`), symmetric `w = z + 1/2`
(`\eqref{charac-w}`), and mean-centered (`\eqref{charac-w-0}`) formulations (including attainment of
the minimum when `essSupEReal u - essInfEReal u ≤ 1`), translation invariance under constant shifts,
failure of weak-$L^1$ lower semicontinuity of `braidesEnergy`, and the nonlocal contrast between
constant functions and genuinely two-valued piecewise-constant functions.

## Main declarations

* Exact relaxation in weak-$L^1$ and weak-$L^p$ (`1 ≤ p < ∞`):
  `weakLscEnvelope_braidesEnergy_eq`, `weakSeqLscEnvelope_braidesEnergy_eq`,
  `weakSeqLscEnvelopeLp_braidesEnergy_eq`, `weakLscEnvelopeLp_braidesEnergy_eq`.
* Expanded, symmetric, and centered formulations and translation invariance:
  `braidesCharacFormula_eq_expanded`, `braidesCharacFormula_eq_w`,
  `exists_isMinOn_braidesCharacFormula_w`, `braidesEnergy_const_add`,
  `weakLscEnvelope_braidesEnergy_const_add`, `weakLscEnvelope_braidesEnergy_eq_centered`,
  `exists_isMinOn_weakLscEnvelope_centered`.
* Failure of weak lower semicontinuity and nonlocality of recovery sequences:
  `not_lowerSemicontinuous_weakSpace_braidesEnergy`, `exists_recoverySeq_osc_of_lpConst`,
  `weakLscEnvelope_braidesEnergy_eq_self_of_ae_mem_pair`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`):
  - Lines 58–63: `weakLscEnvelopeLp_braidesEnergy_eq`, `weakSeqLscEnvelopeLp_braidesEnergy_eq`,
    `not_lowerSemicontinuous_weakSpace_braidesEnergy`.
  - Lines 123–138, `\eqref{charac}`, `\eqref{charac-w}`, `\eqref{charac-w-0}`:
    `weakLscEnvelope_braidesEnergy_eq`, `weakSeqLscEnvelope_braidesEnergy_eq`,
    `braidesCharacFormula_eq_expanded`, `braidesCharacFormula_eq_w`,
    `exists_isMinOn_braidesCharacFormula_w`, `braidesEnergy_const_add`,
    `weakLscEnvelope_braidesEnergy_const_add`, `weakLscEnvelope_braidesEnergy_eq_centered`,
    `exists_isMinOn_weakLscEnvelope_centered`.
  - Line 194: `exists_recoverySeq_osc_of_lpConst`,
    `weakLscEnvelope_braidesEnergy_eq_self_of_ae_mem_pair`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Exact topological and sequential weak-$L^1$ / weak-$L^p$ relaxation -/

private lemma weakSeqLscEnvelope_braidesEnergy_le_braidesCharacFormula
    (u : Lp ℝ 1 unitLebesgue) :
    weakSeqLscEnvelope braidesEnergy u ≤ braidesCharacFormula u := by
  by_cases hosc : essSupEReal u - essInfEReal u ≤ 1
  · obtain ⟨z, hz, -, heq⟩ := exists_isMinOn_braidesCharacFormula hosc
    rw [heq, weakSeqLscEnvelope_def]
    refine (weakSeqLscEnvelopeLp_le_of_tendsto (tendsto_toWeakSpace_recoveryLp_one hz)).trans_eq ?_
    simp_rw [braidesEnergy_recoveryLp hz]
    exact liminf_const _
  · rw [braidesCharacFormula_eq_top_of_not_essOsc hosc]
    exact le_top

/-- Exact characterization of the topological weak-$L^1$ lower-semicontinuous envelope of
`braidesEnergy`. -/
theorem weakLscEnvelope_braidesEnergy_eq (u : Lp ℝ 1 unitLebesgue) :
    weakLscEnvelope braidesEnergy u = braidesCharacFormula u :=
  le_antisymm
    ((weakLscEnvelope_le_weakSeqLscEnvelope braidesEnergy u).trans
      (weakSeqLscEnvelope_braidesEnergy_le_braidesCharacFormula u))
    (braidesCharacFormula_le_weakLscEnvelope u)

/-- Exact characterization of the sequential weak-$L^1$ lower-semicontinuous envelope of
`braidesEnergy`. -/
theorem weakSeqLscEnvelope_braidesEnergy_eq (u : Lp ℝ 1 unitLebesgue) :
    weakSeqLscEnvelope braidesEnergy u = braidesCharacFormula u :=
  le_antisymm
    (weakSeqLscEnvelope_braidesEnergy_le_braidesCharacFormula u)
    ((braidesCharacFormula_le_weakLscEnvelope u).trans
      (weakLscEnvelope_le_weakSeqLscEnvelope braidesEnergy u))

/-- Exact characterization of the sequential weak-$L^p$ lower-semicontinuous envelope of
`braidesEnergy` for every `1 ≤ p < ∞`. -/
theorem weakSeqLscEnvelopeLp_braidesEnergy_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℝ p unitLebesgue) :
    weakSeqLscEnvelopeLp p
        (fun w ↦ braidesEnergy (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) w)) u =
      braidesCharacFormula (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) := by
  let ι : Lp ℝ p unitLebesgue →L[ℝ] Lp ℝ 1 unitLebesgue :=
    Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p)
  refine le_antisymm ?_ ?_
  · by_cases hosc : essSupEReal (ι u) - essInfEReal (ι u) ≤ 1
    · obtain ⟨z, hz, -, heq⟩ := exists_isMinOn_braidesCharacFormula hosc
      rw [heq]
      have hconst (n : ℕ) :
          braidesEnergy (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p)
            (recoveryLp p (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) z n)) =
            (((∫ x, (ι u) x ∂unitLebesgue - z) ^ 2 +
              (∫ x, (ι u) x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal) := by
        rw [lpToL1CLM_recoveryLp p (ι u) z n, braidesEnergy_recoveryLp hz n]
      refine (weakSeqLscEnvelopeLp_le_of_tendsto
        (tendsto_toWeakSpace_recoveryLp hp hz)).trans_eq ?_
      dsimp only [ι] at heq ⊢
      simp_rw [hconst]
      exact liminf_const _
    · rw [braidesCharacFormula_eq_top_of_not_essOsc hosc]
      exact le_top
  · rw [← weakSeqLscEnvelope_braidesEnergy_eq (ι u)]
    exact weakSeqLscEnvelopeLp_ge_weakSeqLscEnvelope_of_comp p braidesEnergy u

/-- Exact characterization of the topological weak-$L^p$ lower-semicontinuous envelope of
`braidesEnergy` for every `1 ≤ p < ∞`. -/
theorem weakLscEnvelopeLp_braidesEnergy_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℝ p unitLebesgue) :
    weakLscEnvelopeLp p
        (fun w ↦ braidesEnergy (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) w)) u =
      braidesCharacFormula (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) := by
  refine le_antisymm ?_ ?_
  · exact (weakLscEnvelopeLp_le_weakSeqLscEnvelopeLp p _ u).trans_eq
      (weakSeqLscEnvelopeLp_braidesEnergy_eq hp u)
  · rw [← weakLscEnvelope_braidesEnergy_eq]
    exact weakLscEnvelope_le_weakLscEnvelopeLp_comp p braidesEnergy u

/-! ### Expanded, symmetric, and centered formulations and translation invariance -/

/-- Expanded quadratic form of `braidesCharacFormula`. -/
theorem braidesCharacFormula_eq_expanded (u : Lp ℝ 1 unitLebesgue) :
    braidesCharacFormula u =
      sInf ((fun z : ℝ ↦
        (((2 * (∫ x, u x ∂unitLebesgue) ^ 2 -
          2 * (2 * z + 1) * (∫ x, u x ∂unitLebesgue) + 2 * z ^ 2 + 2 * z + 1 : ℝ) : EReal))) ''
        {z : ℝ | braidesConstraint u z}) := by
  rw [braidesCharacFormula_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  have halg : (∫ x, u x ∂unitLebesgue - z) ^ 2 + (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 =
      2 * (∫ x, u x ∂unitLebesgue) ^ 2 - 2 * (2 * z + 1) * (∫ x, u x ∂unitLebesgue) +
        2 * z ^ 2 + 2 * z + 1 := by ring
  rw [halg]

private lemma ereal_sub_coe_le_coe_iff {a : EReal} {c w : ℝ} :
    a - (c : EReal) ≤ (w : EReal) ↔ a ≤ ((w + c : ℝ) : EReal) := by
  induction a with
  | bot => simp only [EReal.bot_sub, bot_le]
  | top => simp only [EReal.top_sub (EReal.coe_ne_top c), top_le_iff, EReal.coe_ne_top]
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add

private lemma coe_le_ereal_add_coe_iff {b : EReal} {c w : ℝ} :
    (w : EReal) ≤ b + (c : EReal) ↔ ((w - c : ℝ) : EReal) ≤ b := by
  induction b with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top => simp only [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c), le_top]
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma coe_le_ereal_sub_coe_iff {b : EReal} {c w : ℝ} :
    (w : EReal) ≤ b - (c : EReal) ↔ ((w + c : ℝ) : EReal) ≤ b := by
  induction b with
  | bot => simp only [EReal.bot_sub, le_bot_iff, EReal.coe_ne_bot]
  | top => simp only [EReal.top_sub (EReal.coe_ne_top c), le_top]
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Symmetric `w = z + 1 / 2` form of `braidesCharacFormula`. -/
theorem braidesCharacFormula_eq_w (u : Lp ℝ 1 unitLebesgue) :
    braidesCharacFormula u =
      sInf ((fun w : ℝ ↦
        (((2 * (∫ x, u x ∂unitLebesgue) ^ 2 - 4 * w * (∫ x, u x ∂unitLebesgue) +
          2 * w ^ 2 + 1 / 2 : ℝ) : EReal))) ''
        {w : ℝ | essSupEReal u - ((1 / 2 : ℝ) : EReal) ≤ (w : EReal) ∧
          (w : EReal) ≤ essInfEReal u + ((1 / 2 : ℝ) : EReal)}) := by
  rw [braidesCharacFormula_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z + 1 / 2, ?_, ?_⟩
    · rw [braidesConstraint_iff] at hz
      refine ⟨ereal_sub_coe_le_coe_iff.mpr ?_, coe_le_ereal_add_coe_iff.mpr ?_⟩
      · simpa only [add_assoc, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hz.2
      · simpa only [add_sub_cancel_right] using hz.1
    · congr 1; ring
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w - 1 / 2, ?_, ?_⟩
    · rw [braidesConstraint_iff]
      refine ⟨coe_le_ereal_add_coe_iff.mp hw.2, ?_⟩
      simpa only [show w - 1 / 2 + 1 = w + 1 / 2 by ring] using ereal_sub_coe_le_coe_iff.mp hw.1
    · congr 1; ring

/-- Attainment of the minimum in the symmetric `w = z + 1 / 2` formulation whenever
`essSupEReal u - essInfEReal u ≤ 1`. -/
theorem exists_isMinOn_braidesCharacFormula_w {u : Lp ℝ 1 unitLebesgue}
    (hu : essSupEReal u - essInfEReal u ≤ 1) :
    ∃ w : ℝ,
      (essSupEReal u - ((1 / 2 : ℝ) : EReal) ≤ (w : EReal) ∧
        (w : EReal) ≤ essInfEReal u + ((1 / 2 : ℝ) : EReal)) ∧
      IsMinOn (fun w' : ℝ ↦
        2 * (∫ x, u x ∂unitLebesgue) ^ 2 - 4 * w' * (∫ x, u x ∂unitLebesgue) +
          2 * w' ^ 2 + 1 / 2)
        {w' : ℝ | essSupEReal u - ((1 / 2 : ℝ) : EReal) ≤ (w' : EReal) ∧
          (w' : EReal) ≤ essInfEReal u + ((1 / 2 : ℝ) : EReal)} w ∧
      weakLscEnvelope braidesEnergy u =
        (((2 * (∫ x, u x ∂unitLebesgue) ^ 2 - 4 * w * (∫ x, u x ∂unitLebesgue) +
          2 * w ^ 2 + 1 / 2 : ℝ) : EReal)) := by
  obtain ⟨z, hz, hmin, heq⟩ := exists_isMinOn_braidesCharacFormula hu
  refine ⟨z + 1 / 2, ?_, ?_, ?_⟩
  · rw [braidesConstraint_iff] at hz
    refine ⟨ereal_sub_coe_le_coe_iff.mpr ?_, coe_le_ereal_add_coe_iff.mpr ?_⟩
    · simpa only [add_assoc, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hz.2
    · simpa only [add_sub_cancel_right] using hz.1
  · intro w' hw'
    have hz' : braidesConstraint u (w' - 1 / 2) := by
      rw [braidesConstraint_iff]
      refine ⟨coe_le_ereal_add_coe_iff.mp hw'.2, ?_⟩
      simpa only [show w' - 1 / 2 + 1 = w' + 1 / 2 by ring] using ereal_sub_coe_le_coe_iff.mp hw'.1
    have hle : (∫ x, u x ∂unitLebesgue - z) ^ 2 + (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 ≤
        (∫ x, u x ∂unitLebesgue - (w' - 1 / 2)) ^ 2 +
          (∫ x, u x ∂unitLebesgue - (w' - 1 / 2) - 1) ^ 2 := hmin hz'
    change 2 * (∫ x, u x ∂unitLebesgue) ^ 2 - 4 * (z + 1 / 2) * (∫ x, u x ∂unitLebesgue) +
        2 * (z + 1 / 2) ^ 2 + 1 / 2 ≤
      2 * (∫ x, u x ∂unitLebesgue) ^ 2 - 4 * w' * (∫ x, u x ∂unitLebesgue) +
        2 * w' ^ 2 + 1 / 2
    linarith [show (∫ x, u x ∂unitLebesgue - z) ^ 2 + (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 =
        2 * (∫ x, u x ∂unitLebesgue) ^ 2 - 4 * (z + 1 / 2) * (∫ x, u x ∂unitLebesgue) +
          2 * (z + 1 / 2) ^ 2 + 1 / 2 by ring,
      show (∫ x, u x ∂unitLebesgue - (w' - 1 / 2)) ^ 2 +
          (∫ x, u x ∂unitLebesgue - (w' - 1 / 2) - 1) ^ 2 =
        2 * (∫ x, u x ∂unitLebesgue) ^ 2 - 4 * w' * (∫ x, u x ∂unitLebesgue) +
          2 * w' ^ 2 + 1 / 2 by ring]
  · rw [weakLscEnvelope_braidesEnergy_eq, heq]
    congr 1
    ring

/-- Translation invariance of `braidesEnergy` under adding a constant function. -/
theorem braidesEnergy_const_add (c : ℝ) (u : Lp ℝ 1 unitLebesgue) :
    braidesEnergy (Lp.const 1 unitLebesgue c + u) = braidesEnergy u := by
  have hae : ⇑(Lp.const 1 unitLebesgue c + u) =ᵐ[unitLebesgue] fun x ↦ c + u x := by
    filter_upwards [Lp.coeFn_add (Lp.const 1 unitLebesgue c) u,
      Lp.coeFn_const 1 unitLebesgue c] with x hadd hc
    rw [hadd, Pi.add_apply, hc, Function.const_apply]
  rw [braidesEnergy_eq_doubleIntegral, braidesEnergy_eq_doubleIntegral,
    doubleIntegral_congr_fun_ae _ hae, doubleIntegral_eq_coe_lintegral]
  congr 1
  refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
  ring_nf

/-- Translation invariance of `weakLscEnvelope braidesEnergy` under adding a constant function. -/
theorem weakLscEnvelope_braidesEnergy_const_add (c : ℝ) (u : Lp ℝ 1 unitLebesgue) :
    weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue c + u) =
      weakLscEnvelope braidesEnergy u := by
  rw [weakLscEnvelope_braidesEnergy_eq, weakLscEnvelope_braidesEnergy_eq,
    braidesCharacFormula_def, braidesCharacFormula_def]
  have hae : ⇑(Lp.const 1 unitLebesgue c + u) =ᵐ[unitLebesgue] fun x ↦ c + u x := by
    filter_upwards [Lp.coeFn_add (Lp.const 1 unitLebesgue c) u,
      Lp.coeFn_const 1 unitLebesgue c] with x hadd hc
    rw [hadd, Pi.add_apply, hc, Function.const_apply]
  have hint : ∫ x, (Lp.const 1 unitLebesgue c + u) x ∂unitLebesgue =
      c + ∫ x, u x ∂unitLebesgue := by
    rw [integral_congr_ae hae, integral_add (integrable_const c) (L1.integrable_coeFn u),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hcon (z : ℝ) : braidesConstraint (Lp.const 1 unitLebesgue c + u) (z + c) ↔
      braidesConstraint u z := by
    rw [braidesConstraint_iff_ae_mem_Icc, braidesConstraint_iff_ae_mem_Icc]
    refine ⟨fun h ↦ (h.and hae).mono fun x ⟨hx, hfx⟩ ↦ ?_,
      fun h ↦ (h.and hae).mono fun x ⟨hx, hfx⟩ ↦ ?_⟩
    · rw [hfx] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [hfx]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z', hz', rfl⟩
    refine ⟨z' - c, (hcon (z' - c)).mp (by simpa only [sub_add_cancel] using hz'), ?_⟩
    rw [hint]; congr 1; ring
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z + c, (hcon z).mpr hz, ?_⟩
    rw [hint]; congr 1; ring

/-- Mean-centered symmetric form of `weakLscEnvelope braidesEnergy u`. -/
theorem weakLscEnvelope_braidesEnergy_eq_centered (u : Lp ℝ 1 unitLebesgue) :
    weakLscEnvelope braidesEnergy u =
      sInf ((fun w : ℝ ↦ (((2 * w ^ 2 + 1 / 2 : ℝ) : EReal))) ''
        {w : ℝ | essSupEReal u - ((∫ x, u x ∂unitLebesgue : ℝ) : EReal) -
            ((1 / 2 : ℝ) : EReal) ≤ (w : EReal) ∧
          (w : EReal) ≤ essInfEReal u - ((∫ x, u x ∂unitLebesgue : ℝ) : EReal) +
            ((1 / 2 : ℝ) : EReal)}) := by
  rw [weakLscEnvelope_braidesEnergy_eq, braidesCharacFormula_eq_w]
  let m : ℝ := ∫ x, u x ∂unitLebesgue
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w - m, ?_, ?_⟩
    · have h1 : essSupEReal u - (m : EReal) - ((1 / 2 : ℝ) : EReal) ≤ ((w - m : ℝ) : EReal) := by
        rw [ereal_sub_coe_le_coe_iff, ereal_sub_coe_le_coe_iff]
        have h1' : essSupEReal u ≤ ((w + 1 / 2 : ℝ) : EReal) :=
          ereal_sub_coe_le_coe_iff.mp hw.1
        simpa only [show (w - m) + (1 / 2 : ℝ) + m = w + 1 / 2 by ring] using h1'
      have h2 : ((w - m : ℝ) : EReal) ≤ essInfEReal u - (m : EReal) + ((1 / 2 : ℝ) : EReal) := by
        rw [coe_le_ereal_add_coe_iff, coe_le_ereal_sub_coe_iff]
        have h2' : ((w - 1 / 2 : ℝ) : EReal) ≤ essInfEReal u :=
          coe_le_ereal_add_coe_iff.mp hw.2
        simpa only [show (w - m) - 1 / 2 + m = w - 1 / 2 by ring] using h2'
      exact ⟨h1, h2⟩
    · congr 1; dsimp only [m]; ring
  · rintro ⟨w', hw', rfl⟩
    refine ⟨w' + m, ?_, ?_⟩
    · have h1 : essSupEReal u - ((1 / 2 : ℝ) : EReal) ≤ ((w' + m : ℝ) : EReal) := by
        rw [ereal_sub_coe_le_coe_iff]
        have h1' : essSupEReal u ≤ ((w' + 1 / 2 + m : ℝ) : EReal) :=
          ereal_sub_coe_le_coe_iff.mp (ereal_sub_coe_le_coe_iff.mp hw'.1)
        simpa only [show (w' + m) + 1 / 2 = w' + 1 / 2 + m by ring] using h1'
      have h2 : ((w' + m : ℝ) : EReal) ≤ essInfEReal u + ((1 / 2 : ℝ) : EReal) := by
        rw [coe_le_ereal_add_coe_iff]
        have h2' : ((w' - 1 / 2 + m : ℝ) : EReal) ≤ essInfEReal u :=
          coe_le_ereal_sub_coe_iff.mp (coe_le_ereal_add_coe_iff.mp hw'.2)
        simpa only [show (w' + m) - 1 / 2 = w' - 1 / 2 + m by ring] using h2'
      exact ⟨h1, h2⟩
    · congr 1; dsimp only [m]; ring

/-- Attainment of the minimum in the mean-centered symmetric formulation whenever
`essSupEReal u - essInfEReal u ≤ 1`. -/
theorem exists_isMinOn_weakLscEnvelope_centered {u : Lp ℝ 1 unitLebesgue}
    (hu : essSupEReal u - essInfEReal u ≤ 1) :
    ∃ w : ℝ,
      (essSupEReal u - ((∫ x, u x ∂unitLebesgue : ℝ) : EReal) -
          ((1 / 2 : ℝ) : EReal) ≤ (w : EReal) ∧
        (w : EReal) ≤ essInfEReal u - ((∫ x, u x ∂unitLebesgue : ℝ) : EReal) +
          ((1 / 2 : ℝ) : EReal)) ∧
      IsMinOn (fun w' : ℝ ↦ 2 * w' ^ 2 + 1 / 2)
        {w' : ℝ | essSupEReal u - ((∫ x, u x ∂unitLebesgue : ℝ) : EReal) -
            ((1 / 2 : ℝ) : EReal) ≤ (w' : EReal) ∧
          (w' : EReal) ≤ essInfEReal u - ((∫ x, u x ∂unitLebesgue : ℝ) : EReal) +
            ((1 / 2 : ℝ) : EReal)} w ∧
      weakLscEnvelope braidesEnergy u = (((2 * w ^ 2 + 1 / 2 : ℝ) : EReal)) := by
  let m : ℝ := ∫ x, u x ∂unitLebesgue
  obtain ⟨w₀, hw₀, hmin₀, heq₀⟩ := exists_isMinOn_braidesCharacFormula_w hu
  refine ⟨w₀ - m, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [ereal_sub_coe_le_coe_iff, ereal_sub_coe_le_coe_iff]
      have h1' : essSupEReal u ≤ ((w₀ + 1 / 2 : ℝ) : EReal) :=
        ereal_sub_coe_le_coe_iff.mp hw₀.1
      simpa only [m, show (w₀ - m) + (1 / 2 : ℝ) + m = w₀ + 1 / 2 by ring] using h1'
    · rw [coe_le_ereal_add_coe_iff, coe_le_ereal_sub_coe_iff]
      have h2' : ((w₀ - 1 / 2 : ℝ) : EReal) ≤ essInfEReal u :=
        coe_le_ereal_add_coe_iff.mp hw₀.2
      simpa only [m, show (w₀ - m) - 1 / 2 + m = w₀ - 1 / 2 by ring] using h2'
  · intro w' hw'
    have hw'_mem : essSupEReal u - ((1 / 2 : ℝ) : EReal) ≤ ((w' + m : ℝ) : EReal) ∧
        ((w' + m : ℝ) : EReal) ≤ essInfEReal u + ((1 / 2 : ℝ) : EReal) := by
      refine ⟨?_, ?_⟩
      · rw [ereal_sub_coe_le_coe_iff]
        have h1' : essSupEReal u ≤ ((w' + 1 / 2 + m : ℝ) : EReal) :=
          ereal_sub_coe_le_coe_iff.mp (ereal_sub_coe_le_coe_iff.mp hw'.1)
        simpa only [m, show (w' + m) + 1 / 2 = w' + 1 / 2 + m by ring] using h1'
      · rw [coe_le_ereal_add_coe_iff]
        have h2' : ((w' - 1 / 2 + m : ℝ) : EReal) ≤ essInfEReal u :=
          coe_le_ereal_sub_coe_iff.mp (coe_le_ereal_add_coe_iff.mp hw'.2)
        simpa only [m, show (w' + m) - 1 / 2 = w' - 1 / 2 + m by ring] using h2'
    have hle : 2 * m ^ 2 - 4 * w₀ * m + 2 * w₀ ^ 2 + 1 / 2 ≤
        2 * m ^ 2 - 4 * (w' + m) * m + 2 * (w' + m) ^ 2 + 1 / 2 := hmin₀ hw'_mem
    change 2 * (w₀ - m) ^ 2 + 1 / 2 ≤ 2 * w' ^ 2 + 1 / 2
    linarith [show 2 * m ^ 2 - 4 * w₀ * m + 2 * w₀ ^ 2 + 1 / 2 =
        2 * (w₀ - m) ^ 2 + 1 / 2 by ring,
      show 2 * m ^ 2 - 4 * (w' + m) * m + 2 * (w' + m) ^ 2 + 1 / 2 =
        2 * w' ^ 2 + 1 / 2 by ring]
  · rw [heq₀]
    congr 1
    dsimp only [m]
    ring

/-! ### Failure of weak lower semicontinuity and nonlocality of recovery sequences -/

/-- `braidesEnergy` is not lower semicontinuous in the weak topology of `L¹(0, 1)`. -/
theorem not_lowerSemicontinuous_weakSpace_braidesEnergy :
    ¬ LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue) ↦
      braidesEnergy ((toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)).symm w)) := by
  intro hlsc
  have hle : braidesEnergy (Lp.const 1 unitLebesgue 0) ≤
      weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue 0) :=
    le_weakLscEnvelope_of_lowerSemicontinuous hlsc le_rfl (Lp.const 1 unitLebesgue 0)
  have hcon : braidesConstraint (Lp.const 1 unitLebesgue 0) (-1 / 2) := by
    rw [braidesConstraint_iff, essInfEReal_const, essSupEReal_const]
    norm_num
  have hchar : braidesCharacFormula (Lp.const 1 unitLebesgue 0) ≤ ((1 / 2 : ℝ) : EReal) := by
    refine (braidesCharacFormula_le_of_braidesConstraint hcon).trans_eq ?_
    rw [integral_lpConst]
    norm_num
  rw [braidesEnergy_lpConst, weakLscEnvelope_braidesEnergy_eq] at hle
  have hbad : (1 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := hle.trans hchar
  rw [← EReal.coe_one, EReal.coe_le_coe_iff] at hbad
  norm_num at hbad

/-- For every constant function `Lp.const 1 unitLebesgue c`, there exists a sequence oscillating
between `c - 1 / 2` and `c + 1 / 2` that converges weakly to `c` and achieves energy `1 / 2`. -/
theorem exists_recoverySeq_osc_of_lpConst (c : ℝ) :
    ∃ v : ℕ → Lp ℝ 1 unitLebesgue,
      Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (Lp.const 1 unitLebesgue c))) ∧
      (∀ n, ∀ᵐ x ∂unitLebesgue, v n x = c - 1 / 2 ∨ v n x = c + 1 / 2) ∧
      Tendsto (fun n ↦ braidesEnergy (v n)) atTop (𝓝 ((1 / 2 : ℝ) : EReal)) := by
  have hz : braidesConstraint (Lp.const 1 unitLebesgue c) (c - 1 / 2) := by
    rw [braidesConstraint_iff, essInfEReal_const, essSupEReal_const, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff]
    constructor <;> linarith
  refine ⟨recoveryLp 1 (Lp.const 1 unitLebesgue c) (c - 1 / 2),
    tendsto_toWeakSpace_recoveryLp_one hz, fun n ↦ ?_, ?_⟩
  · refine (coeFn_recoveryLp 1 (Lp.const 1 unitLebesgue c) (c - 1 / 2) n).mono fun x hx ↦ ?_
    rw [hx]
    simpa only [show c - 1 / 2 + 1 = c + 1 / 2 by ring] using
      recoveryFun_eq_pair hz n x
  · have hconst (n : ℕ) : braidesEnergy (recoveryLp 1 (Lp.const 1 unitLebesgue c) (c - 1 / 2) n) =
        ((1 / 2 : ℝ) : EReal) := by
      rw [braidesEnergy_recoveryLp hz n, integral_lpConst]
      congr 1; ring
    simp_rw [hconst]
    exact tendsto_const_nhds

/-- If `u` takes only two values `z` and `z + 1` on sets of positive measure, then `u` is its own
recovery sequence: `weakLscEnvelope braidesEnergy u = braidesEnergy u`. -/
theorem weakLscEnvelope_braidesEnergy_eq_self_of_ae_mem_pair
    {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (hz : ∀ᵐ x ∂unitLebesgue, u x = z ∨ u x = z + 1)
    (hz0 : 0 < unitLebesgue {x | u x = z})
    (hz1 : 0 < unitLebesgue {x | u x = z + 1}) :
    weakLscEnvelope braidesEnergy u = braidesEnergy u := by
  have hinf_ge : (z : EReal) ≤ essInfEReal u :=
    le_essInfEReal_of_ae_le (hz.mono fun x hx ↦ by
      rw [EReal.coe_le_coe_iff]
      rcases hx with h | h <;> linarith)
  have hinf_le : essInfEReal u ≤ (z : EReal) := by
    obtain ⟨x, hx0, hx_le⟩ := exists_mem_of_unitLebesgue_pos_ae hz0 (ae_essInfEReal_le u)
    have hux : u x = z := hx0
    rwa [hux] at hx_le
  have hsup_le : essSupEReal u ≤ ((z + 1 : ℝ) : EReal) :=
    essSupEReal_le_of_ae_le (hz.mono fun x hx ↦ by
      rw [EReal.coe_le_coe_iff]
      rcases hx with h | h <;> linarith)
  have hsup_ge : ((z + 1 : ℝ) : EReal) ≤ essSupEReal u := by
    obtain ⟨x, hx1, hx_ge⟩ := exists_mem_of_unitLebesgue_pos_ae hz1 (ae_le_essSupEReal u)
    have hux : u x = z + 1 := hx1
    rwa [hux] at hx_ge
  have hset : {w : ℝ | braidesConstraint u w} = {z} := by
    ext w
    simp only [Set.mem_ofPred_eq, braidesConstraint_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hw1 : w ≤ z := EReal.coe_le_coe_iff.mp (h1.trans hinf_le)
      have hw2 : z + 1 ≤ w + 1 := EReal.coe_le_coe_iff.mp (hsup_ge.trans h2)
      linarith
    · rintro rfl
      exact ⟨hinf_ge, hsup_le⟩
  rw [weakLscEnvelope_braidesEnergy_eq, braidesCharacFormula_def, hset, Set.image_singleton,
    sInf_singleton, (braidesEnergy_eq_of_ae_mem_pair hz).2]

end Papers.arxiv_2212_11200

end

end
