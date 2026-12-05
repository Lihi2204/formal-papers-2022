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

public import Papers.arxiv_2212_11200.ApproxCompactness

import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Two-value partition and characterization lower bound for coercive approximations

This module establishes the three-way domain partition lemma and derives the asymptotic lower bound
`braidesCharacFormula u ≤ r` whenever `weakLscEnvelope (doubleIntegral (f n)) u < r` for all `n`
along a monotone, lower-semicontinuous, superlinearly coercive approximating sequence `f n`.

## Main declarations

* `braidesCharacFormula_le_of_forall_weakLscEnvelope_lt`: shows `braidesCharacFormula u ≤ r` from
  uniform strict upper bounds on the approximating envelopes.

## Source correspondence

* `main.tex` (`arXiv:2212.11200`), lines 70 and 196–200.

## Formalization Notes

None (see `MonotoneTruncation.lean` and `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Private two-value partition and set-integral helpers -/

private lemma exists_partition_of_doubleIntegral_lt {g : ℝ → ℝ≥0∞} {w : Lp ℝ 1 unitLebesgue}
    {ε₁ δ₁ δ M r : ℝ} (hε₁1 : ε₁ < 1) (hδ : 0 < δ) (h2δ : 2 * δ < δ₁)
    (hδ8 : δ ≤ 1 / 8) (hM : 0 < M) (hr : 0 < r)
    (hg_near : ∀ z : ℝ, |z| < δ₁ → ENNReal.ofReal (1 - ε₁) ≤ g z)
    (hg_away : ∀ z : ℝ, δ ≤ |z| → δ ≤ |z - 1| → δ ≤ |z + 1| → ENNReal.ofReal M ≤ g z)
    (hw_le : doubleIntegral g w ≤ (r : EReal)) :
    ∃ (z' : ℝ) (P Q B : Set ℝ),
      MeasurableSet P ∧ MeasurableSet Q ∧ MeasurableSet B ∧
      Disjoint P Q ∧ Disjoint P B ∧ Disjoint Q B ∧ P ∪ Q ∪ B = Set.univ ∧
      unitLebesgue.real B ≤ 2 * r / M + Real.sqrt (r / M) ∧
      (∀ᵐ x ∂unitLebesgue, (x ∈ P → |w x - z'| < δ) ∧ (x ∈ Q → |w x - (z' + 1)| < δ)) ∧
      (1 - ε₁) * (unitLebesgue.real P ^ 2 + unitLebesgue.real Q ^ 2) ≤ r := by
  let w' : ℝ → ℝ := (Lp.aestronglyMeasurable w).mk w
  have hw' : ⇑w =ᵐ[unitLebesgue] w' := (Lp.aestronglyMeasurable w).ae_eq_mk
  have hw'_meas : Measurable w' := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
  have hdiff_meas : Measurable (fun p : ℝ × ℝ ↦ w' p.1 - w' p.2) :=
    (hw'_meas.comp measurable_fst).sub (hw'_meas.comp measurable_snd)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ |
    δ ≤ |w' p.1 - w' p.2| ∧ δ ≤ |w' p.1 - w' p.2 - 1| ∧ δ ≤ |w' p.1 - w' p.2 + 1|}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hdiff_meas)).inter
      ((measurableSet_le measurable_const
          (continuous_abs.measurable.comp (hdiff_meas.sub measurable_const))).inter
        (measurableSet_le measurable_const
          (continuous_abs.measurable.comp (hdiff_meas.add measurable_const))))
  have hlin_w' : ∫⁻ p : ℝ × ℝ, g (w' p.1 - w' p.2) ∂(unitLebesgue.prod unitLebesgue) ≤
      ENNReal.ofReal r := by
    have hae : (fun p : ℝ × ℝ ↦ g (w' p.1 - w' p.2))
        =ᵐ[unitLebesgue.prod unitLebesgue] fun p ↦ g (w p.1 - w p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw',
        Measure.quasiMeasurePreserving_snd.ae hw'] with p hp1 hp2
      rw [hp1, hp2]
    rw [lintegral_congr_ae hae]
    have hw_coe : ((∫⁻ p : ℝ × ℝ, g (w p.1 - w p.2) ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) :
        EReal) ≤ ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
      rw [← doubleIntegral_eq_coe_lintegral, EReal.coe_ennreal_ofReal, max_eq_left hr.le]
      exact hw_le
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hw_coe
  have hprod_S : (unitLebesgue.prod unitLebesgue) S ≤ ENNReal.ofReal (r / M) := by
    have hmul_le : ENNReal.ofReal M * (unitLebesgue.prod unitLebesgue) S ≤ ENNReal.ofReal r := by
      calc ENNReal.ofReal M * (unitLebesgue.prod unitLebesgue) S
        _ = ∫⁻ _ in S, ENNReal.ofReal M ∂(unitLebesgue.prod unitLebesgue) :=
            (setLIntegral_const S (ENNReal.ofReal M)).symm
        _ ≤ ∫⁻ p in S, g (w' p.1 - w' p.2) ∂(unitLebesgue.prod unitLebesgue) :=
            lintegral_mono_ae ((ae_restrict_mem hS_meas).mono fun p hp ↦
              hg_away _ hp.1 hp.2.1 hp.2.2)
        _ ≤ ∫⁻ p : ℝ × ℝ, g (w' p.1 - w' p.2) ∂(unitLebesgue.prod unitLebesgue) :=
            setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal r := hlin_w'
    have hM_ne_zero : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
    calc (unitLebesgue.prod unitLebesgue) S
      _ = (ENNReal.ofReal M)⁻¹ * (ENNReal.ofReal M * (unitLebesgue.prod unitLebesgue) S) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hM_ne_zero ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal r := mul_le_mul_right hmul_le _
      _ = ENNReal.ofReal r / ENNReal.ofReal M := by rw [mul_comm, ← div_eq_mul_inv]
      _ = ENNReal.ofReal (r / M) := (ENNReal.ofReal_div_of_pos hM).symm
  have hex_y : ∃ y₀ : ℝ, unitLebesgue ((fun x ↦ (x, y₀)) ⁻¹' S) ≤ ENNReal.ofReal (2 * (r / M)) := by
    by_contra! hgt
    have hfub : (unitLebesgue.prod unitLebesgue) S =
        ∫⁻ y : ℝ, unitLebesgue ((fun x ↦ (x, y)) ⁻¹' S) ∂unitLebesgue :=
      Measure.prod_apply_symm hS_meas
    have hbad : ENNReal.ofReal (2 * (r / M)) ≤ ENNReal.ofReal (r / M) := by
      calc ENNReal.ofReal (2 * (r / M))
        _ = ∫⁻ _ : ℝ, ENNReal.ofReal (2 * (r / M)) ∂unitLebesgue := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ y : ℝ, unitLebesgue ((fun x ↦ (x, y)) ⁻¹' S) ∂unitLebesgue :=
            lintegral_mono fun y ↦ (hgt y).le
        _ = (unitLebesgue.prod unitLebesgue) S := hfub.symm
        _ ≤ ENNReal.ofReal (r / M) := hprod_S
    rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg hr.le hM.le)] at hbad
    have hrM : 0 < r / M := div_pos hr hM
    linarith
  obtain ⟨y₀, hy₀⟩ := hex_y
  let z₀ : ℝ := w' y₀
  let E : Set ℝ := (fun x ↦ (x, y₀)) ⁻¹' S
  have hE_meas : MeasurableSet E := hS_meas.preimage (measurable_id.prodMk measurable_const)
  let A0 : Set ℝ := {x : ℝ | |w' x - z₀| < δ}
  let A1 : Set ℝ := {x : ℝ | |w' x - (z₀ + 1)| < δ}
  let An1 : Set ℝ := {x : ℝ | |w' x - (z₀ - 1)| < δ}
  have hA0_meas : MeasurableSet A0 :=
    measurableSet_lt (continuous_abs.measurable.comp (hw'_meas.sub measurable_const))
      measurable_const
  have hA1_meas : MeasurableSet A1 :=
    measurableSet_lt (continuous_abs.measurable.comp (hw'_meas.sub measurable_const))
      measurable_const
  have hAn1_meas : MeasurableSet An1 :=
    measurableSet_lt (continuous_abs.measurable.comp (hw'_meas.sub measurable_const))
      measurable_const
  have hdisj01 : Disjoint A0 A1 := Set.disjoint_left.mpr fun x h0 h1 ↦ by
    have h0' := abs_lt.mp (show |w' x - z₀| < δ from h0)
    have h1' := abs_lt.mp (show |w' x - (z₀ + 1)| < δ from h1)
    linarith
  have hdisj0n1 : Disjoint A0 An1 := Set.disjoint_left.mpr fun x h0 hn1 ↦ by
    have h0' := abs_lt.mp (show |w' x - z₀| < δ from h0)
    have hn1' := abs_lt.mp (show |w' x - (z₀ - 1)| < δ from hn1)
    linarith
  have hdisj1n1 : Disjoint A1 An1 := Set.disjoint_left.mpr fun x h1 hn1 ↦ by
    have h1' := abs_lt.mp (show |w' x - (z₀ + 1)| < δ from h1)
    have hn1' := abs_lt.mp (show |w' x - (z₀ - 1)| < δ from hn1)
    linarith
  have hcompl_sub : (A0 ∪ A1 ∪ An1)ᶜ ⊆ E := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, A0, A1, An1]
      at hx
    exact ⟨hx.1.1, by simpa only [sub_sub] using hx.1.2,
      by convert hx.2 using 2; dsimp only [z₀]; ring⟩
  have hprod_sub : A1 ×ˢ An1 ⊆ S := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' := abs_lt.mp (show |w' x - (z₀ + 1)| < δ from hx)
    have hy' := abs_lt.mp (show |w' y - (z₀ - 1)| < δ from hy)
    refine ⟨?_, ?_, ?_⟩ <;> rw [le_abs]
    · left; linarith
    · left; linarith
    · left; linarith
  have hprod_le : unitLebesgue A1 * unitLebesgue An1 ≤ ENNReal.ofReal (r / M) := by
    rw [← Measure.prod_prod]
    exact (measure_mono hprod_sub).trans hprod_S
  have hreal_prod_le : unitLebesgue.real A1 * unitLebesgue.real An1 ≤ r / M := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hr.le hM.le) hprod_le
  have hmin_sqrt : min (unitLebesgue.real A1) (unitLebesgue.real An1) ≤ Real.sqrt (r / M) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hm_nn : 0 ≤ min (unitLebesgue.real A1) (unitLebesgue.real An1) :=
      le_min measureReal_nonneg measureReal_nonneg
    calc min (unitLebesgue.real A1) (unitLebesgue.real An1) ^ 2
      _ = min (unitLebesgue.real A1) (unitLebesgue.real An1) *
            min (unitLebesgue.real A1) (unitLebesgue.real An1) := sq _
      _ ≤ unitLebesgue.real A1 * unitLebesgue.real An1 :=
          mul_le_mul (min_le_left _ _) (min_le_right _ _) hm_nn measureReal_nonneg
      _ ≤ r / M := hreal_prod_le
  have hE_real : unitLebesgue.real E ≤ 2 * r / M := by
    rw [measureReal_def, show 2 * r / M = 2 * (r / M) by ring]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hy₀
  have hfinish : ∀ (z' : ℝ) (P Q : Set ℝ), MeasurableSet P → MeasurableSet Q → Disjoint P Q →
      (P ∪ Q)ᶜ ⊆ E ∪ (if z' = z₀ then An1 else A1) →
      unitLebesgue.real (if z' = z₀ then An1 else A1) ≤ Real.sqrt (r / M) →
      (∀ x ∈ P, |w' x - z'| < δ) → (∀ x ∈ Q, |w' x - (z' + 1)| < δ) →
      ∃ (z' : ℝ) (P Q B : Set ℝ),
        MeasurableSet P ∧ MeasurableSet Q ∧ MeasurableSet B ∧
        Disjoint P Q ∧ Disjoint P B ∧ Disjoint Q B ∧ P ∪ Q ∪ B = Set.univ ∧
        unitLebesgue.real B ≤ 2 * r / M + Real.sqrt (r / M) ∧
        (∀ᵐ x ∂unitLebesgue, (x ∈ P → |w x - z'| < δ) ∧ (x ∈ Q → |w x - (z' + 1)| < δ)) ∧
        (1 - ε₁) * (unitLebesgue.real P ^ 2 + unitLebesgue.real Q ^ 2) ≤ r := by
    intro z' P Q hP hQ hPQ hB_sub hdrop_le hP_bd hQ_bd
    let B : Set ℝ := (P ∪ Q)ᶜ
    have hB : MeasurableSet B := (hP.union hQ).compl
    have hPB : Disjoint P B := Set.disjoint_left.mpr fun _ hx hnx ↦ hnx (Or.inl hx)
    have hQB : Disjoint Q B := Set.disjoint_left.mpr fun _ hx hnx ↦ hnx (Or.inr hx)
    have huniv : P ∪ Q ∪ B = Set.univ := Set.union_compl_self (P ∪ Q)
    have hB_real : unitLebesgue.real B ≤ 2 * r / M + Real.sqrt (r / M) := by
      have hmeas_drop : MeasurableSet (if z' = z₀ then An1 else A1) := by
        split_ifs <;> assumption
      calc unitLebesgue.real B
        _ ≤ unitLebesgue.real (E ∪ (if z' = z₀ then An1 else A1)) :=
            measureReal_mono hB_sub
        _ ≤ unitLebesgue.real E + unitLebesgue.real (if z' = z₀ then An1 else A1) :=
            measureReal_union_le E _
        _ ≤ 2 * r / M + Real.sqrt (r / M) := add_le_add hE_real hdrop_le
    have hae_w : ∀ᵐ x ∂unitLebesgue,
        (x ∈ P → |w x - z'| < δ) ∧ (x ∈ Q → |w x - (z' + 1)| < δ) := by
      filter_upwards [hw'] with x hwx
      rw [hwx]
      exact ⟨fun hxP ↦ hP_bd x hxP, fun hxQ ↦ hQ_bd x hxQ⟩
    have hnear_prod : ∀ p ∈ (P ×ˢ P) ∪ (Q ×ˢ Q),
        ENNReal.ofReal (1 - ε₁) ≤ g (w' p.1 - w' p.2) := by
      rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · refine hg_near _ ?_
        have hx' := abs_lt.mp (hP_bd x hx)
        have hy' := abs_lt.mp (hP_bd y hy)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · refine hg_near _ ?_
        have hx' := abs_lt.mp (hQ_bd x hx)
        have hy' := abs_lt.mp (hQ_bd y hy)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdisj_prod : Disjoint (P ×ˢ P) (Q ×ˢ Q) :=
      Set.disjoint_left.mpr fun _ hpP hpQ ↦ Set.disjoint_left.mp hPQ hpP.1 hpQ.1
    have hPP_meas : MeasurableSet (P ×ˢ P) := hP.prod hP
    have hQQ_meas : MeasurableSet (Q ×ˢ Q) := hQ.prod hQ
    have hmul_le : ENNReal.ofReal (1 - ε₁) *
        (unitLebesgue P * unitLebesgue P + unitLebesgue Q * unitLebesgue Q) ≤ ENNReal.ofReal r := by
      calc ENNReal.ofReal (1 - ε₁) *
            (unitLebesgue P * unitLebesgue P + unitLebesgue Q * unitLebesgue Q)
        _ = ENNReal.ofReal (1 - ε₁) *
              (unitLebesgue.prod unitLebesgue) ((P ×ˢ P) ∪ (Q ×ˢ Q)) := by
            rw [measure_union hdisj_prod hQQ_meas, Measure.prod_prod, Measure.prod_prod]
        _ = ∫⁻ _ in (P ×ˢ P) ∪ (Q ×ˢ Q), ENNReal.ofReal (1 - ε₁)
              ∂(unitLebesgue.prod unitLebesgue) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ p in (P ×ˢ P) ∪ (Q ×ˢ Q), g (w' p.1 - w' p.2)
              ∂(unitLebesgue.prod unitLebesgue) :=
            lintegral_mono_ae ((ae_restrict_mem (hPP_meas.union hQQ_meas)).mono hnear_prod)
        _ ≤ ∫⁻ p : ℝ × ℝ, g (w' p.1 - w' p.2) ∂(unitLebesgue.prod unitLebesgue) :=
            setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal r := hlin_w'
    have hsq_le : (1 - ε₁) * (unitLebesgue.real P ^ 2 + unitLebesgue.real Q ^ 2) ≤ r := by
      have hP_ne : unitLebesgue P ≠ ⊤ := measure_ne_top _ _
      have hQ_ne : unitLebesgue Q ≠ ⊤ := measure_ne_top _ _
      have hPP_ne : unitLebesgue P * unitLebesgue P ≠ ⊤ := ENNReal.mul_ne_top hP_ne hP_ne
      have hQQ_ne : unitLebesgue Q * unitLebesgue Q ≠ ⊤ := ENNReal.mul_ne_top hQ_ne hQ_ne
      have htoReal := ENNReal.toReal_le_of_le_ofReal hr.le hmul_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_add hPP_ne hQQ_ne, ENNReal.toReal_mul, ENNReal.toReal_mul] at htoReal
      simpa only [measureReal_def, sq] using htoReal
    exact ⟨z', P, Q, B, hP, hQ, hB, hPQ, hPB, hQB, huniv, hB_real, hae_w, hsq_le⟩
  rcases le_or_gt (unitLebesgue.real An1) (unitLebesgue.real A1) with hle | hgt
  · refine hfinish z₀ A0 A1 hA0_meas hA1_meas hdisj01 ?_ ?_ (fun _ h ↦ h) (fun _ h ↦ h)
    · intro x hx
      by_cases hxE : x ∈ E
      · exact Or.inl hxE
      · right
        rw [ite_eq_left rfl]
        have hmem := not_not.mp fun hnot ↦ hxE (hcompl_sub hnot)
        rcases hmem with (h0 | h1) | hn1
        · exact False.elim (hx (Or.inl h0))
        · exact False.elim (hx (Or.inr h1))
        · exact hn1
    · rw [ite_eq_left rfl]
      exact (min_eq_right hle ▸ hmin_sqrt)
  · have hne : z₀ - 1 ≠ z₀ := by linarith
    refine hfinish (z₀ - 1) An1 A0 hAn1_meas hA0_meas hdisj0n1.symm ?_ ?_
      (fun _ h ↦ h) (fun x h ↦ by
        simpa only [sub_add_cancel] using (show |w' x - z₀| < δ from h))
    · intro x hx
      by_cases hxE : x ∈ E
      · exact Or.inl hxE
      · right
        rw [ite_eq_right hne]
        have hmem := not_not.mp fun hnot ↦ hxE (hcompl_sub hnot)
        rcases hmem with (h0 | h1) | hn1
        · exact False.elim (hx (Or.inr h0))
        · exact h1
        · exact False.elim (hx (Or.inl hn1))
    · rw [ite_eq_right hne]
      exact (min_eq_left hgt.le ▸ hmin_sqrt)

private lemma setIntegral_bounds_of_ae_abs_sub_lt {w : Lp ℝ 1 unitLebesgue}
    {T : Set ℝ} (hT : MeasurableSet T) {c δ : ℝ}
    (hae : ∀ᵐ x ∂unitLebesgue, x ∈ T → |w x - c| < δ) :
    (c - δ) * unitLebesgue.real T ≤ ∫ x in T, w x ∂unitLebesgue ∧
      ∫ x in T, w x ∂unitLebesgue ≤ (c + δ) * unitLebesgue.real T := by
  have hw_int : IntegrableOn (fun x ↦ w x) T unitLebesgue := (L1.integrable_coeFn w).integrableOn
  have hae_res : ∀ᵐ x ∂unitLebesgue.restrict T, c - δ ≤ w x ∧ w x ≤ c + δ := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hT] with x hx hxT
    have hlt := abs_lt.mp (hx hxT)
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · calc (c - δ) * unitLebesgue.real T
      _ = ∫ _ in T, (c - δ) ∂unitLebesgue := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in T, w x ∂unitLebesgue :=
          setIntegral_mono_ae_restrict integrableOn_const hw_int (hae_res.mono fun _ h ↦ h.1)
  · calc ∫ x in T, w x ∂unitLebesgue
      _ ≤ ∫ _ in T, (c + δ) ∂unitLebesgue :=
          setIntegral_mono_ae_restrict hw_int integrableOn_const (hae_res.mono fun _ h ↦ h.2)
      _ = (c + δ) * unitLebesgue.real T := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-! ### Asymptotic characterization bound along approximating sequences -/

/-- If `weakLscEnvelope (doubleIntegral (f n)) u < r` for every `n` where `f n ↑ braidesIntegrand`
pointwise with each `f n` lower semicontinuous and `f n₀` superlinearly coercive, then
`braidesCharacFormula u ≤ r`. -/
theorem braidesCharacFormula_le_of_forall_weakLscEnvelope_lt {f : ℕ → ℝ → ℝ≥0∞}
    (hf_mono : ∀ z, Monotone (fun n ↦ f n z))
    (hf_lim : ∀ z, Tendsto (fun n ↦ f n z) atTop (𝓝 (braidesIntegrand z)))
    (hf_lsc : ∀ n, LowerSemicontinuous (f n))
    {Φ : ℝ → ℝ} (hΦ : Tendsto (fun t ↦ Φ t / t) atTop atTop)
    {n₀ : ℕ} (hcoerc : ∀ z : ℝ, ENNReal.ofReal (Φ |z|) ≤ f n₀ z)
    (u : Lp ℝ 1 unitLebesgue) {r : ℝ}
    (hr : ∀ n : ℕ, weakLscEnvelope (doubleIntegral (f n)) u < (r : EReal)) :
    braidesCharacFormula u ≤ (r : EReal) := by
  obtain ⟨v, R_A, hr_pos, hRA_nn, hv_norm, hv_E, hv_weak, hv_ui⟩ :=
    exists_weak_subseq_of_forall_weakLscEnvelope_lt hf_mono (hf_lsc n₀) hΦ hcoerc u hr
  let εk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hεk_pos (k : ℕ) : 0 < εk k := by dsimp [εk]; positivity
  have hεk_lt1 (k : ℕ) : εk k < 1 := by
    dsimp [εk]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnear_ex (k : ℕ) :=
    eventually_ge_near_zero_of_tendsto_lsc hf_mono hf_lim hf_lsc (hεk_pos k)
  choose N₁ δ₁ hδ₁_pos hnear_bd using hnear_ex
  let δk : ℕ → ℝ := fun k ↦ min (δ₁ k / 3) (1 / ((k : ℝ) + 8))
  have hδk_pos (k : ℕ) : 0 < δk k := lt_min (div_pos (hδ₁_pos k) (by norm_num)) (by positivity)
  have h2δk_lt (k : ℕ) : 2 * δk k < δ₁ k := by
    have h1 : δk k ≤ δ₁ k / 3 := min_le_left _ _
    linarith [hδ₁_pos k]
  have hδk_le8 (k : ℕ) : δk k ≤ 1 / 8 := by
    refine (min_le_right _ _).trans (one_div_le_one_div_of_le (by norm_num) ?_)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let Mk : ℕ → ℝ := fun k ↦ max 1 (8 * r * ((k : ℝ) + 2) ^ 2)
  have hMk_pos (k : ℕ) : 0 < Mk k := lt_of_lt_of_le one_pos (le_max_left 1 _)
  have haway_ex (k : ℕ) := eventually_ge_away_of_tendsto_lsc_coercive hf_mono hf_lim hf_lsc hΦ
    hcoerc (M := Mk k) (hδk_pos k)
  choose N₂ _ haway_bd using haway_ex
  let j : ℕ → ℕ := Nat.rec (max (N₁ 0) (N₂ 0))
    (fun k prev ↦ max (prev + 1) (max (N₁ (k + 1)) (N₂ (k + 1))))
  have hj_strictMono : StrictMono j := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (j k)) (le_max_left (j k + 1) _)
  have hj_ge_N₁ (k : ℕ) : N₁ k ≤ j k := by
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact (le_max_left _ _).trans (le_max_right _ _)
  have hj_ge_N₂ (k : ℕ) : N₂ k ≤ j k := by
    cases k with
    | zero => exact le_max_right _ _
    | succ k => exact (le_max_right _ _).trans (le_max_right _ _)
  have hpart_ex (k : ℕ) := exists_partition_of_doubleIntegral_lt
    (hε₁1 := hεk_lt1 k) (hδ := hδk_pos k) (h2δ := h2δk_lt k) (hδ8 := hδk_le8 k)
    (hM := hMk_pos k) (hr := hr_pos)
    (fun z hz ↦ hnear_bd k (n₀ + j k) ((hj_ge_N₁ k).trans (Nat.le_add_left _ _)) z hz)
    (fun z h0 h1 hn1 ↦ haway_bd k (n₀ + j k) ((hj_ge_N₂ k).trans (Nat.le_add_left _ _)) z h0 h1 hn1)
    (hv_E (j k)).le
  choose z' P Q B hP_meas hQ_meas hB_meas hPQ hPB hQB hPQB hB_bd hae_w hsq_bd using hpart_ex
  have hb_rate (k : ℕ) :
      unitLebesgue.real (B k) ≤ 1 / (4 * ((k : ℝ) + 2) ^ 2) + 1 / (2 * ((k : ℝ) + 2)) := by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hM_ge : 8 * r * ((k : ℝ) + 2) ^ 2 ≤ Mk k := le_max_right 1 _
    have h1 : 2 * r / Mk k ≤ 1 / (4 * ((k : ℝ) + 2) ^ 2) := by
      rw [div_le_div_iff₀ (hMk_pos k) (by positivity)]
      nlinarith
    have h2 : Real.sqrt (r / Mk k) ≤ 1 / (2 * ((k : ℝ) + 2)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, one_pow, show (2 * ((k : ℝ) + 2)) ^ 2 = 4 * ((k : ℝ) + 2) ^ 2 by ring,
        div_le_div_iff₀ (hMk_pos k) (by positivity)]
      nlinarith
    exact (hB_bd k).trans (add_le_add h1 h2)
  have hb_half (k : ℕ) : unitLebesgue.real (B k) ≤ 5 / 16 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 / (4 * ((k : ℝ) + 2) ^ 2) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h2 : 1 / (2 * ((k : ℝ) + 2)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (hb_rate k).trans (by linarith)
  have hpqb_sum (k : ℕ) :
      unitLebesgue.real (P k) + unitLebesgue.real (Q k) + unitLebesgue.real (B k) = 1 := by
    rw [← measureReal_union (hPQ k) (hQ_meas k),
      ← measureReal_union ((hPB k).union_left (hQB k)) (hB_meas k), hPQB k, probReal_univ]
  have hpq_half (k : ℕ) : 1 / 2 ≤ unitLebesgue.real (P k) + unitLebesgue.real (Q k) := by
    linarith [hpqb_sum k, hb_half k]
  have hz'_bd (k : ℕ) : z' k ∈ Set.Icc (-(2 * R_A + 2)) (2 * R_A + 2) := by
    have hP_bd := setIntegral_bounds_of_ae_abs_sub_lt (hP_meas k)
      ((hae_w k).mono fun _ h hx ↦ h.1 hx)
    have hQ_bd := setIntegral_bounds_of_ae_abs_sub_lt (hQ_meas k)
      ((hae_w k).mono fun _ h hx ↦ h.2 hx)
    have hint_PQ : ∫ x in P k ∪ Q k, v (j k) x ∂unitLebesgue =
        ∫ x in P k, v (j k) x ∂unitLebesgue + ∫ x in Q k, v (j k) x ∂unitLebesgue :=
      setIntegral_union (hPQ k) (hQ_meas k) (L1.integrable_coeFn _).integrableOn
        (L1.integrable_coeFn _).integrableOn
    have habs_PQ : |∫ x in P k ∪ Q k, v (j k) x ∂unitLebesgue| ≤ R_A := by
      calc |∫ x in P k ∪ Q k, v (j k) x ∂unitLebesgue|
        _ = ‖∫ x in P k ∪ Q k, v (j k) x ∂unitLebesgue‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in P k ∪ Q k, ‖(v (j k) : ℝ → ℝ) x‖ ∂unitLebesgue :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖(v (j k) : ℝ → ℝ) x‖ ∂unitLebesgue :=
            setIntegral_le_integral (L1.integrable_coeFn _).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
        _ = ‖v (j k)‖ := (L1.norm_eq_integral_norm (v (j k))).symm
        _ ≤ R_A := hv_norm (j k)
    have hP_nn : 0 ≤ unitLebesgue.real (P k) := measureReal_nonneg
    have hQ_nn : 0 ≤ unitLebesgue.real (Q k) := measureReal_nonneg
    have hlo : (z' k - 1) * (unitLebesgue.real (P k) + unitLebesgue.real (Q k)) ≤
        ∫ x in P k ∪ Q k, v (j k) x ∂unitLebesgue := by
      have h1 : (z' k - 1) * unitLebesgue.real (P k) ≤ (z' k - δk k) * unitLebesgue.real (P k) :=
        mul_le_mul_of_nonneg_right (by linarith [hδk_le8 k]) hP_nn
      have h2 : (z' k - 1) * unitLebesgue.real (Q k) ≤
          (z' k + 1 - δk k) * unitLebesgue.real (Q k) :=
        mul_le_mul_of_nonneg_right (by linarith [hδk_le8 k]) hQ_nn
      linarith
    have hhi : ∫ x in P k ∪ Q k, v (j k) x ∂unitLebesgue ≤
        (z' k + 2) * (unitLebesgue.real (P k) + unitLebesgue.real (Q k)) := by
      have h1 : (z' k + δk k) * unitLebesgue.real (P k) ≤ (z' k + 2) * unitLebesgue.real (P k) :=
        mul_le_mul_of_nonneg_right (by linarith [hδk_le8 k]) hP_nn
      have h2 : (z' k + 1 + δk k) * unitLebesgue.real (Q k) ≤
          (z' k + 2) * unitLebesgue.real (Q k) :=
        mul_le_mul_of_nonneg_right (by linarith [hδk_le8 k]) hQ_nn
      linarith
    have habs_le := abs_le.mp habs_PQ
    have hpq_ge := hpq_half k
    constructor
    · by_contra! hlt
      have hneg : z' k + 2 < -2 * R_A := by linarith
      nlinarith
    · by_contra! hlt
      have hpos : 2 * R_A < z' k - 1 := by linarith
      nlinarith
  obtain ⟨z, -, φ₁, hφ₁_mono, hz_lim⟩ := isCompact_Icc.tendsto_subseq hz'_bd
  have hq_mem (m : ℕ) : unitLebesgue.real (Q (φ₁ m)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_mono (Set.subset_univ _) |>.trans_eq probReal_univ⟩
  obtain ⟨t, -, φ₂, hφ₂_mono, hq_lim⟩ := isCompact_Icc.tendsto_subseq hq_mem
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hz'_lim : Tendsto (fun m ↦ z' (ψ m)) atTop (𝓝 z) := hz_lim.comp hφ₂_mono.tendsto_atTop
  have hq_lim' : Tendsto (fun m ↦ unitLebesgue.real (Q (ψ m))) atTop (𝓝 t) := hq_lim
  have hb_lim : Tendsto (fun m ↦ unitLebesgue.real (B (ψ m))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / (4 * ((k : ℝ) + 2) ^ 2)) atTop (𝓝 0) := by
      have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))
      have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnat
      have hden : Tendsto (fun k : ℕ ↦ 4 * ((k : ℝ) + 2) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hpow
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
    have h2 : Tendsto (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 2))) atTop (𝓝 0) := by
      have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))
      have hden : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 2)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hnat
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
    have hsum := h1.add h2
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsum.comp hψ_mono.tendsto_atTop) (fun _ ↦ measureReal_nonneg) (fun m ↦ hb_rate (ψ m))
  have hp_lim : Tendsto (fun m ↦ unitLebesgue.real (P (ψ m))) atTop (𝓝 (1 - t)) := by
    have heq (m : ℕ) : unitLebesgue.real (P (ψ m)) =
        1 - unitLebesgue.real (B (ψ m)) - unitLebesgue.real (Q (ψ m)) := by
      linarith [hpqb_sum (ψ m)]
    simp_rw [heq]
    simpa only [sub_zero] using (tendsto_const_nhds.sub hb_lim).sub hq_lim'
  have hδ_lim : Tendsto (fun m ↦ δk (ψ m)) atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 8) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 8)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hinv.comp hψ_mono.tendsto_atTop) (fun m ↦ (hδk_pos (ψ m)).le)
      (fun m ↦ min_le_right _ _)
  have hε_lim : Tendsto (fun m ↦ εk (ψ m)) atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
    exact hinv.comp hψ_mono.tendsto_atTop
  have hv_B_lim : Tendsto (fun m ↦ ∫ x in B (ψ m), ‖(v (j (ψ m)) : ℝ → ℝ) x‖ ∂unitLebesgue)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hη_le⟩ := hv_ui (ε / 2) (half_pos hε)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hb_lim.eventually (Iio_mem_nhds hη))
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hb_lt : unitLebesgue (B (ψ m)) ≤ ENNReal.ofReal η := by
      have hmem : unitLebesgue.real (B (ψ m)) < η := hM₀ m hm
      rw [measureReal_def] at hmem
      have hne : unitLebesgue (B (ψ m)) ≠ ⊤ := measure_ne_top _ _
      exact (ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hmem.le)
    have hnorm_le := hη_le (j (ψ m)) (B (ψ m)) (hB_meas (ψ m)) hb_lt
    have hnn : 0 ≤ ∫ x in B (ψ m), ‖(v (j (ψ m)) : ℝ → ℝ) x‖ ∂unitLebesgue :=
      setIntegral_nonneg (hB_meas (ψ m)) fun _ _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  have hv_sub_weak : Tendsto (fun m ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v (j (ψ m))))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)) :=
    hv_weak.comp (hj_strictMono.comp hψ_mono).tendsto_atTop
  have hsq_lim : (1 - t) ^ 2 + t ^ 2 ≤ r := by
    have hlim_lhs : Tendsto (fun m ↦ (1 - εk (ψ m)) *
        (unitLebesgue.real (P (ψ m)) ^ 2 + unitLebesgue.real (Q (ψ m)) ^ 2))
        atTop (𝓝 ((1 - 0) * ((1 - t) ^ 2 + t ^ 2))) :=
      (tendsto_const_nhds.sub hε_lim).mul ((hp_lim.pow 2).add (hq_lim'.pow 2))
    rw [sub_zero, one_mul] at hlim_lhs
    exact le_of_tendsto hlim_lhs (Eventually.of_forall fun m ↦ hsq_bd (ψ m))
  have hint_u_eq : ∫ x, u x ∂unitLebesgue = z + t := by
    have hmean_lim := tendsto_integral_of_tendsto_toWeakSpace hv_sub_weak
    have happrox_lim : Tendsto (fun m ↦
        z' (ψ m) * unitLebesgue.real (P (ψ m)) +
          (z' (ψ m) + 1) * unitLebesgue.real (Q (ψ m))) atTop (𝓝 (z + t)) := by
      have hlim := (hz'_lim.mul hp_lim).add ((hz'_lim.add_const 1).mul hq_lim')
      simpa only [show z * (1 - t) + (z + 1) * t = z + t by ring] using hlim
    have hdiff_lim : Tendsto (fun m ↦
        ∫ x, v (j (ψ m)) x ∂unitLebesgue -
          (z' (ψ m) * unitLebesgue.real (P (ψ m)) +
            (z' (ψ m) + 1) * unitLebesgue.real (Q (ψ m)))) atTop (𝓝 0) := by
      have hbound_zero : Tendsto (fun m ↦
          2 * δk (ψ m) + ∫ x in B (ψ m), ‖(v (j (ψ m)) : ℝ → ℝ) x‖ ∂unitLebesgue)
          atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul hδ_lim).add hv_B_lim
      refine squeeze_zero_norm' (Eventually.of_forall fun m ↦ ?_) hbound_zero
      let k := ψ m
      have hv_int : Integrable (fun x ↦ v (j k) x) unitLebesgue := L1.integrable_coeFn _
      have huniv_int : ∫ x, v (j k) x ∂unitLebesgue =
          ∫ x in P k, v (j k) x ∂unitLebesgue + ∫ x in Q k, v (j k) x ∂unitLebesgue +
            ∫ x in B k, v (j k) x ∂unitLebesgue := by
        rw [← setIntegral_univ (f := fun x ↦ v (j k) x) (μ := unitLebesgue), ← hPQB k,
          setIntegral_union ((hPB k).union_left (hQB k)) (hB_meas k)
            hv_int.integrableOn hv_int.integrableOn,
          setIntegral_union (hPQ k) (hQ_meas k) hv_int.integrableOn hv_int.integrableOn]
      have hP_bd := setIntegral_bounds_of_ae_abs_sub_lt (hP_meas k)
        ((hae_w k).mono fun _ h hx ↦ h.1 hx)
      have hQ_bd := setIntegral_bounds_of_ae_abs_sub_lt (hQ_meas k)
        ((hae_w k).mono fun _ h hx ↦ h.2 hx)
      have hP_le1 : unitLebesgue.real (P k) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hQ_le1 : unitLebesgue.real (Q k) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hP_err : |∫ x in P k, v (j k) x ∂unitLebesgue - z' k * unitLebesgue.real (P k)| ≤
          δk k := by
        rw [abs_le]
        constructor <;> nlinarith [(hδk_pos k).le]
      have hQ_err : |∫ x in Q k, v (j k) x ∂unitLebesgue -
          (z' k + 1) * unitLebesgue.real (Q k)| ≤ δk k := by
        rw [abs_le]
        constructor <;> nlinarith [(hδk_pos k).le]
      have hB_err : |∫ x in B k, v (j k) x ∂unitLebesgue| ≤
          ∫ x in B k, ‖(v (j k) : ℝ → ℝ) x‖ ∂unitLebesgue := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      rw [Real.norm_eq_abs, huniv_int]
      have hid_eq : ∫ x in P k, v (j k) x ∂unitLebesgue +
            ∫ x in Q k, v (j k) x ∂unitLebesgue + ∫ x in B k, v (j k) x ∂unitLebesgue -
            (z' k * unitLebesgue.real (P k) + (z' k + 1) * unitLebesgue.real (Q k)) =
          (∫ x in P k, v (j k) x ∂unitLebesgue - z' k * unitLebesgue.real (P k)) +
            (∫ x in Q k, v (j k) x ∂unitLebesgue - (z' k + 1) * unitLebesgue.real (Q k)) +
            ∫ x in B k, v (j k) x ∂unitLebesgue := by ring
      rw [hid_eq]
      exact (abs_add_three _ _ _).trans (by linarith)
    have hmean_eq_lim : Tendsto (fun m ↦ ∫ x, v (j (ψ m)) x ∂unitLebesgue) atTop (𝓝 (z + t)) := by
      have hadd := hdiff_lim.add happrox_lim
      rw [zero_add] at hadd
      exact hadd.congr (fun m ↦ by ring)
    exact tendsto_nhds_unique hmean_lim hmean_eq_lim
  have hset_bounds (E : Set ℝ) (hE : MeasurableSet E) :
      z * unitLebesgue.real E ≤ ∫ x in E, u x ∂unitLebesgue ∧
        ∫ x in E, u x ∂unitLebesgue ≤ (z + 1) * unitLebesgue.real E := by
    have hE_lim : Tendsto (fun m ↦ ∫ x in E, v (j (ψ m)) x ∂unitLebesgue)
        atTop (𝓝 (∫ x in E, u x ∂unitLebesgue)) :=
      MeasureTheory.Lp.tendsto_setIntegral_of_tendsto_toWeakSpace hv_sub_weak E
    have hEPQ_real (m : ℕ) :
        unitLebesgue.real (E ∩ (P (ψ m) ∪ Q (ψ m))) =
          unitLebesgue.real E - unitLebesgue.real (E ∩ B (ψ m)) := by
      have hdisj : Disjoint (E ∩ (P (ψ m) ∪ Q (ψ m))) (E ∩ B (ψ m)) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦
          Set.disjoint_left.mp ((hPB (ψ m)).union_left (hQB (ψ m))) h1.2 h2.2
      have hunion : (E ∩ (P (ψ m) ∪ Q (ψ m))) ∪ (E ∩ B (ψ m)) = E := by
        rw [← Set.inter_union_distrib_left, hPQB (ψ m), Set.inter_univ]
      have heq := measureReal_union (μ := unitLebesgue) hdisj (hE.inter (hB_meas (ψ m)))
      rw [hunion] at heq
      linarith
    have hEB_lim : Tendsto (fun m ↦ unitLebesgue.real (E ∩ B (ψ m))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb_lim
        (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono Set.inter_subset_right)
    have hEPQ_lim : Tendsto (fun m ↦ unitLebesgue.real (E ∩ (P (ψ m) ∪ Q (ψ m))))
        atTop (𝓝 (unitLebesgue.real E)) := by
      simp_rw [hEPQ_real]
      simpa only [sub_zero] using tendsto_const_nhds.sub hEB_lim
    have hE_int_B_lim :
        Tendsto (fun m ↦ ∫ x in E ∩ B (ψ m), v (j (ψ m)) x ∂unitLebesgue) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun m ↦ ?_) hv_B_lim
      rw [Real.norm_eq_abs]
      calc |∫ x in E ∩ B (ψ m), v (j (ψ m)) x ∂unitLebesgue|
        _ = ‖∫ x in E ∩ B (ψ m), v (j (ψ m)) x ∂unitLebesgue‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in E ∩ B (ψ m), ‖(v (j (ψ m)) : ℝ → ℝ) x‖ ∂unitLebesgue :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in B (ψ m), ‖(v (j (ψ m)) : ℝ → ℝ) x‖ ∂unitLebesgue :=
            setIntegral_mono_set (L1.integrable_coeFn _).norm.integrableOn
              (Eventually.of_forall fun _ ↦ norm_nonneg _) Set.inter_subset_right.eventuallySubset
    have hEPQ_decomp (m : ℕ) :
        (z' (ψ m) - δk (ψ m)) * unitLebesgue.real (E ∩ (P (ψ m) ∪ Q (ψ m))) +
            ∫ x in E ∩ B (ψ m), v (j (ψ m)) x ∂unitLebesgue ≤
          ∫ x in E, v (j (ψ m)) x ∂unitLebesgue ∧
        ∫ x in E, v (j (ψ m)) x ∂unitLebesgue ≤
          (z' (ψ m) + 1 + δk (ψ m)) * unitLebesgue.real (E ∩ (P (ψ m) ∪ Q (ψ m))) +
            ∫ x in E ∩ B (ψ m), v (j (ψ m)) x ∂unitLebesgue := by
      let k := ψ m
      have hv_int : Integrable (fun x ↦ v (j k) x) unitLebesgue := L1.integrable_coeFn _
      have hEP : MeasurableSet (E ∩ P k) := hE.inter (hP_meas k)
      have hEQ : MeasurableSet (E ∩ Q k) := hE.inter (hQ_meas k)
      have hEB : MeasurableSet (E ∩ B k) := hE.inter (hB_meas k)
      have hdisj_PQ : Disjoint (E ∩ P k) (E ∩ Q k) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp (hPQ k) h1.2 h2.2
      have hdisj_PQB : Disjoint (E ∩ (P k ∪ Q k)) (E ∩ B k) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦
          Set.disjoint_left.mp ((hPB k).union_left (hQB k)) h1.2 h2.2
      have hunion_PQ : (E ∩ P k) ∪ (E ∩ Q k) = E ∩ (P k ∪ Q k) :=
        (Set.inter_union_distrib_left E (P k) (Q k)).symm
      have hunion_E : (E ∩ (P k ∪ Q k)) ∪ (E ∩ B k) = E := by
        rw [← Set.inter_union_distrib_left, hPQB k, Set.inter_univ]
      have hsplit : ∫ x in E, v (j k) x ∂unitLebesgue =
          ∫ x in E ∩ P k, v (j k) x ∂unitLebesgue +
            ∫ x in E ∩ Q k, v (j k) x ∂unitLebesgue +
            ∫ x in E ∩ B k, v (j k) x ∂unitLebesgue := by
        conv_lhs => rw [← hunion_E]
        rw [setIntegral_union hdisj_PQB hEB hv_int.integrableOn hv_int.integrableOn,
          ← hunion_PQ, setIntegral_union hdisj_PQ hEQ hv_int.integrableOn hv_int.integrableOn]
      have hm_split : unitLebesgue.real (E ∩ (P k ∪ Q k)) =
          unitLebesgue.real (E ∩ P k) + unitLebesgue.real (E ∩ Q k) := by
        rw [← hunion_PQ, measureReal_union hdisj_PQ hEQ]
      have hEP_bd := setIntegral_bounds_of_ae_abs_sub_lt hEP
        ((hae_w k).mono fun _ h hx ↦ h.1 hx.2)
      have hEQ_bd := setIntegral_bounds_of_ae_abs_sub_lt hEQ
        ((hae_w k).mono fun _ h hx ↦ h.2 hx.2)
      have h1 : (z' k - δk k) * unitLebesgue.real (E ∩ Q k) ≤
          (z' k + 1 - δk k) * unitLebesgue.real (E ∩ Q k) :=
        mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      have h2 : (z' k + δk k) * unitLebesgue.real (E ∩ P k) ≤
          (z' k + 1 + δk k) * unitLebesgue.real (E ∩ P k) :=
        mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      rw [hsplit, hm_split]
      exact ⟨by linarith, by linarith⟩
    have hlo_lim : Tendsto (fun m ↦
        (z' (ψ m) - δk (ψ m)) * unitLebesgue.real (E ∩ (P (ψ m) ∪ Q (ψ m))) +
          ∫ x in E ∩ B (ψ m), v (j (ψ m)) x ∂unitLebesgue)
        atTop (𝓝 (z * unitLebesgue.real E)) := by
      simpa only [sub_zero, add_zero] using ((hz'_lim.sub hδ_lim).mul hEPQ_lim).add hE_int_B_lim
    have hhi_lim : Tendsto (fun m ↦
        (z' (ψ m) + 1 + δk (ψ m)) * unitLebesgue.real (E ∩ (P (ψ m) ∪ Q (ψ m))) +
          ∫ x in E ∩ B (ψ m), v (j (ψ m)) x ∂unitLebesgue)
        atTop (𝓝 ((z + 1) * unitLebesgue.real E)) := by
      simpa only [add_zero] using
        (((hz'_lim.add_const 1).add hδ_lim).mul hEPQ_lim).add hE_int_B_lim
    exact ⟨le_of_tendsto_of_tendsto' hlo_lim hE_lim fun m ↦ (hEPQ_decomp m).1,
      le_of_tendsto_of_tendsto' hE_lim hhi_lim fun m ↦ (hEPQ_decomp m).2⟩
  have hcon_u : braidesConstraint u z := by
    let u' : ℝ → ℝ := (Lp.aestronglyMeasurable u).mk u
    have hu' : ⇑u =ᵐ[unitLebesgue] u' := (Lp.aestronglyMeasurable u).ae_eq_mk
    have hu'_meas : Measurable u' := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
    have hu'_int : Integrable u' unitLebesgue := (L1.integrable_coeFn u).congr hu'
    have hlo_ae : ∀ᵐ x ∂unitLebesgue, z ≤ u' x := by
      let E₁ : Set ℝ := {x : ℝ | u' x < z}
      have hE₁ : MeasurableSet E₁ := hu'_meas measurableSet_Iio
      have hle := (hset_bounds E₁ hE₁).1
      rw [integral_congr_ae (ae_restrict_of_ae hu')] at hle
      have hdiff_nn : ∀ᵐ x ∂unitLebesgue.restrict E₁, 0 ≤ z - u' x :=
        (ae_restrict_mem hE₁).mono fun _ hx ↦ sub_nonneg.mpr (le_of_lt hx)
      have hdiff_int : IntegrableOn (fun x ↦ z - u' x) E₁ unitLebesgue :=
        IntegrableOn.sub integrableOn_const hu'_int.integrableOn
      have hdiff_zero : ∫ x in E₁, (z - u' x) ∂unitLebesgue = 0 := by
        refine le_antisymm ?_ (integral_nonneg_of_ae hdiff_nn)
        rw [integral_sub integrableOn_const hu'_int.integrableOn, setIntegral_const, smul_eq_mul,
          mul_comm]
        linarith
      have hnull : unitLebesgue E₁ = 0 := by
        have hbot : ∀ᵐ x ∂unitLebesgue.restrict E₁, False := by
          filter_upwards [ae_restrict_mem hE₁,
            (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero] with x hx hzx
          rw [Pi.zero_apply] at hzx
          have hlt : u' x < z := hx
          linarith
        rw [ae_iff] at hbot
        simpa [Measure.restrict_apply_univ] using hbot
      rw [ae_iff]
      simpa only [not_le, E₁] using hnull
    have hhi_ae : ∀ᵐ x ∂unitLebesgue, u' x ≤ z + 1 := by
      let E₂ : Set ℝ := {x : ℝ | z + 1 < u' x}
      have hE₂ : MeasurableSet E₂ := hu'_meas measurableSet_Ioi
      have hle := (hset_bounds E₂ hE₂).2
      rw [integral_congr_ae (ae_restrict_of_ae hu')] at hle
      have hdiff_nn : ∀ᵐ x ∂unitLebesgue.restrict E₂, 0 ≤ u' x - (z + 1) :=
        (ae_restrict_mem hE₂).mono fun _ hx ↦ sub_nonneg.mpr (le_of_lt hx)
      have hdiff_int : IntegrableOn (fun x ↦ u' x - (z + 1)) E₂ unitLebesgue :=
        hu'_int.integrableOn.sub integrableOn_const
      have hdiff_zero : ∫ x in E₂, (u' x - (z + 1)) ∂unitLebesgue = 0 := by
        refine le_antisymm ?_ (integral_nonneg_of_ae hdiff_nn)
        rw [integral_sub hu'_int.integrableOn integrableOn_const, setIntegral_const, smul_eq_mul,
          mul_comm]
        linarith
      have hnull : unitLebesgue E₂ = 0 := by
        have hbot : ∀ᵐ x ∂unitLebesgue.restrict E₂, False := by
          filter_upwards [ae_restrict_mem hE₂,
            (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero] with x hx hzx
          rw [Pi.zero_apply] at hzx
          have hlt : z + 1 < u' x := hx
          linarith
        rw [ae_iff] at hbot
        simpa [Measure.restrict_apply_univ] using hbot
      rw [ae_iff]
      simpa only [not_le, E₂] using hnull
    refine braidesConstraint_iff_ae_mem_Icc.mpr ?_
    filter_upwards [hu', hlo_ae, hhi_ae] with x hux h1 h2
    rw [hux]
    exact ⟨h1, h2⟩
  refine (braidesCharacFormula_le_of_braidesConstraint hcon_u).trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [hint_u_eq]
  linarith [show (z + t - z) ^ 2 + (z + t - z - 1) ^ 2 = (1 - t) ^ 2 + t ^ 2 by ring]

end Papers.arxiv_2212_11200
end
end
