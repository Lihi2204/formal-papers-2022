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

public import Papers.arxiv_2212_11200.MonotoneTruncation

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak-$L^1$ compactness and uniform lower bounds for coercive approximations

This module establishes the Dunford–Pettis weak-$L^1$ sublevel compactness and uniform pointwise
lower bounds used to prove `tendsto_weakLscEnvelope_of_monotone_lsc_coercive` in
`Approximation.lean`, formalizing the finite-integrand approximation remark at lines 70 and
196–200 of `main.tex` (`arXiv:2212.11200`).

## Main declarations

* `exists_weak_subseq_of_forall_weakLscEnvelope_lt`: extracts a uniformly integrable, bounded,
  weakly convergent sequence from uniform upper bounds on `weakLscEnvelope (doubleIntegral (f n))`.
* `eventually_ge_near_zero_of_tendsto_lsc`: uniform lower bound near `0` from lower
  semicontinuity and monotone convergence `f n ↑ braidesIntegrand`.
* `eventually_ge_away_of_tendsto_lsc_coercive`: uniform coercive lower bound away from
  `{-1, 0, 1}`.

## Source correspondence

* `main.tex` (`arXiv:2212.11200`), lines 70 and 196–200.

## Formalization Notes

None (see `MonotoneTruncation.lean` and `README.md#formalization-notes` for why lower semicontinuity
and superlinear
coercivity are required).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Private Dunford–Pettis sublevel compactness helpers -/

private lemma exists_ofReal_le_add_mul_ofReal_phi {Φ : ℝ → ℝ}
    (hΦ : Tendsto (fun t ↦ Φ t / t) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, 0 < N ∧ ∀ t : ℝ,
      ENNReal.ofReal t ≤ ENNReal.ofReal N + ENNReal.ofReal δ * ENNReal.ofReal (Φ t) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hΦ.eventually_ge_atTop δ⁻¹).and (eventually_gt_atTop (0 : ℝ)))
  let N : ℝ := max N₀ 1
  refine ⟨N, by positivity, fun t ↦ ?_⟩
  rcases le_or_gt N t with hNt | htN
  · obtain ⟨h1, h2⟩ := hN₀ t ((le_max_left N₀ 1).trans hNt)
    have ht_le : t ≤ δ * Φ t := by
      rw [le_div_iff₀ h2] at h1
      rw [← inv_mul_le_iff₀ hδ]
      linarith
    calc
      ENNReal.ofReal t ≤ ENNReal.ofReal (δ * Φ t) := ENNReal.ofReal_le_ofReal ht_le
      _ = ENNReal.ofReal δ * ENNReal.ofReal (Φ t) := ENNReal.ofReal_mul hδ.le
      _ ≤ ENNReal.ofReal N + ENNReal.ofReal δ * ENNReal.ofReal (Φ t) := le_add_self
  · exact (ENNReal.ofReal_le_ofReal htN.le).trans le_self_add

private lemma lintegral_doubleIntegral_phi_le {f₀ : ℝ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    {v : Lp ℝ 1 unitLebesgue} (hv_E : doubleIntegral f₀ v ≤ (C : EReal)) :
    ∫⁻ p : ℝ × ℝ, f₀ (v p.1 - v p.2) ∂(unitLebesgue.prod unitLebesgue) ≤ ENNReal.ofReal C := by
  rw [doubleIntegral_eq_coe_lintegral] at hv_E
  have hcoe :
      ((∫⁻ p : ℝ × ℝ, f₀ (v p.1 - v p.2) ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal) ≤
        ((ENNReal.ofReal C : ℝ≥0∞) : EReal) := by
    rwa [EReal.coe_ennreal_ofReal, max_eq_left hC]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hcoe

private lemma setLIntegral_enorm_le_of_doubleIntegral_phi_of_bound {Φ : ℝ → ℝ} {f₀ : ℝ → ℝ≥0∞}
    (hf₀ : LowerSemicontinuous f₀)
    (hcoerc : ∀ z : ℝ, ENNReal.ofReal (Φ |z|) ≤ f₀ z)
    {N δ : ℝ}
    (hΦN : ∀ t : ℝ, ENNReal.ofReal t ≤ ENNReal.ofReal N + ENNReal.ofReal δ * ENNReal.ofReal (Φ t))
    {M₀ C : ℝ} (hC : 0 ≤ C)
    {v : Lp ℝ 1 unitLebesgue} (hv_int : |∫ x, v x ∂unitLebesgue| ≤ M₀)
    (hv_E : doubleIntegral f₀ v ≤ (C : EReal))
    (S : Set ℝ) :
    ∫⁻ x in S, ‖v x‖ₑ ∂unitLebesgue ≤
      (ENNReal.ofReal N + ENNReal.ofReal M₀) * unitLebesgue S +
        ENNReal.ofReal δ * ENNReal.ofReal C := by
  let v' : ℝ → ℝ := (Lp.aestronglyMeasurable v).mk v
  have hv' : ⇑v =ᵐ[unitLebesgue] v' := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hv'_meas : Measurable v' := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hv'_int : Integrable v' unitLebesgue := (L1.integrable_coeFn v).congr hv'
  have h1 : ∀ p : ℝ × ℝ, ‖v' p.1 - v' p.2‖ₑ ≤
      ENNReal.ofReal N + ENNReal.ofReal δ * f₀ (v' p.1 - v' p.2) := fun p ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact (hΦN |v' p.1 - v' p.2|).trans (add_le_add_right (mul_le_mul_right (hcoerc _) _) _)
  have h2 (x : ℝ) :
      |v' x| ≤ |v' x - ∫ y, v' y ∂unitLebesgue| + |∫ y, v' y ∂unitLebesgue| := by
    simpa [sub_add_cancel] using
      abs_add_le (v' x - ∫ y, v' y ∂unitLebesgue) (∫ y, v' y ∂unitLebesgue)
  have hmean_eq : ∫ y, v' y ∂unitLebesgue = ∫ y, v y ∂unitLebesgue :=
    (integral_congr_ae hv').symm
  have hmean_abs : ENNReal.ofReal |∫ y, v' y ∂unitLebesgue| ≤ ENNReal.ofReal M₀ := by
    rw [hmean_eq]
    exact ENNReal.ofReal_le_ofReal hv_int
  have h3 (x : ℝ) : |v' x - ∫ y, v' y ∂unitLebesgue| = |∫ y, (v' x - v' y) ∂unitLebesgue| := by
    congr 1
    rw [integral_sub (integrable_const _) hv'_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  have h4 (x : ℝ) : ‖v' x - ∫ y, v' y ∂unitLebesgue‖ₑ ≤
      ∫⁻ y, ‖v' x - v' y‖ₑ ∂unitLebesgue := by
    rw [Real.eNorm_eq_ofReal_abs, h3 x]
    have hnorm : |∫ y, (v' x - v' y) ∂unitLebesgue| ≤ ∫ y, |v' x - v' y| ∂unitLebesgue := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y ↦ v' x - v' y)
    have hint_diff : Integrable (fun y ↦ |v' x - v' y|) unitLebesgue :=
      ((integrable_const (v' x)).sub hv'_int).norm
    calc
      ENNReal.ofReal |∫ y, (v' x - v' y) ∂unitLebesgue|
        ≤ ENNReal.ofReal (∫ y, |v' x - v' y| ∂unitLebesgue) := ENNReal.ofReal_le_ofReal hnorm
      _ = ∫⁻ y, ENNReal.ofReal |v' x - v' y| ∂unitLebesgue := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_diff
            (ae_of_all _ fun _ ↦ abs_nonneg _)]
      _ = ∫⁻ y, ‖v' x - v' y‖ₑ ∂unitLebesgue := by
          simp_rw [Real.eNorm_eq_ofReal_abs]
  have h5 : ∀ x : ℝ, ‖v' x‖ₑ ≤
      (ENNReal.ofReal N + ENNReal.ofReal M₀) +
        ENNReal.ofReal δ * ∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue := by
    intro x
    have hle : ‖v' x‖ₑ ≤ ‖v' x - ∫ y, v' y ∂unitLebesgue‖ₑ + ENNReal.ofReal M₀ := by
      rw [Real.eNorm_eq_ofReal_abs]
      calc
        ENNReal.ofReal |v' x| ≤ ENNReal.ofReal
            (|v' x - ∫ y, v' y ∂unitLebesgue| + |∫ y, v' y ∂unitLebesgue|) :=
          ENNReal.ofReal_le_ofReal (h2 x)
        _ = ENNReal.ofReal |v' x - ∫ y, v' y ∂unitLebesgue| +
            ENNReal.ofReal |∫ y, v' y ∂unitLebesgue| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ ‖v' x - ∫ y, v' y ∂unitLebesgue‖ₑ + ENNReal.ofReal M₀ := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact add_le_add_right hmean_abs _
    have hlin_y : ∫⁻ y, ‖v' x - v' y‖ₑ ∂unitLebesgue ≤
        ENNReal.ofReal N + ENNReal.ofReal δ * ∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue := by
      calc
        ∫⁻ y, ‖v' x - v' y‖ₑ ∂unitLebesgue
          ≤ ∫⁻ y, (ENNReal.ofReal N + ENNReal.ofReal δ * f₀ (v' x - v' y)) ∂unitLebesgue :=
            lintegral_mono fun y ↦ h1 (x, y)
        _ = ∫⁻ _ : ℝ, ENNReal.ofReal N ∂unitLebesgue +
            ∫⁻ y, ENNReal.ofReal δ * f₀ (v' x - v' y) ∂unitLebesgue :=
            lintegral_add_left measurable_const _
        _ = ENNReal.ofReal N + ENNReal.ofReal δ * ∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue := by
            rw [lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      ‖v' x‖ₑ ≤ ‖v' x - ∫ y, v' y ∂unitLebesgue‖ₑ + ENNReal.ofReal M₀ := hle
      _ ≤ (∫⁻ y, ‖v' x - v' y‖ₑ ∂unitLebesgue) + ENNReal.ofReal M₀ := add_le_add_left (h4 x) _
      _ ≤ (ENNReal.ofReal N + ENNReal.ofReal δ * ∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue) +
            ENNReal.ofReal M₀ := add_le_add_left hlin_y _
      _ = (ENNReal.ofReal N + ENNReal.ofReal M₀) +
            ENNReal.ofReal δ * ∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue := by ring
  have hprod_le :
      ∫⁻ x in S, (∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue) ∂unitLebesgue ≤ ENNReal.ofReal C := by
    have hle_univ :
        ∫⁻ x in S, (∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue) ∂unitLebesgue ≤
          ∫⁻ x, (∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue) ∂unitLebesgue :=
      setLIntegral_le_lintegral S _
    have hprod_eq :
        ∫⁻ x, (∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue) ∂unitLebesgue =
          ∫⁻ p : ℝ × ℝ, f₀ (v p.1 - v p.2) ∂(unitLebesgue.prod unitLebesgue) := by
      have hae_prod : (fun p : ℝ × ℝ ↦ f₀ (v' p.1 - v' p.2))
          =ᵐ[unitLebesgue.prod unitLebesgue] fun p ↦ f₀ (v p.1 - v p.2) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv',
          Measure.quasiMeasurePreserving_snd.ae hv'] with p hp1 hp2
        rw [hp1, hp2]
      have hmeas_p : Measurable (fun p : ℝ × ℝ ↦ f₀ (v' p.1 - v' p.2)) :=
        hf₀.measurable.comp ((hv'_meas.comp measurable_fst).sub (hv'_meas.comp measurable_snd))
      rw [← lintegral_congr_ae hae_prod, lintegral_prod _ hmeas_p.aemeasurable]
    exact hle_univ.trans (hprod_eq ▸ lintegral_doubleIntegral_phi_le hC hv_E)
  have hS_congr : ∫⁻ x in S, ‖v x‖ₑ ∂unitLebesgue = ∫⁻ x in S, ‖v' x‖ₑ ∂unitLebesgue :=
    lintegral_congr_ae ((ae_restrict_of_ae hv').mono fun _ hx ↦ congrArg (‖·‖ₑ) hx)
  rw [hS_congr]
  calc
    ∫⁻ x in S, ‖v' x‖ₑ ∂unitLebesgue
      ≤ ∫⁻ x in S, ((ENNReal.ofReal N + ENNReal.ofReal M₀) +
          ENNReal.ofReal δ * ∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue) ∂unitLebesgue :=
        lintegral_mono fun x ↦ h5 x
    _ = (∫⁻ _ in S, (ENNReal.ofReal N + ENNReal.ofReal M₀) ∂unitLebesgue) +
          ∫⁻ x in S, ENNReal.ofReal δ * ∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue ∂unitLebesgue :=
        lintegral_add_left measurable_const _
    _ = (ENNReal.ofReal N + ENNReal.ofReal M₀) * unitLebesgue S +
          ENNReal.ofReal δ * ∫⁻ x in S, (∫⁻ y, f₀ (v' x - v' y) ∂unitLebesgue) ∂unitLebesgue := by
        rw [setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (ENNReal.ofReal N + ENNReal.ofReal M₀) * unitLebesgue S +
          ENNReal.ofReal δ * ENNReal.ofReal C :=
        add_le_add_right (mul_le_mul_right hprod_le _) _

private lemma isCompact_closure_toWeakSpace_sublevel_phi {Φ : ℝ → ℝ}
    (hΦ : Tendsto (fun t ↦ Φ t / t) atTop atTop) {f₀ : ℝ → ℝ≥0∞}
    (hf₀ : LowerSemicontinuous f₀)
    (hcoerc : ∀ z : ℝ, ENNReal.ofReal (Φ |z|) ≤ f₀ z)
    {M₀ C : ℝ} (hM₀ : 0 ≤ M₀) (hC : 0 ≤ C) :
    IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) ''
      {v : Lp ℝ 1 unitLebesgue | |∫ x, v x ∂unitLebesgue| ≤ M₀ ∧
        doubleIntegral f₀ v ≤ (C : EReal)})) := by
  let A : Set (Lp ℝ 1 unitLebesgue) :=
    {v : Lp ℝ 1 unitLebesgue | |∫ x, v x ∂unitLebesgue| ≤ M₀ ∧
      doubleIntegral f₀ v ≤ (C : EReal)}
  refine MeasureTheory.Lp.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_setIntegral_le.mpr
    ⟨?_, ?_⟩
  · obtain ⟨N₁, hN₁pos, hN₁_le⟩ := exists_ofReal_le_add_mul_ofReal_phi hΦ one_pos
    refine isBounded_iff_forall_norm_le.mpr ⟨N₁ + M₀ + C, fun v hv ↦ ?_⟩
    have hbound := setLIntegral_enorm_le_of_doubleIntegral_phi_of_bound hf₀ hcoerc
      hN₁_le hC hv.1 hv.2 Set.univ
    rw [Measure.restrict_univ, measure_univ, mul_one, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_add hN₁pos.le hM₀, ← ENNReal.ofReal_add (by positivity) hC] at hbound
    rw [MeasureTheory.Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using hbound)
  · intro ε hε
    let δ : ℝ := (ε / 2) / (C + 1)
    have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
    obtain ⟨N, hNpos, hN_le⟩ := exists_ofReal_le_add_mul_ofReal_phi hΦ hδ
    let R : ℝ := N + M₀
    have hRpos : 0 < R := by positivity
    refine ⟨(ε / 2) / R, div_pos (half_pos hε) hRpos, fun v hv S hS hSμ ↦ ?_⟩
    have hbound := setLIntegral_enorm_le_of_doubleIntegral_phi_of_bound hf₀ hcoerc
      hN_le hC hv.1 hv.2 S
    have hlin_int : ENNReal.ofReal (∫ x in S, ‖(v : ℝ → ℝ) x‖ ∂unitLebesgue) =
        ∫⁻ x in S, ‖(v : ℝ → ℝ) x‖ₑ ∂unitLebesgue :=
      ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn v).integrableOn
    have hterm1 : (ENNReal.ofReal N + ENNReal.ofReal M₀) * unitLebesgue S ≤
        ENNReal.ofReal (ε / 2) := by
      calc
        (ENNReal.ofReal N + ENNReal.ofReal M₀) * unitLebesgue S
          = ENNReal.ofReal R * unitLebesgue S := by rw [← ENNReal.ofReal_add hNpos.le hM₀]
        _ ≤ ENNReal.ofReal R * ENNReal.ofReal ((ε / 2) / R) := mul_le_mul_right hSμ _
        _ = ENNReal.ofReal (R * ((ε / 2) / R)) := (ENNReal.ofReal_mul hRpos.le).symm
        _ = ENNReal.ofReal (ε / 2) := by congr 1; field_simp [hRpos.ne']
    have hterm2 : ENNReal.ofReal δ * ENNReal.ofReal C ≤ ENNReal.ofReal (ε / 2) := by
      have hle : δ * C ≤ ε / 2 := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < C + 1)]
        nlinarith [half_pos hε]
      exact (ENNReal.ofReal_mul hδ.le).symm.trans_le (ENNReal.ofReal_le_ofReal hle)
    have htot : ENNReal.ofReal (∫ x in S, ‖(v : ℝ → ℝ) x‖ ∂unitLebesgue) ≤ ENNReal.ofReal ε := by
      calc
        ENNReal.ofReal (∫ x in S, ‖(v : ℝ → ℝ) x‖ ∂unitLebesgue)
          = ∫⁻ x in S, ‖(v : ℝ → ℝ) x‖ₑ ∂unitLebesgue := hlin_int
        _ ≤ (ENNReal.ofReal N + ENNReal.ofReal M₀) * unitLebesgue S +
              ENNReal.ofReal δ * ENNReal.ofReal C := hbound
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hterm1 hterm2
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
            ring_nf
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp htot

/-! ### Weak-$L^1$ subsequence extraction and uniform pointwise lower bounds -/

/-- From uniform upper bounds `weakLscEnvelope (doubleIntegral (f n)) u < r` under monotone
increase, lower semicontinuity of `f n₀`, and uniform superlinear coercivity `Φ ‖z‖ ≤ f n₀ z`,
extract a bounded, uniformly integrable sequence `v k` converging weakly in `L¹(0, 1)` to `u`
with `doubleIntegral (f (n₀ + k)) (v k) < r`. -/
theorem exists_weak_subseq_of_forall_weakLscEnvelope_lt {f : ℕ → ℝ → ℝ≥0∞}
    (hf_mono : ∀ z, Monotone (fun n ↦ f n z))
    {n₀ : ℕ} (hf₀ : LowerSemicontinuous (f n₀))
    {Φ : ℝ → ℝ} (hΦ : Tendsto (fun t ↦ Φ t / t) atTop atTop)
    (hcoerc : ∀ z : ℝ, ENNReal.ofReal (Φ |z|) ≤ f n₀ z)
    (u : Lp ℝ 1 unitLebesgue) {r : ℝ}
    (hr : ∀ n : ℕ, weakLscEnvelope (doubleIntegral (f n)) u < (r : EReal)) :
    ∃ (v : ℕ → Lp ℝ 1 unitLebesgue) (R_A : ℝ),
      0 < r ∧ 0 ≤ R_A ∧
      (∀ k, ‖v k‖ ≤ R_A) ∧
      (∀ k, doubleIntegral (f (n₀ + k)) (v k) < (r : EReal)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v k))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)) ∧
      (∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ k : ℕ, ∀ S : Set ℝ, MeasurableSet S →
        unitLebesgue S ≤ ENNReal.ofReal η →
          ∫ x in S, ‖(v k : ℝ → ℝ) x‖ ∂unitLebesgue ≤ ε) := by
  have hr_pos : 0 < r := by
    have h0 : (0 : EReal) ≤ weakLscEnvelope (doubleIntegral (f 0)) u :=
      le_weakLscEnvelope_of_lowerSemicontinuous lowerSemicontinuous_const
        (fun w ↦ doubleIntegral_nonneg _ w) u
    rw [← EReal.coe_zero] at h0
    exact EReal.coe_lt_coe_iff.mp (h0.trans_lt (hr 0))
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨φ, -, hφ_inj⟩ := TauCeti.exists_seq_dual_injOn_of_isSeparable ℝ
    (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance :
      TopologicalSpace.IsSeparable (Set.univ : Set (Lp ℝ 1 unitLebesgue)))
  let e := toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)
  let ψ₀ : StrongDual ℝ (Lp ℝ 1 unitLebesgue) :=
    Set.setIntegralLp (𝕜 := ℝ) Set.univ (measure_lt_top unitLebesgue _)
  have hψ₀_apply (w : Lp ℝ 1 unitLebesgue) : ψ₀ w = ∫ x, w x ∂unitLebesgue := by
    simp only [ψ₀, Set.setIntegralLp_apply, setIntegral_univ]
  let U : ℕ → Set (WeakSpace ℝ (Lp ℝ 1 unitLebesgue)) := fun j ↦
    {w | |ψ₀ (e.symm w) - ψ₀ u| < 1 ∧
      ∀ m ∈ Finset.range (j + 1), |φ m (e.symm w) - φ m u| < 1 / ((j : ℝ) + 1)}
  have heval_nhds (g : StrongDual ℝ (Lp ℝ 1 unitLebesgue)) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ w in 𝓝 (e u), |g (e.symm w) - g u| < ε := by
    have hid : Tendsto (fun w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue) ↦ e (e.symm w))
        (𝓝 (e u)) (𝓝 (e u)) := by
      simpa only [e, LinearEquiv.apply_symm_apply] using continuous_id'.continuousAt.tendsto
    have hg := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hid g
    simpa only [Real.dist_eq] using hg.eventually (Metric.ball_mem_nhds (g u) hε)
  have hU_nhds (j : ℕ) : U j ∈ 𝓝 (e u) :=
    (heval_nhds ψ₀ one_pos).and ((eventually_all_finset (Finset.range (j + 1))).mpr
      fun m _ ↦ heval_nhds (φ m) (by positivity))
  have hex_w (j : ℕ) : ∃ w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue),
      w ∈ U j ∧ doubleIntegral (f (n₀ + j)) (e.symm w) < (r : EReal) := by
    have hlt := hr (n₀ + j)
    rw [weakLscEnvelope_eq_iSup_nhds] at hlt
    have hiInf : ⨅ w ∈ U j, doubleIntegral (f (n₀ + j)) (e.symm w) < (r : EReal) :=
      (le_biSup (fun s ↦ ⨅ w ∈ s, doubleIntegral (f (n₀ + j)) (e.symm w))
        (hU_nhds j)).trans_lt hlt
    by_contra! hge
    exact hiInf.not_ge (le_iInf₂ fun w hw ↦ hge w hw)
  choose w₀ hw₀_mem hw₀_lt using hex_w
  let w : ℕ → Lp ℝ 1 unitLebesgue := fun j ↦ e.symm (w₀ j)
  let M₀ : ℝ := |∫ x, u x ∂unitLebesgue| + 1
  let A : Set (Lp ℝ 1 unitLebesgue) :=
    {v : Lp ℝ 1 unitLebesgue | |∫ x, v x ∂unitLebesgue| ≤ M₀ ∧
      doubleIntegral (f n₀) v ≤ (r : EReal)}
  have hw_mem (j : ℕ) : w j ∈ A := by
    refine ⟨?_, ?_⟩
    · have hmean : |∫ x, w j x ∂unitLebesgue - ∫ x, u x ∂unitLebesgue| < 1 := by
        simpa only [hψ₀_apply, w] using (hw₀_mem j).1
      have htri := abs_sub_abs_le_abs_sub (∫ x, w j x ∂unitLebesgue) (∫ x, u x ∂unitLebesgue)
      dsimp only [M₀]
      linarith
    · exact (doubleIntegral_mono (fun z ↦ hf_mono z (Nat.le_add_right n₀ j)) (w j)).trans
        (hw₀_lt j).le
  have hK : IsCompact (closure (e '' A)) :=
    isCompact_closure_toWeakSpace_sublevel_phi hΦ hf₀ hcoerc (by positivity) hr_pos.le
  obtain ⟨u', σ, hσ_mono, hw_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK hw_mem
  have hu'_eq : u' = u := by
    refine hφ_inj (Set.mem_univ u') (Set.mem_univ u) (funext fun m ↦ ?_)
    have hlim₁ : Tendsto (fun k ↦ φ m (w (σ k))) atTop (𝓝 (φ m u')) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim (φ m)
    have hlim₂ : Tendsto (fun k ↦ φ m (w (σ k))) atTop (𝓝 (φ m u)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK_inv⟩ := exists_nat_one_div_lt hε
      refine ⟨max K m, fun k hk ↦ ?_⟩
      have hkm : m ≤ k := (le_max_right K m).trans hk
      have hkσ : k ≤ σ k := hσ_mono.id_le k
      have hm_mem : m ∈ Finset.range (σ k + 1) := Finset.mem_range.mpr (by omega)
      have hbd := (hw₀_mem (σ k)).2 m hm_mem
      have hdiv : 1 / ((σ k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast Nat.add_le_add_right ((le_max_left K m).trans hk |>.trans hkσ) 1
      rw [Real.dist_eq]
      exact (hbd.trans_le hdiv).trans hK_inv
    exact tendsto_nhds_unique hlim₁ hlim₂
  rw [hu'_eq] at hw_lim
  obtain ⟨hA_bdd, hA_ui⟩ :=
    MeasureTheory.Lp.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_setIntegral_le.mp hK
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA_bdd
  let R_A : ℝ := max R 0
  refine ⟨fun k ↦ w (σ k), R_A, hr_pos, le_max_right R 0,
    fun k ↦ (hR _ (hw_mem (σ k))).trans (le_max_left R 0), fun k ↦ ?_, hw_lim,
    fun ε hε ↦ ?_⟩
  · have hle_k : n₀ + k ≤ n₀ + σ k := Nat.add_le_add_left (hσ_mono.id_le k) n₀
    exact (doubleIntegral_mono (fun z ↦ hf_mono z hle_k) (w (σ k))).trans_lt (hw₀_lt (σ k))
  · obtain ⟨η, hη, hη_le⟩ := hA_ui ε hε
    exact ⟨η, hη, fun k S hS hSμ ↦ hη_le _ (hw_mem (σ k)) S hS hSμ⟩

/-- Uniform lower bound `1 - ε ≤ f n z` near `z = 0` for `n ≥ N` under monotone convergence
`f n ↑ braidesIntegrand` and lower semicontinuity of each `f n`. -/
theorem eventually_ge_near_zero_of_tendsto_lsc {f : ℕ → ℝ → ℝ≥0∞}
    (hf_mono : ∀ z, Monotone (fun n ↦ f n z))
    (hf_lim : ∀ z, Tendsto (fun n ↦ f n z) atTop (𝓝 (braidesIntegrand z)))
    (hf_lsc : ∀ n, LowerSemicontinuous (f n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ > (0 : ℝ), ∀ n ≥ N, ∀ z : ℝ, |z| < δ → ENNReal.ofReal (1 - ε) ≤ f n z := by
  have hlt1 : ENNReal.ofReal (1 - ε) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    linarith
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal (1 - ε) < f n 0 :=
    (hf_lim 0).eventually (by rw [braidesIntegrand_zero]; exact Ioi_mem_nhds hlt1)
  obtain ⟨N, hN⟩ := hev.exists
  have hopen : IsOpen ((f N) ⁻¹' Set.Ioi (ENNReal.ofReal (1 - ε))) :=
    (hf_lsc N).isOpen_preimage _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hN
  refine ⟨N, δ, hδ, fun n hn z hz ↦ ?_⟩
  have hlt : ENNReal.ofReal (1 - ε) < f N z := hball (by simpa only [Metric.mem_ball, Real.dist_eq,
    sub_zero] using hz)
  exact hlt.le.trans (hf_mono z hn)

/-- Uniform lower bound `M ≤ f n z` away from `{-1, 0, 1}` for `n ≥ N` under monotone
convergence `f n ↑ braidesIntegrand`, lower semicontinuity, and superlinear coercivity. -/
theorem eventually_ge_away_of_tendsto_lsc_coercive {f : ℕ → ℝ → ℝ≥0∞}
    (hf_mono : ∀ z, Monotone (fun n ↦ f n z))
    (hf_lim : ∀ z, Tendsto (fun n ↦ f n z) atTop (𝓝 (braidesIntegrand z)))
    (hf_lsc : ∀ n, LowerSemicontinuous (f n))
    {Φ : ℝ → ℝ} (hΦ : Tendsto (fun t ↦ Φ t / t) atTop atTop)
    {n₀ : ℕ} (hcoerc : ∀ z : ℝ, ENNReal.ofReal (Φ |z|) ≤ f n₀ z)
    {δ M : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, n₀ ≤ N ∧ ∀ n ≥ N, ∀ z : ℝ,
      δ ≤ |z| → δ ≤ |z - 1| → δ ≤ |z + 1| → ENNReal.ofReal M ≤ f n z := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hΦ.eventually_ge_atTop (max M 0)))
  let K : Set ℝ := Set.Icc (-R) R ∩
    ({z : ℝ | δ ≤ |z|} ∩ ({z : ℝ | δ ≤ |z - 1|} ∩ {z : ℝ | δ ≤ |z + 1|}))
  have hK_closed : IsClosed
      ({z : ℝ | δ ≤ |z|} ∩ ({z : ℝ | δ ≤ |z - 1|} ∩ {z : ℝ | δ ≤ |z + 1|})) :=
    (isClosed_le continuous_const continuous_abs).inter
      ((isClosed_le continuous_const
          (continuous_abs.comp (continuous_id.sub continuous_const))).inter
        (isClosed_le continuous_const (continuous_abs.comp (continuous_id.add continuous_const))))
  have hK : IsCompact K := isCompact_Icc.inter_right hK_closed
  let U : ℕ → Set ℝ := fun n ↦ (f n) ⁻¹' Set.Ioi (ENNReal.ofReal M)
  have hU_open (n : ℕ) : IsOpen (U n) := (hf_lsc n).isOpen_preimage _
  have hK_sub : K ⊆ ⋃ n : ℕ, U n := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ by
      have hle : δ ≤ |z| := hz.2.1
      rw [h, abs_zero] at hle; linarith
    have hz1 : z ≠ 1 := fun h ↦ by
      have hle : δ ≤ |z - 1| := hz.2.2.1
      rw [h, sub_self, abs_zero] at hle; linarith
    have hzn1 : z ≠ -1 := fun h ↦ by
      have hle : δ ≤ |z + 1| := hz.2.2.2
      rw [h, neg_add_cancel, abs_zero] at hle; linarith
    have hlim_z : Tendsto (fun n ↦ f n z) atTop (𝓝 ⊤) := by
      simpa only [braidesIntegrand_of_ne hz0 hz1 hzn1] using hf_lim z
    obtain ⟨n, hn⟩ := (hlim_z.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)).exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hK_sub
  let N : ℕ := max n₀ (s.sup id)
  refine ⟨N, le_max_left n₀ _, fun n hn z h0 h1 hn1 ↦ ?_⟩
  by_cases hzR : |z| ≤ R
  · have hzK : z ∈ K := ⟨abs_le.mp hzR, h0, h1, hn1⟩
    obtain ⟨m, hm_s, hm_U⟩ := Set.mem_iUnion₂.mp (hs hzK)
    have hmn : m ≤ n := ((Finset.le_sup (f := id) hm_s).trans (le_max_right n₀ _)).trans hn
    exact hm_U.le.trans (hf_mono z hmn)
  · have hR_lt : R < |z| := lt_of_not_ge hzR
    obtain ⟨ht1, hΦ_ge⟩ := hR |z| hR_lt.le
    have hM_le : M ≤ Φ |z| := by
      rw [le_div_iff₀ (by linarith)] at hΦ_ge
      calc M ≤ max M 0 := le_max_left M 0
        _ ≤ max M 0 * |z| := le_mul_of_one_le_right (le_max_right M 0) ht1
        _ ≤ Φ |z| := hΦ_ge
    exact (ENNReal.ofReal_le_ofReal hM_le).trans ((hcoerc z).trans
      (hf_mono z ((le_max_left n₀ _).trans hn)))

end Papers.arxiv_2212_11200
end
end
