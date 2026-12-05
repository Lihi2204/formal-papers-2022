module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "Multicarrier
   Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions",
   arXiv:2206.13382 (v1), https://arxiv.org/abs/2206.13382. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13382.Defs
public import Papers.arxiv_2206_13382.PulseOrthogonality
public import Papers.arxiv_2206_13382.Modulation
public import Papers.arxiv_2206_13382.Demodulation
public import Papers.arxiv_2206_13382.ChannelMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples and Non-Vacuity Witnesses for `arXiv:2206.13382v1`

Formal counterexamples on genuine `DDSystemParams` and `SqrtNyquistPulse` carriers for the four
boundary/wrap-around/phase discrepancies in Hai Lin and Jinhong Yuan, *Multicarrier Modulation on
Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions* (`arXiv:2206.13382v1`),
together with a non-degenerate joint non-vacuity witness showing all standing hypotheses hold
simultaneously.

## Main theorems

- `standing_hypotheses_nonvacuous`: simultaneous satisfiability of `DDSystemParams`, `1 < N`,
  `4 * Q ≤ M`, `SqrtNyquistPulse`, `1 < L`, `0 < K`, `L + 2 * Q ≤ M + 1`, full nonzero transmit
  symbol matrix `X`, and exact channel-matrix equivalence `ddMatchedFilter = H *ᵥ vec(X) ≠ 0`.
- `lemma1_boundary_counterexample`: concrete counterexample (`M = 8, N = 4, Q = 1, T = 1`,
  `m = 7, n = 1`) showing `ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m n ≠ 0` in the
  boundary region `M - 2Q < |m| ≤ M - 1`, `0 < |n| ≤ N - 1` of Lemma 1 (, eq. (5),
  `icc2022_CR.tex:566-569`).
- `eq12_phase_prefactor_counterexample`: concrete counterexample (`M = 8, N = 4, Q = 1, T = 1`,
  `m = 7, n = 1`) showing the literal eq. (12) (, `icc2022_CR.tex:724-726, 739`)
  leading exponential with `ṁ = m - M` differs from `ddAmbiguityReal` by `e^{-j 2π n / N} ≠ 1`.
- `eq7_tail_boundary_counterexample`: concrete counterexample (`M = 8, N = 4, Q = 1, T = 1`,
  `m = 7, n = 0`, single identity path `{h = 1, l = 0, k = 0}`) showing eq. (7) fails in the
  tail-boundary regime `m > M - 2Q` without `NoTailSuffixLeak`, even when `0 ≤ n - k_p < N`.
- `eq7_doppler_wrap_counterexample`: concrete counterexample (`M = 8, N = 4, Q = 1, T = 1`,
  `m = 0, n = 0`, `k_p = 1`) satisfying `4 * Q ≤ M`, `m ≤ M - 2Q`, `2 * |k_p| < N`,
  `NoCrossDelayOverlap`, and `NoTailSuffixLeak`, showing `ddMatchedFilter` disagrees with
  unwrapped eq. (7) (, `icc2022_CR.tex:593-599`) by
  `dopplerWrapFactor P (SqrtNyquistPulse.rect P) 1 = (8 / π) * sin(π / 8) ≠ 1`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2206_13382

/-! ### 1. Non-Degenerate Standing-Hypothesis Non-Vacuity Witness -/

/-- All standing hypotheses of the paper (`DDSystemParams`, `1 < N`, `4 * Q ≤ M`,
`SqrtNyquistPulse P`, `1 < L`, `0 < K`, `L + 2 * Q ≤ M + 1`, non-degenerate channel grid `G`, and
full nonzero symbol matrix `X`) hold jointly on genuine domain objects (`M = 8, N = 4, Q = 1,
T = 1, L = 2, K = 1, m = 2, n = 1`) with exact channel matrix equivalence
`ddMatchedFilter = H *ᵥ vec(X) ≠ 0`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (P : DDSystemParams) (a : SqrtNyquistPulse P) (L K : ℕ)
      (hLM : L ≤ P.M) (G : DDChannelGrid L K) (X : Fin P.M → Fin P.N → ℂ)
      (m : Fin P.M) (n : Fin P.N),
      1 < P.N ∧ 4 * P.Q ≤ P.M ∧ L + 2 * P.Q ≤ P.M + 1 ∧ 1 < L ∧ 0 < K ∧
      (m : ℕ) ≤ P.M - 2 * P.Q ∧ K < (n : ℕ) + 1 ∧ (n : ℕ) + K < P.N ∧
      (∀ m' n', X m' n' ≠ 0) ∧
      (∫ t : ℝ, (pulseTrain P a t) ^ 2 = 1) ∧
      ddMatchedFilter P (pulseTrain P a)
        (ddReceivedSignal P (cpPulseTrain P a) X (ddChannelGridPaths G) 0) m n =
        Matrix.mulVec (ddEquivalentChannelMatrix P hLM G) (Function.uncurry X) (m, n) ∧
      Matrix.mulVec (ddEquivalentChannelMatrix P hLM G) (Function.uncurry X) (m, n) ≠ 0 := by
  let P : DDSystemParams :=
    { M := 8, N := 4, Q := 1, T := 1,
      hM := by decide, hN := by decide, hQ := by decide, hQM := by decide,
      hT := zero_lt_one }
  let a : SqrtNyquistPulse P := SqrtNyquistPulse.rect P
  let G : DDChannelGrid 2 1 := fun k l ↦ if (k : ℕ) = 1 ∧ (l : ℕ) = 0 then 1 else 0
  let X : Fin P.M → Fin P.N → ℂ := fun _ _ ↦ 1
  let m2 : Fin P.M := ⟨2, by decide⟩
  let n1 : Fin P.N := ⟨1, by decide⟩
  have hLM : 2 ≤ P.M := by decide
  refine ⟨P, a, 2, 1, hLM, G, X, m2, n1,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (fun _ _ ↦ one_ne_zero), pulseTrain_energy a, ?_, ?_⟩
  · exact ddDemod_noiseless_eq_channelMatrix_mulVec_interior P a hLM (by decide) G X m2 n1
      (by decide) (by decide) (by decide)
  · rw [ddEquivalentChannelMatrix_mulVec]
    simp_rw [ddCyclicShiftSymbol_def, dopplerOffset_def]
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp [P, G, X, m2, n1]

/-! ### 2. Boundary Counterexamples to Lemma 1 and Eq. (7) Tail Boundary -/

private def counterexampleParams : DDSystemParams where
  M := 8
  N := 4
  Q := 1
  T := 1
  hM := by decide
  hN := by decide
  hQ := by decide
  hQM := by decide
  hT := zero_lt_one

/-- Piecewise-constant symmetric square-root Nyquist pulse on `[-1/8, 1/8]`
(`M = 8, N = 4, Q = 1, T = 1`) taking value `1` on `|t| ≤ 3/32`, `-1` on `3/32 < |t| ≤ 1/8`,
and `0` elsewhere. -/
private def boundaryPulseFun (t : ℝ) : ℝ :=
  if |t| ≤ (3 : ℝ) / 32 then 1
  else if |t| ≤ (1 : ℝ) / 8 then -1
  else 0

private lemma boundaryPulseFun_eq_one {x : ℝ} (hx : |x| ≤ (3 : ℝ) / 32) :
    boundaryPulseFun x = 1 := by
  unfold boundaryPulseFun
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))

private lemma boundaryPulseFun_eq_neg_one {x : ℝ} (hlo : (3 : ℝ) / 32 < |x|)
    (hhi : |x| ≤ (1 : ℝ) / 8) :
    boundaryPulseFun x = -1 := by
  unfold boundaryPulseFun
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hlo) h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hhi))]

private lemma boundaryPulseFun_eq_zero {x : ℝ} (hx : (1 : ℝ) / 8 < |x|) :
    boundaryPulseFun x = 0 := by
  have h1 : ¬ |x| ≤ (3 : ℝ) / 32 := by linarith
  have h2 : ¬ |x| ≤ (1 : ℝ) / 8 := not_le.mpr hx
  unfold boundaryPulseFun
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]

private lemma boundaryPulseFun_even (t : ℝ) :
    boundaryPulseFun (-t) = boundaryPulseFun t := by
  simp [boundaryPulseFun, abs_neg]

private lemma boundaryPulseFun_support (t : ℝ)
    (ht : counterexampleParams.Q * counterexampleParams.delayRes < |t|) :
    boundaryPulseFun t = 0 := by
  have hbound : (1 : ℝ) / 8 < |t| := by
    simpa [counterexampleParams, DDSystemParams.delayRes_def] using ht
  exact boundaryPulseFun_eq_zero hbound

private lemma boundaryPulseFun_eq_indicator (t : ℝ) :
    boundaryPulseFun t =
      Set.indicator (Set.Icc (-(3 / 32 : ℝ)) (3 / 32)) (fun _ ↦ (1 : ℝ)) t +
      Set.indicator (Set.Ico (-(1 / 8 : ℝ)) (-(3 / 32))) (fun _ ↦ (-1 : ℝ)) t +
      Set.indicator (Set.Ioc (3 / 32 : ℝ) (1 / 8)) (fun _ ↦ (-1 : ℝ)) t := by
  by_cases h1 : |t| ≤ (3 : ℝ) / 32
  · have h1' := abs_le.mp h1
    have m1 : t ∈ Set.Icc (-(3 / 32 : ℝ)) (3 / 32) := h1'
    have m2 : t ∉ Set.Ico (-(1 / 8 : ℝ)) (-(3 / 32)) := fun h ↦ by linarith [h.2, h1'.1]
    have m3 : t ∉ Set.Ioc (3 / 32 : ℝ) (1 / 8) := fun h ↦ by linarith [h.1, h1'.2]
    rw [boundaryPulseFun_eq_one h1, Set.indicator_of_mem m1, Set.indicator_of_notMem m2,
      Set.indicator_of_notMem m3]
    norm_num
  · by_cases h2 : |t| ≤ (1 : ℝ) / 8
    · have h1' : ¬ (-(3 / 32 : ℝ) ≤ t ∧ t ≤ 3 / 32) := by rwa [abs_le] at h1
      have h2' : -(1 / 8 : ℝ) ≤ t ∧ t ≤ 1 / 8 := abs_le.mp h2
      have m1 : t ∉ Set.Icc (-(3 / 32 : ℝ)) (3 / 32) := h1'
      rcases lt_or_ge t (-(3 / 32 : ℝ)) with hlt | hge
      · have m2 : t ∈ Set.Ico (-(1 / 8 : ℝ)) (-(3 / 32)) := ⟨h2'.1, hlt⟩
        have m3 : t ∉ Set.Ioc (3 / 32 : ℝ) (1 / 8) := fun h ↦ by linarith [h.1]
        rw [boundaryPulseFun_eq_neg_one (not_le.mp h1) h2, Set.indicator_of_notMem m1,
          Set.indicator_of_mem m2, Set.indicator_of_notMem m3]
        norm_num
      · have hgt : (3 / 32 : ℝ) < t := by by_contra hle; exact h1' ⟨hge, not_lt.mp hle⟩
        have m2 : t ∉ Set.Ico (-(1 / 8 : ℝ)) (-(3 / 32)) := fun h ↦ by linarith [h.2]
        have m3 : t ∈ Set.Ioc (3 / 32 : ℝ) (1 / 8) := ⟨hgt, h2'.2⟩
        rw [boundaryPulseFun_eq_neg_one (not_le.mp h1) h2, Set.indicator_of_notMem m1,
          Set.indicator_of_notMem m2, Set.indicator_of_mem m3]
        norm_num
    · have m1 : t ∉ Set.Icc (-(3 / 32 : ℝ)) (3 / 32) := fun h ↦ h1 (abs_le.mpr h)
      have m2 : t ∉ Set.Ico (-(1 / 8 : ℝ)) (-(3 / 32)) := fun h ↦
        h2 (abs_le.mpr ⟨h.1, by linarith [h.2]⟩)
      have m3 : t ∉ Set.Ioc (3 / 32 : ℝ) (1 / 8) := fun h ↦
        h2 (abs_le.mpr ⟨by linarith [h.1], h.2⟩)
      rw [boundaryPulseFun_eq_zero (not_le.mp h2), Set.indicator_of_notMem m1,
        Set.indicator_of_notMem m2, Set.indicator_of_notMem m3]
      norm_num

private lemma boundaryPulseFun_integrable : Integrable boundaryPulseFun volume := by
  have heq : boundaryPulseFun = fun t ↦
      Set.indicator (Set.Icc (-(3 / 32 : ℝ)) (3 / 32)) (fun _ ↦ (1 : ℝ)) t +
      Set.indicator (Set.Ico (-(1 / 8 : ℝ)) (-(3 / 32))) (fun _ ↦ (-1 : ℝ)) t +
      Set.indicator (Set.Ioc (3 / 32 : ℝ) (1 / 8)) (fun _ ↦ (-1 : ℝ)) t :=
    funext boundaryPulseFun_eq_indicator
  rw [heq]
  refine (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).add
    ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico)).add
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc)

private lemma boundaryPulseFun_memLp_two : MemLp boundaryPulseFun 2 volume := by
  have heq : boundaryPulseFun = fun t ↦
      Set.indicator (Set.Icc (-(3 / 32 : ℝ)) (3 / 32)) (fun _ ↦ (1 : ℝ)) t +
      Set.indicator (Set.Ico (-(1 / 8 : ℝ)) (-(3 / 32))) (fun _ ↦ (-1 : ℝ)) t +
      Set.indicator (Set.Ioc (3 / 32 : ℝ) (1 / 8)) (fun _ ↦ (-1 : ℝ)) t :=
    funext boundaryPulseFun_eq_indicator
  rw [heq]
  refine ((memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet _
      (Or.inr measure_Icc_lt_top.ne)).add
    (memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet _
      (Or.inr measure_Ico_lt_top.ne))).add
    (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _
      (Or.inr measure_Ioc_lt_top.ne))

private lemma boundaryPulseFun_sq (t : ℝ) :
    (boundaryPulseFun t) ^ 2 =
      Set.indicator (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) (fun _ ↦ (1 : ℝ)) t := by
  by_cases h1 : |t| ≤ (3 : ℝ) / 32
  · have hm : t ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
      rw [Set.mem_Icc]; rw [abs_le] at h1; constructor <;> linarith
    rw [boundaryPulseFun_eq_one h1, Set.indicator_of_mem hm]
    norm_num
  · by_cases h2 : |t| ≤ (1 : ℝ) / 8
    · have hm : t ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := Set.mem_Icc.mpr (abs_le.mp h2)
      rw [boundaryPulseFun_eq_neg_one (not_le.mp h1) h2, Set.indicator_of_mem hm]
      norm_num
    · have hm : t ∉ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
        rw [Set.mem_Icc, ← abs_le]; exact h2
      rw [boundaryPulseFun_eq_zero (not_le.mp h2), Set.indicator_of_notMem hm]
      norm_num

private lemma boundaryPulseFun_energy :
    ∫ t : ℝ, (boundaryPulseFun t) ^ 2 = 1 / (counterexampleParams.N : ℝ) := by
  simp_rw [boundaryPulseFun_sq]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  simp [counterexampleParams]
  norm_num

private lemma integral_indicator_Ioc_const (α β c : ℝ) (hab : α ≤ β) :
    ∫ t : ℝ, Set.indicator (Set.Ioc α β) (fun _ ↦ c) t = (β - α) * c := by
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma boundaryPulseFun_nyquist_one :
    ∫ t : ℝ, boundaryPulseFun t * boundaryPulseFun (t - (1 : ℝ) / 8) = 0 := by
  let bad : Set ℝ := {(0 : ℝ), 1 / 32, 3 / 32, 1 / 8}
  have hbad_null : volume bad = 0 := Set.toFinite bad |>.measure_zero volume
  let f : ℝ → ℝ := fun t ↦
    Set.indicator (Set.Ioc (0 : ℝ) (1 / 32)) (fun _ ↦ (-1 : ℝ)) t +
    Set.indicator (Set.Ioc (1 / 32 : ℝ) (3 / 32)) (fun _ ↦ (1 : ℝ)) t +
    Set.indicator (Set.Ioc (3 / 32 : ℝ) (1 / 8)) (fun _ ↦ (-1 : ℝ)) t
  have hae : (fun t : ℝ ↦
      boundaryPulseFun t * boundaryPulseFun (t - (1 : ℝ) / 8)) =ᵐ[volume] f := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hbad_null
    by_contra ht_not_bad
    apply ht
    simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_not_bad
    rcases ht_not_bad with ⟨ht0, ht1, ht2, ht3⟩
    dsimp only [f]
    rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
    · have hm : boundaryPulseFun (t - (1 : ℝ) / 8) = 0 :=
        boundaryPulseFun_eq_zero (lt_abs.mpr (Or.inr (by linarith)))
      have m1 : t ∉ Set.Ioc (0 : ℝ) (1 / 32) := fun h ↦ by linarith [h.1]
      have m2 : t ∉ Set.Ioc (1 / 32 : ℝ) (3 / 32) := fun h ↦ by linarith [h.1]
      have m3 : t ∉ Set.Ioc (3 / 32 : ℝ) (1 / 8) := fun h ↦ by linarith [h.1]
      rw [hm, Set.indicator_of_notMem m1, Set.indicator_of_notMem m2,
        Set.indicator_of_notMem m3]
      ring
    · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
      · have hl : boundaryPulseFun t = 1 :=
          boundaryPulseFun_eq_one (abs_le.mpr ⟨by linarith, by linarith⟩)
        have hr : boundaryPulseFun (t - (1 : ℝ) / 8) = -1 :=
          boundaryPulseFun_eq_neg_one (lt_abs.mpr (Or.inr (by linarith)))
            (abs_le.mpr ⟨by linarith, by linarith⟩)
        have m1 : t ∈ Set.Ioc (0 : ℝ) (1 / 32) := ⟨hgt0, hlt1.le⟩
        have m2 : t ∉ Set.Ioc (1 / 32 : ℝ) (3 / 32) := fun h ↦ by linarith [h.1]
        have m3 : t ∉ Set.Ioc (3 / 32 : ℝ) (1 / 8) := fun h ↦ by linarith [h.1]
        rw [hl, hr, Set.indicator_of_mem m1, Set.indicator_of_notMem m2,
          Set.indicator_of_notMem m3]
        ring
      · rcases lt_or_gt_of_ne ht2 with hlt2 | hgt2
        · have hl : boundaryPulseFun t = 1 :=
            boundaryPulseFun_eq_one (abs_le.mpr ⟨by linarith, by linarith⟩)
          have hr : boundaryPulseFun (t - (1 : ℝ) / 8) = 1 :=
            boundaryPulseFun_eq_one (abs_le.mpr ⟨by linarith, by linarith⟩)
          have m1 : t ∉ Set.Ioc (0 : ℝ) (1 / 32) := fun h ↦ by linarith [h.2]
          have m2 : t ∈ Set.Ioc (1 / 32 : ℝ) (3 / 32) := ⟨hgt1, hlt2.le⟩
          have m3 : t ∉ Set.Ioc (3 / 32 : ℝ) (1 / 8) := fun h ↦ by linarith [h.1]
          rw [hl, hr, Set.indicator_of_notMem m1, Set.indicator_of_mem m2,
            Set.indicator_of_notMem m3]
          ring
        · rcases lt_or_gt_of_ne ht3 with hlt3 | hgt3
          · have hl : boundaryPulseFun t = -1 :=
              boundaryPulseFun_eq_neg_one (lt_abs.mpr (Or.inl hgt2))
                (abs_le.mpr ⟨by linarith, by linarith⟩)
            have hr : boundaryPulseFun (t - (1 : ℝ) / 8) = 1 :=
              boundaryPulseFun_eq_one (abs_le.mpr ⟨by linarith, by linarith⟩)
            have m1 : t ∉ Set.Ioc (0 : ℝ) (1 / 32) := fun h ↦ by linarith [h.2]
            have m2 : t ∉ Set.Ioc (1 / 32 : ℝ) (3 / 32) := fun h ↦ by linarith [h.2]
            have m3 : t ∈ Set.Ioc (3 / 32 : ℝ) (1 / 8) := ⟨hgt2, hlt3.le⟩
            rw [hl, hr, Set.indicator_of_notMem m1, Set.indicator_of_notMem m2,
              Set.indicator_of_mem m3]
            ring
          · have hl : boundaryPulseFun t = 0 :=
              boundaryPulseFun_eq_zero (lt_abs.mpr (Or.inl hgt3))
            have m1 : t ∉ Set.Ioc (0 : ℝ) (1 / 32) := fun h ↦ by linarith [h.2]
            have m2 : t ∉ Set.Ioc (1 / 32 : ℝ) (3 / 32) := fun h ↦ by linarith [h.2]
            have m3 : t ∉ Set.Ioc (3 / 32 : ℝ) (1 / 8) := fun h ↦ by linarith [h.2]
            rw [hl, Set.indicator_of_notMem m1, Set.indicator_of_notMem m2,
              Set.indicator_of_notMem m3]
            ring
  have i1 : Integrable (fun t : ℝ ↦
      Set.indicator (Set.Ioc (0 : ℝ) (1 / 32)) (fun _ ↦ (-1 : ℝ)) t) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have i2 : Integrable (fun t : ℝ ↦
      Set.indicator (Set.Ioc (1 / 32 : ℝ) (3 / 32)) (fun _ ↦ (1 : ℝ)) t) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have i3 : Integrable (fun t : ℝ ↦
      Set.indicator (Set.Ioc (3 / 32 : ℝ) (1 / 8)) (fun _ ↦ (-1 : ℝ)) t) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have i12 : Integrable (fun t : ℝ ↦
      Set.indicator (Set.Ioc (0 : ℝ) (1 / 32)) (fun _ ↦ (-1 : ℝ)) t +
      Set.indicator (Set.Ioc (1 / 32 : ℝ) (3 / 32)) (fun _ ↦ (1 : ℝ)) t) volume := i1.add i2
  rw [integral_congr_ae hae]
  dsimp only [f]
  rw [integral_add i12 i3, integral_add i1 i2,
    integral_indicator_Ioc_const _ _ _ (by norm_num),
    integral_indicator_Ioc_const _ _ _ (by norm_num),
    integral_indicator_Ioc_const _ _ _ (by norm_num)]
  norm_num

private lemma boundaryPulseFun_nyquist (m : ℤ) :
    ∫ t : ℝ, boundaryPulseFun t *
      boundaryPulseFun (t - (m : ℝ) * counterexampleParams.delayRes) =
      if m = 0 then 1 / (counterexampleParams.N : ℝ) else 0 := by
  have hΔ : counterexampleParams.delayRes = (1 : ℝ) / 8 := by
    simp [counterexampleParams, DDSystemParams.delayRes_def]
  rw [hΔ]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Int.cast_zero, zero_mul, sub_zero, ↓reduceIte, ← sq]
    exact boundaryPulseFun_energy
  · simp only [hm0, ↓reduceIte]
    rcases le_or_gt m (-2) with hm_le | hm_gt
    · have hae : (fun t : ℝ ↦ boundaryPulseFun t *
          boundaryPulseFun (t - (m : ℝ) * ((1 : ℝ) / 8))) =ᵐ[volume] 0 := by
        let bad : Set ℝ := {-(1 / 8 : ℝ), 1 / 8}
        have hbad_null : volume bad = 0 := Set.toFinite bad |>.measure_zero volume
        rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) hbad_null
        by_contra hnot
        apply ht
        simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        simp only [Pi.zero_apply, mul_eq_zero]
        by_cases hlt : |t| < (1 : ℝ) / 8
        · right
          have hm' : (m : ℝ) ≤ -2 := by exact_mod_cast hm_le
          have hlo : (1 : ℝ) / 8 < t - (m : ℝ) * ((1 : ℝ) / 8) := by
            linarith [abs_lt.mp hlt]
          exact boundaryPulseFun_eq_zero (lt_abs.mpr (Or.inl hlo))
        · left
          have hgt : (1 : ℝ) / 8 < |t| := lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ by
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mp heq.symm with h1 | h2
            · exact hnot.2 h1
            · exact hnot.1 h2
          exact boundaryPulseFun_eq_zero hgt
      rw [integral_congr_ae hae]
      exact integral_zero ℝ ℝ
    · rcases le_or_gt 2 m with hm_ge | hm_lt
      · have hae : (fun t : ℝ ↦ boundaryPulseFun t *
            boundaryPulseFun (t - (m : ℝ) * ((1 : ℝ) / 8))) =ᵐ[volume] 0 := by
          let bad : Set ℝ := {-(1 / 8 : ℝ), 1 / 8}
          have hbad_null : volume bad = 0 := Set.toFinite bad |>.measure_zero volume
          rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
          refine measure_mono_null (fun t ht ↦ ?_) hbad_null
          by_contra hnot
          apply ht
          simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
          simp only [Pi.zero_apply, mul_eq_zero]
          by_cases hlt : |t| < (1 : ℝ) / 8
          · right
            have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
            have hhi : t - (m : ℝ) * ((1 : ℝ) / 8) < -(1 / 8 : ℝ) := by
              linarith [abs_lt.mp hlt]
            exact boundaryPulseFun_eq_zero (lt_abs.mpr (Or.inr (by linarith)))
          · left
            have hgt : (1 : ℝ) / 8 < |t| := lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ by
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mp heq.symm with h1 | h2
              · exact hnot.2 h1
              · exact hnot.1 h2
            exact boundaryPulseFun_eq_zero hgt
        rw [integral_congr_ae hae]
        exact integral_zero ℝ ℝ
      · have hm1 : m = -1 ∨ m = 1 := by omega
        rcases hm1 with rfl | rfl
        · have hshift :
              (∫ t : ℝ, boundaryPulseFun t *
                boundaryPulseFun (t - ((-1 : ℤ) : ℝ) * ((1 : ℝ) / 8))) =
              ∫ t : ℝ, boundaryPulseFun (t + (1 : ℝ) / 8) *
                boundaryPulseFun (t + (1 : ℝ) / 8 - (1 : ℝ) / 8) := by
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            have ht1 : t = t + (1 : ℝ) / 8 - (1 : ℝ) / 8 := by ring
            have ht2 : t - ((-1 : ℤ) : ℝ) * ((1 : ℝ) / 8) = t + (1 : ℝ) / 8 := by
              push_cast; ring
            dsimp only
            rw [ht2, ← ht1, mul_comm]
          rw [hshift, integral_add_right_eq_self
            (fun u : ℝ ↦ boundaryPulseFun u * boundaryPulseFun (u - (1 : ℝ) / 8)) ((1 : ℝ) / 8)]
          exact boundaryPulseFun_nyquist_one
        · have h1 : (∫ t : ℝ, boundaryPulseFun t *
              boundaryPulseFun (t - ((1 : ℤ) : ℝ) * ((1 : ℝ) / 8))) =
              ∫ t : ℝ, boundaryPulseFun t * boundaryPulseFun (t - (1 : ℝ) / 8) := by
            push_cast
            simp_rw [one_mul]
          rw [h1]
          exact boundaryPulseFun_nyquist_one

private def boundaryCounterexamplePulse : SqrtNyquistPulse counterexampleParams where
  toFun := boundaryPulseFun
  integrable := boundaryPulseFun_integrable
  memLp_two := boundaryPulseFun_memLp_two
  even := boundaryPulseFun_even
  support_subset := boundaryPulseFun_support
  energy := boundaryPulseFun_energy
  nyquist_orth := boundaryPulseFun_nyquist

private lemma integral_Ioc_cos_pi_div_two {α β : ℝ} (hab : α ≤ β) :
    ∫ v : ℝ, Set.indicator (Set.Ioc α β) (fun x ↦ Real.cos (Real.pi * x / 2)) v =
      (2 / Real.pi) * (Real.sin (Real.pi * β / 2) - Real.sin (Real.pi * α / 2)) := by
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc α β,
      HasDerivAt (fun y : ℝ ↦ (2 / Real.pi) * Real.sin (Real.pi * y / 2))
        (Real.cos (Real.pi * x / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 2) (Real.pi * 1 / 2) x :=
      ((hasDerivAt_id x).const_mul Real.pi).div_const 2
    have h2 := (Real.hasDerivAt_sin (Real.pi * x / 2)).comp x h1
    exact (h2.const_mul (2 / Real.pi)).congr_deriv (by field_simp [Real.pi_ne_zero])
  have hcont : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * x / 2)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id').div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
    mul_sub]

private lemma boundary_prod_cos_integral_pos :
    0 < ∫ v : ℝ, boundaryPulseFun (v - 1 / 16) * boundaryPulseFun (v + 1 / 16) *
      Real.cos (Real.pi * v / 2) := by
  let bad : Set ℝ := {-(1 / 16 : ℝ), -(1 / 32 : ℝ), 1 / 32, 1 / 16}
  have hbad_null : volume bad = 0 := Set.toFinite bad |>.measure_zero volume
  let f : ℝ → ℝ := fun v ↦
    Set.indicator (Set.Ioc (-(1 / 16 : ℝ)) (-(1 / 32)))
      (fun x ↦ -Real.cos (Real.pi * x / 2)) v +
    Set.indicator (Set.Ioc (-(1 / 32 : ℝ)) (1 / 32))
      (fun x ↦ Real.cos (Real.pi * x / 2)) v +
    Set.indicator (Set.Ioc (1 / 32 : ℝ) (1 / 16))
      (fun x ↦ -Real.cos (Real.pi * x / 2)) v
  have hae : (fun v : ℝ ↦ boundaryPulseFun (v - 1 / 16) * boundaryPulseFun (v + 1 / 16) *
      Real.cos (Real.pi * v / 2)) =ᵐ[volume] f := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (fun v hv ↦ ?_) hbad_null
    by_contra hnot
    apply hv
    simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    rcases hnot with ⟨hv0, hv1, hv2, hv3⟩
    dsimp only [f]
    rcases lt_or_gt_of_ne hv0 with hlt0 | hgt0
    · have hl : boundaryPulseFun (v - 1 / 16) = 0 :=
        boundaryPulseFun_eq_zero (lt_abs.mpr (Or.inr (by linarith)))
      have m1 : v ∉ Set.Ioc (-(1 / 16 : ℝ)) (-(1 / 32)) := fun h ↦ by linarith [h.1]
      have m2 : v ∉ Set.Ioc (-(1 / 32 : ℝ)) (1 / 32) := fun h ↦ by linarith [h.1]
      have m3 : v ∉ Set.Ioc (1 / 32 : ℝ) (1 / 16) := fun h ↦ by linarith [h.1]
      rw [hl, Set.indicator_of_notMem m1, Set.indicator_of_notMem m2,
        Set.indicator_of_notMem m3]
      ring
    · rcases lt_or_gt_of_ne hv1 with hlt1 | hgt1
      · have hl : boundaryPulseFun (v - 1 / 16) = -1 :=
          boundaryPulseFun_eq_neg_one (lt_abs.mpr (Or.inr (by linarith)))
            (abs_le.mpr ⟨by linarith, by linarith⟩)
        have hr : boundaryPulseFun (v + 1 / 16) = 1 :=
          boundaryPulseFun_eq_one (abs_le.mpr ⟨by linarith, by linarith⟩)
        have m1 : v ∈ Set.Ioc (-(1 / 16 : ℝ)) (-(1 / 32)) := ⟨hgt0, hlt1.le⟩
        have m2 : v ∉ Set.Ioc (-(1 / 32 : ℝ)) (1 / 32) := fun h ↦ by linarith [h.1]
        have m3 : v ∉ Set.Ioc (1 / 32 : ℝ) (1 / 16) := fun h ↦ by linarith [h.1]
        rw [hl, hr, Set.indicator_of_mem m1, Set.indicator_of_notMem m2,
          Set.indicator_of_notMem m3]
        ring
      · rcases lt_or_gt_of_ne hv2 with hlt2 | hgt2
        · have hl : boundaryPulseFun (v - 1 / 16) = 1 :=
            boundaryPulseFun_eq_one (abs_le.mpr ⟨by linarith, by linarith⟩)
          have hr : boundaryPulseFun (v + 1 / 16) = 1 :=
            boundaryPulseFun_eq_one (abs_le.mpr ⟨by linarith, by linarith⟩)
          have m1 : v ∉ Set.Ioc (-(1 / 16 : ℝ)) (-(1 / 32)) := fun h ↦ by linarith [h.2]
          have m2 : v ∈ Set.Ioc (-(1 / 32 : ℝ)) (1 / 32) := ⟨hgt1, hlt2.le⟩
          have m3 : v ∉ Set.Ioc (1 / 32 : ℝ) (1 / 16) := fun h ↦ by linarith [h.1]
          rw [hl, hr, Set.indicator_of_notMem m1, Set.indicator_of_mem m2,
            Set.indicator_of_notMem m3]
          ring
        · rcases lt_or_gt_of_ne hv3 with hlt3 | hgt3
          · have hl : boundaryPulseFun (v - 1 / 16) = 1 :=
              boundaryPulseFun_eq_one (abs_le.mpr ⟨by linarith, by linarith⟩)
            have hr : boundaryPulseFun (v + 1 / 16) = -1 :=
              boundaryPulseFun_eq_neg_one (lt_abs.mpr (Or.inl (by linarith)))
                (abs_le.mpr ⟨by linarith, by linarith⟩)
            have m1 : v ∉ Set.Ioc (-(1 / 16 : ℝ)) (-(1 / 32)) := fun h ↦ by linarith [h.2]
            have m2 : v ∉ Set.Ioc (-(1 / 32 : ℝ)) (1 / 32) := fun h ↦ by linarith [h.2]
            have m3 : v ∈ Set.Ioc (1 / 32 : ℝ) (1 / 16) := ⟨hgt2, hlt3.le⟩
            rw [hl, hr, Set.indicator_of_notMem m1, Set.indicator_of_notMem m2,
              Set.indicator_of_mem m3]
            ring
          · have hr : boundaryPulseFun (v + 1 / 16) = 0 :=
              boundaryPulseFun_eq_zero (lt_abs.mpr (Or.inl (by linarith)))
            have m1 : v ∉ Set.Ioc (-(1 / 16 : ℝ)) (-(1 / 32)) := fun h ↦ by linarith [h.2]
            have m2 : v ∉ Set.Ioc (-(1 / 32 : ℝ)) (1 / 32) := fun h ↦ by linarith [h.2]
            have m3 : v ∉ Set.Ioc (1 / 32 : ℝ) (1 / 16) := fun h ↦ by linarith [h.2]
            rw [hr, Set.indicator_of_notMem m1, Set.indicator_of_notMem m2,
              Set.indicator_of_notMem m3]
            ring
  have hcos_cont : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * x / 2)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id').div_const 2)
  have i1 : Integrable (fun v : ℝ ↦ Set.indicator (Set.Ioc (-(1 / 16 : ℝ)) (-(1 / 32)))
      (fun x ↦ -Real.cos (Real.pi * x / 2)) v) volume :=
    (hcos_cont.neg.continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have i2 : Integrable (fun v : ℝ ↦ Set.indicator (Set.Ioc (-(1 / 32 : ℝ)) (1 / 32))
      (fun x ↦ Real.cos (Real.pi * x / 2)) v) volume :=
    (hcos_cont.continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have i3 : Integrable (fun v : ℝ ↦ Set.indicator (Set.Ioc (1 / 32 : ℝ) (1 / 16))
      (fun x ↦ -Real.cos (Real.pi * x / 2)) v) volume :=
    (hcos_cont.neg.continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have i12 : Integrable (fun v : ℝ ↦
      Set.indicator (Set.Ioc (-(1 / 16 : ℝ)) (-(1 / 32))) (fun x ↦ -Real.cos (Real.pi * x / 2)) v +
      Set.indicator (Set.Ioc (-(1 / 32 : ℝ)) (1 / 32)) (fun x ↦ Real.cos (Real.pi * x / 2)) v)
      volume := i1.add i2
  have hind_neg : ∀ α β : ℝ,
      (fun v : ℝ ↦ Set.indicator (Set.Ioc α β) (fun x ↦ -Real.cos (Real.pi * x / 2)) v) =
      fun v : ℝ ↦ -(Set.indicator (Set.Ioc α β) (fun x ↦ Real.cos (Real.pi * x / 2)) v) := by
    intro α β; ext v; by_cases hv : v ∈ Set.Ioc α β <;> simp [hv]
  rw [integral_congr_ae hae]
  dsimp only [f]
  rw [integral_add i12 i3, integral_add i1 i2, hind_neg, hind_neg, integral_neg, integral_neg,
    integral_Ioc_cos_pi_div_two (by norm_num),
    integral_Ioc_cos_pi_div_two (by norm_num),
    integral_Ioc_cos_pi_div_two (by norm_num)]
  have hm32 : Real.pi * (-(1 / 32 : ℝ)) / 2 = -(Real.pi / 64) := by ring
  have hp32 : Real.pi * (1 / 32 : ℝ) / 2 = Real.pi / 64 := by ring
  have hm16 : Real.pi * (-(1 / 16 : ℝ)) / 2 = -(Real.pi / 32) := by ring
  have hp16 : Real.pi * (1 / 16 : ℝ) / 2 = Real.pi / 32 := by ring
  rw [hm32, hp32, hm16, hp16, Real.sin_neg, Real.sin_neg]
  have hval :
      -((2 / Real.pi) * (-Real.sin (Real.pi / 64) - -Real.sin (Real.pi / 32))) +
        (2 / Real.pi) * (Real.sin (Real.pi / 64) - -Real.sin (Real.pi / 64)) +
        -((2 / Real.pi) * (Real.sin (Real.pi / 32) - Real.sin (Real.pi / 64))) =
      (4 / Real.pi) * (2 * Real.sin (Real.pi / 64) - Real.sin (Real.pi / 32)) := by
    ring
  rw [hval]
  have h2m : Real.pi / 32 = 2 * (Real.pi / 64) := by ring
  rw [h2m, Real.sin_two_mul]
  have hfac : 2 * Real.sin (Real.pi / 64) - 2 * Real.sin (Real.pi / 64) * Real.cos (Real.pi / 64) =
      2 * Real.sin (Real.pi / 64) * (1 - Real.cos (Real.pi / 64)) := by ring
  rw [hfac]
  have hsin_pos : 0 < Real.sin (Real.pi / 64) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos (Real.pi / 64) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1c : 0 < 1 - Real.cos (Real.pi / 64) := sub_pos.mpr hcos_lt
  positivity

private lemma boundary_cross_integral_add_ne_zero :
    (∫ τ : ℝ, ((boundaryCounterexamplePulse τ : ℂ) *
      (boundaryCounterexamplePulse (τ + (1 : ℝ) / 8) : ℂ) *
      Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 2)))) ≠ 0 := by
  intro hzero
  have hrot :
      (Complex.exp (-(Real.pi * Complex.I / 32)) *
        ∫ τ : ℝ, ((boundaryCounterexamplePulse τ : ℂ) *
          (boundaryCounterexamplePulse (τ + (1 : ℝ) / 8) : ℂ) *
          Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 2)))).re = 0 := by
    rw [hzero, mul_zero, Complex.zero_re]
  have hshift :
      (Complex.exp (-(Real.pi * Complex.I / 32)) *
        ∫ τ : ℝ, ((boundaryCounterexamplePulse τ : ℂ) *
          (boundaryCounterexamplePulse (τ + (1 : ℝ) / 8) : ℂ) *
          Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 2)))) =
      ∫ v : ℝ, ((boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I * (v : ℂ) / 2))) := by
    rw [← integral_const_mul]
    have harg : (fun τ : ℝ ↦ Complex.exp (-(Real.pi * Complex.I / 32)) *
          ((boundaryCounterexamplePulse τ : ℂ) *
            (boundaryCounterexamplePulse (τ + (1 : ℝ) / 8) : ℂ) *
            Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 2)))) =
        fun τ : ℝ ↦ (boundaryPulseFun ((τ + 1 / 16) - 1 / 16) : ℂ) *
          (boundaryPulseFun ((τ + 1 / 16) + 1 / 16) : ℂ) *
          Complex.exp (-(Real.pi * Complex.I * ((τ + 1 / 16 : ℝ) : ℂ) / 2)) := by
      ext τ
      have ht1 : (τ + 1 / 16) - 1 / 16 = τ := by ring
      have ht2 : (τ + 1 / 16) + 1 / 16 = τ + (1 : ℝ) / 8 := by ring
      have hexp :
          Complex.exp (-(Real.pi * Complex.I / 32)) *
            Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 2)) =
          Complex.exp (-(Real.pi * Complex.I * ((τ + 1 / 16 : ℝ) : ℂ) / 2)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      change Complex.exp (-(Real.pi * Complex.I / 32)) *
          ((boundaryPulseFun τ : ℂ) * (boundaryPulseFun (τ + (1 : ℝ) / 8) : ℂ) *
            Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 2))) = _
      rw [ht1, ht2, ← hexp]
      ring
    rw [harg]
    exact integral_add_right_eq_self
      (fun v : ℝ ↦ (boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I * (v : ℂ) / 2))) (1 / 16 : ℝ)
  have hint : Integrable (fun v : ℝ ↦ (boundaryPulseFun (v - 1 / 16) : ℂ) *
      (boundaryPulseFun (v + 1 / 16) : ℂ) *
      Complex.exp (-(Real.pi * Complex.I * (v : ℂ) / 2))) volume := by
    have hbase : Integrable (fun v : ℝ ↦
        boundaryPulseFun (v - 1 / 16) * boundaryPulseFun (v + 1 / 16)) volume := by
      have h0 := (boundaryCounterexamplePulse.integrable_mul_shift
        (-((1 : ℝ) / 8))).comp_sub_right (1 / 16 : ℝ)
      exact h0.congr (.of_forall fun v ↦ by
        change boundaryPulseFun (v - 1 / 16) *
            boundaryPulseFun (v - 1 / 16 - -((1 : ℝ) / 8)) =
          boundaryPulseFun (v - 1 / 16) * boundaryPulseFun (v + 1 / 16)
        ring_nf)
    have hbase_c : Integrable (fun v : ℝ ↦
        (boundaryPulseFun (v - 1 / 16) : ℂ) * (boundaryPulseFun (v + 1 / 16) : ℂ)) volume := by
      simpa [Complex.ofReal_mul] using hbase.ofReal (𝕜 := ℂ)
    have hexp : AEStronglyMeasurable
        (fun v : ℝ ↦ Complex.exp (-(Real.pi * Complex.I * (v : ℂ) / 2))) volume :=
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    refine (hbase_c.bdd_mul (c := (1 : ℝ)) hexp
      (ae_of_all _ fun v ↦ ?_)).congr (.of_forall fun v ↦ by dsimp only; ring)
    have ha : -(Real.pi * Complex.I * (v : ℂ) / 2) =
        (((-(Real.pi * v / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [ha, Complex.norm_exp_ofReal_mul_I]
  have hre_int :
      (∫ v : ℝ, (boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I * (v : ℂ) / 2))).re =
      ∫ v : ℝ, ((boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I * (v : ℂ) / 2))).re := by
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  have hfun_re : (fun v : ℝ ↦ ((boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I * (v : ℂ) / 2))).re) =
      fun v : ℝ ↦ boundaryPulseFun (v - 1 / 16) * boundaryPulseFun (v + 1 / 16) *
        Real.cos (Real.pi * v / 2) := by
    ext v
    have ha : -(Real.pi * Complex.I * (v : ℂ) / 2) =
        (((-(Real.pi * v / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [ha, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, zero_mul, sub_zero]
  rw [hshift, hre_int, hfun_re] at hrot
  have hpos := boundary_prod_cos_integral_pos
  linarith

private lemma boundary_cross_integral_sub_ne_zero :
    (∫ τ : ℝ, ((boundaryCounterexamplePulse (τ - (1 : ℝ) / 8) : ℂ) *
      (boundaryCounterexamplePulse τ : ℂ) *
      Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 2))) ≠ 0 := by
  intro hzero
  have hrot :
      (Complex.exp (-(Real.pi * Complex.I / 32)) *
        ∫ τ : ℝ, ((boundaryCounterexamplePulse (τ - (1 : ℝ) / 8) : ℂ) *
          (boundaryCounterexamplePulse τ : ℂ) *
          Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 2))).re = 0 := by
    rw [hzero, mul_zero, Complex.zero_re]
  have hshift :
      (Complex.exp (-(Real.pi * Complex.I / 32)) *
        ∫ τ : ℝ, ((boundaryCounterexamplePulse (τ - (1 : ℝ) / 8) : ℂ) *
          (boundaryCounterexamplePulse τ : ℂ) *
          Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 2))) =
      ∫ v : ℝ, ((boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (v : ℂ) / 2)) := by
    rw [← integral_const_mul]
    have harg : (fun τ : ℝ ↦ Complex.exp (-(Real.pi * Complex.I / 32)) *
          ((boundaryCounterexamplePulse (τ - (1 : ℝ) / 8) : ℂ) *
            (boundaryCounterexamplePulse τ : ℂ) *
            Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 2))) =
        fun τ : ℝ ↦ (boundaryPulseFun ((τ - 1 / 16) - 1 / 16) : ℂ) *
          (boundaryPulseFun ((τ - 1 / 16) + 1 / 16) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ((τ - 1 / 16 : ℝ) : ℂ) / 2) := by
      ext τ
      have ht1 : (τ - 1 / 16) - 1 / 16 = τ - (1 : ℝ) / 8 := by ring
      have ht2 : (τ - 1 / 16) + 1 / 16 = τ := by ring
      have hexp :
          Complex.exp (-(Real.pi * Complex.I / 32)) *
            Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 2) =
          Complex.exp (Real.pi * Complex.I * ((τ - 1 / 16 : ℝ) : ℂ) / 2) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      change Complex.exp (-(Real.pi * Complex.I / 32)) *
          ((boundaryPulseFun (τ - (1 : ℝ) / 8) : ℂ) * (boundaryPulseFun τ : ℂ) *
            Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 2)) = _
      rw [ht1, ht2, ← hexp]
      ring
    rw [harg]
    exact integral_sub_right_eq_self
      (fun v : ℝ ↦ (boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (v : ℂ) / 2)) (1 / 16 : ℝ)
  have hint : Integrable (fun v : ℝ ↦ (boundaryPulseFun (v - 1 / 16) : ℂ) *
      (boundaryPulseFun (v + 1 / 16) : ℂ) *
      Complex.exp (Real.pi * Complex.I * (v : ℂ) / 2)) volume := by
    have hbase : Integrable (fun v : ℝ ↦
        boundaryPulseFun (v - 1 / 16) * boundaryPulseFun (v + 1 / 16)) volume := by
      have h0 := (boundaryCounterexamplePulse.integrable_mul_shift
        (-((1 : ℝ) / 8))).comp_sub_right (1 / 16 : ℝ)
      exact h0.congr (.of_forall fun v ↦ by
        change boundaryPulseFun (v - 1 / 16) *
            boundaryPulseFun (v - 1 / 16 - -((1 : ℝ) / 8)) =
          boundaryPulseFun (v - 1 / 16) * boundaryPulseFun (v + 1 / 16)
        ring_nf)
    have hbase_c : Integrable (fun v : ℝ ↦
        (boundaryPulseFun (v - 1 / 16) : ℂ) * (boundaryPulseFun (v + 1 / 16) : ℂ)) volume := by
      simpa [Complex.ofReal_mul] using hbase.ofReal (𝕜 := ℂ)
    have hexp : AEStronglyMeasurable
        (fun v : ℝ ↦ Complex.exp (Real.pi * Complex.I * (v : ℂ) / 2)) volume :=
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    refine (hbase_c.bdd_mul (c := (1 : ℝ)) hexp
      (ae_of_all _ fun v ↦ ?_)).congr (.of_forall fun v ↦ by dsimp only; ring)
    have ha : Real.pi * Complex.I * (v : ℂ) / 2 =
        (((Real.pi * v / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [ha, Complex.norm_exp_ofReal_mul_I]
  have hre_int :
      (∫ v : ℝ, (boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (v : ℂ) / 2)).re =
      ∫ v : ℝ, ((boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (v : ℂ) / 2)).re := by
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  have hfun_re : (fun v : ℝ ↦ ((boundaryPulseFun (v - 1 / 16) : ℂ) *
        (boundaryPulseFun (v + 1 / 16) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (v : ℂ) / 2)).re) =
      fun v : ℝ ↦ boundaryPulseFun (v - 1 / 16) * boundaryPulseFun (v + 1 / 16) *
        Real.cos (Real.pi * v / 2) := by
    ext v
    have ha : Real.pi * Complex.I * (v : ℂ) / 2 =
        (((Real.pi * v / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [ha, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  rw [hshift, hre_int, hfun_re] at hrot
  have hpos := boundary_prod_cos_integral_pos
  linarith

private lemma boundary_Ico_sum_ne_zero :
    (∑ nDot ∈ Finset.Ico 1 counterexampleParams.N,
      Complex.exp (-2 * Real.pi * Complex.I *
        ((((1 : ℤ) : ℝ) * (nDot : ℝ)) / (counterexampleParams.N : ℝ)))) ≠ 0 := by
  have hN : counterexampleParams.N = 4 := rfl
  rw [hN]
  intro h0
  have hre0 := congrArg Complex.re h0
  have hico : Finset.Ico (1 : ℕ) 4 = {1, 2, 3} := by decide
  rw [hico] at hre0
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Complex.add_re,
    Complex.zero_re] at hre0
  have hre : ∀ k : ℕ,
      (Complex.exp (-2 * Real.pi * Complex.I *
        ((((1 : ℤ) : ℝ) * (k : ℝ)) / ((4 : ℕ) : ℝ)))).re =
      Real.cos (Real.pi * (k : ℝ) / 2) := by
    intro k
    have ha : -2 * Real.pi * Complex.I * ((((1 : ℤ) : ℝ) * (k : ℝ)) / ((4 : ℕ) : ℝ)) =
        (((-(Real.pi * (k : ℝ) / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [ha, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre 1, hre 2, hre 3] at hre0
  have h1 : Real.pi * ((1 : ℕ) : ℝ) / 2 = Real.pi / 2 := by norm_num
  have h2 : Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi := by norm_num
  have h3 : Real.pi * ((3 : ℕ) : ℝ) / 2 = Real.pi + Real.pi / 2 := by ring
  rw [h1, h2, h3, Real.cos_pi_div_two, Real.cos_pi, Real.cos_add_pi_div_two,
    Real.sin_pi] at hre0
  linarith

private lemma boundary_int_7_1_ne_zero :
    (∫ τ : ℝ, ((boundaryCounterexamplePulse τ : ℂ) *
      (boundaryCounterexamplePulse
        (τ - (((7 : ℤ) - (counterexampleParams.M : ℤ) : ℤ) : ℝ) *
          counterexampleParams.delayRes) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((((1 : ℤ) : ℝ) * τ) /
          ((counterexampleParams.N : ℝ) * counterexampleParams.T))))) ≠ 0 := by
  have hM : counterexampleParams.M = 8 := rfl
  have hN : counterexampleParams.N = 4 := rfl
  have hT : counterexampleParams.T = 1 := rfl
  rw [hM, hN, hT]
  have hint_eq :
      (∫ τ : ℝ, ((boundaryCounterexamplePulse τ : ℂ) *
        (boundaryCounterexamplePulse (τ - ((7 - ((8 : ℕ) : ℤ) : ℤ) : ℝ) *
          counterexampleParams.delayRes) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((((1 : ℤ) : ℝ) * τ) / (((4 : ℕ) : ℝ) * (1 : ℝ)))))) =
      ∫ τ : ℝ, ((boundaryCounterexamplePulse τ : ℂ) *
        (boundaryCounterexamplePulse (τ + (1 : ℝ) / 8) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 2))) := by
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only
    have hshift : τ - ((7 - ((8 : ℕ) : ℤ) : ℤ) : ℝ) * counterexampleParams.delayRes =
        τ + (1 : ℝ) / 8 := by
      simp [counterexampleParams, DDSystemParams.delayRes_def]
    have harg : -2 * Real.pi * Complex.I *
          ((((1 : ℤ) : ℝ) * τ) / (((4 : ℕ) : ℝ) * (1 : ℝ))) =
        -(Real.pi * Complex.I * (τ : ℂ) / 2) := by
      push_cast; ring
    rw [hshift, harg]
  rw [hint_eq]
  exact boundary_cross_integral_add_ne_zero

/-- Counterexample to Lemma 1 (, eq. (5), `icc2022_CR.tex:566-569`) on the boundary
regime `M - 2Q < |m| ≤ M - 1`, `0 < |n| ≤ N - 1`: for `M = 8, N = 4, Q = 1, T = 1` (which
satisfies `4 * Q ≤ M`), `m = 7`, and `n = 1`, `ddAmbiguityReal` is strictly nonzero. -/
theorem lemma1_boundary_counterexample :
    ∃ (P : DDSystemParams) (a : SqrtNyquistPulse P) (m n : ℤ),
      4 * P.Q ≤ P.M ∧
      (P.M : ℤ) - 2 * (P.Q : ℤ) < |m| ∧ |m| ≤ (P.M : ℤ) - 1 ∧
      0 < |n| ∧ |n| ≤ (P.N : ℤ) - 1 ∧
      ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m n ≠ 0 := by
  refine ⟨counterexampleParams, boundaryCounterexamplePulse, 7, 1,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [ambiguity_u_boundary_pos_formula boundaryCounterexamplePulse (by decide)
    (by decide) (by decide) 1, mul_ne_zero_iff]
  exact ⟨mul_ne_zero (Complex.exp_ne_zero _) boundary_Ico_sum_ne_zero, boundary_int_7_1_ne_zero⟩

/-- Counterexample witnessing the spurious `+T` / `ṁ = m - M` leading phase factor in Appendix A
eq. (12) (, `icc2022_CR.tex:724-726, 739`): for `M = 8, N = 4, Q = 1, T = 1`, `m = 7`,
and `n = 1`, the literal eq. (12) right-hand side with `ṁ = -1` in the leading exponential
differs from `ddAmbiguityReal` by the factor `e^{-j 2π / 4} = -i ≠ 1`. -/
theorem eq12_phase_prefactor_counterexample :
    ∃ (P : DDSystemParams) (a : SqrtNyquistPulse P) (m n : ℤ),
      4 * P.Q ≤ P.M ∧
      (P.M : ℤ) - 2 * (P.Q : ℤ) < m ∧ m ≤ (P.M : ℤ) - 1 ∧
      0 < |n| ∧ |n| ≤ (P.N : ℤ) - 1 ∧
      let mDot : ℤ := m - (P.M : ℤ)
      ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m n ≠
        Complex.exp (2 * Real.pi * Complex.I *
            (((mDot : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          (∑ nDot ∈ Finset.Ico 1 P.N,
            Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) *
          ∫ τ : ℝ, ((a τ : ℂ) * (a (τ - (mDot : ℝ) * P.delayRes) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T)))) := by
  refine ⟨counterexampleParams, boundaryCounterexamplePulse, 7, 1,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  dsimp only
  rw [ambiguity_u_boundary_pos_formula boundaryCounterexamplePulse (by decide)
    (by decide) (by decide) 1]
  intro heq
  have h1 := mul_right_cancel₀ boundary_int_7_1_ne_zero heq
  have h2 := mul_right_cancel₀ boundary_Ico_sum_ne_zero h1
  have hM : counterexampleParams.M = 8 := rfl
  have hN : counterexampleParams.N = 4 := rfl
  rw [hM, hN] at h2
  have hmul := congrArg (· * Complex.exp (Real.pi * Complex.I / 16)) h2
  rw [← Complex.exp_add, ← Complex.exp_add] at hmul
  have hexpL :
      2 * Real.pi * Complex.I *
          ((((7 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) / (((8 : ℕ) : ℝ) * ((4 : ℕ) : ℝ))) +
        Real.pi * Complex.I / 16 =
      (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have hexpR :
      2 * Real.pi * Complex.I *
          ((((7 - ((8 : ℕ) : ℤ) : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) /
            (((8 : ℕ) : ℝ) * ((4 : ℕ) : ℝ))) +
        Real.pi * Complex.I / 16 = 0 := by
    push_cast; ring
  rw [hexpL, hexpR, Complex.exp_zero] at hmul
  have hre := congrArg Complex.re hmul
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, Complex.one_re] at hre
  norm_num at hre

/-- Counterexample showing eq. (7) (, `icc2022_CR.tex:593-599`) fails in the
tail-boundary regime `m > M - 2Q` even when `0 ≤ (n : ℤ) - p.k < N` (no Doppler wrap-around) if
`NoTailSuffixLeak` is omitted: for `M = 8, N = 4, Q = 1, T = 1`, `L = 1`, a single identity path
`{h = 1, l = 0, k = 0}`, and a unit transmit symbol at `(m', n') = (0, 1)`, the matched-filter
output at `(m, n) = (7, 0)` is strictly nonzero whereas the eq. (7) RHS vanishes. -/
theorem eq7_tail_boundary_counterexample :
    ∃ (P : DDSystemParams) (a : SqrtNyquistPulse P)
      (X : Fin P.M → Fin P.N → ℂ) (paths : List DDChannelPath)
      (m : Fin P.M) (n : Fin P.N),
      4 * P.Q ≤ P.M ∧
      1 + 2 * P.Q ≤ P.M + 1 ∧
      (∀ p ∈ paths, p.l < 1) ∧
      (∀ p ∈ paths, 0 ≤ (n : ℤ) - p.k ∧ (n : ℤ) - p.k < (P.N : ℤ)) ∧
      ddMatchedFilter P (pulseTrain P a)
        (ddReceivedSignal P (cpPulseTrain P a) X paths 0) m n ≠
      (paths.map fun p ↦
        p.h * ddCyclicShiftSymbol P X ((m : ℤ) - (p.l : ℤ)) ((n : ℤ) - p.k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((p.k : ℝ) * ((m : ℝ) - (p.l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))).sum := by
  let a : SqrtNyquistPulse counterexampleParams := boundaryCounterexamplePulse
  let X : Fin counterexampleParams.M → Fin counterexampleParams.N → ℂ :=
    fun m' n' ↦ if (m' : ℕ) = 0 ∧ (n' : ℕ) = 1 then 1 else 0
  let p0 : DDChannelPath := { h := 1, l := 0, k := 0 }
  let m7 : Fin counterexampleParams.M := ⟨7, by decide⟩
  let n0 : Fin counterexampleParams.N := ⟨0, by decide⟩
  let m0 : Fin counterexampleParams.M := ⟨0, by decide⟩
  let n1 : Fin counterexampleParams.N := ⟨1, by decide⟩
  refine ⟨counterexampleParams, a, X, [p0], m7, n0, by decide, by decide, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    decide
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    decide
  · have hrhs :
        (([p0].map fun p ↦
          p.h * ddCyclicShiftSymbol counterexampleParams X ((m7 : ℤ) - (p.l : ℤ))
              ((n0 : ℤ) - p.k) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((p.k : ℝ) * ((m7 : ℝ) - (p.l : ℝ))) /
                ((counterexampleParams.M : ℝ) * (counterexampleParams.N : ℝ))))).sum) = 0 := by
      rw [List.map_singleton, List.sum_singleton, ddCyclicShiftSymbol_def]
      have hM8 : counterexampleParams.M = 8 := rfl
      have hN4 : counterexampleParams.N = 4 := rfl
      have hm7Z : (m7 : ℤ) = 7 := by simp [m7]
      have hn0Z : (n0 : ℤ) = 0 := by simp [n0]
      have hpl : (p0.l : ℤ) = 0 := rfl
      have hpk : p0.k = 0 := rfl
      have hnonneg : 0 ≤ (m7 : ℤ) - (p0.l : ℤ) := by rw [hm7Z, hpl]; norm_num
      have hmod1 : Int.natMod ((m7 : ℤ) - (p0.l : ℤ)) counterexampleParams.M = 7 := by
        rw [hm7Z, hpl, hM8]; decide
      have hmod2 : Int.natMod ((n0 : ℤ) - p0.k) counterexampleParams.N = 0 := by
        rw [hn0Z, hpk, hN4]; decide
      have hfin1 : (⟨Int.natMod ((m7 : ℤ) - (p0.l : ℤ)) counterexampleParams.M,
          Int.natMod_lt counterexampleParams.hM.ne'⟩ : Fin counterexampleParams.M) = m7 :=
        Fin.ext hmod1
      have hfin2 : (⟨Int.natMod ((n0 : ℤ) - p0.k) counterexampleParams.N,
          Int.natMod_lt counterexampleParams.hN.ne'⟩ : Fin counterexampleParams.N) = n0 :=
        Fin.ext hmod2
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnonneg)), hfin1, hfin2]
      simp [m7, X]
    rw [hrhs,
      ddMatchedFilter_ddReceivedSignal_eq_sum counterexampleParams a X [p0] MemLp.zero m7 n0,
      ddMatchedFilter_zero, add_zero, List.map_singleton, List.sum_singleton]
    have hsum_single :
        (∑ m' : Fin counterexampleParams.M, ∑ n' : Fin counterexampleParams.N,
          p0.h * X m' n' * ddPathKernelIntegral counterexampleParams a m7 m' n0 n' p0.l p0.k) =
        ddPathKernelIntegral counterexampleParams a m7 m0 n0 n1 0 0 := by
      rw [Finset.sum_eq_single m0]
      · rw [Finset.sum_eq_single n1]
        · simp [p0, X, m0, n1]
        · intro n' _ hn'
          have hne : (n' : ℕ) ≠ 1 := fun h ↦ hn' (Fin.ext (by simp [n1, h]))
          simp [X, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun n' _ ↦ ?_
        have hne : (m' : ℕ) ≠ 0 := fun h ↦ hm' (Fin.ext (by simp [m0, h]))
        simp [X, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum_single, ddPathKernelIntegral_def]
    let bad : Set ℝ :=
      ⋃ nDot ∈ Finset.range 4,
        {(7 / 8 : ℝ) + (nDot : ℝ) - 1 / 8, (7 / 8 : ℝ) + (nDot : ℝ) + 1 / 8}
    have hbad_null : volume bad = 0 :=
      ((Finset.finite_toSet (Finset.range 4)).biUnion fun _ _ ↦
        Set.toFinite _).measure_zero volume
    let term (nDot : ℕ) (t : ℝ) : ℂ :=
      (a (t - ((nDot + 1 : ℕ) : ℝ)) : ℂ) * (a (t - (7 / 8 : ℝ) - (nDot : ℝ)) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2)
    have hae :
        (fun t : ℝ ↦
          (cpPulseTrain counterexampleParams a
              (t - (((m0 : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℝ) * counterexampleParams.delayRes) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((n1 : ℝ) + ((0 : ℤ) : ℝ)) *
                (t - (((m0 : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℝ) * counterexampleParams.delayRes)) /
                ((counterexampleParams.N : ℝ) * counterexampleParams.T))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((0 : ℤ) : ℝ) * (m0 : ℝ)) /
                ((counterexampleParams.M : ℝ) * (counterexampleParams.N : ℝ)))) *
            (pulseTrain counterexampleParams a (t - (m7 : ℝ) * counterexampleParams.delayRes) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((n0 : ℝ) * (t - (m7 : ℝ) * counterexampleParams.delayRes)) /
                ((counterexampleParams.N : ℝ) * counterexampleParams.T)))) =ᵐ[volume]
        fun t : ℝ ↦ ∑ nDot ∈ Finset.range 3, term nDot t := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hbad_null
      by_contra hnot
      apply ht
      simp only [bad, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, not_exists,
        not_or] at hnot
      have hΔ : counterexampleParams.delayRes = (1 : ℝ) / 8 := by
        simp [counterexampleParams, DDSystemParams.delayRes_def]
      have hQ1 : counterexampleParams.Q = 1 := rfl
      have hT : counterexampleParams.T = 1 := rfl
      have hN : counterexampleParams.N = 4 := rfl
      have hm7 : (m7 : ℝ) * counterexampleParams.delayRes = 7 / 8 := by
        simp [m7, hΔ]; norm_num
      have hterm1 : cpPulseTrain counterexampleParams a
          (t - (((m0 : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℝ) * counterexampleParams.delayRes) =
          cpPulseTrain counterexampleParams a t := by
        congr 2; simp [m0]
      have hterm2 :
          Complex.exp (2 * Real.pi * Complex.I *
            ((((n1 : ℝ) + ((0 : ℤ) : ℝ)) *
              (t - (((m0 : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℝ) * counterexampleParams.delayRes)) /
              ((counterexampleParams.N : ℝ) * counterexampleParams.T))) =
          Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) := by
        congr 1; simp [n1, m0, hN, hT]; ring
      have hterm3 :
          Complex.exp (2 * Real.pi * Complex.I *
            ((((0 : ℤ) : ℝ) * (m0 : ℝ)) /
              ((counterexampleParams.M : ℝ) * (counterexampleParams.N : ℝ)))) = 1 := by
        simp
      have hterm4 :
          pulseTrain counterexampleParams a (t - (m7 : ℝ) * counterexampleParams.delayRes) =
          pulseTrain counterexampleParams a (t - 7 / 8) := by
        rw [hm7]
      have hterm5 :
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n0 : ℝ) * (t - (m7 : ℝ) * counterexampleParams.delayRes)) /
              ((counterexampleParams.N : ℝ) * counterexampleParams.T))) = 1 := by
        simp [n0]
      rw [hterm1, hterm2, hterm3, hterm4, hterm5, mul_one, mul_one]
      simp only [cpPulseTrain_apply, pulseTrain_apply, hN, hT, mul_one, Complex.ofReal_sum,
        Finset.sum_mul, Finset.mul_sum]
      have hsum4 :
          (∑ nDot ∈ Finset.range 4, ∑ j ∈ Finset.range 5,
            (a (t - (((j : ℤ) - 1 : ℤ) : ℝ)) : ℂ) *
              Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) *
              (a (t - 7 / 8 - (nDot : ℝ)) : ℂ)) =
          ∑ nDot ∈ Finset.range 4,
            if hn3 : nDot < 3 then term nDot t else 0 := by
        refine Finset.sum_congr rfl fun nDot hnDot ↦ ?_
        have hnDot_lt : nDot < 4 := Finset.mem_range.mp hnDot
        have hj_zero : ∀ j ∈ Finset.range 5, j ≠ nDot + 2 →
            (a (t - (((j : ℤ) - 1 : ℤ) : ℝ)) : ℂ) *
              Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) *
              (a (t - 7 / 8 - (nDot : ℝ)) : ℂ) = 0 := by
          intro j _ hjne
          by_contra hnz
          have ha1 : |t - (((j : ℤ) - 1 : ℤ) : ℝ)| ≤ (1 : ℝ) / 8 := by
            by_contra hgt; push Not at hgt
            have ha0 : a (t - (((j : ℤ) - 1 : ℤ) : ℝ)) = 0 := by
              apply a.eq_zero_of_abs_gt
              rw [hQ1, hΔ, Nat.cast_one, one_mul]
              exact hgt
            rw [ha0, Complex.ofReal_zero, zero_mul, zero_mul] at hnz
            exact hnz rfl
          have ha2_le : |t - 7 / 8 - (nDot : ℝ)| ≤ (1 : ℝ) / 8 := by
            by_contra hgt; push Not at hgt
            have ha0 : a (t - 7 / 8 - (nDot : ℝ)) = 0 := by
              apply a.eq_zero_of_abs_gt
              rw [hQ1, hΔ, Nat.cast_one, one_mul]
              exact hgt
            rw [ha0, Complex.ofReal_zero, mul_zero] at hnz
            exact hnz rfl
          have ha2 : |t - 7 / 8 - (nDot : ℝ)| < (1 : ℝ) / 8 := by
            refine lt_of_le_of_ne ha2_le fun heq ↦ ?_
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mp heq with hp | hn
            · exact (hnot nDot hnDot).2 (by linarith)
            · exact (hnot nDot hnDot).1 (by linarith)
          have hdist : |(((j : ℤ) - 1 - (nDot : ℤ) : ℤ) : ℝ) - 7 / 8| < 1 / 4 := by
            have heq : (((j : ℤ) - 1 - (nDot : ℤ) : ℤ) : ℝ) - 7 / 8 =
                (t - 7 / 8 - (nDot : ℝ)) - (t - (((j : ℤ) - 1 : ℤ) : ℝ)) := by
              push_cast; ring
            rw [heq]
            calc |(t - 7 / 8 - (nDot : ℝ)) - (t - (((j : ℤ) - 1 : ℤ) : ℝ))|
                ≤ |t - 7 / 8 - (nDot : ℝ)| + |t - (((j : ℤ) - 1 : ℤ) : ℝ)| := abs_sub _ _
              _ < 1 / 8 + 1 / 8 := by linarith
              _ = 1 / 4 := by norm_num
          rw [abs_lt] at hdist
          push_cast at hdist
          have hq : ((j : ℤ) - 1 - (nDot : ℤ)) = 1 := by
            have hlo : ((5 : ℝ) / 8) < (j : ℝ) - 1 - (nDot : ℝ) := by linarith
            have hhi : (j : ℝ) - 1 - (nDot : ℝ) < (9 : ℝ) / 8 := by linarith
            have hloZ : (0 : ℤ) < (j : ℤ) - 1 - (nDot : ℤ) := by
              by_contra h
              have : (((j : ℤ) - 1 - (nDot : ℤ) : ℤ) : ℝ) ≤ 0 := by
                exact_mod_cast (not_lt.mp h)
              push_cast at this
              linarith
            have hhiZ : (j : ℤ) - 1 - (nDot : ℤ) < 2 := by
              by_contra h
              have : (2 : ℝ) ≤ (((j : ℤ) - 1 - (nDot : ℤ) : ℤ) : ℝ) := by
                exact_mod_cast (not_lt.mp h)
              push_cast at this
              linarith
            omega
          omega
        split_ifs with hn3
        · have hjmem : nDot + 2 ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (nDot + 2) (fun j hj hjne ↦ hj_zero j hj hjne)
            (fun h ↦ False.elim (h hjmem))]
          dsimp only [term]
          have hcast : ((((nDot + 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = ((nDot + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hcast]; ring
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj5 : j < 5 := Finset.mem_range.mp hj
          exact hj_zero j hj (by omega)
      have h4_eq_3 :
          (∑ nDot ∈ Finset.range 4, if nDot < 3 then term nDot t else 0) =
          ∑ nDot ∈ Finset.range 3, term nDot t := by
        rw [Finset.sum_range_succ]
        have hlt3 : ∀ nDot ∈ Finset.range 3,
            (if nDot < 3 then term nDot t else 0) = term nDot t := fun nDot hn ↦
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_range.mp hn))
        rw [Finset.sum_congr rfl hlt3,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), add_zero]
      exact hsum4.trans h4_eq_3
    have hint_term : ∀ nDot ∈ Finset.range 3, Integrable (term nDot) volume := by
      intro nDot _
      have hbase : Integrable (fun t : ℝ ↦
          a (t - ((nDot + 1 : ℕ) : ℝ)) * a (t - (7 / 8 : ℝ) - (nDot : ℝ))) volume := by
        have h0 := (a.integrable_mul_shift (-((1 : ℝ) / 8))).comp_sub_right
          (((nDot + 1 : ℕ) : ℝ))
        refine h0.congr (.of_forall fun t ↦ ?_)
        dsimp only
        have ht : t - ((nDot + 1 : ℕ) : ℝ) - -((1 : ℝ) / 8) = t - (7 / 8 : ℝ) - (nDot : ℝ) := by
          push_cast; ring
        rw [ht]
      have hbase_c : Integrable (fun t : ℝ ↦
          (a (t - ((nDot + 1 : ℕ) : ℝ)) : ℂ) * (a (t - (7 / 8 : ℝ) - (nDot : ℝ)) : ℂ))
          volume := by
        simpa [Complex.ofReal_mul] using hbase.ofReal (𝕜 := ℂ)
      have hexp : AEStronglyMeasurable
          (fun t : ℝ ↦ Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2)) volume :=
        (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      refine (hbase_c.bdd_mul (c := (1 : ℝ)) hexp
        (ae_of_all _ fun t ↦ ?_)).congr (.of_forall fun t ↦ ?_)
      · have ha : Real.pi * Complex.I * (t : ℂ) / 2 =
            (((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [ha, Complex.norm_exp_ofReal_mul_I]
      · dsimp only [term]; ring
    rw [integral_congr_ae hae, integral_finsetSum _ hint_term]
    have hfactor : ∀ nDot ∈ Finset.range 3,
        (∫ t : ℝ, term nDot t) =
        Complex.exp (2 * Real.pi * Complex.I * ((nDot : ℝ) / 4)) *
          Complex.exp (2 * Real.pi * Complex.I * (7 / 32 : ℝ)) *
          ∫ τ : ℝ, ((a (τ - (1 : ℝ) / 8) : ℂ) * (a τ : ℂ) *
            Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 2)) := by
      intro nDot _
      rw [← integral_const_mul]
      have harg : (fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((nDot : ℝ) / 4)) *
            Complex.exp (2 * Real.pi * Complex.I * (7 / 32 : ℝ)) *
            ((a (t - (1 : ℝ) / 8) : ℂ) * (a t : ℂ) *
              Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2))) =
          fun t : ℝ ↦ term nDot (t + (7 / 8 : ℝ) + (nDot : ℝ)) := by
        ext t
        dsimp only [term]
        have ha1 : (t + 7 / 8 + (nDot : ℝ)) - ((nDot + 1 : ℕ) : ℝ) = t - 1 / 8 := by
          push_cast; ring
        have ha2 : (t + 7 / 8 + (nDot : ℝ)) - 7 / 8 - (nDot : ℝ) = t := by ring
        have hexp :
            Complex.exp (2 * Real.pi * Complex.I * ((nDot : ℝ) / 4)) *
              Complex.exp (2 * Real.pi * Complex.I * (7 / 32 : ℝ)) *
              Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) =
            Complex.exp (Real.pi * Complex.I * ((t + 7 / 8 + (nDot : ℝ) : ℝ) : ℂ) / 2) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [ha1, ha2, ← hexp]
        ring
      rw [harg]
      simpa [add_assoc] using
        (integral_add_right_eq_self (term nDot) ((7 / 8 : ℝ) + (nDot : ℝ))).symm
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, ← Finset.sum_mul, mul_ne_zero_iff]
    refine ⟨mul_ne_zero ?_ (Complex.exp_ne_zero _), boundary_cross_integral_sub_ne_zero⟩
    have hsum_im :
        (∑ nDot ∈ Finset.range 3,
          Complex.exp (2 * Real.pi * Complex.I * ((nDot : ℝ) / 4))).im = (1 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.add_im]
      have him : ∀ k : ℕ,
          (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / 4))).im =
          Real.sin (Real.pi * (k : ℝ) / 2) := by
        intro k
        have ha : 2 * Real.pi * Complex.I * ((k : ℝ) / 4) =
            (((Real.pi * (k : ℝ) / 2 : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [ha, Complex.exp_ofReal_mul_I_im]
      rw [him 0, him 1, him 2]
      have h0 : Real.pi * ((0 : ℕ) : ℝ) / 2 = 0 := by norm_num
      have h1 : Real.pi * ((1 : ℕ) : ℝ) / 2 = Real.pi / 2 := by norm_num
      have h2 : Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi := by norm_num
      rw [h0, h1, h2, Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi]
      norm_num
    intro h0
    rw [h0, Complex.zero_im] at hsum_im
    linarith

/-! ### 4. Doppler Wrap-Around Counterexample to Unqualified Eq. (7) -/

/-- Counterexample to the unwrapped statement of eq. (7) (,
`icc2022_CR.tex:593-599`) when `(n : ℤ) - k_p` wraps modulo `N`: even under `4 * Q ≤ M`,
`m ≤ M - 2Q`, `2 * |k_p| < N`, `NoCrossDelayOverlap`, and `NoTailSuffixLeak`, for
`M = 8, N = 4, Q = 1, T = 1`, `L = 1` (`L + 2Q ≤ M + 1`), a single unit path with delay
`l_p = 0` and Doppler `k_p = 1`, and a unit symbol at `(m', n') = (0, 3)`, the matched-filter
output at `(m, n) = (0, 0)` equals `(8 / π) * sin(π / 8) ≠ 1`. -/
theorem eq7_doppler_wrap_counterexample :
    ∃ (P : DDSystemParams) (a : SqrtNyquistPulse P)
      (X : Fin P.M → Fin P.N → ℂ) (paths : List DDChannelPath)
      (m : Fin P.M) (n : Fin P.N),
      4 * P.Q ≤ P.M ∧
      1 + 2 * P.Q ≤ P.M + 1 ∧
      (m : ℕ) ≤ P.M - 2 * P.Q ∧
      (∀ p ∈ paths, p.l < 1 ∧ 2 * Int.natAbs p.k < P.N) ∧
      (∀ p ∈ paths, NoCrossDelayOverlap P X m p.l ∧ NoTailSuffixLeak P X m p.l) ∧
      ddMatchedFilter P (pulseTrain P a)
        (ddReceivedSignal P (cpPulseTrain P a) X paths 0) m n ≠
      (paths.map fun p ↦
        p.h * ddCyclicShiftSymbol P X ((m : ℤ) - (p.l : ℤ)) ((n : ℤ) - p.k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((p.k : ℝ) * ((m : ℝ) - (p.l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))).sum := by
  let a : SqrtNyquistPulse counterexampleParams := SqrtNyquistPulse.rect counterexampleParams
  let X : Fin counterexampleParams.M → Fin counterexampleParams.N → ℂ :=
    fun m' n' ↦ if (m' : ℕ) = 0 ∧ (n' : ℕ) = 3 then 1 else 0
  let p0 : DDChannelPath := { h := 1, l := 0, k := 1 }
  let m0 : Fin counterexampleParams.M := ⟨0, by decide⟩
  let n0 : Fin counterexampleParams.N := ⟨0, by decide⟩
  have hno_ov : ∀ p ∈ [p0], NoCrossDelayOverlap counterexampleParams X m0 p.l := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    rw [noCrossDelayOverlap_def]
    intro m' hne0 _
    right
    intro n'
    have hm'0 : (m' : ℕ) ≠ 0 := by
      intro h
      apply hne0
      simp [m0, p0, h]
    simp [X, hm'0]
  refine ⟨counterexampleParams, a, X, [p0], m0, n0, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    decide
  · intro p hp
    refine ⟨hno_ov p hp, ?_⟩
    exact noTailSuffixLeak_of_le counterexampleParams X
      (by decide : (m0 : ℕ) ≤ counterexampleParams.M - 2 * counterexampleParams.Q) p.l
  · rw [ddDemod_eq_sum_general counterexampleParams a X [p0] MemLp.zero m0 n0 (L := 1)
        (by decide) (fun p hp ↦ by simp only [List.mem_singleton] at hp; subst hp; decide) hno_ov,
      ddMatchedFilter_zero, add_zero]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hM8 : counterexampleParams.M = 8 := rfl
    have hN4 : counterexampleParams.N = 4 := rfl
    have hm0Z : (m0 : ℤ) = 0 := by simp [m0]
    have hm0R : (m0 : ℝ) = 0 := by simp [m0]
    have hpl : p0.l = 0 := rfl
    have hpk : p0.k = 1 := rfl
    have hph : p0.h = 1 := rfl
    rw [hph, hpl, hpk, hm0Z, hm0R]
    have hdiv : -(((0 : ℤ) - 1) / (counterexampleParams.N : ℤ)) = 1 := by
      rw [hN4]; decide
    have hsym : ddCyclicShiftSymbol counterexampleParams X ((0 : ℤ) - 0) ((0 : ℤ) - 1) = 1 := by
      rw [ddCyclicShiftSymbol_def]
      dsimp only
      rw [sub_self, ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))]
      have hnat1 : Int.natMod 0 counterexampleParams.M = 0 := by
        rw [hM8]; decide
      have hnat2 : Int.natMod ((0 : ℤ) - 1) counterexampleParams.N = 3 := by
        rw [hN4]; decide
      have hfin1 : (⟨Int.natMod 0 counterexampleParams.M,
          Int.natMod_lt counterexampleParams.hM.ne'⟩ : Fin counterexampleParams.M) = m0 :=
        Fin.ext hnat1
      have hfin2 : (⟨Int.natMod ((0 : ℤ) - 1) counterexampleParams.N,
          Int.natMod_lt counterexampleParams.hN.ne'⟩ : Fin counterexampleParams.N) =
          ⟨3, by rw [hN4]; decide⟩ :=
        Fin.ext hnat2
      rw [hfin1, hfin2]
      simp [X, m0]
    have hexp0 : Complex.exp (2 * Real.pi * Complex.I *
        (((1 : ℤ) : ℝ) * ((0 : ℝ) - (0 : ℝ)) /
          ((counterexampleParams.M : ℝ) * (counterexampleParams.N : ℝ)))) = 1 := by
      simp
    rw [hdiv, hsym, hexp0, one_mul, mul_one, mul_one]
    intro hwrap1
    simp only [mul_one] at hwrap1
    have hre := congrArg Complex.re hwrap1
    have hT1 : counterexampleParams.T = 1 := rfl
    rw [dopplerWrapFactor_apply, hN4, hT1, Complex.one_re] at hre
    have hre_calc :
        (((4 : ℕ) : ℂ) * ∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ)))).re =
        (8 / Real.pi) * Real.sin (Real.pi / 8) := by
      have hfun : ∀ τ : ℝ, (((a τ : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ)))).re =
          (a τ) ^ 2 * Real.cos (2 * Real.pi * τ) := by
        intro τ
        have harg : 2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ)) =
            (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      have hint_a : Integrable (fun τ : ℝ ↦ ((a τ : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ)))) volume := by
        have hsq : Integrable (fun τ : ℝ ↦ (a τ) ^ 2) volume := by
          simpa [sq] using a.integrable_mul_shift 0
        have hsq_c : Integrable (fun τ : ℝ ↦ ((a τ : ℂ) ^ 2)) volume := by
          simpa [Complex.ofReal_pow] using hsq.ofReal (𝕜 := ℂ)
        have hexp : AEStronglyMeasurable
            (fun τ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ))))
            volume :=
          (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
        refine (hsq_c.bdd_mul (c := (1 : ℝ)) hexp
          (ae_of_all _ fun τ ↦ ?_)).congr (.of_forall fun τ ↦ by dsimp only; ring)
        have harg : 2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ)) =
            (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hre_int' : (∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ)))).re =
          ∫ τ : ℝ, (a τ) ^ 2 * Real.cos (2 * Real.pi * τ) := by
        have hcomm : (∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ)))).re =
            ∫ τ : ℝ, (((a τ : ℂ) ^ 2) *
              Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * τ / (1 : ℝ)))).re := by
          simpa using (Complex.reCLM.integral_comp_comm hint_a).symm
        rw [hcomm]
        exact integral_congr_ae (.of_forall hfun)
      rw [Complex.mul_re, show ((4 : ℕ) : ℂ).re = 4 by norm_num,
        show ((4 : ℕ) : ℂ).im = 0 by norm_num, zero_mul, sub_zero, hre_int']
      have hrect_sq : ∀ τ : ℝ, (a τ) ^ 2 * Real.cos (2 * Real.pi * τ) =
          Set.indicator (Set.Icc (-(1 / 16 : ℝ)) (1 / 16))
            (fun t ↦ (2 : ℝ) * Real.cos (2 * Real.pi * t)) τ := by
        intro τ
        have hΔ : counterexampleParams.delayRes = (1 : ℝ) / 8 := by
          simp [counterexampleParams, DDSystemParams.delayRes_def]
        have hNΔ : (counterexampleParams.N : ℝ) * counterexampleParams.delayRes =
            (1 : ℝ) / 2 := by
          rw [hΔ]; norm_num [counterexampleParams]
        dsimp only [a]
        rw [SqrtNyquistPulse.rect_apply, hNΔ, hΔ]
        have hhalf : ((1 : ℝ) / 8) / 2 = (1 : ℝ) / 16 := by norm_num
        rw [hhalf]
        by_cases hτ : τ ∈ Set.Icc (-(1 / 16 : ℝ)) (1 / 16)
        · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
          have hsq2 : (1 / Real.sqrt ((1 : ℝ) / 2)) ^ 2 = (2 : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
            norm_num
          rw [hsq2]
        · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, zero_pow two_ne_zero,
            zero_mul]
      simp_rw [hrect_sq]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num)]
      have hderiv : ∀ t ∈ Set.uIcc (-(1 / 16 : ℝ)) (1 / 16),
          HasDerivAt (fun x : ℝ ↦ (1 / Real.pi) * Real.sin (2 * Real.pi * x))
            ((2 : ℝ) * Real.cos (2 * Real.pi * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        have h2 := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1
        exact (h2.const_mul (1 / Real.pi)).congr_deriv (by
          field_simp [Real.pi_ne_zero])
      have hcont_cos : Continuous (fun x : ℝ ↦ (2 : ℝ) * Real.cos (2 * Real.pi * x)) :=
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id'))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_cos.intervalIntegrable _ _)]
      have hsin1 : 2 * Real.pi * (1 / 16 : ℝ) = Real.pi / 8 := by ring
      have hsin2 : 2 * Real.pi * (-(1 / 16 : ℝ)) = -(Real.pi / 8) := by ring
      rw [hsin1, hsin2, Real.sin_neg]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hre_calc] at hre
    have hlt : (8 / Real.pi) * Real.sin (Real.pi / 8) < (8 / Real.pi) * (Real.pi / 8) :=
      mul_lt_mul_of_pos_left (Real.sin_lt (by positivity)) (by positivity)
    have hprod : (8 / Real.pi) * (Real.pi / 8) = 1 := by
      field_simp [Real.pi_ne_zero]
    linarith

end Papers.arxiv_2206_13382
end
end
