module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.TruncatedUnitary.Weak
public import Papers.arxiv_2206_08815.TruncatedUnitary.Strong

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncated Unitary Ensembles (Propositions 1.6 and 1.7, Erratum 4)

This module re-exports `TruncatedUnitary.Weak` (weak non-unitarity moments and bulk limits) and
`TruncatedUnitary.Strong` (strong non-unitarity suitability, Theorem 1.2 bulk/edge specializations,
and Proposition 1.7 microscopic origin limits), and proves the remaining parts of Proposition 1.6:

1. **Weak non-unitarity edge scaling limits (`\eqref{VN truncated weak edge}`)**:
   `tendsto_weakTruncated_complexNumberVariance_edge` and
   `tendsto_weakTruncated_symplecticNumberVariance_edge`.
2. **Small-$a$ expected disc-count asymptotics and Erratum 4 (`ABEv2.tex` line 712)**:
   `isEquivalent_weakTruncated_complexExpected_nhdsGT_zero`, the repaired $\beta = 4$ asymptotic
   `isEquivalent_weakTruncated_symplecticExpected_nhdsGT_zero`, and the concrete counterexample
   `erratum_weakTruncated_symplectic_small_a`.
3. **Degeneration to circular ensembles as $c \to -1^+$ (`ABEv2.tex` line 703)**: vanishing of the
   weak bulk and edge limiting variances (`tendsto_weakTruncated_bulk_limit_nhdsGT_neg_one` and
   `tendsto_weakTruncated_edge_limit_nhdsGT_neg_one`).

## Main declarations

* `Papers.arxiv_2206_08815.tendsto_weakTruncated_complexNumberVariance_edge`,
  `Papers.arxiv_2206_08815.tendsto_weakTruncated_symplecticNumberVariance_edge`
* `Papers.arxiv_2206_08815.isEquivalent_weakTruncated_complexExpected_nhdsGT_zero`,
  `Papers.arxiv_2206_08815.isEquivalent_weakTruncated_symplecticExpected_nhdsGT_zero`,
  `Papers.arxiv_2206_08815.erratum_weakTruncated_symplectic_small_a`
* `Papers.arxiv_2206_08815.tendsto_weakTruncated_bulk_limit_nhdsGT_neg_one`,
  `Papers.arxiv_2206_08815.tendsto_weakTruncated_complexVariance_limit_nhdsGT_neg_one`,
  `Papers.arxiv_2206_08815.tendsto_weakTruncated_symplecticVariance_limit_nhdsGT_neg_one`,
  `Papers.arxiv_2206_08815.tendsto_weakTruncated_edge_limit_nhdsGT_neg_one`

## Source correspondence

* `ABEv2.tex`, Section 1.4 (Proposition 1.6,
  `\eqref{VN truncated weak edge}`, lines 689–712) and Section 4.3 (lines 1739–1756).

## Formalization Notes

* `ABEv2.tex` line 712 states for Proposition 1.6(ii) that as $a \to 0^+$, the weak non-unitarity
  limiting expected count satisfies $E^{(\beta)}(a) \sim a^2 / B(\beta/2, c + 1)$. While valid for
  $\beta = 2$, for $\beta = 4$ the leading incomplete Beta term is $I_{a^2}(2, c + 1) \sim
  a^4 / (2 B(2, c + 1))$. Theorem `erratum_weakTruncated_symplectic_small_a` shows at $\beta = 4$,
  $c = 0$ that $E^{(4)}(a) = a^4 / (1 - a^4)$ on $(0, 1)$, refuting $a^2 / B(2, 1)$, and
  `isEquivalent_weakTruncated_symplecticExpected_nhdsGT_zero` proves the repaired asymptotic.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set ProbabilityTheory
open scoped Nat Real Topology

namespace Papers.arxiv_2206_08815

/-! ### 1. Weak edge scaling limits (`\eqref{VN truncated weak edge}`) -/

private def unitIntervalStep (N : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ico (0 : ℝ) 1 then f ⌊(N : ℝ) * t⌋₊ else 0

private lemma unitIntervalStep_eq_sum {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) (t : ℝ) :
    unitIntervalStep N f t = ∑ j ∈ Finset.range N,
      (Ico ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ))).indicator (fun _ ↦ f j) t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases ht : t ∈ Ico (0 : ℝ) 1
  · rw [unitIntervalStep, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    let k : ℕ := ⌊(N : ℝ) * t⌋₊
    have hkN : k < N := by
      have h1 : (N : ℝ) * t < (N : ℝ) := by nlinarith [ht.2]
      exact Nat.floor_lt' (by omega) |>.mpr h1
    have htk : t ∈ Ico ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      refine ⟨(div_le_iff₀' hN_pos).mpr (Nat.floor_le (mul_nonneg hN_pos.le ht.1)), ?_⟩
      rw [lt_div_iff₀' hN_pos]; push_cast; exact Nat.lt_floor_add_one _
    rw [Finset.sum_eq_single k]
    · rw [indicator_of_mem htk]
    · intro j _ hjk
      refine indicator_of_notMem (fun hj ↦ hjk ?_) _
      have h1 : (j : ℝ) < (k + 1 : ℕ) := by
        have := (div_le_iff₀' hN_pos).mp hj.1 |>.trans_lt ((lt_div_iff₀' hN_pos).mp htk.2)
        exact_mod_cast this
      have h2 : (k : ℝ) < (j + 1 : ℕ) := by
        have := (div_le_iff₀' hN_pos).mp htk.1 |>.trans_lt ((lt_div_iff₀' hN_pos).mp hj.2)
        exact_mod_cast this
      exact_mod_cast Nat.le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h1))
        (Nat.lt_succ_iff.mp (by exact_mod_cast h2))
    · intro hk_not; exact absurd (Finset.mem_range.mpr hkN) hk_not
  · rw [unitIntervalStep, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    symm; refine Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hjt ↦ ht ?_) _
    have hjN : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    exact ⟨(div_nonneg (Nat.cast_nonneg j) hN_pos.le).trans hjt.1,
      hjt.2.trans_le ((div_le_one hN_pos).mpr hjN)⟩

private lemma setIntegral_Ioo_unitIntervalStep {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∫ t in Ioo (0 : ℝ) 1, unitIntervalStep N f t) =
      1 / (N : ℝ) * ∑ j ∈ Finset.range N, f j := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : (fun t : ℝ ↦ unitIntervalStep N f t) = fun t ↦ ∑ j ∈ Finset.range N,
      (Ico ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ))).indicator (fun _ ↦ f j) t :=
    funext (unitIntervalStep_eq_sum hN f)
  have hint : ∀ j ∈ Finset.range N, Integrable
      ((Ico ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ))).indicator (fun _ ↦ f j))
      volume := fun j _ ↦
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hIoo : (∫ t in Ioo (0 : ℝ) 1, unitIntervalStep N f t) =
      ∫ t : ℝ, unitIntervalStep N f t := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    by_cases ht_mem : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht_mem]
    · have ht_not : t ∉ Ico (0 : ℝ) 1 := fun ⟨h0, h1⟩ ↦
        ht_mem ⟨lt_of_le_of_ne h0 ht0.symm, h1⟩
      rw [indicator_of_notMem ht_mem, unitIntervalStep,
        ite_eq_right_iff.mpr (fun h ↦ absurd h ht_not)]
  rw [hIoo, hsum, integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico, smul_eq_mul]
  have hsub : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    push_cast; field_simp [hN_pos.ne']; ring
  rw [hsub, max_eq_left (by positivity)]

private lemma tendsto_weakTruncated_edge_aux {d : ℕ} (hd : 1 ≤ d) {c S : ℝ} (hc : -1 < c)
    (hS : 0 ≤ S) :
    Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) *
        momentVarianceSum d N (weakTruncatedPotential c N) (1 - S / (2 * (d : ℝ) * (N : ℝ))))
      atTop
      (𝓝 ((1 / S) * ∫ u in (0 : ℝ)..S,
        TauCeti.regularizedGamma (c + 1) u * Real.regularizedUpperGamma (c + 1) u)) := by
  rcases eq_or_lt_of_le hS with rfl | hS_pos
  · simp only [zero_div, sub_zero, intervalIntegral.integral_same, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hzero : momentVarianceSum d N (weakTruncatedPotential c N) 1 = 0 := by
      rw [momentVarianceSum_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsq := sq (planarMoment N (weakTruncatedPotential c N) (d * j + (d - 1)))
      rw [hsq, ← div_mul_div_comm,
        upperTruncMoment_div_planarMoment_weakTruncated hc hN (d * j + (d - 1))
          ⟨zero_le_one, le_rfl⟩,
        one_pow, sub_self,
        TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos (by linarith) _ le_rfl, mul_zero]
    rw [hzero, mul_zero]
  · let a_seq : ℕ → ℝ := fun N ↦ 1 - S / (2 * (d : ℝ) * (N : ℝ))
    let term (N j : ℕ) : ℝ :=
      TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (c + 1) (a_seq N ^ 2) *
        TauCeti.regularizedIncompleteBeta (c + 1) ((d : ℝ) * ((j : ℝ) + 1)) (1 - a_seq N ^ 2)
    let F : ℕ → ℝ → ℝ := fun N t ↦ unitIntervalStep N (term N) t
    let F_lim : ℝ → ℝ := fun t ↦
      TauCeti.regularizedGamma (c + 1) (S * t) * Real.regularizedUpperGamma (c + 1) (S * t)
    have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hmeas_F : ∀ N : ℕ, AEStronglyMeasurable (F N) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      intro N
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have hF0 : ∀ t ∈ Ioo (0 : ℝ) 1, F 0 t = term 0 0 := fun t ht ↦ by
          dsimp [F, unitIntervalStep]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht.1.le, ht.2⟩ h)]; simp
        exact aestronglyMeasurable_const.congr
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hF0 t ht).symm)
      · rw [show F N = ∑ j ∈ Finset.range N,
          (Ico ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ))).indicator (fun _ ↦ term N j)
            from by ext t; simp [F, unitIntervalStep_eq_sum hN (term N)]]
        exact (Finset.aestronglyMeasurable_sum _ fun _ _ ↦
          aestronglyMeasurable_const.indicator measurableSet_Ico).mono_measure
          Measure.restrict_le_self
    have hbound : ∀ N : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖F N t‖ ≤ (1 : ℝ) :=
      fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        dsimp [F, unitIntervalStep]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht.1.le, ht.2⟩ h),
          abs_of_nonneg (mul_nonneg (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
            (TauCeti.regularizedIncompleteBeta_nonneg _ _ _))]
        exact (mul_le_mul (TauCeti.regularizedIncompleteBeta_le_one _ _ _)
          (TauCeti.regularizedIncompleteBeta_le_one _ _ _)
          (TauCeti.regularizedIncompleteBeta_nonneg _ _ _) zero_le_one).trans_eq (mul_one 1)
    have hlim_ae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun N : ℕ ↦ F N t) atTop (𝓝 (F_lim t)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have hfloor : Tendsto (fun N : ℕ ↦ ((⌊(N : ℝ) * t⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ))
          atTop (𝓝 t) := by
        have h1 : Tendsto (fun N : ℕ ↦ t + (1 : ℝ) / (N : ℝ)) atTop (𝓝 t) := by
          simpa using (tendsto_const_nhds (x := t)).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          refine (le_div_iff₀ hN_pos).mpr ?_
          push_cast; linarith [Nat.lt_floor_add_one ((N : ℝ) * t)]
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          refine (div_le_iff₀ hN_pos).mpr ?_
          push_cast; field_simp [hN_pos.ne']
          linarith [Nat.floor_le (mul_nonneg hN_pos.le ht.1.le)]
      let M_seq : ℕ → ℝ := fun N ↦ (d : ℝ) * ((⌊(N : ℝ) * t⌋₊ + 1 : ℕ) : ℝ)
      let x_seq : ℕ → ℝ := fun N ↦ 1 - a_seq N ^ 2
      have hM_top : Tendsto M_seq atTop atTop := by
        have h1 : Tendsto (fun N : ℕ ↦
            (N : ℝ) * ((d : ℝ) * (((⌊(N : ℝ) * t⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ)))) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_pos (mul_pos (by positivity) ht.1)
            (hfloor.const_mul (d : ℝ))
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
        dsimp [M_seq]; field_simp [hN_ne]
      have hx_nonneg : ∀ᶠ N : ℕ in atTop, 0 ≤ x_seq N := by
        filter_upwards [eventually_ge_atTop (Nat.ceil S + 1)] with N hN
        have hN1 : 1 ≤ N := by omega
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        have hS_le : S / (2 * (d : ℝ) * (N : ℝ)) ≤ 1 := by
          have hN1 : S ≤ (N : ℝ) :=
            (Nat.le_ceil S).trans (by exact_mod_cast (by omega : Nat.ceil S ≤ N))
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          exact (div_le_one (by positivity)).mpr (by nlinarith)
        have ha_mem : a_seq N ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hS_le, sub_le_self _ (by positivity)⟩
        dsimp [x_seq]; nlinarith [ha_mem.1, ha_mem.2]
      have hMx : Tendsto (fun N : ℕ ↦ M_seq N * x_seq N) atTop (𝓝 (S * t)) := by
        have hS_tend :
            Tendsto (fun N : ℕ ↦ S - S ^ 2 / (4 * (d : ℝ) * (N : ℝ))) atTop (𝓝 S) := by
          simpa using tendsto_const_nhds.sub
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 4 * (d : ℝ))))
        have hmul := hfloor.mul hS_tend
        rw [mul_comm t S] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
        have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
        dsimp [M_seq, x_seq, a_seq]; field_simp [hN_ne, hd_ne]; ring
      have hP := tendsto_regularizedIncompleteBeta_of_tendsto_mul (by linarith : 0 < c + 1)
        hx_nonneg hM_top hMx
      have hQ : Tendsto
          (fun N : ℕ ↦ 1 - TauCeti.regularizedIncompleteBeta (c + 1) (M_seq N) (x_seq N))
          atTop (𝓝 (Real.regularizedUpperGamma (c + 1) (S * t))) := by
        rw [Real.regularizedUpperGamma_eq_one_sub (by linarith)]
        exact tendsto_const_nhds.sub hP
      refine (hP.mul hQ).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      have hM_pos : 0 < M_seq N := by dsimp [M_seq]; positivity
      have h1x : 1 - x_seq N = a_seq N ^ 2 := by dsimp [x_seq]; ring
      have hsym' : 1 - TauCeti.regularizedIncompleteBeta (c + 1) (M_seq N) (x_seq N) =
          TauCeti.regularizedIncompleteBeta (M_seq N) (c + 1) (a_seq N ^ 2) := by
        rw [TauCeti.regularizedIncompleteBeta_symm (by linarith : 0 < c + 1) hM_pos (x_seq N),
          h1x]
        ring
      have hM_eq : (d : ℝ) * ((⌊(N : ℝ) * t⌋₊ : ℝ) + 1) = M_seq N := by
        dsimp [M_seq]; push_cast; ring
      have hx_eq' : 1 - a_seq N ^ 2 = x_seq N := rfl
      dsimp [F, unitIntervalStep, term]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht.1.le, ht.2⟩ h), hsym',
        mul_comm (TauCeti.regularizedIncompleteBeta (c + 1) _ _), hx_eq', hM_eq]
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      hmeas_F hbound_int hbound hlim_ae
    have hint_lim : (∫ t in Ioo (0 : ℝ) 1, F_lim t) =
        (1 / S) * ∫ u in (0 : ℝ)..S,
          TauCeti.regularizedGamma (c + 1) u * Real.regularizedUpperGamma (c + 1) u := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ TauCeti.regularizedGamma (c + 1) u * Real.regularizedUpperGamma (c + 1) u)
        hS_pos.ne' (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [← one_div] at hcomp
      exact hcomp
    rw [hint_lim] at hdct
    refine hdct.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil S + 1)] with N hN
    have hN1 : 1 ≤ N := by omega
    have hS_le : S / (2 * (d : ℝ) * (N : ℝ)) ≤ 1 := by
      have hN_ge : S ≤ (N : ℝ) :=
        (Nat.le_ceil S).trans (by exact_mod_cast (by omega : Nat.ceil S ≤ N))
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    have ha_mem : a_seq N ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hS_le, sub_le_self _ (by positivity)⟩
    dsimp [F]
    rw [setIntegral_Ioo_unitIntervalStep hN1 (term N), momentVarianceSum_def]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq := sq (planarMoment N (weakTruncatedPotential c N) (d * j + (d - 1)))
    have hcast : ((d * j + (d - 1) : ℕ) : ℝ) + 1 = (d : ℝ) * ((j : ℝ) + 1) := by
      have hnat : d * j + (d - 1) + 1 = d * (j + 1) := by
        have : (d - 1) + 1 = d := Nat.sub_add_cancel hd
        nlinarith
      rw [← Nat.cast_add_one, hnat]; push_cast; ring
    dsimp [term]
    rw [hsq, ← div_mul_div_comm,
      lowerTruncMoment_div_planarMoment_weakTruncated hc hN1 (d * j + (d - 1)) ha_mem,
      upperTruncMoment_div_planarMoment_weakTruncated hc hN1 (d * j + (d - 1)) ha_mem, hcast]

/-- Edge scaling limit of the complex ($\beta = 2$) weak truncated unitary number variance
(`\eqref{VN truncated weak edge}`): for $c > -1$ and $\mathcal{S} \ge 0$,
$\frac{1}{N} V_N^{(2)}(1 - \frac{\mathcal{S}}{2 N}) \to
\frac{1}{\mathcal{S}} \int_0^{\mathcal{S}} P(c + 1, u) Q(c + 1, u)\,du$. -/
theorem tendsto_weakTruncated_complexNumberVariance_edge {c S : ℝ} (hc : -1 < c) (hS : 0 ≤ S) :
    Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) *
        complexNumberVariance N (weakTruncatedPotential c N) (1 - S / (2 * (N : ℝ))))
      atTop
      (𝓝 ((1 / S) * ∫ u in (0 : ℝ)..S,
        TauCeti.regularizedGamma (c + 1) u * Real.regularizedUpperGamma (c + 1) u)) := by
  refine (tendsto_weakTruncated_edge_aux le_rfl hc hS).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexNumberVariance_eq_sum (hasFiniteMoments_weakTruncated hc hN N), momentVarianceSum_one]
  norm_num

/-- Edge scaling limit of the symplectic ($\beta = 4$) weak truncated unitary number variance
(`\eqref{VN truncated weak edge}`): for $c > -1$ and $\mathcal{S} \ge 0$,
$\frac{1}{N} V_N^{(4)}(1 - \frac{\mathcal{S}}{4 N}) \to
\frac{1}{\mathcal{S}} \int_0^{\mathcal{S}} P(c + 1, u) Q(c + 1, u)\,du$. -/
theorem tendsto_weakTruncated_symplecticNumberVariance_edge {c S : ℝ} (hc : -1 < c) (hS : 0 ≤ S) :
    Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) *
        symplecticNumberVariance N (weakTruncatedPotential c N) (1 - S / (4 * (N : ℝ))))
      atTop
      (𝓝 ((1 / S) * ∫ u in (0 : ℝ)..S,
        TauCeti.regularizedGamma (c + 1) u * Real.regularizedUpperGamma (c + 1) u)) := by
  refine (tendsto_weakTruncated_edge_aux (d := 2) (by omega) hc hS).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticNumberVariance_eq_sum (hasFiniteMoments_weakTruncated hc hN (2 * N)),
    momentVarianceSum_two]
  norm_num

/-! ### 2. Weak small-$a$ asymptotics and Erratum 4 (`ABEv2.tex` line 712) -/

private lemma isEquivalent_regularizedIncompleteBeta_nhdsGT_zero {α c : ℝ} (hα : 0 < α)
    (hc : -1 < c) :
    (fun x : ℝ ↦ TauCeti.regularizedIncompleteBeta α (c + 1) x) ~[𝓝[>] 0]
      (fun x : ℝ ↦ x ^ α / (α * ProbabilityTheory.beta α (c + 1))) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hc1 : 0 < c + 1 := by linarith
  have h1c : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ c) 0 := by
    refine ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))
  have hlo_lim : Tendsto (fun x : ℝ ↦ min 1 ((1 - x) ^ c)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((continuousAt_const (y := (1 : ℝ))).min h1c).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h1
  have hhi_lim : Tendsto (fun x : ℝ ↦ max 1 ((1 - x) ^ c)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((continuousAt_const (y := (1 : ℝ))).max h1c).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_ <;>
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x ⟨hx0, hx_half⟩
    have hx1 : x < 1 := hx_half.trans (by norm_num)
    have hden_pos : 0 < x ^ α / (α * ProbabilityTheory.beta α (c + 1)) :=
      div_pos (Real.rpow_pos_of_pos hx0 α)
        (mul_pos hα (ProbabilityTheory.beta_pos hα hc1))
    have hii1 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hα hc1
      (u := 0) (v := x) ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1.le⟩
    have hii_p := intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)
      (a := 0) (b := x)
    have hp_val : (∫ t in (0 : ℝ)..x, t ^ (α - 1)) = x ^ α / α := by
      rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
        Real.zero_rpow hα.ne', sub_zero]
    dsimp only [Pi.div_apply]
    rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hα hc1 ⟨hx0.le, hx1.le⟩]
    first
    | (rw [le_div_iff₀ hden_pos]
       have hint_lo : min 1 ((1 - x) ^ c) * (x ^ α / α) ≤
           ∫ t in (0 : ℝ)..x, t ^ (α - 1) * (1 - t) ^ (c + 1 - 1) := by
         rw [← hp_val, ← intervalIntegral.integral_const_mul]
         refine intervalIntegral.integral_mono_on hx0.le (hii_p.const_mul _) hii1 fun t ht ↦ ?_
         have h1t : min 1 ((1 - x) ^ c) ≤ (1 - t) ^ c := by
           rcases le_total 0 c with hc0 | hc0
           · exact (min_le_right _ _).trans
               (Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) hc0)
           · exact (min_le_left _ _).trans
               (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [ht.2])
                 (by linarith [ht.1]) hc0)
         rw [add_sub_cancel_right, mul_comm (min _ _)]
         exact mul_le_mul_of_nonneg_left h1t (Real.rpow_nonneg ht.1 _)
       have hβ_pos := ProbabilityTheory.beta_pos hα hc1
       calc
         min 1 ((1 - x) ^ c) * (x ^ α / (α * ProbabilityTheory.beta α (c + 1)))
           = (min 1 ((1 - x) ^ c) * (x ^ α / α)) / ProbabilityTheory.beta α (c + 1) := by
             field_simp [hα.ne', hβ_pos.ne']
         _ ≤ _ := div_le_div_of_nonneg_right hint_lo hβ_pos.le)
    | (rw [div_le_iff₀ hden_pos]
       have hint_hi : (∫ t in (0 : ℝ)..x, t ^ (α - 1) * (1 - t) ^ (c + 1 - 1)) ≤
           max 1 ((1 - x) ^ c) * (x ^ α / α) := by
         rw [← hp_val, ← intervalIntegral.integral_const_mul]
         refine intervalIntegral.integral_mono_on hx0.le hii1 (hii_p.const_mul _) fun t ht ↦ ?_
         have h1t : (1 - t) ^ c ≤ max 1 ((1 - x) ^ c) := by
           rcases le_total 0 c with hc0 | hc0
           · exact (Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) hc0).trans
               (le_max_left _ _)
           · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.2]) hc0).trans
               (le_max_right _ _)
         rw [add_sub_cancel_right, mul_comm (max _ _)]
         exact mul_le_mul_of_nonneg_left h1t (Real.rpow_nonneg ht.1 _)
       have hβ_pos := ProbabilityTheory.beta_pos hα hc1
       calc
         (∫ t in (0 : ℝ)..x, t ^ (α - 1) * (1 - t) ^ (c + 1 - 1)) / ProbabilityTheory.beta α (c + 1)
           ≤ (max 1 ((1 - x) ^ c) * (x ^ α / α)) / ProbabilityTheory.beta α (c + 1) :=
             div_le_div_of_nonneg_right hint_hi hβ_pos.le
         _ = max 1 ((1 - x) ^ c) * (x ^ α / (α * ProbabilityTheory.beta α (c + 1))) := by
             field_simp [hα.ne', hβ_pos.ne'])

private lemma isEquivalent_weakTruncated_expected_nhdsGT_zero {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc : -1 < c) :
    (fun a : ℝ ↦
        ∑' j : ℕ, TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (c + 1) (a ^ 2))
      ~[𝓝[>] 0] fun a : ℝ ↦ a ^ (2 * d) / ((d : ℝ) * ProbabilityTheory.beta (d : ℝ) (c + 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : Tendsto (fun a : ℝ ↦ a ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_pow 2).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).trans_eq (congrArg 𝓝 (zero_pow two_ne_zero)),
        eventually_nhdsWithin_of_forall fun _ ha ↦ sq_pos_of_pos ha⟩
  have hhead : (fun a : ℝ ↦ TauCeti.regularizedIncompleteBeta (d : ℝ) (c + 1) (a ^ 2)) ~[𝓝[>] 0]
      fun a : ℝ ↦ a ^ (2 * d) / ((d : ℝ) * ProbabilityTheory.beta (d : ℝ) (c + 1)) := by
    refine ((isEquivalent_regularizedIncompleteBeta_nhdsGT_zero hd_pos hc).comp_tendsto
      hsq).congr_right ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    dsimp only [Function.comp_apply]
    rw [Real.rpow_natCast, ← pow_mul, mul_comm 2 d]
  have hhalf_sum : Summable fun k : ℕ ↦
      (1 / 2 : ℝ) ^ (d * (k + 2)) /
        ((d * (k + 2) : ℝ) * ProbabilityTheory.beta (d * (k + 2) : ℝ) (c + 1)) := by
    have hbase := summable_pow_div_mul_beta hc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    let idx : ℕ → ℕ := fun k ↦ d * (k + 2) - 1
    have hidx : Function.Injective idx := fun k₁ k₂ h ↦ by
      dsimp [idx] at h
      have h1 : 1 ≤ d * (k₁ + 2) := Nat.mul_pos hd (by omega)
      have h2 : 1 ≤ d * (k₂ + 2) := Nat.mul_pos hd (by omega)
      have hmul : d * (k₁ + 2) = d * (k₂ + 2) := by omega
      have hcan := mul_left_cancel₀ (by omega : d ≠ 0) hmul
      omega
    refine (hbase.comp_injective hidx).congr fun k ↦ ?_
    have h1 : 1 ≤ d * (k + 2) := Nat.mul_pos hd (by omega)
    dsimp [idx]
    have hnat : d * (k + 2) - 1 + 1 = d * (k + 2) := Nat.sub_add_cancel h1
    rw [← Nat.cast_add_one, hnat]; push_cast; rfl
  let C₂ : ℝ := max 1 ((1 / 2 : ℝ) ^ c) * (2 : ℝ) ^ (2 * d) *
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (d * (k + 2)) /
      ((d * (k + 2) : ℝ) * ProbabilityTheory.beta (d * (k + 2) : ℝ) (c + 1)))
  have htail : (fun a : ℝ ↦ ∑' k : ℕ,
        TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((k + 1 : ℕ) + 1 : ℝ)) (c + 1) (a ^ 2))
      =o[𝓝[>] 0] fun a : ℝ ↦ a ^ (2 * d) / ((d : ℝ) * ProbabilityTheory.beta (d : ℝ) (c + 1)) := by
    have ho_pow : (fun a : ℝ ↦ a ^ (4 * d)) =o[𝓝[>] 0]
        fun a : ℝ ↦ a ^ (2 * d) / ((d : ℝ) * ProbabilityTheory.beta (d : ℝ) (c + 1)) := by
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) h0
        have hpos : 0 < a ^ (2 * d) / ((d : ℝ) * ProbabilityTheory.beta (d : ℝ) (c + 1)) :=
          div_pos (pow_pos ha (2 * d))
            (mul_pos hd_pos (ProbabilityTheory.beta_pos hd_pos (by linarith)))
        exact absurd h0 hpos.ne')]
      have h0 :
          Tendsto (fun a : ℝ ↦ ((d : ℝ) * ProbabilityTheory.beta (d : ℝ) (c + 1)) * a ^ (2 * d))
            (𝓝[>] 0) (𝓝 0) := by
        have hc_cont : Continuous (fun a : ℝ ↦
            ((d : ℝ) * ProbabilityTheory.beta (d : ℝ) (c + 1)) * a ^ (2 * d)) := by fun_prop
        have ht := (hc_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [zero_pow (by omega : 2 * d ≠ 0)] using ht
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      have ha_ne : a ≠ 0 := ha.ne'
      rw [show 4 * d = 2 * d + 2 * d by omega, pow_add]
      field_simp [pow_ne_zero (2 * d) ha_ne]
    refine (Asymptotics.isBigO_iff.mpr ⟨C₂, ?_⟩).trans_isLittleO ho_pow
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with a ⟨ha0, ha_half⟩
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha0
    have ha2_le : a ^ 2 ≤ 1 / 2 := by nlinarith
    have ha2_lt1 : a ^ 2 < 1 := ha2_le.trans_lt (by norm_num)
    have hsum_tail := (summable_nat_add_iff 1).mpr
      (summable_weakTruncated_expected hc ⟨ha0, ha_half.trans (by norm_num)⟩ hd)
    have htsum_nonneg : 0 ≤ ∑' k : ℕ,
        TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((k + 1 : ℕ) + 1 : ℝ)) (c + 1) (a ^ 2) :=
      tsum_nonneg fun _ ↦ TauCeti.regularizedIncompleteBeta_nonneg _ _ _
    have hC1_le : max 1 ((1 - a ^ 2) ^ c) ≤ max 1 ((1 / 2 : ℝ) ^ c) := by
      rcases le_total 0 c with hc0 | hc0
      · have h1 : (1 - a ^ 2) ^ c ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hc0
        exact max_le (le_max_left _ _) (h1.trans (le_max_left _ _))
      · have h1 : (1 - a ^ 2) ^ c ≤ (1 / 2 : ℝ) ^ c :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) hc0
        exact max_le (le_max_left _ _) (h1.trans (le_max_right _ _))
    have hterm_le : ∀ k : ℕ,
        TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((k + 1 : ℕ) + 1 : ℝ)) (c + 1) (a ^ 2) ≤
          (max 1 ((1 / 2 : ℝ) ^ c) * (2 : ℝ) ^ (2 * d) * a ^ (4 * d)) *
            ((1 / 2 : ℝ) ^ (d * (k + 2)) /
              ((d * (k + 2) : ℝ) * ProbabilityTheory.beta (d * (k + 2) : ℝ) (c + 1))) := fun k ↦ by
      have h1 := regularizedIncompleteBeta_le_const_mul hc ha2_pos ha2_lt1
        (k := d * (k + 2)) (Nat.mul_pos hd (by omega))
      have hcast : ((d * (k + 2) : ℕ) : ℝ) = (d * (k + 2) : ℝ) := by push_cast; ring
      have hcast2 : (d : ℝ) * ((k + 1 : ℕ) + 1 : ℝ) = (d * (k + 2) : ℝ) := by push_cast; ring
      rw [hcast] at h1
      have hpow_le : (a ^ 2) ^ (d * (k + 2)) ≤
          ((2 : ℝ) ^ (2 * d) * a ^ (4 * d)) * (1 / 2 : ℝ) ^ (d * (k + 2)) := by
        have h_eq1 : (a ^ 2) ^ (d * (k + 2)) = a ^ (4 * d) * (a ^ 2) ^ (d * k) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        have h_eq2 : ((2 : ℝ) ^ (2 * d) * a ^ (4 * d)) * (1 / 2 : ℝ) ^ (d * (k + 2)) =
            a ^ (4 * d) * (1 / 2 : ℝ) ^ (d * k) := by
          have h2c : (2 : ℝ) ^ (2 * d) * (1 / 2 : ℝ) ^ (2 * d) = 1 := by
            rw [← mul_pow]; norm_num
          rw [show d * (k + 2) = 2 * d + d * k by ring, pow_add]
          calc
            (2 : ℝ) ^ (2 * d) * a ^ (4 * d) * ((1 / 2 : ℝ) ^ (2 * d) * (1 / 2 : ℝ) ^ (d * k))
              = ((2 : ℝ) ^ (2 * d) * (1 / 2 : ℝ) ^ (2 * d)) * a ^ (4 * d) *
                  (1 / 2 : ℝ) ^ (d * k) := by ring
            _ = a ^ (4 * d) * (1 / 2 : ℝ) ^ (d * k) := by rw [h2c, one_mul]
        rw [h_eq1, h_eq2]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha2_pos.le ha2_le _) (by positivity)
      rw [hcast2]
      refine h1.trans ?_
      have hden_pos : 0 < (d * (k + 2) : ℝ) * ProbabilityTheory.beta (d * (k + 2) : ℝ) (c + 1) :=
        mul_pos (by positivity) (ProbabilityTheory.beta_pos (by positivity) (by linarith))
      calc
        max 1 ((1 - a ^ 2) ^ c) * ((a ^ 2) ^ (d * (k + 2)) /
            ((d * (k + 2) : ℝ) * ProbabilityTheory.beta (d * (k + 2) : ℝ) (c + 1)))
          ≤ max 1 ((1 / 2 : ℝ) ^ c) * (((2 : ℝ) ^ (2 * d) * a ^ (4 * d)) *
              (1 / 2 : ℝ) ^ (d * (k + 2)) /
                ((d * (k + 2) : ℝ) * ProbabilityTheory.beta (d * (k + 2) : ℝ) (c + 1))) :=
            mul_le_mul hC1_le (div_le_div_of_nonneg_right hpow_le hden_pos.le) (by positivity)
              (by positivity)
        _ = _ := by ring
    have hsum_le := (hsum_tail.congr (fun k ↦ by push_cast; rfl)).tsum_le_tsum hterm_le
      (hhalf_sum.mul_left _)
    rw [tsum_mul_left] at hsum_le
    rw [Real.norm_eq_abs, abs_of_nonneg htsum_nonneg,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha0.le _)]
    exact hsum_le.trans_eq (by dsimp [C₂]; ring)
  refine (hhead.add_isLittleO htail).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a ha
  have hsum := (summable_weakTruncated_expected hc ha hd).tsum_eq_zero_add
  simpa using hsum.symm

/-- Repaired small-$a$ asymptotic for the complex ($\beta = 2$) weak truncated unitary limiting
expected count: $E^{(2)}(a) \sim a^2 / B(1, c + 1)$ as $a \to 0^+$. -/
theorem isEquivalent_weakTruncated_complexExpected_nhdsGT_zero {c : ℝ} (hc : -1 < c) :
    (fun a : ℝ ↦ ∑' j : ℕ, TauCeti.regularizedIncompleteBeta (j + 1) (c + 1) (a ^ 2))
      ~[𝓝[>] 0] fun a : ℝ ↦ a ^ 2 / ProbabilityTheory.beta 1 (c + 1) := by
  simpa using isEquivalent_weakTruncated_expected_nhdsGT_zero (d := 1) le_rfl hc

/-- Repaired small-$a$ asymptotic for the symplectic ($\beta = 4$) weak truncated unitary limiting
expected count (Erratum 4 repair):
$E^{(4)}(a) \sim a^4 / (2 B(2, c + 1))$ as $a \to 0^+$. -/
theorem isEquivalent_weakTruncated_symplecticExpected_nhdsGT_zero {c : ℝ} (hc : -1 < c) :
    (fun a : ℝ ↦ ∑' j : ℕ, TauCeti.regularizedIncompleteBeta (2 * j + 2) (c + 1) (a ^ 2))
      ~[𝓝[>] 0] fun a : ℝ ↦ a ^ 4 / (2 * ProbabilityTheory.beta 2 (c + 1)) := by
  have h := isEquivalent_weakTruncated_expected_nhdsGT_zero (d := 2) (by omega) hc
  simpa [show ∀ j : ℕ, (2 : ℝ) * ((j : ℝ) + 1) = 2 * (j : ℝ) + 2 from fun _ ↦ by ring] using h

/-- Erratum 4 counterexample (`ABEv2.tex` line 712): at $\beta = 4, c = 0$, the limiting expected
disc count evaluates to $E^{(4)}(a) = a^4 / (1 - a^4)$ on $(0, 1)$, refuting the literal
small-argument formula $E^{(4)}(a) \sim a^2 / B(2, 1)$ as $a \to 0^+$. -/
theorem erratum_weakTruncated_symplectic_small_a :
    (∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∑' j : ℕ, TauCeti.regularizedIncompleteBeta (2 * j + 2) 1 (a ^ 2) = a ^ 4 / (1 - a ^ 4)) ∧
    ¬ ((fun a : ℝ ↦ ∑' j : ℕ, TauCeti.regularizedIncompleteBeta (2 * j + 2) 1 (a ^ 2))
        ~[𝓝[>] 0] fun a : ℝ ↦ a ^ 2 / ProbabilityTheory.beta 2 1) := by
  have heval : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∑' j : ℕ, TauCeti.regularizedIncompleteBeta (2 * j + 2) 1 (a ^ 2) = a ^ 4 / (1 - a ^ 4) := by
    intro a ha
    have ha2 : a ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg a, by nlinarith [ha.1, ha.2]⟩
    have ha4_nonneg : 0 ≤ a ^ 4 := pow_nonneg ha.1.le 4
    have ha4_lt1 : a ^ 4 < 1 := by
      have : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
      nlinarith [sq_nonneg a]
    have hgeom := (hasSum_geometric_of_lt_one ha4_nonneg ha4_lt1).mul_left (a ^ 4)
    have hterm : ∀ j : ℕ,
        TauCeti.regularizedIncompleteBeta (2 * (j : ℝ) + 2) 1 (a ^ 2) = a ^ 4 * (a ^ 4) ^ j :=
      fun j ↦ by
        rw [TauCeti.regularizedIncompleteBeta_one_right (by positivity) ha2.1 ha2.2,
          show (2 * (j : ℝ) + 2) = ((2 * (j + 1) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, ← pow_mul, show 2 * (2 * (j + 1)) = 4 + 4 * j by ring,
          pow_add, pow_mul]
    simp_rw [hterm]
    rw [hgeom.tsum_eq]; ring
  refine ⟨heval, fun h_lit ↦ ?_⟩
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) h0
    have hpos := div_pos (sq_pos_of_pos ha) (ProbabilityTheory.beta_pos two_pos one_pos)
    exact absurd h0 hpos.ne')).mp h_lit
  have hzero : Tendsto (fun a : ℝ ↦
      (∑' j : ℕ, TauCeti.regularizedIncompleteBeta (2 * j + 2) 1 (a ^ 2)) /
        (a ^ 2 / ProbabilityTheory.beta 2 1)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun a : ℝ ↦ ProbabilityTheory.beta 2 1 * (a ^ 2 / (1 - a ^ 4))) 0 :=
      ContinuousAt.mul continuousAt_const
        ((continuousAt_id.pow 2).div (continuousAt_const.sub (continuousAt_id.pow 4))
          (by norm_num))
    have h0 : Tendsto (fun a : ℝ ↦ ProbabilityTheory.beta 2 1 * (a ^ 2 / (1 - a ^ 4)))
        (𝓝[>] 0) (𝓝 0) := by
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ht
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a ha
    rw [heval a ha]
    have ha_ne : a ≠ 0 := ha.1.ne'
    have ha2_lt1 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
    have h1a4 : 1 - a ^ 4 ≠ 0 := by
      have : a ^ 4 < 1 := by nlinarith [sq_nonneg a]
      linarith
    have hb_ne : ProbabilityTheory.beta 2 1 ≠ 0 := (ProbabilityTheory.beta_pos two_pos one_pos).ne'
    rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]
    field_simp [ha_ne, h1a4, hb_ne]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hratio hzero
  norm_num at h10

/-! ### 3. Degeneration to circular ensembles as $c \to -1^+$ (`ABEv2.tex`, line 703) -/

private lemma one_le_natCast_mul_beta {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    1 ≤ (k : ℝ) * ProbabilityTheory.beta (k : ℝ) s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdef := TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hk_pos hs0 ⟨zero_le_one, le_rfl⟩
  rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hk_pos.le hs0 le_rfl] at hdef
  have hβ_pos := ProbabilityTheory.beta_pos hk_pos hs0
  have hβ_eq : ProbabilityTheory.beta (k : ℝ) s =
      ∫ t in Ioo (0 : ℝ) 1, t ^ ((k : ℝ) - 1) * (1 - t) ^ (s - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact ((div_eq_one_iff_eq hβ_pos.ne').mp hdef.symm).symm
  have hii_lhs : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) - 1)) (Ioo 0 1) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hii_rhs : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) - 1) * (1 - t) ^ (s - 1))
      (Ioo 0 1) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one]
    exact TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hk_pos hs0 ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hmono : (1 : ℝ) / (k : ℝ) ≤ ProbabilityTheory.beta (k : ℝ) s := by
    have hint_pow : (∫ t in Ioo (0 : ℝ) 1, t ^ ((k : ℝ) - 1)) = 1 / (k : ℝ) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (k : ℝ) - 1)), sub_add_cancel,
        Real.one_rpow, Real.zero_rpow hk_pos.ne', sub_zero]
    rw [← hint_pow, hβ_eq]
    refine setIntegral_mono_on hii_lhs hii_rhs measurableSet_Ioo fun t ht ↦ ?_
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_le1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hpow_ge : 1 ≤ (1 - t) ^ (s - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1t_pos h1t_le1 (by linarith)
    exact le_mul_of_one_le_right (Real.rpow_nonneg ht.1.le _) hpow_ge
  exact (div_le_iff₀ hk_pos).mp hmono |>.trans_eq (mul_comm _ _)

/-- Vanishing of the weak non-unitarity bulk number-variance limit as $c \to -1^+$
(`ABEv2.tex`, line 703, `\eqref{VN truncated weak bulk}`) for every symmetry index $d \ge 1$ and
$a \in (0, 1)$. -/
theorem tendsto_weakTruncated_bulk_limit_nhdsGT_neg_one {d : ℕ} (hd : 1 ≤ d) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun c : ℝ ↦ ∑' j : ℕ,
        TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (c + 1) (a ^ 2) *
          TauCeti.regularizedIncompleteBeta (c + 1) ((d : ℝ) * ((j : ℝ) + 1)) (1 - a ^ 2))
      (𝓝[>] (-1)) (𝓝 0) := by
  let x : ℝ := a ^ 2
  have hx0 : 0 < x := sq_pos_of_pos ha.1
  have hx1 : x < 1 := by dsimp [x]; nlinarith [ha.1, ha.2]
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  let bound : ℕ → ℝ := fun j ↦ (1 - x)⁻¹ * (x ^ d) ^ (j + 1)
  have hsum_bd : Summable bound :=
    ((summable_geometric_of_lt_one (pow_nonneg hx0.le d)
      (pow_lt_one₀ hx0.le hx1 (by omega))).comp_injective Nat.succ_injective).mul_left (1 - x)⁻¹
  have hIoo_mem : Ioo (-1 : ℝ) 0 ∈ 𝓝[>] (-1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio 0, isOpen_Iio, by norm_num, fun y ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hpt : ∀ j : ℕ, Tendsto (fun c : ℝ ↦
      TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (c + 1) x *
        TauCeti.regularizedIncompleteBeta (c + 1) ((d : ℝ) * ((j : ℝ) + 1)) (1 - x))
      (𝓝[>] (-1)) (𝓝 0) := fun j ↦ by
    let k : ℕ := d * (j + 1)
    have hk : 1 ≤ k := Nat.mul_pos hd (Nat.succ_pos j)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hinv_gamma : Tendsto (fun c : ℝ ↦ (Real.Gamma (c + 1))⁻¹) (𝓝[>] (-1)) (𝓝 0) := by
      have hc : ContinuousAt (fun c : ℝ ↦ (Real.Gamma (c + 1))⁻¹) (-1) :=
        Real.continuous_inv_Gamma.continuousAt.comp (continuousAt_id.add continuousAt_const)
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
      simpa using ht
    have hnum_gamma : Tendsto (fun c : ℝ ↦ Real.Gamma ((k : ℝ) + (c + 1)))
        (𝓝[>] (-1)) (𝓝 (Real.Gamma (k : ℝ))) := by
      have hdiff : DifferentiableAt ℝ Real.Gamma (k : ℝ) :=
        Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hc : ContinuousAt (fun c : ℝ ↦ Real.Gamma ((k : ℝ) + (c + 1))) (-1) :=
        hdiff.continuousAt.comp_of_eq
          (continuousAt_const.add (continuousAt_id.add continuousAt_const)) (by ring)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
    have hlim : Tendsto (fun c : ℝ ↦ (1 - x)⁻¹ * x ^ k / ((k : ℝ) * Real.Gamma (k : ℝ)) *
        (Real.Gamma ((k : ℝ) + (c + 1)) * (Real.Gamma (c + 1))⁻¹)) (𝓝[>] (-1)) (𝓝 0) := by
      simpa using (hnum_gamma.mul hinv_gamma).const_mul
        ((1 - x)⁻¹ * x ^ k / ((k : ℝ) * Real.Gamma (k : ℝ)))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg
      (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
      (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)) ?_ hlim
    filter_upwards [hIoo_mem] with c hc
    have hs_pos : 0 < c + 1 := by linarith [hc.1]
    have hbd_c : TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (c + 1) x *
        TauCeti.regularizedIncompleteBeta (c + 1) ((d : ℝ) * ((j : ℝ) + 1)) (1 - x) ≤
        TauCeti.regularizedIncompleteBeta (k : ℝ) (c + 1) x := by
      have hcast : (d : ℝ) * ((j : ℝ) + 1) = (k : ℝ) := by dsimp [k]; push_cast; ring
      rw [hcast]
      exact mul_le_of_le_one_right (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
        (TauCeti.regularizedIncompleteBeta_le_one _ _ _)
    have hreg_le := regularizedIncompleteBeta_le_const_mul hc.1 hx0 hx1 hk
    have h1xc_le : max 1 ((1 - x) ^ c) ≤ (1 - x)⁻¹ := by
      refine max_le (one_le_inv₀ h1x_pos |>.mpr (by linarith)) ?_
      rw [← Real.rpow_neg_one (1 - x)]
      exact Real.rpow_le_rpow_of_exponent_ge h1x_pos (by linarith) hc.1.le
    refine hbd_c.trans (hreg_le.trans ?_)
    have hden_pos : 0 < (k : ℝ) * ProbabilityTheory.beta (k : ℝ) (c + 1) :=
      mul_pos hk_pos (ProbabilityTheory.beta_pos hk_pos hs_pos)
    refine (mul_le_mul_of_nonneg_right h1xc_le (div_nonneg (pow_nonneg hx0.le k)
      hden_pos.le)).trans_eq ?_
    rw [ProbabilityTheory.beta]
    have hGk : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    have hGc : Real.Gamma (c + 1) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
    have hGkc : Real.Gamma ((k : ℝ) + (c + 1)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (add_pos hk_pos hs_pos)).ne'
    field_simp [hk_pos.ne', hGk, hGc, hGkc]
  have hmaj : ∀ᶠ c : ℝ in 𝓝[>] (-1), ∀ j : ℕ,
      ‖TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (c + 1) x *
        TauCeti.regularizedIncompleteBeta (c + 1) ((d : ℝ) * ((j : ℝ) + 1)) (1 - x)‖ ≤
        bound j := by
    filter_upwards [hIoo_mem] with c hc j
    let k : ℕ := d * (j + 1)
    have hk : 1 ≤ k := Nat.mul_pos hd (Nat.succ_pos j)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hs_pos : 0 < c + 1 := by linarith [hc.1]
    have hs_le1 : c + 1 ≤ 1 := by linarith [hc.2]
    rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
      (TauCeti.regularizedIncompleteBeta_nonneg _ _ _))]
    have hcast : (d : ℝ) * ((j : ℝ) + 1) = (k : ℝ) := by dsimp [k]; push_cast; ring
    have hmul_le : TauCeti.regularizedIncompleteBeta (k : ℝ) (c + 1) x *
        TauCeti.regularizedIncompleteBeta (c + 1) (k : ℝ) (1 - x) ≤
        TauCeti.regularizedIncompleteBeta (k : ℝ) (c + 1) x :=
      mul_le_of_le_one_right (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
        (TauCeti.regularizedIncompleteBeta_le_one _ _ _)
    have hreg_le := regularizedIncompleteBeta_le_const_mul hc.1 hx0 hx1 hk
    have h1xc_le : max 1 ((1 - x) ^ c) ≤ (1 - x)⁻¹ := by
      refine max_le (one_le_inv₀ h1x_pos |>.mpr (by linarith)) ?_
      rw [← Real.rpow_neg_one (1 - x)]
      exact Real.rpow_le_rpow_of_exponent_ge h1x_pos (by linarith) hc.1.le
    have hk_beta := one_le_natCast_mul_beta hk hs_pos hs_le1
    have hdiv_le : x ^ k / ((k : ℝ) * ProbabilityTheory.beta (k : ℝ) (c + 1)) ≤ x ^ k :=
      div_le_self (pow_nonneg hx0.le k) hk_beta
    rw [hcast]
    refine hmul_le.trans (hreg_le.trans ?_)
    calc max 1 ((1 - x) ^ c) * (x ^ k / ((k : ℝ) * ProbabilityTheory.beta (k : ℝ) (c + 1)))
        ≤ (1 - x)⁻¹ * x ^ k :=
          mul_le_mul h1xc_le hdiv_le (div_nonneg (pow_nonneg hx0.le k) (by positivity))
            (inv_nonneg.mpr h1x_pos.le)
      _ = bound j := by dsimp [bound, k, x]; ring
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum_bd hpt hmaj

/-- Vanishing of the complex ($\beta = 2$) weak truncated unitary bulk variance limit as
$c \to -1^+$ (`ABEv2.tex`, line 703). -/
theorem tendsto_weakTruncated_complexVariance_limit_nhdsGT_neg_one {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun c : ℝ ↦ ∑' j : ℕ,
        TauCeti.regularizedIncompleteBeta (j + 1) (c + 1) (a ^ 2) *
          TauCeti.regularizedIncompleteBeta (c + 1) (j + 1) (1 - a ^ 2))
      (𝓝[>] (-1)) (𝓝 0) := by
  simpa using tendsto_weakTruncated_bulk_limit_nhdsGT_neg_one (d := 1) le_rfl ha

/-- Vanishing of the symplectic ($\beta = 4$) weak truncated unitary bulk variance limit as
$c \to -1^+$ (`ABEv2.tex`, line 703). -/
theorem tendsto_weakTruncated_symplecticVariance_limit_nhdsGT_neg_one {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun c : ℝ ↦ ∑' j : ℕ,
        TauCeti.regularizedIncompleteBeta (2 * j + 2) (c + 1) (a ^ 2) *
          TauCeti.regularizedIncompleteBeta (c + 1) (2 * j + 2) (1 - a ^ 2))
      (𝓝[>] (-1)) (𝓝 0) := by
  have h := tendsto_weakTruncated_bulk_limit_nhdsGT_neg_one (d := 2) (by omega) ha
  simpa [show ∀ j : ℕ, (2 : ℝ) * ((j : ℝ) + 1) = 2 * (j : ℝ) + 2 from fun _ ↦ by ring] using h

/-- Vanishing of the weak non-unitarity edge number-variance limit as $c \to -1^+$
(`ABEv2.tex`, line 703, `\eqref{VN truncated weak edge}`) for every $\mathcal{S} \ge 0$. -/
theorem tendsto_weakTruncated_edge_limit_nhdsGT_neg_one {S : ℝ} (hS : 0 ≤ S) :
    Tendsto (fun c : ℝ ↦ (1 / S) * ∫ u in (0 : ℝ)..S,
        TauCeti.regularizedGamma (c + 1) u * Real.regularizedUpperGamma (c + 1) u)
      (𝓝[>] (-1)) (𝓝 0) := by
  rcases eq_or_lt_of_le hS with rfl | hS_pos
  · simp
  · have hIoo_mem : Ioo (-1 : ℝ) 0 ∈ 𝓝[>] (-1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio 0, isOpen_Iio, by norm_num, fun y ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) S)) :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hdct : Tendsto (fun c : ℝ ↦ ∫ u in Ioc (0 : ℝ) S,
        TauCeti.regularizedGamma (c + 1) u * Real.regularizedUpperGamma (c + 1) u)
        (𝓝[>] (-1)) (𝓝 (∫ _ in Ioc (0 : ℝ) S, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
        (Eventually.of_forall fun c ↦ ((TauCeti.continuous_regularizedGamma (c + 1)).mul
          (Real.continuous_regularizedUpperGamma (c + 1))).aestronglyMeasurable)
        (Eventually.of_forall fun c ↦ Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.regularizedGamma_nonneg _ _)
            (Real.regularizedUpperGamma_nonneg _ _))]
          exact (mul_le_of_le_one_left (Real.regularizedUpperGamma_nonneg _ _)
            (TauCeti.regularizedGamma_le_one _ _)).trans
            (Real.regularizedUpperGamma_le_one _ _))
        hbound_int ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
      have hu_pos : 0 < u := hu.1
      have hinv_gamma : Tendsto (fun c : ℝ ↦ (Real.Gamma (c + 1))⁻¹) (𝓝[>] (-1)) (𝓝 0) := by
        have hc : ContinuousAt (fun c : ℝ ↦ (Real.Gamma (c + 1))⁻¹) (-1) :=
          Real.continuous_inv_Gamma.continuousAt.comp (continuousAt_id.add continuousAt_const)
        have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
        simpa using ht
      let K_u : ℝ := max 1 u⁻¹ * ∫ t in Ioi u, Real.exp (-t)
      have hlim_u : Tendsto (fun c : ℝ ↦ K_u * (Real.Gamma (c + 1))⁻¹) (𝓝[>] (-1)) (𝓝 0) := by
        simpa using hinv_gamma.const_mul K_u
      refine squeeze_zero' (Eventually.of_forall fun c ↦ mul_nonneg
        (TauCeti.regularizedGamma_nonneg _ _) (Real.regularizedUpperGamma_nonneg _ _)) ?_ hlim_u
      filter_upwards [hIoo_mem] with c hc
      have hs_pos : 0 < c + 1 := by linarith [hc.1]
      have hPQ : TauCeti.regularizedGamma (c + 1) u * Real.regularizedUpperGamma (c + 1) u ≤
          Real.regularizedUpperGamma (c + 1) u :=
        mul_le_of_le_one_left (Real.regularizedUpperGamma_nonneg _ _)
          (TauCeti.regularizedGamma_le_one _ _)
      have hQ_eq : Real.regularizedUpperGamma (c + 1) u =
          Real.upperIncompleteGamma (c + 1) u * (Real.Gamma (c + 1))⁻¹ := by
        rw [Real.regularizedUpperGamma_of_pos_left hs_pos, div_eq_mul_inv]
      have h_int_exp : IntegrableOn (fun t : ℝ ↦ max 1 u⁻¹ * Real.exp (-t)) (Ioi u) volume :=
        ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) u).congr_fun (fun t _ ↦ by
          simp) measurableSet_Ioi).const_mul _
      have hU_le : Real.upperIncompleteGamma (c + 1) u ≤ K_u := by
        rw [Real.upperIncompleteGamma_eq_integral hu_pos.le]
        refine (setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hu_pos) h_int_exp
          measurableSet_Ioi fun t (ht : u < t) ↦ ?_).trans_eq (integral_const_mul _ _)
        rw [add_sub_cancel_right]
        have htc_le : t ^ c ≤ max 1 u⁻¹ := by
          rcases le_or_gt 1 t with ht1 | ht1
          · have h1 : 1 ≤ t ^ (-c) := Real.one_le_rpow ht1 (by linarith [hc.2])
            have hinv : t ^ c ≤ 1 := by
              calc t ^ c = (t ^ (-c))⁻¹ := by rw [Real.rpow_neg (by positivity), inv_inv]
                _ ≤ 1⁻¹ := inv_anti₀ zero_lt_one h1
                _ = 1 := inv_one
            exact hinv.trans (le_max_left _ _)
          · have h1 : t ^ c ≤ u ^ c := Real.rpow_le_rpow_of_nonpos hu_pos ht.le hc.2.le
            have h2 : u ^ c ≤ u ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hu_pos (ht.trans ht1).le hc.1.le
            rw [Real.rpow_neg_one] at h2
            exact (h1.trans h2).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right htc_le (Real.exp_pos _).le
      refine hPQ.trans (hQ_eq.trans_le ?_)
      exact mul_le_mul_of_nonneg_right hU_le (inv_nonneg.mpr (Real.Gamma_pos_of_pos hs_pos).le)
    rw [integral_zero] at hdct
    simpa [intervalIntegral.integral_of_le hS] using hdct.const_mul (1 / S)

end Papers.arxiv_2206_08815
