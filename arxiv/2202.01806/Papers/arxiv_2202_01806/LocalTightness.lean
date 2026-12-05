module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v1),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.LocalLowerBound

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Tightness of the Local Error Lower Bound (Remark 2)

Formalization of Remark 2 from `arXiv:2202.01806v1` (Section IV-A and Appendix C): equality cases
showing when `localErrorLowerBound` matches `min (localErrorProb localMech1)
(localErrorProb localMech2)`.

## Main declarations

- `localErrorLowerBound_eq_of_disjoint`: simplification of `localErrorLowerBound` when
  `Disjoint L S`.
- `remark2_disjoint_full_dep`: Remark 2 `(1)(a)` when `Disjoint L S` and
  $I(A; \mathbf{X}_{\mathcal{S}}) = H(A)$.
- `remark2_disjoint_indep_query`, `remark2_disjoint_indep_block`: Remark 2 `(1)(b)` under
  query-level and block-level independence when `Disjoint L S`.
- `remark2_subset`: Remark 2 `(2)` (repaired $\mathcal{L} \subseteq \mathcal{S}$).

## Source correspondence

- `main.tex`: Remark 2 (`main.tex:386-397`) and Appendix C
  (`main.tex:875-911`, Equations `(36)`–`(38)`).

## Formalization Notes

- Remark 2 `(2)` (`main.tex:394-395`, `main.tex:910`) writes $\mathcal{L} \in \mathcal{S}$ for
  $\mathcal{L} \subseteq \mathcal{S}$ and states $LB(P_e) = \min\{P_{e,1}, P_{e,2}\} = 0$ instead of
  $\min\{P_A(0), P_A(1)\}$; Remark 2 `(1)(b)` (`main.tex:902`) writes $P_{e,1} = P_{e,2} = 0$
  under $I(A; \mathbf{X}_{\mathcal{S}}) = 0$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Remark 2: Tightness in Special Cases -/

section Remark2

variable {N : ℕ} {𝒳 : Type*}

private lemma localOverlapAns_eq_true_of_disjoint [DecidableEq 𝒳] {L S : Finset (Fin N)}
    (hLS : Disjoint L S) (v : L → 𝒳) (x : Fin N → 𝒳) :
    localOverlapAns L S v x = true := by
  have hempty : overlapLocs L S = ∅ := overlapLocs_eq_empty_iff.mpr hLS
  rw [localOverlapAns_eq_true_iff]
  ext ⟨i, hi⟩
  exact absurd (hempty ▸ hi) (Finset.notMem_empty i)

private lemma localQueryAns_eq_nonSensitive_of_disjoint [DecidableEq 𝒳] {L S : Finset (Fin N)}
    (hLS : Disjoint L S) (v : L → 𝒳) :
    localQueryAns L v = localNonSensitiveAns L S v := by
  funext x
  rw [localQueryAns_eq_and L S v x, localOverlapAns_eq_true_of_disjoint hLS v x, Bool.and_true]

private lemma measureReal_query_eq_blockProb [Finite 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳) :
    P.toMeasure.real {x : Fin N → 𝒳 | localQueryAns L v x = true} = blockProb P L v := by
  let _ : Fintype 𝒳 := Fintype.ofFinite 𝒳
  let s : Set (Fin N → 𝒳) := {x | localQueryAns L v x = true}
  rw [Measure.real, P.toMeasure_apply (s := s) MeasurableSet.of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : x ∈ s
      · simp [hx, P.apply_ne_top x]
      · simp [hx],
    blockProb_def, marginalPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : v = L.restrict x
      · simp [hx, P.apply_ne_top x]
      · simp [hx]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : L.restrict x = v
  · have hx' : x ∈ s := by simp [s, hx]
    simp [s, hx]
  · have hx' : x ∉ s := by simp [s, hx]
    simp [s, hx, Ne.symm hx]

private lemma overlapMismatchProb_eq_zero_of_disjoint [Finite 𝒳] {L S : Finset (Fin N)}
    (P : PMF (Fin N → 𝒳)) (v : L → 𝒳) (hLS : Disjoint L S) :
    overlapMismatchProb P L S v = 0 := by
  classical
  let _ : Fintype 𝒳 := Fintype.ofFinite 𝒳
  have hempty : overlapLocs L S = ∅ := overlapLocs_eq_empty_iff.mpr hLS
  have huniq : Unique (overlapLocs L S → 𝒳) :=
    ⟨⟨fun i ↦ absurd (hempty ▸ i.2) (Finset.notMem_empty i.1)⟩, fun u ↦ by
      ext i; exact absurd (hempty ▸ i.2) (Finset.notMem_empty i.1)⟩
  have hsum := sum_blockProb P (overlapLocs L S)
  rw [Fintype.sum_subsingleton _ (restrictRefOverlap L S v)] at hsum
  rw [overlapMismatchProb_def, hsum, sub_self]

private lemma localErrorProb_nonneg [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) (W : DiscreteChannel (Fin N → 𝒳) Bool) :
    0 ≤ localErrorProb P L v W :=
  (localErrorProb_mem_Icc P L v W).1

/-- When `Disjoint L S`, `localErrorLowerBound P L S v` simplifies to
`invBinEntropy (mutualInfoRV (localQueryAns L v) S.restrict P.toMeasure).toReal`. -/
theorem localErrorLowerBound_eq_of_disjoint [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) {L S : Finset (Fin N)} (v : L → 𝒳)
    (hLS : Disjoint L S) :
    localErrorLowerBound P L S v =
      invBinEntropy (mutualInfoRV (localQueryAns L v) S.restrict P.toMeasure).toReal := by
  rw [localErrorLowerBound_def]
  have hov : (localOverlapAns L S v) = fun _ ↦ true :=
    funext (localOverlapAns_eq_true_of_disjoint hLS v)
  have hns :
      condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure =
        shannonEntropyRVReal (localQueryAns L v) P.toMeasure := by
    rw [← localQueryAns_eq_nonSensitive_of_disjoint hLS v, hov,
      condEntropyRVReal_const_right true Measurable.of_discrete.aemeasurable]
  have hle : condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure ≤
      shannonEntropyRVReal (localQueryAns L v) P.toMeasure :=
    condEntropyRVReal_le_shannonEntropyRVReal Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  rw [hns, min_eq_right hle,
    ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]

private lemma measureReal_inter_eq_toReal_jointMarginal [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) (w : J → 𝒳) :
    P.toMeasure.real (I.restrict ⁻¹' {u} ∩ J.restrict ⁻¹' {w}) =
      (jointMarginalPMF P I J (u, w)).toReal := by
  classical
  let _ : Fintype 𝒳 := Fintype.ofFinite 𝒳
  let s : Set (Fin N → 𝒳) := I.restrict ⁻¹' {u} ∩ J.restrict ⁻¹' {w}
  rw [Measure.real, P.toMeasure_apply (s := s) MeasurableSet.of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : x ∈ s
      · simp [hx, P.apply_ne_top x]
      · simp [hx],
    jointMarginalPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : (u, w) = (I.restrict x, J.restrict x)
      · simp [hx, P.apply_ne_top x]
      · simp [hx]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : I.restrict x = u ∧ J.restrict x = w
  · have hs : x ∈ s := by simp [s, hx]
    have heq : (u, w) = (I.restrict x, J.restrict x) := Prod.ext hx.1.symm hx.2.symm
    simp [hs, heq]
  · have hs : x ∉ s := by simp [s, hx]
    have hne : (u, w) ≠ (I.restrict x, J.restrict x) :=
      fun heq ↦ hx ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    simp [hs, hne]

private lemma measureReal_restrict_singleton [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) (u : I → 𝒳) :
    P.toMeasure.real (I.restrict ⁻¹' {u}) = blockProb P I u := by
  rw [Measure.real,
    ← Measure.map_apply_of_aemeasurable (f := I.restrict) Measurable.of_discrete.aemeasurable
      (measurableSet_singleton u),
    PMF.toMeasure_map _ P Measurable.of_discrete, ← Measure.real,
    measureReal_toMeasure_singleton, blockProb_def, marginalPMF_def]

/-- When `Disjoint L S` and $I(A^{(k)}; \mathbf{X}^{(k)}_{\mathcal{S}}) = h(A^{(k)})$, both
`localErrorLowerBound` and $\min\{P_{e,1}^{(k)}, P_{e,2}^{(k)}\}$ equal
$\min\{P_A(0), P_A(1)\}$. -/
theorem remark2_disjoint_full_dep [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) {L S : Finset (Fin N)} (v : L → 𝒳)
    (hLS : Disjoint L S)
    (hI : (mutualInfoRV (localQueryAns L v) S.restrict P.toMeasure).toReal =
      shannonEntropyRVReal (localQueryAns L v) P.toMeasure) :
    localErrorLowerBound P L S v = min (blockProb P L v) (1 - blockProb P L v) ∧
      min (localErrorProb P L v (localMech1 P L S v))
          (localErrorProb P L v (localMech2 P L S v)) =
        min (blockProb P L v) (1 - blockProb P L v) := by
  have hlb : localErrorLowerBound P L S v = min (blockProb P L v) (1 - blockProb P L v) := by
    rw [localErrorLowerBound_eq_of_disjoint P v hLS, hI,
      shannonEntropyRVReal_bool_eq_binEntropy P.toMeasure Measurable.of_discrete.aemeasurable,
      measureReal_query_eq_blockProb]
    exact invBinEntropy_binEntropy_eq_min ⟨blockProb_nonneg P L v, blockProb_le_one P L v⟩
  refine ⟨hlb, ?_⟩
  have hE : overlapMismatchProb P L S v = 0 := overlapMismatchProb_eq_zero_of_disjoint P v hLS
  have hEle : overlapMismatchProb P L S v ≤ 1 / 2 := by linarith
  have hPe1 := localErrorProb_localMech1_le_half P L S v hEle
  have hPe2 := localErrorProb_localMech2_le_half P L S v hEle
  rw [hE, mul_zero, zero_sub, neg_mul] at hPe1
  have hcond0 : condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure = 0 := by
    linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (U := localQueryAns L v) (V := S.restrict) (P := P.toMeasure)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hdet := (condEntropyRVReal_eq_zero_iff_measureReal Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mp hcond0
  by_cases hp0 : blockProb P L v = 0
  · have hnn1 := localErrorProb_nonneg P L v (localMech1 P L S v)
    have hnn2 := localErrorProb_nonneg P L v (localMech2 P L S v)
    have hm1 : localErrorProb P L v (localMech1 P L S v) = 0 := by
      linarith [minCondBlockProb_nonneg P (nonSensitiveQueryLocs L S) S
        (restrictRefNonSensitive L S v)]
    rw [hm1, hp0, sub_zero, min_eq_left hnn2, min_eq_left zero_le_one]
  by_cases hp1 : blockProb P L v = 1
  · have hnn1 := localErrorProb_nonneg P L v (localMech1 P L S v)
    have hnn2 := localErrorProb_nonneg P L v (localMech2 P L S v)
    have hsum_nn : 0 ≤ ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u :=
      Finset.sum_nonneg fun _ _ ↦ minCondBlockProb_nonneg P _ S _
    have hm2 : localErrorProb P L v (localMech2 P L S v) = 0 := by linarith
    rw [hm2, hp1, sub_self, min_eq_right hnn1, min_eq_right zero_le_one]
  have hp_pos : 0 < blockProb P L v := lt_of_le_of_ne (blockProb_nonneg P L v) (Ne.symm hp0)
  have hp_lt1 : blockProb P L v < 1 := lt_of_le_of_ne (blockProb_le_one P L v) hp1
  have hquery_eq : localQueryAns L v = localNonSensitiveAns L S v :=
    localQueryAns_eq_nonSensitive_of_disjoint hLS v
  have hpre_true :
      (localQueryAns L v ⁻¹' {true} : Set (Fin N → 𝒳)) =
        (nonSensitiveQueryLocs L S).restrict ⁻¹'
          ({restrictRefNonSensitive L S v} : Set (nonSensitiveQueryLocs L S → 𝒳)) := by
    ext x; simp [hquery_eq, localNonSensitiveAns_eq_true_iff]
  have hjoint_true : ∀ xS : S → 𝒳,
      P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS}) =
        (jointMarginalPMF P (nonSensitiveQueryLocs L S) S
          (restrictRefNonSensitive L S v, xS)).toReal := fun xS ↦ by
    rw [hpre_true, measureReal_inter_eq_toReal_jointMarginal]
  have hsum_true :
      ∑ xS : S → 𝒳,
          P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS}) =
        blockProb P L v := by
    simp_rw [hjoint_true]
    have hfil : ∀ xS : S → 𝒳, restrictStoOverlap L S xS = restrictRefOverlap L S v := by
      intro xS; ext i; exact absurd ((overlapLocs_eq_empty_iff.mpr hLS) ▸ i.2)
        (Finset.notMem_empty i.1)
    simpa [hfil] using jointMarginalPMF_nonSensitive_S_sum_eq_blockProb_L P L S v
  have hunion_xS : ∀ xS : S → 𝒳,
      (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS}) ∪
        (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS}) =
        (S.restrict ⁻¹' {xS} : Set (Fin N → 𝒳)) := fun xS ↦ by
    ext x; cases hq : localQueryAns L v x <;> simp [hq]
  have hdis_xS : ∀ xS : S → 𝒳,
      Disjoint (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS})
        (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS}) := fun xS ↦ by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact Bool.false_ne_true (hx2.1.symm.trans hx1.1)
  have hmin_self :
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) = 0 := by
    have hsum_false :
        ∑ xS : S → 𝒳,
            P.toMeasure.real (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS}) =
          1 - blockProb P L v := by
      have hdisj : ∀ xS : S → 𝒳,
          P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS}) +
            P.toMeasure.real (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS}) =
          blockProb P S xS := fun xS ↦ by
        rw [← measureReal_union (μ := P.toMeasure) (hdis_xS xS) MeasurableSet.of_discrete,
          hunion_xS xS, measureReal_restrict_singleton]
      have hsum_eq :
          ∑ xS : S → 𝒳,
              (P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS}) +
                P.toMeasure.real (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS})) =
            1 := by
        simp_rw [hdisj, sum_blockProb]
      rw [Finset.sum_add_distrib] at hsum_eq
      linarith
    have hex : ∃ xS : S → 𝒳,
        0 < P.toMeasure.real (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS}) := by
      by_contra! hle0
      have hle_sum :
          ∑ xS : S → 𝒳,
              P.toMeasure.real (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS}) ≤ 0 :=
        Finset.sum_nonpos fun xS _ ↦ hle0 xS
      linarith
    obtain ⟨xS₀, hxS₀_pos⟩ := hex
    have hxS₀_supp : P.toMeasure.real (S.restrict ⁻¹' {xS₀}) ≠ 0 := by
      have hmono : P.toMeasure.real (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS₀}) ≤
          P.toMeasure.real (S.restrict ⁻¹' {xS₀}) :=
        measureReal_mono Set.inter_subset_right
      linarith
    obtain ⟨b, hb⟩ := hdet xS₀ hxS₀_supp
    have hb_false : b = false := by
      cases b
      · rfl
      · have hadd :=
          measureReal_union (μ := P.toMeasure) (hdis_xS xS₀) MeasurableSet.of_discrete
        rw [hunion_xS xS₀, hb] at hadd
        linarith
    rw [hb_false] at hb
    have htrue0 :
        P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS₀}) = 0 := by
      have hadd :=
        measureReal_union (μ := P.toMeasure) (hdis_xS xS₀) MeasurableSet.of_discrete
      rw [hunion_xS xS₀, hb] at hadd
      linarith
    have hxS₀_ne : marginalPMF P S xS₀ ≠ 0 := by
      intro h0
      apply hxS₀_supp
      rw [measureReal_restrict_singleton, blockProb_def, h0, ENNReal.toReal_zero]
    refine minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P _ S _ hxS₀_ne ?_
    rw [condBlockProb_def, ← hjoint_true xS₀, htrue0, zero_div]
  have hmin_other : ∀ u ≠ restrictRefNonSensitive L S v,
      minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 0 := by
    intro u hu
    have hex : ∃ xS : S → 𝒳,
        0 < P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS}) := by
      by_contra! hle0
      have hle_sum :
          ∑ xS : S → 𝒳,
              P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS}) ≤ 0 :=
        Finset.sum_nonpos fun xS _ ↦ hle0 xS
      linarith
    obtain ⟨xS₁, hxS₁_pos⟩ := hex
    have hxS₁_supp : P.toMeasure.real (S.restrict ⁻¹' {xS₁}) ≠ 0 := by
      have hmono : P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS₁}) ≤
          P.toMeasure.real (S.restrict ⁻¹' {xS₁}) :=
        measureReal_mono Set.inter_subset_right
      linarith
    obtain ⟨b, hb⟩ := hdet xS₁ hxS₁_supp
    have hb_true : b = true := by
      cases b
      · have hadd :=
          measureReal_union (μ := P.toMeasure) (hdis_xS xS₁) MeasurableSet.of_discrete
        rw [hunion_xS xS₁, hb] at hadd
        linarith
      · rfl
    rw [hb_true] at hb
    have hfalse0 :
        P.toMeasure.real (localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS₁}) = 0 := by
      have hadd :=
        measureReal_union (μ := P.toMeasure) (hdis_xS xS₁) MeasurableSet.of_discrete
      rw [hunion_xS xS₁, hb] at hadd
      linarith
    have hsub :
        ((nonSensitiveQueryLocs L S).restrict ⁻¹' {u} : Set (Fin N → 𝒳)) ∩
            (S.restrict ⁻¹' {xS₁} : Set (Fin N → 𝒳)) ⊆
          localQueryAns L v ⁻¹' {false} ∩ S.restrict ⁻¹' {xS₁} := by
      rintro x ⟨hxu, hxs⟩
      refine ⟨?_, hxs⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, hquery_eq]
      refine Bool.eq_false_iff.mpr fun htrue ↦ hu ?_
      rw [localNonSensitiveAns_eq_true_iff] at htrue
      exact (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hxu)).symm.trans htrue
    have hj0 : (jointMarginalPMF P (nonSensitiveQueryLocs L S) S (u, xS₁)).toReal = 0 := by
      rw [← measureReal_inter_eq_toReal_jointMarginal]
      exact le_antisymm ((measureReal_mono hsub).trans_eq hfalse0) measureReal_nonneg
    have hxS₁_ne : marginalPMF P S xS₁ ≠ 0 := by
      intro h0
      apply hxS₁_supp
      rw [measureReal_restrict_singleton, blockProb_def, h0, ENNReal.toReal_zero]
    refine minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P _ S _ hxS₁_ne ?_
    rw [condBlockProb_def, hj0, zero_div]
  have hsum_other : ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
      minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hmin_other u (Finset.mem_erase.mp hu).1
  have hPe1' : localErrorProb P L v (localMech1 P L S v) = blockProb P L v := by linarith
  have hPe2' : localErrorProb P L v (localMech2 P L S v) = 1 - blockProb P L v := by linarith
  rw [hPe1', hPe2']

/-- When `Disjoint L S` and $I(A^{(k)}; \mathbf{X}^{(k)}_{\mathcal{S}}) = 0$, both
`localErrorLowerBound` and `localErrorProb P L v (localMech1 P L S v)` vanish (hence
$\min\{P_{e,1}^{(k)}, P_{e,2}^{(k)}\} = 0$). -/
theorem remark2_disjoint_indep_query [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) {L S : Finset (Fin N)} (v : L → 𝒳)
    (hLS : Disjoint L S)
    (hI : (mutualInfoRV (localQueryAns L v) S.restrict P.toMeasure).toReal = 0) :
    localErrorLowerBound P L S v = 0 ∧
      localErrorProb P L v (localMech1 P L S v) = 0 ∧
      min (localErrorProb P L v (localMech1 P L S v))
        (localErrorProb P L v (localMech2 P L S v)) = 0 := by
  have hlb : localErrorLowerBound P L S v = 0 := by
    rw [localErrorLowerBound_eq_of_disjoint P v hLS, hI, invBinEntropy_zero]
  have hmi0 : mutualInfoRV (localQueryAns L v) S.restrict P.toMeasure = 0 := by
    have hfin := mutualInfoRV_ne_top_of_fintype (localQueryAns L v) S.restrict P.toMeasure
    exact ((ENNReal.toReal_eq_zero_iff _).mp hI).resolve_right hfin
  have hind : localQueryAns L v ⟂ᵢ[P.toMeasure] S.restrict :=
    (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mp hmi0
  have hquery_eq : localQueryAns L v = localNonSensitiveAns L S v :=
    localQueryAns_eq_nonSensitive_of_disjoint hLS v
  have hpre_true :
      (localQueryAns L v ⁻¹' {true} : Set (Fin N → 𝒳)) =
        (nonSensitiveQueryLocs L S).restrict ⁻¹'
          ({restrictRefNonSensitive L S v} : Set (nonSensitiveQueryLocs L S → 𝒳)) := by
    ext x; simp [hquery_eq, localNonSensitiveAns_eq_true_iff]
  have hcond : ∀ xS ∈ supportFinset P S,
      condBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) xS =
        blockProb P L v := fun xS hxS ↦ by
    have hind_real :
        P.toMeasure.real (localQueryAns L v ⁻¹' {true} ∩ S.restrict ⁻¹' {xS}) =
          P.toMeasure.real (localQueryAns L v ⁻¹' {true}) *
            P.toMeasure.real (S.restrict ⁻¹' {xS}) := by
      simpa [Measure.real, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal
          (hind.measure_inter_preimage_eq_mul {true} {xS}
            (measurableSet_singleton true) (measurableSet_singleton xS))
    rw [hpre_true, measureReal_inter_eq_toReal_jointMarginal, ← hpre_true] at hind_real
    change _ = P.toMeasure.real {x : Fin N → 𝒳 | localQueryAns L v x = true} *
        P.toMeasure.real (S.restrict ⁻¹' {xS}) at hind_real
    rw [measureReal_query_eq_blockProb, measureReal_restrict_singleton] at hind_real
    have hne0 : blockProb P S xS ≠ 0 := by
      intro h0
      apply (mem_supportFinset_iff P S xS).mp hxS
      exact ((ENNReal.toReal_eq_zero_iff _).mp (blockProb_def P S xS ▸ h0)).resolve_right
        ((marginalPMF P S).apply_ne_top xS)
    rw [condBlockProb_def, hind_real, mul_div_cancel_right₀ _ hne0]
  have hmin : minCondBlockProb P (nonSensitiveQueryLocs L S) S
      (restrictRefNonSensitive L S v) = blockProb P L v := by
    rw [minCondBlockProb_def]
    exact le_antisymm
      (by
        obtain ⟨xS, hxS⟩ := supportFinset_nonempty P S
        exact (Finset.inf'_le _ hxS).trans (hcond xS hxS).le)
      (Finset.le_inf' _ _ fun xS hxS ↦ (hcond xS hxS).ge)
  have hE : overlapMismatchProb P L S v = 0 := overlapMismatchProb_eq_zero_of_disjoint P v hLS
  have hPe1 : localErrorProb P L v (localMech1 P L S v) = 0 := by
    rw [localErrorProb_localMech1_le_half P L S v (by linarith), hE, hmin]
    ring
  have hnn2 := localErrorProb_nonneg P L v (localMech2 P L S v)
  exact ⟨hlb, hPe1, by rw [hPe1, min_eq_left hnn2]⟩

/-- When `Disjoint L S` under full block independence
$\mathbf{X}^{(k)}_{\mathcal{L}} \perp \mathbf{X}^{(k)}_{\mathcal{S}}$, both `localMech1` and
`localMech2` achieve zero error probability, matching `localErrorLowerBound = 0`. -/
theorem remark2_disjoint_indep_block [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) {L S : Finset (Fin N)} (v : L → 𝒳)
    (hLS : Disjoint L S) (hind : L.restrict ⟂ᵢ[P.toMeasure] S.restrict) :
    localErrorLowerBound P L S v = 0 ∧
      localErrorProb P L v (localMech1 P L S v) = 0 ∧
      localErrorProb P L v (localMech2 P L S v) = 0 ∧
      min (localErrorProb P L v (localMech1 P L S v))
        (localErrorProb P L v (localMech2 P L S v)) = 0 := by
  have hquery_comp : localQueryAns L v = (fun u ↦ decide (u = v)) ∘ L.restrict := by
    funext x; rw [localQueryAns_def]; rfl
  have hind_q : localQueryAns L v ⟂ᵢ[P.toMeasure] S.restrict := by
    rw [hquery_comp]
    exact hind.comp Measurable.of_discrete measurable_id
  have hI : (mutualInfoRV (localQueryAns L v) S.restrict P.toMeasure).toReal = 0 := by
    have hmi := (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mpr hind_q
    simp [hmi]
  obtain ⟨hlb, hPe1, hmin⟩ := remark2_disjoint_indep_query P v hLS hI
  have hE : overlapMismatchProb P L S v = 0 := overlapMismatchProb_eq_zero_of_disjoint P v hLS
  let toL : (nonSensitiveQueryLocs L S → 𝒳) → (L → 𝒳) := fun u i ↦
    u ⟨i.1, mem_nonSensitiveQueryLocs.mpr ⟨i.2, Finset.disjoint_left.mp hLS i.2⟩⟩
  have hLbar_eq : ∀ (u : nonSensitiveQueryLocs L S → 𝒳),
      ((nonSensitiveQueryLocs L S).restrict ⁻¹' {u} : Set (Fin N → 𝒳)) =
        L.restrict ⁻¹' ({toL u} : Set (L → 𝒳)) := fun u ↦ by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; ext i
      exact congrFun h ⟨i.1, mem_nonSensitiveQueryLocs.mpr ⟨i.2, Finset.disjoint_left.mp hLS i.2⟩⟩
    · intro h; ext i; exact congrFun h ⟨i.1, (mem_nonSensitiveQueryLocs.mp i.2).1⟩
  have hcond : ∀ u : nonSensitiveQueryLocs L S → 𝒳, ∀ xS ∈ supportFinset P S,
      condBlockProb P (nonSensitiveQueryLocs L S) S u xS =
        blockProb P (nonSensitiveQueryLocs L S) u := fun u xS hxS ↦ by
    have hind_real :
        P.toMeasure.real (L.restrict ⁻¹' {toL u} ∩ S.restrict ⁻¹' {xS}) =
          P.toMeasure.real (L.restrict ⁻¹' {toL u}) * P.toMeasure.real (S.restrict ⁻¹' {xS}) := by
      simpa [Measure.real, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal
          (hind.measure_inter_preimage_eq_mul {toL u} {xS}
            (measurableSet_singleton (toL u)) (measurableSet_singleton xS))
    rw [← hLbar_eq u, measureReal_inter_eq_toReal_jointMarginal,
      measureReal_restrict_singleton, measureReal_restrict_singleton] at hind_real
    have hne0 : blockProb P S xS ≠ 0 := by
      intro h0
      apply (mem_supportFinset_iff P S xS).mp hxS
      exact ((ENNReal.toReal_eq_zero_iff _).mp (blockProb_def P S xS ▸ h0)).resolve_right
        ((marginalPMF P S).apply_ne_top xS)
    rw [condBlockProb_def, hind_real, mul_div_cancel_right₀ _ hne0]
  have hmin_all : ∀ (u : nonSensitiveQueryLocs L S → 𝒳),
      minCondBlockProb P (nonSensitiveQueryLocs L S) S u =
        blockProb P (nonSensitiveQueryLocs L S) u := fun u ↦ by
    rw [minCondBlockProb_def]
    exact le_antisymm
      (by
        obtain ⟨xS, hxS⟩ := supportFinset_nonempty P S
        exact (Finset.inf'_le _ hxS).trans (hcond u xS hxS).le)
      (Finset.le_inf' _ _ fun xS hxS ↦ (hcond u xS hxS).ge)
  have hself : blockProb P (nonSensitiveQueryLocs L S) (restrictRefNonSensitive L S v) =
      blockProb P L v := by
    rw [← measureReal_restrict_singleton, hLbar_eq,
      show toL (restrictRefNonSensitive L S v) = v by
        ext i; exact restrictRefNonSensitive_apply L S v _,
      measureReal_restrict_singleton]
  have hsum_erase :
      ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
          minCondBlockProb P (nonSensitiveQueryLocs L S) S u =
        1 - blockProb P L v := by
    simp_rw [hmin_all]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun u ↦ blockProb P (nonSensitiveQueryLocs L S) u)
      (Finset.mem_univ (restrictRefNonSensitive L S v))
    rw [sum_blockProb, hself] at hadd
    linarith
  have hPe2 : localErrorProb P L v (localMech2 P L S v) = 0 := by
    rw [localErrorProb_localMech2_le_half P L S v (by linarith), hsum_erase]
    ring
  exact ⟨hlb, hPe1, hPe2, hmin⟩

/-- When `L ⊆ S`, both `localErrorLowerBound` and $\min\{P_{e,1}^{(k)}, P_{e,2}^{(k)}\}$
equal $\min\{P_A(0), P_A(1)\}$. -/
theorem remark2_subset [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) {L S : Finset (Fin N)} (v : L → 𝒳)
    (hLS : L ⊆ S) :
    localErrorLowerBound P L S v = min (blockProb P L v) (1 - blockProb P L v) ∧
      min (localErrorProb P L v (localMech1 P L S v))
          (localErrorProb P L v (localMech2 P L S v)) =
        min (blockProb P L v) (1 - blockProb P L v) := by
  have hLbar_empty : nonSensitiveQueryLocs L S = ∅ := nonSensitiveQueryLocs_eq_empty_iff.mpr hLS
  have huniq : Unique (nonSensitiveQueryLocs L S → 𝒳) :=
    ⟨⟨fun i ↦ absurd (hLbar_empty ▸ i.2) (Finset.notMem_empty i.1)⟩, fun u ↦ by
      ext i; exact absurd (hLbar_empty ▸ i.2) (Finset.notMem_empty i.1)⟩
  have hconst_ns : localNonSensitiveAns L S v = fun _ ↦ true := by
    funext x
    rw [localNonSensitiveAns_eq_true_iff]
    exact Subsingleton.elim _ _
  let gSub : (S → 𝒳) → Bool := fun xS ↦ decide ((fun i : L ↦ xS ⟨i.1, hLS i.2⟩) = v)
  have hcomp_q : localQueryAns L v = gSub ∘ S.restrict := by
    funext x
    simp only [Function.comp_apply, localQueryAns_def, gSub]
    rfl
  have hce1 :
      condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure = 0 := by
    rw [hconst_ns]
    exact condEntropyRVReal_const_left true Measurable.of_discrete.aemeasurable
  have hce2 : condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure = 0 := by
    rw [hcomp_q]
    exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable
  have hlb : localErrorLowerBound P L S v = min (blockProb P L v) (1 - blockProb P L v) := by
    rw [localErrorLowerBound_def, hce1, hce2, min_self, sub_zero,
      shannonEntropyRVReal_bool_eq_binEntropy P.toMeasure Measurable.of_discrete.aemeasurable,
      measureReal_query_eq_blockProb]
    exact invBinEntropy_binEntropy_eq_min ⟨blockProb_nonneg P L v, blockProb_le_one P L v⟩
  refine ⟨hlb, ?_⟩
  have hmin1 : minCondBlockProb P (nonSensitiveQueryLocs L S) S
      (restrictRefNonSensitive L S v) = 1 := by
    have hcond1 : ∀ w ∈ supportFinset P S,
        condBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) w = 1 :=
      fun w hw ↦ by
        have hs := sum_condBlockProb P (nonSensitiveQueryLocs L S) S
          ((mem_supportFinset_iff P S w).mp hw)
        rwa [Fintype.sum_subsingleton _ (restrictRefNonSensitive L S v)] at hs
    rw [minCondBlockProb_def]
    exact le_antisymm
      (by
        obtain ⟨w, hw⟩ := supportFinset_nonempty P S
        exact (Finset.inf'_le _ hw).trans (hcond1 w hw).le)
      (Finset.le_inf' _ _ fun w hw ↦ (hcond1 w hw).ge)
  have herase_empty : (Finset.univ : Finset (nonSensitiveQueryLocs L S → 𝒳)).erase
      (restrictRefNonSensitive L S v) = ∅ := by
    ext u; simp [Subsingleton.elim u (restrictRefNonSensitive L S v)]
  have hov_eq : blockProb P (overlapLocs L S) (restrictRefOverlap L S v) = blockProb P L v := by
    have hpre :
        ((overlapLocs L S).restrict ⁻¹' {restrictRefOverlap L S v} : Set (Fin N → 𝒳)) =
          (L.restrict ⁻¹' {v} : Set (Fin N → 𝒳)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; ext i
        exact (congrFun h ⟨i.1, mem_overlapLocs.mpr ⟨i.2, hLS i.2⟩⟩).trans
          (restrictRefOverlap_apply L S v _)
      · intro h; ext i
        exact (congrFun h ⟨i.1, (mem_overlapLocs.mp i.2).1⟩).trans
          (restrictRefOverlap_apply L S v i).symm
    rw [← measureReal_restrict_singleton, hpre, measureReal_restrict_singleton]
  have hE : overlapMismatchProb P L S v = 1 - blockProb P L v := by
    rw [overlapMismatchProb_def, hov_eq]
  by_cases hEle : overlapMismatchProb P L S v ≤ 1 / 2
  · have hPe1 := localErrorProb_localMech1_le_half P L S v hEle
    have hPe2 := localErrorProb_localMech2_le_half P L S v hEle
    rw [hE, hmin1] at hPe1
    rw [herase_empty, Finset.sum_empty, sub_zero] at hPe2
    have hPe1' : localErrorProb P L v (localMech1 P L S v) = 1 - blockProb P L v := by linarith
    rw [hPe1', hPe2, min_self, min_eq_right (by linarith [hE])]
  · have hEgt : 1 / 2 < overlapMismatchProb P L S v := not_le.mp hEle
    have hPe1 := localErrorProb_localMech1_gt_half P L S v hEgt
    have hPe2 := localErrorProb_localMech2_gt_half P L S v hEgt
    rw [herase_empty, Finset.sum_empty, sub_zero, hE, hmin1] at hPe2
    have hPe2' : localErrorProb P L v (localMech2 P L S v) = blockProb P L v := by linarith
    rw [hPe1, hPe2', min_self, min_eq_left (by linarith [hE])]

end Remark2

end Papers.arxiv_2202_01806
end
end
