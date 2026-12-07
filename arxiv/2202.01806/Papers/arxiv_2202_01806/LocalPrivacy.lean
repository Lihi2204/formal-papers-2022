module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v2),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Local Privacy Mechanisms and Error Probability Analysis

Formalization of the local privacy mechanism analysis from `arXiv:2202.01806v2` (Section IV-A and
Appendix A), together with Remark 1:

- Block-decomposition probability identities (`toReal_jointMarginalPMF_eq_mul_condBlockProb`,
  `sum_condBlockProb`, `minCondBlockProb_eq_zero_of_condBlockProb_eq_zero`,
  `jointMarginalPMF_nonSensitive_S_sum_eq_blockProb_L`, `overlapMismatchProb_eq_sum_filter`).
- General factorized local channels `factorizedChannel` and `dualFactorizedChannel`, their exact
  error probability formulas, and optimality over the factorized class (Appendix A).
- Theorem 1 (`localMech1_isLocallyPerfectlyPrivate`, `localMech2_isLocallyPerfectlyPrivate`).
- Theorem 2 (`localErrorProb_localMech1_le_half`, `localErrorProb_localMech2_le_half`,
  `localErrorProb_localMech1_gt_half`, `localErrorProb_localMech2_gt_half`).
- Remark 1: dependence of `localMech1` and `localMech2` solely on `(L ∪ S).restrict x` and
  `marginalPMF P (L ∪ S)`.

## Source correspondence

- `main.tex`: Theorem 1 (,
  `main.tex:248-267`), Theorem 2 (, Equation `(9)`, `main.tex:269-290`), Remark 1
  (`main.tex:368-369`), and Appendix A (`main.tex:719-825`, Equations `(20)`–`(27)`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Block-Decomposition Probability Identities -/

section BlockDecomposition

variable {N : ℕ} {𝒳 : Type*}

/-- Restrict a sensitive-location assignment `xS : S → 𝒳` to $\mathcal{L} \cap \mathcal{S}$. -/
def restrictStoOverlap (L S : Finset (Fin N)) (xS : S → 𝒳) : overlapLocs L S → 𝒳 :=
  fun i ↦ xS ⟨i.1, (mem_overlapLocs.mp i.2).2⟩

/-- Definitional unfolding of `restrictStoOverlap`. -/
lemma restrictStoOverlap_def (L S : Finset (Fin N)) (xS : S → 𝒳) :
    restrictStoOverlap L S xS = fun i ↦ xS ⟨i.1, (mem_overlapLocs.mp i.2).2⟩ := by rfl

/-- Pointwise evaluation of `restrictStoOverlap`. -/
@[simp] lemma restrictStoOverlap_apply (L S : Finset (Fin N)) (xS : S → 𝒳)
    (i : overlapLocs L S) :
    restrictStoOverlap L S xS i = xS ⟨i.1, (mem_overlapLocs.mp i.2).2⟩ := by rfl

/-- Restricting `S.restrict x` to `overlapLocs L S` yields `(overlapLocs L S).restrict x`. -/
@[simp] lemma restrictStoOverlap_restrict (L S : Finset (Fin N)) (x : Fin N → 𝒳) :
    restrictStoOverlap L S (S.restrict x) = (overlapLocs L S).restrict x := by
  ext i; simp [Finset.restrict_def]

private lemma toReal_marginalPMF_apply [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (I : Finset (Fin N)) (u : I → 𝒳) [∀ x : Fin N → 𝒳, Decidable (I.restrict x = u)] :
    (marginalPMF P I u).toReal =
      ∑ x : Fin N → 𝒳, if I.restrict x = u then (P x).toReal else 0 := by
  classical
  rw [marginalPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : I.restrict x = u
  · simp [← h]
  · simp [h, Ne.symm h]

private lemma toReal_jointMarginalPMF_apply [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (I J : Finset (Fin N)) (u : I → 𝒳) (w : J → 𝒳)
    [∀ x : Fin N → 𝒳, Decidable (I.restrict x = u ∧ J.restrict x = w)] :
    (jointMarginalPMF P I J (u, w)).toReal =
      ∑ x : Fin N → 𝒳,
        if I.restrict x = u ∧ J.restrict x = w then (P x).toReal else 0 := by
  classical
  rw [jointMarginalPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : I.restrict x = u ∧ J.restrict x = w
  · have heq : (u, w) = (I.restrict x, J.restrict x) := Prod.ext h.1.symm h.2.symm
    simp [h, heq]
  · have hne : (u, w) ≠ (I.restrict x, J.restrict x) :=
      fun heq ↦ h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    simp [h, hne]

private lemma map_snd_jointMarginalPMF (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N)) :
    (jointMarginalPMF P I J).map Prod.snd = marginalPMF P J := by
  rw [jointMarginalPMF_def, marginalPMF_def, PMF.map_comp]; rfl

private lemma sum_toReal_jointMarginalPMF_snd [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (I J : Finset (Fin N)) (w : J → 𝒳) :
    ∑ u : I → 𝒳, (jointMarginalPMF P I J (u, w)).toReal = blockProb P J w := by
  rw [blockProb_def, ← map_snd_jointMarginalPMF P I J, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun u _ ↦ (jointMarginalPMF P I J).apply_ne_top (u, w)]

private lemma jointMarginalPMF_eq_zero_of_blockProb_eq_zero [Finite 𝒳]
    (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N)) (u : I → 𝒳) {w : J → 𝒳}
    (hw : blockProb P J w = 0) :
    jointMarginalPMF P I J (u, w) = 0 := by
  let _ : Fintype 𝒳 := Fintype.ofFinite 𝒳
  have hsum : ∑ u' : I → 𝒳, (jointMarginalPMF P I J (u', w)).toReal = 0 := by
    rw [sum_toReal_jointMarginalPMF_snd, hw]
  have h0 : (jointMarginalPMF P I J (u, w)).toReal = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hsum u
      (Finset.mem_univ u)
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right
    ((jointMarginalPMF P I J).apply_ne_top (u, w))

/-- Joint marginal probability factorization
$P_{\mathbf{X}_I, \mathbf{X}_J}(u, w) =
P_{\mathbf{X}_J}(w) P_{\mathbf{X}_I \mid \mathbf{X}_J}(u \mid w)$. -/
theorem toReal_jointMarginalPMF_eq_mul_condBlockProb [Finite 𝒳] (P : PMF (Fin N → 𝒳))
    (I J : Finset (Fin N)) (u : I → 𝒳) (w : J → 𝒳) :
    (jointMarginalPMF P I J (u, w)).toReal = blockProb P J w * condBlockProb P I J u w := by
  rw [condBlockProb_def]
  by_cases hw : blockProb P J w = 0
  · simp [hw, jointMarginalPMF_eq_zero_of_blockProb_eq_zero P I J u hw]
  · exact (mul_div_cancel₀ _ hw).symm

/-- Conditional block probabilities sum to `1` on any supported conditioning block `w`. -/
theorem sum_condBlockProb [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    {w : J → 𝒳} (hw : marginalPMF P J w ≠ 0) :
    ∑ u : I → 𝒳, condBlockProb P I J u w = 1 := by
  have hw' : blockProb P J w ≠ 0 := fun h0 ↦
    hw (((ENNReal.toReal_eq_zero_iff _).mp (blockProb_def P J w ▸ h0)).resolve_right
      ((marginalPMF P J).apply_ne_top w))
  simp only [condBlockProb_def, ← Finset.sum_div, sum_toReal_jointMarginalPMF_snd]
  exact div_self hw'

/-- If `condBlockProb P I J u w = 0` at a supported `w`, then `minCondBlockProb P I J u = 0`. -/
theorem minCondBlockProb_eq_zero_of_condBlockProb_eq_zero [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (I J : Finset (Fin N)) (u : I → 𝒳) {w : J → 𝒳} (hw : marginalPMF P J w ≠ 0)
    (h0 : condBlockProb P I J u w = 0) :
    minCondBlockProb P I J u = 0 :=
  le_antisymm (h0 ▸ minCondBlockProb_le_of_ne_zero P I J u hw)
    (minCondBlockProb_nonneg P I J u)

private lemma sum_mul_toReal_eq_sum_jointMarginal [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (I J : Finset (Fin N)) (g : (I → 𝒳) → (J → 𝒳) → ℝ) :
    ∑ x : Fin N → 𝒳, (P x).toReal * g (I.restrict x) (J.restrict x) =
      ∑ u : I → 𝒳, ∑ w : J → 𝒳, (jointMarginalPMF P I J (u, w)).toReal * g u w := by
  classical
  have hrhs :
      ∑ u : I → 𝒳, ∑ w : J → 𝒳, (jointMarginalPMF P I J (u, w)).toReal * g u w =
        ∑ u : I → 𝒳, ∑ w : J → 𝒳, ∑ x : Fin N → 𝒳,
          if I.restrict x = u ∧ J.restrict x = w then (P x).toReal * g u w else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [toReal_jointMarginalPMF_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : I.restrict x = u ∧ J.restrict x = w <;> simp [h, mul_comm]
  rw [hrhs]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (J → 𝒳)))
    (t := (Finset.univ : Finset (Fin N → 𝒳)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  symm
  rw [Finset.sum_eq_single (I.restrict x)]
  · rw [Finset.sum_eq_single (J.restrict x)]
    · simp
    · intro w _ hw; simp [hw.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; refine Finset.sum_eq_zero fun w _ ↦ ?_; simp [hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Summing `jointMarginalPMF P (nonSensitiveQueryLocs L S) S` at `restrictRefNonSensitive L S v`
over sensitive assignments matching `v` on `L ∩ S` yields `blockProb P L v`. -/
theorem jointMarginalPMF_nonSensitive_S_sum_eq_blockProb_L [Fintype 𝒳] [DecidableEq 𝒳]
    (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    ∑ xS : S → 𝒳 with restrictStoOverlap L S xS = restrictRefOverlap L S v,
      (jointMarginalPMF P (nonSensitiveQueryLocs L S) S
        (restrictRefNonSensitive L S v, xS)).toReal =
      blockProb P L v := by
  let g : (nonSensitiveQueryLocs L S → 𝒳) → (S → 𝒳) → ℝ :=
    fun u w ↦ if u = restrictRefNonSensitive L S v ∧
        restrictStoOverlap L S w = restrictRefOverlap L S v then 1 else 0
  have hlhs :
      ∑ x : Fin N → 𝒳,
          (P x).toReal * g ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x) =
        blockProb P L v := by
    rw [blockProb_def, toReal_marginalPMF_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [g]
    by_cases h : L.restrict x = v
    · have h' := (restrict_eq_iff_sdiff_and_inter L S v x).mp h
      simp [h, h'.1, h'.2]
    · have h' : ¬((nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
          (overlapLocs L S).restrict x = restrictRefOverlap L S v) := by
        simpa [← restrict_eq_iff_sdiff_and_inter L S v x] using h
      simp [h, h']
  have hrhs :
      ∑ u : nonSensitiveQueryLocs L S → 𝒳, ∑ w : S → 𝒳,
          (jointMarginalPMF P (nonSensitiveQueryLocs L S) S (u, w)).toReal * g u w =
        ∑ xS : S → 𝒳 with restrictStoOverlap L S xS = restrictRefOverlap L S v,
          (jointMarginalPMF P (nonSensitiveQueryLocs L S) S
            (restrictRefNonSensitive L S v, xS)).toReal := by
    rw [Finset.sum_eq_single (restrictRefNonSensitive L S v)]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun xS _ ↦ ?_
      by_cases h : restrictStoOverlap L S xS = restrictRefOverlap L S v <;> simp [g, h]
    · intro u _ hu; refine Finset.sum_eq_zero fun w _ ↦ ?_; dsimp [g]; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hlhs, sum_mul_toReal_eq_sum_jointMarginal P (nonSensitiveQueryLocs L S) S g, hrhs]

/-- Complement of `overlapMismatchProb` equals the marginal overlap probability. -/
theorem one_sub_overlapMismatchProb_eq_blockProb (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) :
    1 - overlapMismatchProb P L S v =
      blockProb P (overlapLocs L S) (restrictRefOverlap L S v) := by
  rw [overlapMismatchProb_def]; ring

/-- Overlap marginal block probability expressed as a sum of `blockProb P S xS`. -/
theorem blockProb_overlap_eq_sum_filter [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (w₀ : overlapLocs L S → 𝒳) :
    blockProb P (overlapLocs L S) w₀ =
      ∑ xS : S → 𝒳 with restrictStoOverlap L S xS = w₀, blockProb P S xS := by
  let g : (nonSensitiveQueryLocs L S → 𝒳) → (S → 𝒳) → ℝ :=
    fun _ w ↦ if restrictStoOverlap L S w = w₀ then 1 else 0
  have hlhs :
      ∑ x : Fin N → 𝒳,
          (P x).toReal * g ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x) =
        blockProb P (overlapLocs L S) w₀ := by
    rw [blockProb_def, toReal_marginalPMF_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : (overlapLocs L S).restrict x = w₀ <;>
      simp [g, restrictStoOverlap_restrict, h]
  have hrhs :
      ∑ u : nonSensitiveQueryLocs L S → 𝒳, ∑ w : S → 𝒳,
          (jointMarginalPMF P (nonSensitiveQueryLocs L S) S (u, w)).toReal * g u w =
        ∑ xS : S → 𝒳 with restrictStoOverlap L S xS = w₀, blockProb P S xS := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun xS _ ↦ ?_
    dsimp [g]; split_ifs
    · simp only [mul_one]; exact sum_toReal_jointMarginalPMF_snd P (nonSensitiveQueryLocs L S) S xS
    · simp
  rw [← hlhs, sum_mul_toReal_eq_sum_jointMarginal P (nonSensitiveQueryLocs L S) S g, hrhs]

/-- Overlap mismatch probability $\mathcal{E}$ as the sum of `blockProb P S xS` over `xS`
differing from `v` on `L ∩ S`. -/
theorem overlapMismatchProb_eq_sum_filter [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    overlapMismatchProb P L S v =
      ∑ xS : S → 𝒳 with restrictStoOverlap L S xS ≠ restrictRefOverlap L S v,
        blockProb P S xS := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (S → 𝒳))
    (fun xS ↦ restrictStoOverlap L S xS = restrictRefOverlap L S v) (fun xS ↦ blockProb P S xS)
  rw [sum_blockProb P S,
    ← blockProb_overlap_eq_sum_filter P L S (restrictRefOverlap L S v)] at hsplit
  rw [overlapMismatchProb_def]; linarith

end BlockDecomposition

/-! ### Appendix A General Factorized Local Channels -/

section FactorizedChannels

variable {N : ℕ} {𝒳 : Type*}

/-- Release-`true` probability of a factorized local channel parameterized by `f1`. -/
def factorizedChannelProb (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (x : Fin N → 𝒳) : ℝ :=
  f1 ((nonSensitiveQueryLocs L S).restrict x) /
    condBlockProb P (nonSensitiveQueryLocs L S) S
      ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x)

/-- Definitional unfolding of `factorizedChannelProb`. -/
lemma factorizedChannelProb_def (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (x : Fin N → 𝒳) :
    factorizedChannelProb P L S f1 x =
      f1 ((nonSensitiveQueryLocs L S).restrict x) /
        condBlockProb P (nonSensitiveQueryLocs L S) S
          ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x) := by rfl

/-- `factorizedChannelProb` lies in `[0, 1]` when `0 ≤ f1 u ≤ minCondBlockProb P (L \ S) S u`. -/
lemma factorizedChannelProb_mem_Icc [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    {f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ} (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) (x : Fin N → 𝒳) :
    factorizedChannelProb P L S f1 x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [factorizedChannelProb_def, Set.mem_Icc]
  set u := (nonSensitiveQueryLocs L S).restrict x
  set w := S.restrict x
  refine ⟨div_nonneg (hf0 u) (condBlockProb_nonneg P _ S u w), ?_⟩
  by_cases hc : condBlockProb P (nonSensitiveQueryLocs L S) S u w = 0
  · simp [hc]
  · have hpos : 0 < condBlockProb P (nonSensitiveQueryLocs L S) S u w :=
      lt_of_le_of_ne (condBlockProb_nonneg P _ S u w) (Ne.symm hc)
    have hw : marginalPMF P S w ≠ 0 := fun h0 ↦
      hc (by rw [condBlockProb_def, blockProb_def, h0]; simp)
    exact (div_le_one hpos).mpr ((hf1 u).trans (minCondBlockProb_le_of_ne_zero P _ S u hw))

/-- General factorized local channel (`bernoulliChannel` of `factorizedChannelProb`). -/
def factorizedChannel [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    DiscreteChannel (Fin N → 𝒳) Bool :=
  bernoulliChannel (factorizedChannelProb P L S f1)
    (factorizedChannelProb_mem_Icc P L S hf0 hf1)

/-- Definitional unfolding of `factorizedChannel`. -/
lemma factorizedChannel_def [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    factorizedChannel P L S f1 hf0 hf1 =
      bernoulliChannel (factorizedChannelProb P L S f1)
        (factorizedChannelProb_mem_Icc P L S hf0 hf1) := by rfl

/-- Evaluation of `factorizedChannel` at `true`. -/
@[simp] lemma toReal_factorizedChannel_true [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) (x : Fin N → 𝒳) :
    (factorizedChannel P L S f1 hf0 hf1 x true).toReal = factorizedChannelProb P L S f1 x := by
  rw [factorizedChannel_def, toReal_bernoulliChannel_apply]; rfl

/-- Evaluation of `factorizedChannel` at `false`. -/
@[simp] lemma toReal_factorizedChannel_false [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) (x : Fin N → 𝒳) :
    (factorizedChannel P L S f1 hf0 hf1 x false).toReal =
      1 - factorizedChannelProb P L S f1 x := by
  rw [factorizedChannel_def, toReal_bernoulliChannel_apply]; rfl

/-- Evaluation of `factorizedChannel` at any `y : Bool`. -/
lemma toReal_factorizedChannel_apply [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
    (x : Fin N → 𝒳) (y : Bool) :
    (factorizedChannel P L S f1 hf0 hf1 x y).toReal =
      if y then factorizedChannelProb P L S f1 x else 1 - factorizedChannelProb P L S f1 x := by
  cases y <;> simp

/-- Release-`true` probability of a dual factorized local channel parameterized by `f0`. -/
def dualFactorizedChannelProb (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (x : Fin N → 𝒳) : ℝ :=
  1 - factorizedChannelProb P L S f0 x

/-- Definitional unfolding of `dualFactorizedChannelProb`. -/
lemma dualFactorizedChannelProb_def (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (x : Fin N → 𝒳) :
    dualFactorizedChannelProb P L S f0 x = 1 - factorizedChannelProb P L S f0 x := by rfl

/-- `dualFactorizedChannelProb` lies in `[0, 1]` under the factor bounds on `f0`. -/
lemma dualFactorizedChannelProb_mem_Icc [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) {f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ} (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) (x : Fin N → 𝒳) :
    dualFactorizedChannelProb P L S f0 x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := factorizedChannelProb_mem_Icc P L S hf0 hf1 x
  rw [dualFactorizedChannelProb_def, Set.mem_Icc]
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

/-- Dual factorized local channel (`bernoulliChannel` of `dualFactorizedChannelProb`). -/
def dualFactorizedChannel [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    DiscreteChannel (Fin N → 𝒳) Bool :=
  bernoulliChannel (dualFactorizedChannelProb P L S f0)
    (dualFactorizedChannelProb_mem_Icc P L S hf0 hf1)

/-- Definitional unfolding of `dualFactorizedChannel`. -/
lemma dualFactorizedChannel_def [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    dualFactorizedChannel P L S f0 hf0 hf1 =
      bernoulliChannel (dualFactorizedChannelProb P L S f0)
        (dualFactorizedChannelProb_mem_Icc P L S hf0 hf1) := by rfl

/-- Evaluation of `dualFactorizedChannel` at `true`. -/
@[simp] lemma toReal_dualFactorizedChannel_true [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) (x : Fin N → 𝒳) :
    (dualFactorizedChannel P L S f0 hf0 hf1 x true).toReal =
      1 - factorizedChannelProb P L S f0 x := by
  rw [dualFactorizedChannel_def, toReal_bernoulliChannel_apply]
  simp [dualFactorizedChannelProb_def]

/-- Evaluation of `dualFactorizedChannel` at `false`. -/
@[simp] lemma toReal_dualFactorizedChannel_false [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) (x : Fin N → 𝒳) :
    (dualFactorizedChannel P L S f0 hf0 hf1 x false).toReal =
      factorizedChannelProb P L S f0 x := by
  rw [dualFactorizedChannel_def, toReal_bernoulliChannel_apply]
  simp [dualFactorizedChannelProb_def]

/-- Evaluation of `dualFactorizedChannel` at any `y : Bool`. -/
lemma toReal_dualFactorizedChannel_apply [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
    (x : Fin N → 𝒳) (y : Bool) :
    (dualFactorizedChannel P L S f0 hf0 hf1 x y).toReal =
      (factorizedChannel P L S f0 hf0 hf1 x (!y)).toReal := by
  cases y <;> simp

private lemma dualFactorizedChannel_eq_map_not [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) (x : Fin N → 𝒳) :
    dualFactorizedChannel P L S f0 hf0 hf1 x =
      (factorizedChannel P L S f0 hf0 hf1 x).map Bool.not := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff'
    ((dualFactorizedChannel P L S f0 hf0 hf1 x).apply_ne_top y)
    (((factorizedChannel P L S f0 hf0 hf1 x).map Bool.not).apply_ne_top y)).mp ?_
  rw [toReal_dualFactorizedChannel_apply, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun b _ ↦ by
      split_ifs <;> [exact (factorizedChannel P L S f0 hf0 hf1 x).apply_ne_top b;
        exact ENNReal.zero_ne_top]]
  rw [Finset.sum_eq_single (!y)]
  · cases y <;> simp
  · intro b _ hb; have hne : y ≠ !b := by cases y <;> cases b <;> simp_all
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Optimal factor function `f1` for `localMech1`. -/
def localMech1Factor [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) (u : nonSensitiveQueryLocs L S → 𝒳) : ℝ :=
  if u = restrictRefNonSensitive L S v ∧ overlapMismatchProb P L S v ≤ 1 / 2 then
    minCondBlockProb P (nonSensitiveQueryLocs L S) S u
  else 0

/-- Definitional unfolding of `localMech1Factor`. -/
lemma localMech1Factor_def [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (u : nonSensitiveQueryLocs L S → 𝒳) :
    localMech1Factor P L S v u =
      if u = restrictRefNonSensitive L S v ∧ overlapMismatchProb P L S v ≤ 1 / 2 then
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u
      else 0 := by rfl

/-- `localMech1Factor` is nonnegative. -/
lemma localMech1Factor_nonneg [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (u : nonSensitiveQueryLocs L S → 𝒳) :
    0 ≤ localMech1Factor P L S v u := by
  rw [localMech1Factor_def]; split_ifs
  · exact minCondBlockProb_nonneg P _ S u
  · exact le_rfl

/-- `localMech1Factor` is bounded above by `minCondBlockProb`. -/
lemma localMech1Factor_le [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (u : nonSensitiveQueryLocs L S → 𝒳) :
    localMech1Factor P L S v u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u := by
  rw [localMech1Factor_def]; split_ifs
  · exact le_rfl
  · exact minCondBlockProb_nonneg P _ S u

/-- Optimal factor function `f0` for `localMech2`. -/
def localMech2Factor [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) (u : nonSensitiveQueryLocs L S → 𝒳) : ℝ :=
  if u = restrictRefNonSensitive L S v ∧ overlapMismatchProb P L S v ≤ 1 / 2 then 0
  else minCondBlockProb P (nonSensitiveQueryLocs L S) S u

/-- Definitional unfolding of `localMech2Factor`. -/
lemma localMech2Factor_def [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (u : nonSensitiveQueryLocs L S → 𝒳) :
    localMech2Factor P L S v u =
      if u = restrictRefNonSensitive L S v ∧ overlapMismatchProb P L S v ≤ 1 / 2 then 0
      else minCondBlockProb P (nonSensitiveQueryLocs L S) S u := by rfl

/-- `localMech2Factor` is nonnegative. -/
lemma localMech2Factor_nonneg [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (u : nonSensitiveQueryLocs L S → 𝒳) :
    0 ≤ localMech2Factor P L S v u := by
  rw [localMech2Factor_def]; split_ifs
  · exact le_rfl
  · exact minCondBlockProb_nonneg P _ S u

/-- `localMech2Factor` is bounded above by `minCondBlockProb`. -/
lemma localMech2Factor_le [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (u : nonSensitiveQueryLocs L S → 𝒳) :
    localMech2Factor P L S v u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u := by
  rw [localMech2Factor_def]; split_ifs
  · exact minCondBlockProb_nonneg P _ S u
  · exact le_rfl

private lemma localMech1Factor_self_of_le [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (hE : overlapMismatchProb P L S v ≤ 1 / 2) :
    localMech1Factor P L S v (restrictRefNonSensitive L S v) =
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) := by
  rw [localMech1Factor_def]; split_ifs with h
  · rfl
  · exact absurd ⟨rfl, hE⟩ h

private lemma localMech1Factor_self_of_gt [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (hE : 1 / 2 < overlapMismatchProb P L S v) :
    localMech1Factor P L S v (restrictRefNonSensitive L S v) = 0 := by
  rw [localMech1Factor_def]; split_ifs with h
  · linarith [h.2]
  · rfl

private lemma sum_erase_localMech1Factor [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v), localMech1Factor P L S v u = 0 :=
  Finset.sum_eq_zero fun u hu ↦ by rw [localMech1Factor_def]; simp [(Finset.mem_erase.mp hu).1]

private lemma localMech2Factor_self_of_le [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (hE : overlapMismatchProb P L S v ≤ 1 / 2) :
    localMech2Factor P L S v (restrictRefNonSensitive L S v) = 0 := by
  rw [localMech2Factor_def]; split_ifs with h
  · rfl
  · exact absurd ⟨rfl, hE⟩ h

private lemma localMech2Factor_self_of_gt [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (hE : 1 / 2 < overlapMismatchProb P L S v) :
    localMech2Factor P L S v (restrictRefNonSensitive L S v) =
      minCondBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) := by
  rw [localMech2Factor_def]; split_ifs with h
  · linarith [h.2]
  · rfl

private lemma sum_erase_localMech2Factor [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v), localMech2Factor P L S v u =
      ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb P (nonSensitiveQueryLocs L S) S u :=
  Finset.sum_congr rfl fun u hu ↦ by rw [localMech2Factor_def]; simp [(Finset.mem_erase.mp hu).1]

/-- `localMech1` is a `factorizedChannel` with factor `localMech1Factor`. -/
theorem localMech1_eq_factorizedChannel [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    localMech1 P L S v =
      factorizedChannel P L S (localMech1Factor P L S v)
        (localMech1Factor_nonneg P L S v) (localMech1Factor_le P L S v) := by
  funext x; ext y
  refine (ENNReal.toReal_eq_toReal_iff' ((localMech1 P L S v x).apply_ne_top y)
    ((factorizedChannel P L S _ _ _ x).apply_ne_top y)).mp ?_
  rw [toReal_localMech1_apply, toReal_factorizedChannel_apply, localMech1Prob_def,
    factorizedChannelProb_def, localMech1Factor_def, dependenceRatio_def]
  split_ifs <;> simp

/-- `localMech2` is a `dualFactorizedChannel` with factor `localMech2Factor`. -/
theorem localMech2_eq_dualFactorizedChannel [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    localMech2 P L S v =
      dualFactorizedChannel P L S (localMech2Factor P L S v)
        (localMech2Factor_nonneg P L S v) (localMech2Factor_le P L S v) := by
  funext x; ext y
  refine (ENNReal.toReal_eq_toReal_iff' ((localMech2 P L S v x).apply_ne_top y)
    ((dualFactorizedChannel P L S _ _ _ x).apply_ne_top y)).mp ?_
  rw [toReal_localMech2_apply, toReal_dualFactorizedChannel_apply, toReal_factorizedChannel_apply,
    localMech2Prob_def, factorizedChannelProb_def, localMech2Factor_def, dependenceRatio_def]
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    split_ifs <;> ring
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    split_ifs <;> ring

private lemma toReal_jointMarginalPMF_mul_factorized [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) {f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ} (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u)
    (u : nonSensitiveQueryLocs L S → 𝒳) (w : S → 𝒳) :
    (jointMarginalPMF P (nonSensitiveQueryLocs L S) S (u, w)).toReal *
        (f1 u / condBlockProb P (nonSensitiveQueryLocs L S) S u w) =
      blockProb P S w * f1 u := by
  rw [toReal_jointMarginalPMF_eq_mul_condBlockProb]
  by_cases hw : blockProb P S w = 0
  · simp [hw]
  · by_cases hc : condBlockProb P (nonSensitiveQueryLocs L S) S u w = 0
    · have hw' : marginalPMF P S w ≠ 0 := fun h0 ↦
        hw (by rw [blockProb_def, h0]; simp)
      have hmin := minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P _ S u hw' hc
      have hf : f1 u = 0 := le_antisymm ((hf1 u).trans hmin.le) (hf0 u)
      simp [hc, hf]
    · rw [mul_assoc, mul_comm (condBlockProb P _ S u w), div_mul_cancel₀ _ hc]

/-- Output probability of emitting `true` under `factorizedChannel` equals `∑ u, f1 u`. -/
theorem toReal_channelOutputPMF_factorizedChannel_true [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    (channelOutputPMF P (factorizedChannel P L S f1 hf0 hf1) true).toReal =
      ∑ u : nonSensitiveQueryLocs L S → 𝒳, f1 u := by
  rw [toReal_channelOutputPMF_apply]
  simp only [toReal_factorizedChannel_true, factorizedChannelProb_def]
  rw [sum_mul_toReal_eq_sum_jointMarginal P (nonSensitiveQueryLocs L S) S
    (fun u w ↦ f1 u / condBlockProb P (nonSensitiveQueryLocs L S) S u w)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  calc ∑ w : S → 𝒳,
        (jointMarginalPMF P (nonSensitiveQueryLocs L S) S (u, w)).toReal *
          (f1 u / condBlockProb P (nonSensitiveQueryLocs L S) S u w)
      = ∑ w : S → 𝒳, blockProb P S w * f1 u :=
        Finset.sum_congr rfl fun w _ ↦ toReal_jointMarginalPMF_mul_factorized P L S hf0 hf1 u w
    _ = (∑ w : S → 𝒳, blockProb P S w) * f1 u := (Finset.sum_mul _ _ _).symm
    _ = f1 u := by rw [sum_blockProb P S, one_mul]

private lemma toReal_map_channelJointPMF_sensitive [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) (W : DiscreteChannel (Fin N → 𝒳) Bool) (y : Bool) (xS : S → 𝒳)
    [∀ x : Fin N → 𝒳, Decidable (S.restrict x = xS)] :
    ((channelJointPMF P W).map (fun p ↦ (p.2, S.restrict p.1)) (y, xS)).toReal =
      ∑ x : Fin N → 𝒳,
        if S.restrict x = xS then (P x).toReal * (W x y).toReal else 0 := by
  calc ((channelJointPMF P W).map (fun p ↦ (p.2, S.restrict p.1)) (y, xS)).toReal
      = (∑ x : Fin N → 𝒳, if S.restrict x = xS then P x * W x y else 0).toReal := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
          refine congrArg ENNReal.toReal (Finset.sum_congr rfl fun x _ ↦ ?_)
          rw [Finset.sum_eq_single y]
          · by_cases hx : S.restrict x = xS
            · simp [channelJointPMF_apply, hx]
            · have hne : (y, xS) ≠ (y, S.restrict x) := fun heq ↦ hx (Prod.mk.inj heq).2.symm
              simp [hx, hne]
          · intro b _ hb
            have hne : (y, xS) ≠ (b, S.restrict x) := fun heq ↦ hb (Prod.mk.inj heq).1.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ x : Fin N → 𝒳, if S.restrict x = xS then (P x).toReal * (W x y).toReal else 0 := by
          rw [ENNReal.toReal_sum fun x _ ↦ by
            split_ifs <;> [exact ENNReal.mul_ne_top (P.apply_ne_top x) ((W x).apply_ne_top y);
              exact ENNReal.zero_ne_top]]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> [exact ENNReal.toReal_mul; rfl]

private lemma isLocallyPerfectlyPrivate_map_not [Finite 𝒳] (P : PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) {W₁ W₂ : DiscreteChannel (Fin N → 𝒳) Bool}
    (hswap : ∀ x, W₂ x = (W₁ x).map Bool.not)
    (hpriv : IsLocallyPerfectlyPrivate P S W₁) :
    IsLocallyPerfectlyPrivate P S W₂ := by
  classical
  let _ : Fintype 𝒳 := Fintype.ofFinite 𝒳
  rw [isLocallyPerfectlyPrivate_def] at hpriv ⊢
  intro y xS
  have h1 : ∀ x, (W₂ x y).toReal = (W₁ x (!y)).toReal := fun x ↦ by
    rw [hswap x, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (!y)]
    · cases y <;> simp
    · intro b _ hb; have hne : y ≠ !b := by cases y <;> cases b <;> simp_all
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hj : ((channelJointPMF P W₂).map (fun p ↦ (p.2, S.restrict p.1)) (y, xS)).toReal =
      ((channelJointPMF P W₁).map (fun p ↦ (p.2, S.restrict p.1)) (!y, xS)).toReal := by
    rw [toReal_map_channelJointPMF_sensitive, toReal_map_channelJointPMF_sensitive]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [h1 x]
  have ho : (channelOutputPMF P W₂ y).toReal = (channelOutputPMF P W₁ (!y)).toReal := by
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [h1 x]
  rw [hj, ho]; exact hpriv (!y) xS

/-- Every `factorizedChannel` satisfies local perfect privacy. -/
theorem factorizedChannel_isLocallyPerfectlyPrivate [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    IsLocallyPerfectlyPrivate P S (factorizedChannel P L S f1 hf0 hf1) := by
  classical
  rw [isLocallyPerfectlyPrivate_def]
  set W := factorizedChannel P L S f1 hf0 hf1
  have htrue : ∀ xS : S → 𝒳,
      ((channelJointPMF P W).map (fun p ↦ (p.2, S.restrict p.1)) (true, xS)).toReal =
        (channelOutputPMF P W true).toReal * blockProb P S xS := fun xS ↦ by
    rw [toReal_map_channelJointPMF_sensitive]
    have hsum :
        ∑ x : Fin N → 𝒳, (if S.restrict x = xS then (P x).toReal * (W x true).toReal else 0) =
          ∑ x : Fin N → 𝒳, (P x).toReal *
            (if S.restrict x = xS then factorizedChannelProb P L S f1 x else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp [W]
    rw [hsum]
    simp_rw [factorizedChannelProb_def]
    rw [sum_mul_toReal_eq_sum_jointMarginal P (nonSensitiveQueryLocs L S) S
      (fun u w ↦ if w = xS then f1 u / condBlockProb P _ S u w else 0)]
    have hinner :
        ∑ u : nonSensitiveQueryLocs L S → 𝒳, ∑ w : S → 𝒳,
            (jointMarginalPMF P (nonSensitiveQueryLocs L S) S (u, w)).toReal *
              (if w = xS then f1 u / condBlockProb P _ S u w else 0) =
          (∑ u : nonSensitiveQueryLocs L S → 𝒳, f1 u) * blockProb P S xS := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single xS]
      · simp only [↓reduceIte]
        rw [toReal_jointMarginalPMF_mul_factorized P L S hf0 hf1 u xS, mul_comm]
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, toReal_channelOutputPMF_factorizedChannel_true]
  intro y xS
  cases y
  · have hsum_out :
        (channelOutputPMF P W true).toReal + (channelOutputPMF P W false).toReal = 1 := by
      simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (channelOutputPMF P W)
    rw [toReal_map_channelJointPMF_sensitive]
    have hsub :
        ∑ x : Fin N → 𝒳, (if S.restrict x = xS then (P x).toReal * (W x false).toReal else 0) =
          (∑ x : Fin N → 𝒳, if S.restrict x = xS then (P x).toReal else 0) -
            ∑ x : Fin N → 𝒳,
              if S.restrict x = xS then (P x).toReal * (W x true).toReal else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · have hW : (W x true).toReal + (W x false).toReal = 1 := by
          simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (W x)
        have hW' : (W x false).toReal = 1 - (W x true).toReal := eq_sub_of_add_eq' hW
        rw [hW']; ring
      · ring
    have hmar : (∑ x : Fin N → 𝒳, if S.restrict x = xS then (P x).toReal else 0) =
        blockProb P S xS := by rw [blockProb_def, toReal_marginalPMF_apply]
    rw [hsub, hmar, ← toReal_map_channelJointPMF_sensitive, htrue xS]
    rw [show (channelOutputPMF P W false).toReal = 1 - (channelOutputPMF P W true).toReal
      by linarith]
    ring
  · exact htrue xS

/-- Every `dualFactorizedChannel` satisfies local perfect privacy. -/
theorem dualFactorizedChannel_isLocallyPerfectlyPrivate [Fintype 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    IsLocallyPerfectlyPrivate P S (dualFactorizedChannel P L S f0 hf0 hf1) :=
  isLocallyPerfectlyPrivate_map_not P S
    (dualFactorizedChannel_eq_map_not P L S f0 hf0 hf1)
    (factorizedChannel_isLocallyPerfectlyPrivate P L S f0 hf0 hf1)

/-- Exact per-user error probability of `factorizedChannel`. -/
theorem localErrorProb_factorizedChannel [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ)
    (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    localErrorProb P L v (factorizedChannel P L S f1 hf0 hf1) =
      blockProb P L v +
        ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v), f1 u +
          f1 (restrictRefNonSensitive L S v) * (2 * overlapMismatchProb P L S v - 1) := by
  let u₀ := restrictRefNonSensitive L S v
  let w₀ := restrictRefOverlap L S v
  rw [localErrorProb_def]
  have hterm : ∀ x : Fin N → 𝒳,
      (P x).toReal * (factorizedChannel P L S f1 hf0 hf1 x (!localQueryAns L v x)).toReal =
        (if L.restrict x = v then (P x).toReal else 0) +
          (P x).toReal * (if L.restrict x = v then -factorizedChannelProb P L S f1 x
            else factorizedChannelProb P L S f1 x) := fun x ↦ by
    by_cases h : L.restrict x = v
    · have hq : localQueryAns L v x = true := (localQueryAns_eq_true_iff L v x).mpr h
      simp [h, hq]; ring
    · have hq : localQueryAns L v x = false :=
        Bool.eq_false_iff.mpr ((localQueryAns_eq_true_iff L v x).not.mpr h)
      simp [h, hq]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hbase : (∑ x : Fin N → 𝒳, if L.restrict x = v then (P x).toReal else 0) =
      blockProb P L v := by rw [blockProb_def, toReal_marginalPMF_apply]
  rw [hbase]
  let g : (nonSensitiveQueryLocs L S → 𝒳) → (S → 𝒳) → ℝ :=
    fun u w ↦ (if u = u₀ ∧ restrictStoOverlap L S w = w₀ then -1 else 1) *
      (f1 u / condBlockProb P (nonSensitiveQueryLocs L S) S u w)
  have hmatch :
      (∑ x : Fin N → 𝒳, (P x).toReal *
          if L.restrict x = v then -factorizedChannelProb P L S f1 x
          else factorizedChannelProb P L S f1 x) =
        ∑ x : Fin N → 𝒳,
          (P x).toReal * g ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [g, factorizedChannelProb, u₀, w₀]
    simp only [restrict_eq_iff_sdiff_and_inter L S v x, restrictStoOverlap_restrict]
    split_ifs <;> ring
  rw [hmatch, sum_mul_toReal_eq_sum_jointMarginal P (nonSensitiveQueryLocs L S) S g]
  have hsum :
      (∑ u : nonSensitiveQueryLocs L S → 𝒳, ∑ w : S → 𝒳,
          (jointMarginalPMF P (nonSensitiveQueryLocs L S) S (u, w)).toReal * g u w) =
        ∑ u : nonSensitiveQueryLocs L S → 𝒳,
          if u = u₀ then f1 u₀ * (2 * overlapMismatchProb P L S v - 1) else f1 u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hrew : ∀ w : S → 𝒳,
        (jointMarginalPMF P (nonSensitiveQueryLocs L S) S (u, w)).toReal * g u w =
          (if u = u₀ ∧ restrictStoOverlap L S w = w₀ then -1 else 1) *
            (blockProb P S w * f1 u) := fun w ↦ by
      dsimp [g]; rw [mul_left_comm, toReal_jointMarginalPMF_mul_factorized P L S hf0 hf1 u w]
    simp_rw [hrew]
    by_cases hu : u = u₀
    · rw [hu]
      have hsum1 :
          (∑ w : S → 𝒳,
              (if u₀ = u₀ ∧ restrictStoOverlap L S w = w₀ then (-1 : ℝ) else 1) *
                (blockProb P S w * f1 u₀)) =
            (∑ w : S → 𝒳, blockProb P S w) * f1 u₀ -
              2 * (∑ w : S → 𝒳, if restrictStoOverlap L S w = w₀ then blockProb P S w else 0) *
                f1 u₀ := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : restrictStoOverlap L S w = w₀ <;> simp [hw]; ring
      have hfil : (∑ x : S → 𝒳, if restrictStoOverlap L S x = w₀ then blockProb P S x else 0) =
          1 - overlapMismatchProb P L S v := by
        rw [← Finset.sum_filter, ← blockProb_overlap_eq_sum_filter P L S w₀,
          ← one_sub_overlapMismatchProb_eq_blockProb]
      rw [hsum1, sum_blockProb P S, hfil]; simp only [↓reduceIte]; ring
    · simp only [hu, false_and, ↓reduceIte, one_mul, ← Finset.sum_mul, sum_blockProb P S]
  rw [hsum]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (nonSensitiveQueryLocs L S → 𝒳))
    (fun u ↦ if u = u₀ then f1 u₀ * (2 * overlapMismatchProb P L S v - 1) else f1 u)
    (Finset.mem_univ u₀)]
  have herase :
      (∑ u ∈ Finset.univ.erase u₀,
          if u = u₀ then f1 u₀ * (2 * overlapMismatchProb P L S v - 1) else f1 u) =
        ∑ u ∈ Finset.univ.erase u₀, f1 u :=
    Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
  rw [herase]; simp only [↓reduceIte]; ring

/-- Exact per-user error probability of `dualFactorizedChannel`. -/
theorem localErrorProb_dualFactorizedChannel [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ)
    (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    localErrorProb P L v (dualFactorizedChannel P L S f0 hf0 hf1) =
      1 - blockProb P L v -
        ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v), f0 u -
          f0 (restrictRefNonSensitive L S v) * (2 * overlapMismatchProb P L S v - 1) := by
  have hcomp :
      localErrorProb P L v (dualFactorizedChannel P L S f0 hf0 hf1) =
        1 - localErrorProb P L v (factorizedChannel P L S f0 hf0 hf1) := by
    rw [localErrorProb_def, localErrorProb_def]
    have hterm : ∀ x : Fin N → 𝒳,
        (P x).toReal *
            (dualFactorizedChannel P L S f0 hf0 hf1 x (!localQueryAns L v x)).toReal =
          (P x).toReal - (P x).toReal *
            (factorizedChannel P L S f0 hf0 hf1 x (!localQueryAns L v x)).toReal := fun x ↦ by
      rw [toReal_dualFactorizedChannel_apply]
      cases localQueryAns L v x <;> simp <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one P]
  rw [hcomp, localErrorProb_factorizedChannel]; ring

/-- Optimality of `localMech1` over all factorized local mechanisms. -/
theorem localErrorProb_localMech1_le_factorizedChannel [Fintype 𝒳] [DecidableEq 𝒳]
    (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (f1 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f1 u)
    (hf1 : ∀ u, f1 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    localErrorProb P L v (localMech1 P L S v) ≤
      localErrorProb P L v (factorizedChannel P L S f1 hf0 hf1) := by
  rw [localMech1_eq_factorizedChannel, localErrorProb_factorizedChannel,
    localErrorProb_factorizedChannel, sum_erase_localMech1Factor, add_zero]
  have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v), f1 u :=
    Finset.sum_nonneg fun u _ ↦ hf0 u
  by_cases hE : overlapMismatchProb P L S v ≤ 1 / 2
  · rw [localMech1Factor_self_of_le P L S v hE]
    have hmul := mul_le_mul_of_nonpos_right (hf1 (restrictRefNonSensitive L S v))
      (show 2 * overlapMismatchProb P L S v - 1 ≤ 0 by linarith)
    linarith
  · rw [localMech1Factor_self_of_gt P L S v (not_le.mp hE), zero_mul, add_zero]
    have hmul := mul_nonneg (hf0 (restrictRefNonSensitive L S v))
      (show 0 ≤ 2 * overlapMismatchProb P L S v - 1 by linarith [not_le.mp hE])
    linarith

/-- Optimality of `localMech2` over all dual factorized local mechanisms. -/
theorem localErrorProb_localMech2_le_dualFactorizedChannel [Fintype 𝒳] [DecidableEq 𝒳]
    (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (f0 : (nonSensitiveQueryLocs L S → 𝒳) → ℝ) (hf0 : ∀ u, 0 ≤ f0 u)
    (hf1 : ∀ u, f0 u ≤ minCondBlockProb P (nonSensitiveQueryLocs L S) S u) :
    localErrorProb P L v (localMech2 P L S v) ≤
      localErrorProb P L v (dualFactorizedChannel P L S f0 hf0 hf1) := by
  rw [localMech2_eq_dualFactorizedChannel, localErrorProb_dualFactorizedChannel,
    localErrorProb_dualFactorizedChannel, sum_erase_localMech2Factor]
  have hsum_le :
      (∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v), f0 u) ≤
        ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
          minCondBlockProb P (nonSensitiveQueryLocs L S) S u :=
    Finset.sum_le_sum fun u _ ↦ hf1 u
  by_cases hE : overlapMismatchProb P L S v ≤ 1 / 2
  · rw [localMech2Factor_self_of_le P L S v hE, zero_mul, sub_zero]
    have hmul := mul_nonpos_of_nonneg_of_nonpos (hf0 (restrictRefNonSensitive L S v))
      (show 2 * overlapMismatchProb P L S v - 1 ≤ 0 by linarith)
    linarith
  · rw [localMech2Factor_self_of_gt P L S v (not_le.mp hE)]
    have hmul := mul_le_mul_of_nonneg_right (hf1 (restrictRefNonSensitive L S v))
      (show 0 ≤ 2 * overlapMismatchProb P L S v - 1 by linarith [not_le.mp hE])
    linarith

end FactorizedChannels

/-! ### Theorem 1, Theorem 2, and Remark 1 -/

section MainTheorems

variable {N : ℕ} {𝒳 : Type*}

/-- `localMech1` satisfies local perfect privacy for sensitive locations `S`. -/
theorem localMech1_isLocallyPerfectlyPrivate [Fintype 𝒳] [DecidableEq 𝒳]
    (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    IsLocallyPerfectlyPrivate P S (localMech1 P L S v) := by
  rw [localMech1_eq_factorizedChannel]
  exact factorizedChannel_isLocallyPerfectlyPrivate P L S _ _ _

/-- `localMech2` satisfies local perfect privacy for sensitive locations `S`. -/
theorem localMech2_isLocallyPerfectlyPrivate [Fintype 𝒳] [DecidableEq 𝒳]
    (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    IsLocallyPerfectlyPrivate P S (localMech2 P L S v) := by
  rw [localMech2_eq_dualFactorizedChannel]
  exact dualFactorizedChannel_isLocallyPerfectlyPrivate P L S _ _ _

/-- Exact per-user error probability for `localMech1` when $\mathcal{E} \le 1/2$. -/
theorem localErrorProb_localMech1_le_half [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (hE : overlapMismatchProb P L S v ≤ 1 / 2) :
    localErrorProb P L v (localMech1 P L S v) =
      blockProb P L v +
        (2 * overlapMismatchProb P L S v - 1) *
          minCondBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) := by
  rw [localMech1_eq_factorizedChannel, localErrorProb_factorizedChannel,
    sum_erase_localMech1Factor, localMech1Factor_self_of_le P L S v hE]
  ring

/-- Exact per-user error probability for `localMech2` when $\mathcal{E} \le 1/2$. -/
theorem localErrorProb_localMech2_le_half [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (hE : overlapMismatchProb P L S v ≤ 1 / 2) :
    localErrorProb P L v (localMech2 P L S v) =
      1 - blockProb P L v -
        ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
          minCondBlockProb P (nonSensitiveQueryLocs L S) S u := by
  rw [localMech2_eq_dualFactorizedChannel, localErrorProb_dualFactorizedChannel,
    sum_erase_localMech2Factor, localMech2Factor_self_of_le P L S v hE, zero_mul, sub_zero]

/-- Exact per-user error probability for `localMech1` when $\mathcal{E} > 1/2$. -/
theorem localErrorProb_localMech1_gt_half [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (hE : 1 / 2 < overlapMismatchProb P L S v) :
    localErrorProb P L v (localMech1 P L S v) = blockProb P L v := by
  rw [localMech1_eq_factorizedChannel, localErrorProb_factorizedChannel,
    sum_erase_localMech1Factor, localMech1Factor_self_of_gt P L S v hE, zero_mul, add_zero,
    add_zero]

/-- Exact per-user error probability for `localMech2` when $\mathcal{E} > 1/2$. -/
theorem localErrorProb_localMech2_gt_half [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (hE : 1 / 2 < overlapMismatchProb P L S v) :
    localErrorProb P L v (localMech2 P L S v) =
      1 - blockProb P L v -
        ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
          minCondBlockProb P (nonSensitiveQueryLocs L S) S u -
        (2 * overlapMismatchProb P L S v - 1) *
          minCondBlockProb P (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) := by
  rw [localMech2_eq_dualFactorizedChannel, localErrorProb_dualFactorizedChannel,
    sum_erase_localMech2Factor, localMech2Factor_self_of_gt P L S v hE]
  ring

private lemma restrict_subset_eq_of_restrict_eq {I J : Finset (Fin N)} (hIJ : I ⊆ J)
    {x₁ x₂ : Fin N → 𝒳} (hx : J.restrict x₁ = J.restrict x₂) :
    I.restrict x₁ = I.restrict x₂ :=
  funext fun ⟨i, hi⟩ ↦ congrFun hx ⟨i, hIJ hi⟩

/-- `localMech1` depends on the input sequence `x` solely through `(L ∪ S).restrict x`. -/
theorem localMech1_eq_of_restrict_union_eq [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) {x₁ x₂ : Fin N → 𝒳}
    (hx : (L ∪ S).restrict x₁ = (L ∪ S).restrict x₂) :
    localMech1 P L S v x₁ = localMech1 P L S v x₂ := by
  have hLbar : (nonSensitiveQueryLocs L S).restrict x₁ = (nonSensitiveQueryLocs L S).restrict x₂ :=
    restrict_subset_eq_of_restrict_eq (fun _ hi ↦
      Finset.mem_union_left S (mem_nonSensitiveQueryLocs.mp hi).1) hx
  have hS : S.restrict x₁ = S.restrict x₂ :=
    restrict_subset_eq_of_restrict_eq Finset.subset_union_right hx
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' ((localMech1 P L S v x₁).apply_ne_top y)
    ((localMech1 P L S v x₂).apply_ne_top y)).mp ?_
  rw [toReal_localMech1_apply, toReal_localMech1_apply, localMech1Prob_def, localMech1Prob_def,
    hLbar, hS]

/-- `localMech2` depends on the input sequence `x` solely through `(L ∪ S).restrict x`. -/
theorem localMech2_eq_of_restrict_union_eq [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) {x₁ x₂ : Fin N → 𝒳}
    (hx : (L ∪ S).restrict x₁ = (L ∪ S).restrict x₂) :
    localMech2 P L S v x₁ = localMech2 P L S v x₂ := by
  have hLbar : (nonSensitiveQueryLocs L S).restrict x₁ = (nonSensitiveQueryLocs L S).restrict x₂ :=
    restrict_subset_eq_of_restrict_eq (fun _ hi ↦
      Finset.mem_union_left S (mem_nonSensitiveQueryLocs.mp hi).1) hx
  have hS : S.restrict x₁ = S.restrict x₂ :=
    restrict_subset_eq_of_restrict_eq Finset.subset_union_right hx
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' ((localMech2 P L S v x₁).apply_ne_top y)
    ((localMech2 P L S v x₂).apply_ne_top y)).mp ?_
  rw [toReal_localMech2_apply, toReal_localMech2_apply, localMech2Prob_def, localMech2Prob_def,
    hLbar, hS]

private lemma marginalPMF_eq_of_marginalPMF_superset_eq {P₁ P₂ : PMF (Fin N → 𝒳)}
    {I J : Finset (Fin N)} (hIJ : I ⊆ J) (hP : marginalPMF P₁ J = marginalPMF P₂ J) :
    marginalPMF P₁ I = marginalPMF P₂ I := by
  have hmap : ∀ P : PMF (Fin N → 𝒳),
      marginalPMF P I = (marginalPMF P J).map (fun y i ↦ y ⟨i.1, hIJ i.2⟩) := fun P ↦ by
    rw [marginalPMF_def, marginalPMF_def, PMF.map_comp]; rfl
  rw [hmap P₁, hmap P₂, hP]

private lemma jointMarginalPMF_eq_of_marginalPMF_superset_eq {P₁ P₂ : PMF (Fin N → 𝒳)}
    {I J K : Finset (Fin N)} (hIK : I ⊆ K) (hJK : J ⊆ K)
    (hP : marginalPMF P₁ K = marginalPMF P₂ K) :
    jointMarginalPMF P₁ I J = jointMarginalPMF P₂ I J := by
  have hmap : ∀ P : PMF (Fin N → 𝒳),
      jointMarginalPMF P I J =
        (marginalPMF P K).map (fun y ↦ (fun i ↦ y ⟨i.1, hIK i.2⟩, fun j ↦ y ⟨j.1, hJK j.2⟩)) :=
    fun P ↦ by rw [jointMarginalPMF_def, marginalPMF_def, PMF.map_comp]; rfl
  rw [hmap P₁, hmap P₂, hP]

private lemma union_params_eq_of_marginalPMF_union_eq [Fintype 𝒳]
    {P₁ P₂ : PMF (Fin N → 𝒳)} (L S : Finset (Fin N)) (v : L → 𝒳)
    (hP : marginalPMF P₁ (L ∪ S) = marginalPMF P₂ (L ∪ S)) :
    overlapMismatchProb P₁ L S v = overlapMismatchProb P₂ L S v ∧
      dependenceRatio P₁ L S = dependenceRatio P₂ L S := by
  have hO := marginalPMF_eq_of_marginalPMF_superset_eq
    (fun _ hi ↦ Finset.mem_union_left S (mem_overlapLocs (L := L) (S := S).mp hi).1) hP
  have hS := marginalPMF_eq_of_marginalPMF_superset_eq
    (Finset.subset_union_right (s₁ := L) (s₂ := S)) hP
  have hJ := jointMarginalPMF_eq_of_marginalPMF_superset_eq
    (fun _ hi ↦ Finset.mem_union_left S (mem_nonSensitiveQueryLocs (L := L) (S := S).mp hi).1)
    Finset.subset_union_right hP
  have hE : overlapMismatchProb P₁ L S v = overlapMismatchProb P₂ L S v := by
    simp [overlapMismatchProb_def, blockProb_def, hO]
  have hcond : condBlockProb P₁ (nonSensitiveQueryLocs L S) S =
      condBlockProb P₂ (nonSensitiveQueryLocs L S) S := by
    funext u w; simp [condBlockProb_def, blockProb_def, hJ, hS]
  have hsupp : supportFinset P₁ S = supportFinset P₂ S := by
    ext w; simp [mem_supportFinset_iff, hS]
  have hmin : minCondBlockProb P₁ (nonSensitiveQueryLocs L S) S =
      minCondBlockProb P₂ (nonSensitiveQueryLocs L S) S := by
    funext u; simp only [minCondBlockProb_def, hcond, hsupp]
  refine ⟨hE, ?_⟩
  funext u w; simp [dependenceRatio_def, hmin, hcond]

/-- `localMech1` depends on the prior `P` solely through `marginalPMF P (L ∪ S)`. -/
theorem localMech1_eq_of_marginalPMF_union_eq [Fintype 𝒳] [DecidableEq 𝒳]
    {P₁ P₂ : PMF (Fin N → 𝒳)} (L S : Finset (Fin N)) (v : L → 𝒳)
    (hP : marginalPMF P₁ (L ∪ S) = marginalPMF P₂ (L ∪ S)) :
    localMech1 P₁ L S v = localMech1 P₂ L S v := by
  obtain ⟨hE, hR⟩ := union_params_eq_of_marginalPMF_union_eq L S v hP
  funext x; ext y
  refine (ENNReal.toReal_eq_toReal_iff' ((localMech1 P₁ L S v x).apply_ne_top y)
    ((localMech1 P₂ L S v x).apply_ne_top y)).mp ?_
  rw [toReal_localMech1_apply, toReal_localMech1_apply, localMech1Prob_def, localMech1Prob_def,
    hE, hR]

/-- `localMech2` depends on the prior `P` solely through `marginalPMF P (L ∪ S)`. -/
theorem localMech2_eq_of_marginalPMF_union_eq [Fintype 𝒳] [DecidableEq 𝒳]
    {P₁ P₂ : PMF (Fin N → 𝒳)} (L S : Finset (Fin N)) (v : L → 𝒳)
    (hP : marginalPMF P₁ (L ∪ S) = marginalPMF P₂ (L ∪ S)) :
    localMech2 P₁ L S v = localMech2 P₂ L S v := by
  obtain ⟨hE, hR⟩ := union_params_eq_of_marginalPMF_union_eq L S v hP
  funext x; ext y
  refine (ENNReal.toReal_eq_toReal_iff' ((localMech2 P₁ L S v x).apply_ne_top y)
    ((localMech2 P₂ L S v x).apply_ne_top y)).mp ?_
  rw [toReal_localMech2_apply, toReal_localMech2_apply, localMech2Prob_def, localMech2Prob_def,
    hE, hR]

end MainTheorems

end Papers.arxiv_2202_01806
end
end
