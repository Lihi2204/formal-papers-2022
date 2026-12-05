module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04407.Radius

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Random-Coding Expurgation on Cubes and Periodic Tiling of Infinite Constellations

This module formalizes the finite-codebook random-coding expurgation argument
(, lines 1532–1565) and the periodic infinite-constellation tiling
construction (, `unbdd.tex`) of
Yihan Zhang and Shashank Vatedka, *Multiple Packing: Lower Bounds via Infinite Constellations*
(`arXiv:2211.04407`).

## Mathematical overview

1. **General random-coding expurgation (`exists_expurgated_finiteCodebook`)**:
   - For any atomless probability measure $\mu$ supported on $[-K, K]^n$, if the single-list
     bad-event probability
     $\mathbb{P}(\overline{\mathrm{rad}}^2(X_1, \dots, X_L) \le R_{\mathrm{sq}}) \le p_0$
     satisfies $\frac{M^L}{L!} p_0 < \frac{M}{2}$, then drawing $M$ i.i.d. points from
     $\mu$ and deleting one point from each bad $L$-subset yields a finite codebook
     $C_0 \subseteq [-K, K]^n$ of size $|C_0| \ge M / 2$ with $\overline{\mathrm{rad}}^2(S) >
     R_{\mathrm{sq}}$ for every $L$-subset $S \subseteq C_0$.
2. **Periodic infinite constellation (`periodShift`, `periodicTiling`)**:
   - Tiles $\mathbb{R}^n$ by shifts $2(K + W)\mathbb{Z}^n$ of a finite codebook
     $C_0 \subseteq [-K, K]^n$, guaranteeing pairwise disjoint tiles and cross-tile separation
     $\|x_1 - x_2\| \ge 2 W$ (hence squared separation $\ge 4 W^2$).
3. **Exact normalized logarithmic density (`cubePackingRate_periodicTiling`)**:
   - Computes $R(\mathcal{C}_\infty) = \frac{1}{n}\ln \frac{|C_0|}{(2(K+W))^n} =
     \frac{1}{n}\ln \frac{|C_0|}{(2K)^n} - \ln\frac{K+W}{K}$ for every finite nonempty
     $C_0 \subseteq [-K, K]^n$.
4. **Packing preservation (`isMultiplePacking_periodicTiling`,
   `isAvgRadMultiplePacking_periodicTiling`)**:
   - Lifts both standard Chebyshev $(N, L - 1)$-multiple packing ($W^2 > nN$) and uniform
     $(N, L - 1)$-average-radius multiple packing ($\frac{4(L-1)}{L^2} W^2 \ge nN + \delta$)
     from $C_0$ to `periodicTiling K W C₀`.
5. **Erratum disproof for un-doubled tiling period (`exists_overlap_undoubled_tiling_shift`)**:
   - Shows that the literal shift lattice $(n^2 + n^{3/5})\mathbb{Z}^n$ without the factor of $2$
     allows distinct tiles to overlap on $[-n^2, n^2]^n$.

## Main declarations

- `Papers.arxiv_2211_04407.exists_expurgated_finiteCodebook`
- `Papers.arxiv_2211_04407.periodShift`, `Papers.arxiv_2211_04407.periodicTiling`
- `Papers.arxiv_2211_04407.norm_sub_ge_of_mem_periodicTiling_ne`
- `Papers.arxiv_2211_04407.cubePackingRate_periodicTiling`
- `Papers.arxiv_2211_04407.isMultiplePacking_periodicTiling`,
  `Papers.arxiv_2211_04407.isAvgRadMultiplePacking_periodicTiling`
- `Papers.arxiv_2211_04407.exists_overlap_undoubled_tiling_shift`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### 1. General Random-Coding Expurgation Lemma on `[-K, K]^n` -/

section Expurgation

/-- Measurability of `listAvgRadSq` on `Fin L → EuclideanSpace ℝ (Fin n)`. -/
private lemma measurable_listAvgRadSq (n L : ℕ) :
    Measurable (fun x : Fin L → EuclideanSpace ℝ (Fin n) ↦ listAvgRadSq x) := by
  have hcont : Continuous (fun x : Fin L → EuclideanSpace ℝ (Fin n) ↦ listAvgRadSq x) := by
    have hfun : (fun x : Fin L → EuclideanSpace ℝ (Fin n) ↦ listAvgRadSq x) =
        fun x ↦ (2 * (L : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
      ext x
      exact listAvgRadSq_eq_pairwise_dist_sq x
    rw [hfun]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ ?_)
    exact ((continuous_apply i).sub (continuous_apply j)).norm.pow 2
  exact hcont.measurable

/-- Two distinct coordinates of `Measure.pi (fun _ : Fin M ↦ μ)` are almost surely distinct
when `[NullSingletonClass μ]`. -/
private lemma measure_pi_coord_eq_zero {n M : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {i j : Fin M} (hij : i ≠ j) :
    Measure.pi (fun _ : Fin M ↦ μ)
      {ω : Fin M → EuclideanSpace ℝ (Fin n) | ω i = ω j} = 0 := by
  let P : Measure (Fin M → EuclideanSpace ℝ (Fin n)) := Measure.pi (fun _ : Fin M ↦ μ)
  let pair : (Fin M → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun ω ↦ (ω i, ω j)
  have hmp : MeasurePreserving pair P (μ.prod μ) :=
    TauCeti.measurePreserving_eval_pair (fun _ : Fin M ↦ μ) hij
  let diag : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : pair ⁻¹' diag = {ω : Fin M → EuclideanSpace ℝ (Fin n) | ω i = ω j} := rfl
  rw [← hpre, hmp.measure_preimage hdiag_meas.nullMeasurableSet,
    Measure.prod_apply hdiag_meas]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' diag = {x} := by
    ext y
    simp [diag, eq_comm]
  dsimp only
  rw [hslice, measure_singleton]
  rfl

/-- Coordinate projection along an $L$-subset $I \subseteq \mathrm{Fin}\,M$ is measure-preserving
from `Measure.pi (fun _ : Fin M ↦ μ)` to `Measure.pi (fun _ : Fin L ↦ μ)`. -/
private lemma measurePreserving_subset_eval {n M L : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (I : Finset (Fin M)) (hI : I.card = L) :
    MeasurePreserving
      (fun ω : Fin M → EuclideanSpace ℝ (Fin n) ↦
        fun k : Fin L ↦ ω (I.equivFin.symm (Fin.cast hI.symm k)))
      (Measure.pi (fun _ : Fin M ↦ μ)) (Measure.pi (fun _ : Fin L ↦ μ)) := by
  let emb : Fin L ↪ Fin M :=
    { toFun := fun k ↦ (I.equivFin.symm (Fin.cast hI.symm k)).1
      inj' := fun a b hab ↦ by
        have h1 : I.equivFin.symm (Fin.cast hI.symm a) =
            I.equivFin.symm (Fin.cast hI.symm b) := Subtype.ext hab
        have h2 : Fin.cast hI.symm a = Fin.cast hI.symm b := I.equivFin.symm.injective h1
        exact Fin.cast_injective _ h2 }
  exact TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin M ↦ μ) emb

/-- Expurgation combinatorial step on `Fin M`: removing `I.min'` from each bad $L$-subset $I$
leaves a subset `J ⊆ Fin M` of size at least `M - bad.card` with no bad $L$-subsets. -/
private lemma exists_subset_expurgated_fin {M L : ℕ} (hL : 1 ≤ L)
    (bad : Finset (Finset (Fin M)))
    (hbad_card : ∀ I ∈ bad, I.card = L) :
    ∃ J : Finset (Fin M), M ≤ J.card + bad.card ∧
      ∀ I ∈ (Finset.univ : Finset (Fin M)).powersetCard L, I ⊆ J → I ∉ bad := by
  classical
  have hne : ∀ I ∈ bad, I.Nonempty := fun I hI ↦
    Finset.card_pos.mp ((hbad_card I hI).symm ▸ hL)
  let del : Finset (Fin M) := bad.attach.image fun I ↦ I.1.min' (hne I.1 I.2)
  let J : Finset (Fin M) := Finset.univ \ del
  have hdel_card : del.card ≤ bad.card :=
    (Finset.card_image_le).trans (by simp)
  have hJ_card : M ≤ J.card + bad.card := by
    have hsplit : J.card + del.card = (Finset.univ : Finset (Fin M)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ del)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  refine ⟨J, hJ_card, fun I _ hIJ hIbad ↦ ?_⟩
  have hmin_mem : I.min' (hne I hIbad) ∈ I := Finset.min'_mem I (hne I hIbad)
  have hmin_del : I.min' (hne I hIbad) ∈ del :=
    Finset.mem_image.mpr ⟨⟨I, hIbad⟩, Finset.mem_attach _ _, rfl⟩
  exact (Finset.mem_sdiff.mp (hIJ hmin_mem)).2 hmin_del

/-- **General Random-Coding Expurgation Lemma on `[-K, K]^n` (, lines
1532–1565):**
Let $L \ge 2$ and let $\mu$ be any atomless probability measure
(`[IsProbabilityMeasure μ] [NullSingletonClass μ]`) supported on `scaledCube n K`. If the
single-$L$-tuple bad-event probability is bounded by $p_0 \ge 0$ and
`(M : ℝ) ^ L / (Nat.factorial L : ℝ) * p₀ < (M : ℝ) / 2`, then there exists a finite codebook
`C₀ : Finset (EuclideanSpace ℝ (Fin n))` such that `(C₀ : Set _) ⊆ scaledCube n K`,
`M ≤ 2 * C₀.card`, and every $L$-subset $S \subseteq C_0$ satisfies `R_sq < finsetAvgRadSq S`. -/
theorem exists_expurgated_finiteCodebook {n L M : ℕ}
    (hL : 2 ≤ L) {K R_sq p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsupp : μ (scaledCube n K)ᶜ = 0)
    (hprob : (Measure.pi (fun _ : Fin L ↦ μ)
      {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ R_sq}).toReal ≤ p₀)
    (hbound : (M : ℝ) ^ L / (Nat.factorial L : ℝ) * p₀ < (M : ℝ) / 2) :
    ∃ C₀ : Finset (EuclideanSpace ℝ (Fin n)),
      (C₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ scaledCube n K ∧
        M ≤ 2 * C₀.card ∧
        ∀ S : Finset (EuclideanSpace ℝ (Fin n)),
          (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ (C₀ : Set (EuclideanSpace ℝ (Fin n))) →
            S.card = L → R_sq < finsetAvgRadSq S := by
  classical
  let P : Measure (Fin M → EuclideanSpace ℝ (Fin n)) := Measure.pi (fun _ : Fin M ↦ μ)
  have : IsProbabilityMeasure P := inferInstance
  let badTuple : Set (Fin L → EuclideanSpace ℝ (Fin n)) :=
    {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ R_sq}
  have hbadTuple_meas : MeasurableSet badTuple :=
    (measurable_listAvgRadSq n L) measurableSet_Iic
  let proj : ∀ I : Finset (Fin M), I.card = L →
      (Fin M → EuclideanSpace ℝ (Fin n)) → (Fin L → EuclideanSpace ℝ (Fin n)) :=
    fun I hI ω k ↦ ω (I.equivFin.symm (Fin.cast hI.symm k))
  let badEvent : Finset (Fin M) → Set (Fin M → EuclideanSpace ℝ (Fin n)) := fun I ↦
    if hI : I.card = L then proj I hI ⁻¹' badTuple else ∅
  have hbadEvent_meas : ∀ I : Finset (Fin M), MeasurableSet (badEvent I) := fun I ↦ by
    by_cases hI : I.card = L
    · simp only [badEvent, hI, ↓reduceDIte]
      have hmp := measurePreserving_subset_eval μ I hI
      exact hbadTuple_meas.preimage hmp.measurable
    · simp only [badEvent, hI, ↓reduceDIte, MeasurableSet.empty]
  have hbadEvent_prob : ∀ I : Finset (Fin M), I.card = L →
      (P (badEvent I)).toReal ≤ p₀ := fun I hI ↦ by
    have hmp := measurePreserving_subset_eval μ I hI
    have heq : P (badEvent I) =
        Measure.pi (fun _ : Fin L ↦ μ) badTuple := by
      simp only [badEvent, hI, ↓reduceDIte]
      exact hmp.measure_preimage hbadTuple_meas.nullMeasurableSet
    simpa [heq] using hprob
  let powL : Finset (Finset (Fin M)) :=
    (Finset.univ : Finset (Fin M)).powersetCard L
  let B : (Fin M → EuclideanSpace ℝ (Fin n)) → ℝ := fun ω ↦
    ∑ I ∈ powL, (badEvent I).indicator (fun _ ↦ (1 : ℝ)) ω
  have hB_int : ∀ I ∈ powL, Integrable (fun ω ↦ (badEvent I).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    fun I _ ↦ (integrable_const (1 : ℝ)).indicator (hbadEvent_meas I)
  have hB_sum_int : Integrable B P := integrable_finsetSum powL hB_int
  have hB_expect : ∫ ω, B ω ∂P ≤ (M.choose L : ℝ) * p₀ := by
    rw [integral_finsetSum powL hB_int]
    have hterm : ∀ I ∈ powL,
        ∫ ω, (badEvent I).indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ p₀ := fun I hI ↦ by
      have hIcard : I.card = L := (Finset.mem_powersetCard.mp hI).2
      rw [show (fun _ : Fin M → EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) = 1 from rfl,
        integral_indicator_one (hbadEvent_meas I), Measure.real_def]
      exact hbadEvent_prob I hIcard
    calc ∑ I ∈ powL, ∫ ω, (badEvent I).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
      _ ≤ ∑ _ ∈ powL, p₀ := Finset.sum_le_sum hterm
      _ = (powL.card : ℝ) * p₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (M.choose L : ℝ) * p₀ := by
          simp [powL, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose_le : (M.choose L : ℝ) ≤ (M : ℝ) ^ L / (Nat.factorial L : ℝ) :=
    Nat.choose_le_pow_div L M
  have hB_lt : ∫ ω, B ω ∂P < (M : ℝ) / 2 := by
    have hmul : (M.choose L : ℝ) * p₀ ≤ (M : ℝ) ^ L / (Nat.factorial L : ℝ) * p₀ :=
      mul_le_mul_of_nonneg_right hchoose_le hp₀
    exact (hB_expect.trans hmul).trans_lt hbound
  let good : Set (Fin M → EuclideanSpace ℝ (Fin n)) :=
    {ω | Function.Injective ω ∧ ∀ i : Fin M, ω i ∈ scaledCube n K}
  have hgood_compl_null : P goodᶜ = 0 := by
    have hsub : goodᶜ ⊆
        (⋃ p : {p : Fin M × Fin M // p.1 ≠ p.2},
          {ω : Fin M → EuclideanSpace ℝ (Fin n) | ω p.1.1 = ω p.1.2}) ∪
        (⋃ i : Fin M, Function.eval i ⁻¹' (scaledCube n K)ᶜ) := by
      intro ω hω
      simp only [good, mem_compl_iff, mem_ofPred_eq, not_and, not_forall] at hω
      by_cases hinj : Function.Injective ω
      · obtain ⟨i, hi⟩ := hω hinj
        exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
      · obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hinj
        exact Or.inl (mem_iUnion.mpr ⟨⟨(i, j), hij_ne⟩, hij_eq⟩)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · refine measure_iUnion_null fun p ↦ ?_
      exact measure_pi_coord_eq_zero μ p.2
    · refine measure_iUnion_null fun i ↦ ?_
      exact Measure.pi_eval_preimage_null (fun _ : Fin M ↦ μ) hsupp
  have hgood_prob : P good = 1 := by
    have hcompl_eq : P good + P goodᶜ = P univ := by
      have hnull : NullMeasurableSet good P :=
        NullMeasurableSet.of_compl (NullMeasurableSet.of_null hgood_compl_null)
      exact measure_add_measure_compl₀ hnull
    rw [hgood_compl_null, add_zero, measure_univ] at hcompl_eq
    exact hcompl_eq
  have hex_good : ∃ ω₀ ∈ good, B ω₀ < (M : ℝ) / 2 := by
    by_contra hnone
    push Not at hnone
    have hae : ∀ᵐ ω ∂P, (M : ℝ) / 2 ≤ B ω := by
      have hle_null : P {ω | ¬((M : ℝ) / 2 ≤ B ω)} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) hgood_compl_null
        exact fun hωg ↦ hω (hnone ω hωg)
      exact ae_iff.mpr hle_null
    have hconst_int : Integrable (fun _ : Fin M → EuclideanSpace ℝ (Fin n) ↦ (M : ℝ) / 2) P :=
      integrable_const _
    have hle_int : ∫ _ : Fin M → EuclideanSpace ℝ (Fin n), (M : ℝ) / 2 ∂P ≤ ∫ ω, B ω ∂P :=
      integral_mono_ae hconst_int hB_sum_int hae
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle_int
    linarith
  obtain ⟨ω₀, ⟨hω₀_inj, hω₀_cube⟩, hB_ω₀⟩ := hex_good
  let badIdx : Finset (Finset (Fin M)) := powL.filter fun I ↦ ω₀ ∈ badEvent I
  have hB_card : (badIdx.card : ℝ) = B ω₀ := by
    have hsum : B ω₀ = ∑ I ∈ powL, (if ω₀ ∈ badEvent I then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp [Set.indicator_apply]
    rw [hsum, ← Finset.sum_filter]
    simp [badIdx]
  have hbad_lt_nat : 2 * badIdx.card < M := by
    have h1 : (2 * badIdx.card : ℝ) < (M : ℝ) := by
      have h2 : (badIdx.card : ℝ) < (M : ℝ) / 2 := hB_card ▸ hB_ω₀
      linarith
    exact_mod_cast h1
  have hbad_card_L : ∀ I ∈ badIdx, I.card = L := fun I hI ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
  obtain ⟨J, hJ_card, hJ_clean⟩ :=
    exists_subset_expurgated_fin (by omega : 1 ≤ L) badIdx hbad_card_L
  let C₀ : Finset (EuclideanSpace ℝ (Fin n)) := J.image ω₀
  refine ⟨C₀, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hω₀_cube i
  · rw [Finset.card_image_of_injective J hω₀_inj]
    omega
  · intro S hS_sub hS_card
    have hS_sub_fin : S ⊆ C₀ := by
      intro x hx
      exact Finset.mem_coe.mp (hS_sub (Finset.mem_coe.mpr hx))
    have hpre : ∀ x : S, ∃ i ∈ J, ω₀ i = x.1 := fun x ↦
      Finset.mem_image.mp (hS_sub_fin x.2)
    let pick : S → Fin M := fun x ↦ Classical.choose (hpre x)
    have hpick_mem : ∀ x : S, pick x ∈ J := fun x ↦ (Classical.choose_spec (hpre x)).1
    have hpick_eq : ∀ x : S, ω₀ (pick x) = x.1 := fun x ↦ (Classical.choose_spec (hpre x)).2
    have hpick_inj : Function.Injective pick := fun x y hxy ↦
      Subtype.ext ((hpick_eq x).symm.trans ((congrArg ω₀ hxy).trans (hpick_eq y)))
    let I : Finset (Fin M) := S.attach.image pick
    have hI_sub : I ⊆ J := fun i hi ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
      exact hpick_mem x
    have hI_card : I.card = L := by
      rw [Finset.card_image_of_injective _ (fun x y hxy ↦ hpick_inj hxy),
        Finset.card_attach, hS_card]
    have hI_pow : I ∈ powL := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩
    have hI_not_bad : I ∉ badIdx := hJ_clean I hI_pow hI_sub
    have hω₀_not_bad : ω₀ ∉ badEvent I := by
      intro hmem
      exact hI_not_bad (Finset.mem_filter.mpr ⟨hI_pow, hmem⟩)
    simp only [badEvent, hI_card, ↓reduceDIte, mem_preimage, badTuple, mem_ofPred_eq, not_le]
      at hω₀_not_bad
    let eI : Fin L ≃ I := (finCongr hI_card.symm).trans I.equivFin.symm
    let eIS : I ≃ S := Equiv.ofBijective
      (fun i ↦ ⟨ω₀ i.1, by
        obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp i.2
        have hx : ω₀ i.1 = x.1 := hx_eq ▸ hpick_eq x
        exact hx ▸ x.2⟩)
      ⟨fun i j hij ↦ Subtype.ext (hω₀_inj (Subtype.ext_iff.mp hij)), fun x ↦ by
        refine ⟨⟨pick x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
        exact Subtype.ext (hpick_eq x)⟩
    let eS : Fin L ≃ S := eI.trans eIS
    have heIS : ∀ i : I, ((eIS i : S) : EuclideanSpace ℝ (Fin n)) = ω₀ i.1 := fun _ ↦ rfl
    have heq_tuple : (fun k : Fin L ↦ (eS k : EuclideanSpace ℝ (Fin n))) =
        proj I hI_card ω₀ := by
      ext k
      simp [eS, eI, proj, heIS, finCongr_apply]
    rw [finsetAvgRadSq_eq_of_equiv S eS, heq_tuple]
    exact hω₀_not_bad

end Expurgation

/-! ### 2. Periodic Infinite Constellation and Cross-Tile Separation (`unbdd.tex`) -/

section PeriodicTiling

/-- The periodic lattice translation vector $2(K + W) z \in \mathbb{R}^n$ for
$z : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
def periodShift {n : ℕ} (K W : ℝ) (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ 2 * (K + W) * (z j : ℝ))

/-- Definitional unfolding of `periodShift`. -/
theorem periodShift_def {n : ℕ} (K W : ℝ) (z : Fin n → ℤ) :
    periodShift K W z =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ 2 * (K + W) * (z j : ℝ)) := by rfl

/-- Coordinate evaluation of `periodShift`. -/
@[simp]
theorem periodShift_apply {n : ℕ} (K W : ℝ) (z : Fin n → ℤ) (j : Fin n) :
    periodShift K W z j = 2 * (K + W) * (z j : ℝ) := by
  simp [periodShift_def]

/-- `periodShift` preserves vector addition in $\mathbb{Z}^n$. -/
theorem periodShift_add {n : ℕ} (K W : ℝ) (z₁ z₂ : Fin n → ℤ) :
    periodShift K W (z₁ + z₂) = periodShift K W z₁ + periodShift K W z₂ := by
  ext j
  simp [mul_add]

/-- At $z = 0$, `periodShift K W 0 = 0`. -/
@[simp]
theorem periodShift_zero {n : ℕ} (K W : ℝ) :
    periodShift (n := n) K W 0 = 0 := by
  ext j
  simp

/-- The periodic infinite constellation $\mathcal{C}_\infty = \bigcup_{z \in \mathbb{Z}^n}
(C_0 + 2(K + W)z)$ (`unbdd.tex` lines 6–9, with corrected period $2(K + W)$). -/
def periodicTiling {n : ℕ} (K W : ℝ)
    (C₀ : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ z : Fin n → ℤ, (fun x ↦ x + periodShift K W z) '' C₀

/-- Definitional unfolding of `periodicTiling`. -/
theorem periodicTiling_def {n : ℕ} (K W : ℝ) (C₀ : Set (EuclideanSpace ℝ (Fin n))) :
    periodicTiling K W C₀ =
      ⋃ z : Fin n → ℤ, (fun x ↦ x + periodShift K W z) '' C₀ := by rfl

/-- Membership characterization for `periodicTiling K W C₀`. -/
@[simp, grind =]
theorem mem_periodicTiling {n : ℕ} {K W : ℝ} {C₀ : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ periodicTiling K W C₀ ↔
      ∃ c ∈ C₀, ∃ z : Fin n → ℤ, x = c + periodShift K W z := by
  simp only [periodicTiling_def, mem_iUnion, mem_image]
  exact ⟨fun ⟨z, c, hc, hce⟩ ↦ ⟨c, hc, z, hce.symm⟩,
    fun ⟨c, hc, z, hce⟩ ↦ ⟨z, c, hc, hce.symm⟩⟩

/-- **Cross-tile separation (`unbdd.tex` line 23)**:
for $K > 0$, $W > 0$, $C_0 \subseteq [-K, K]^n$, and distinct integer lattice vectors $z_1 \ne z_2$,
any $x_1 \in C_0 + 2(K + W)z_1$ and $x_2 \in C_0 + 2(K + W)z_2$ satisfy $\|x_1 - x_2\| \ge 2W$. -/
theorem norm_sub_ge_of_mem_periodicTiling_ne {n : ℕ} {K W : ℝ} (hK : 0 < K) (hW : 0 < W)
    {C₀ : Set (EuclideanSpace ℝ (Fin n))} (hC₀ : C₀ ⊆ scaledCube n K)
    {z₁ z₂ : Fin n → ℤ} (hz : z₁ ≠ z₂)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hc₁ : c₁ ∈ C₀) (hc₂ : c₂ ∈ C₀) :
    2 * W ≤ ‖(c₁ + periodShift K W z₁) - (c₂ + periodShift K W z₂)‖ := by
  have hdiff_ne : ∃ j : Fin n, z₁ j ≠ z₂ j := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨j, hj⟩ := hdiff_ne
  have hc₁_j : c₁ j ∈ Icc (-K) K := (mem_scaledCube.mp (hC₀ hc₁)) j
  have hc₂_j : c₂ j ∈ Icc (-K) K := (mem_scaledCube.mp (hC₀ hc₂)) j
  have hcoord : 2 * W ≤ |(c₁ + periodShift K W z₁ - (c₂ + periodShift K W z₂)) j| := by
    have hz_abs : (1 : ℝ) ≤ |(z₁ j : ℝ) - (z₂ j : ℝ)| := by
      have hne_int : z₁ j - z₂ j ≠ 0 := sub_ne_zero.mpr hj
      have h1 : (1 : ℤ) ≤ |z₁ j - z₂ j| := Int.one_le_abs hne_int
      exact_mod_cast h1
    have hshift_eq : (c₁ + periodShift K W z₁ - (c₂ + periodShift K W z₂)) j =
        (c₁ j - c₂ j) + 2 * (K + W) * ((z₁ j : ℝ) - (z₂ j : ℝ)) := by
      simp [periodShift_apply]
      ring
    have hcdiff : |c₁ j - c₂ j| ≤ 2 * K := by
      rw [abs_le]
      exact ⟨by linarith [hc₁_j.1, hc₂_j.2], by linarith [hc₁_j.2, hc₂_j.1]⟩
    have htri : 2 * (K + W) * |(z₁ j : ℝ) - (z₂ j : ℝ)| - |c₁ j - c₂ j| ≤
        |(c₁ j - c₂ j) + 2 * (K + W) * ((z₁ j : ℝ) - (z₂ j : ℝ))| := by
      have hrev := abs_sub_abs_le_abs_sub
        (2 * (K + W) * ((z₁ j : ℝ) - (z₂ j : ℝ))) (-(c₁ j - c₂ j))
      rw [sub_neg_eq_add, add_comm (2 * (K + W) * ((z₁ j : ℝ) - (z₂ j : ℝ))),
        abs_neg, abs_mul, abs_of_pos (by linarith)] at hrev
      linarith
    have hmul : 2 * (K + W) ≤ 2 * (K + W) * |(z₁ j : ℝ) - (z₂ j : ℝ)| := by
      nlinarith
    rw [hshift_eq]
    linarith
  have hnorm_ge : |(c₁ + periodShift K W z₁ - (c₂ + periodShift K W z₂)) j| ≤
      ‖(c₁ + periodShift K W z₁) - (c₂ + periodShift K W z₂)‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le ((c₁ + periodShift K W z₁) - (c₂ + periodShift K W z₂)) j
  exact hcoord.trans hnorm_ge

/-- Squared cross-tile separation: $(2W)^2 \le \|x_1 - x_2\|^2$ for points in distinct tiles. -/
theorem norm_sub_sq_ge_of_mem_periodicTiling_ne {n : ℕ} {K W : ℝ} (hK : 0 < K) (hW : 0 < W)
    {C₀ : Set (EuclideanSpace ℝ (Fin n))} (hC₀ : C₀ ⊆ scaledCube n K)
    {z₁ z₂ : Fin n → ℤ} (hz : z₁ ≠ z₂)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hc₁ : c₁ ∈ C₀) (hc₂ : c₂ ∈ C₀) :
    (2 * W) ^ 2 ≤ ‖(c₁ + periodShift K W z₁) - (c₂ + periodShift K W z₂)‖ ^ 2 := by
  have h := norm_sub_ge_of_mem_periodicTiling_ne hK hW hC₀ hz hc₁ hc₂
  exact sq_le_sq' (by linarith) h

/-- **Unique tile decomposition**: for $K > 0$, $W > 0$, and $C_0 \subseteq [-K, K]^n$, the
translates $C_0 + 2(K + W)z$ are pairwise disjoint across $z : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
theorem pairwise_disjoint_periodicTiling_tiles {n : ℕ} {K W : ℝ} (hK : 0 < K) (hW : 0 < W)
    {C₀ : Set (EuclideanSpace ℝ (Fin n))} (hC₀ : C₀ ⊆ scaledCube n K) :
    Pairwise (Function.onFun Disjoint fun z : Fin n → ℤ ↦
      (fun x ↦ x + periodShift K W z) '' C₀) := by
  intro z₁ z₂ hz
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, heq⟩
  have hsep := norm_sub_ge_of_mem_periodicTiling_ne hK hW hC₀ hz.symm hc₂ hc₁
  dsimp only at heq
  rw [heq, sub_self, norm_zero] at hsep
  linarith

/-- Unique representation of elements of `periodicTiling K W C₀` when $C_0 \subseteq [-K, K]^n$:
if $c_1 + 2(K + W)z_1 = c_2 + 2(K + W)z_2$ with $c_1, c_2 \in C_0$, then $c_1 = c_2$ and
$z_1 = z_2$. -/
theorem periodicTiling_tile_inj {n : ℕ} {K W : ℝ} (hK : 0 < K) (hW : 0 < W)
    {C₀ : Set (EuclideanSpace ℝ (Fin n))} (hC₀ : C₀ ⊆ scaledCube n K)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hc₁ : c₁ ∈ C₀) (hc₂ : c₂ ∈ C₀)
    {z₁ z₂ : Fin n → ℤ}
    (heq : c₁ + periodShift K W z₁ = c₂ + periodShift K W z₂) :
    c₁ = c₂ ∧ z₁ = z₂ := by
  have hz : z₁ = z₂ := by
    by_contra hne
    have hsep := norm_sub_ge_of_mem_periodicTiling_ne hK hW hC₀ hne hc₁ hc₂
    rw [heq, sub_self, norm_zero] at hsep
    linarith
  subst hz
  exact ⟨add_right_cancel heq, rfl⟩

end PeriodicTiling

/-! ### 3. Exact Normalized Logarithmic Density of `periodicTiling` (`unbdd.tex`) -/

section PeriodicDensity

/-- Auxiliary helper: `((2 * m + 1 : ℕ) : ℝ) / ((2 * R) / P) → 1` when
$m(R) = \lfloor (R + c) / P \rfloor$ and $P > 0$. -/
private lemma tendsto_tileCount_div_atTop {P : ℝ} (hP : 0 < P) (c : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * ((⌊(R + c) / P⌋ : ℤ) : ℝ) + 1) / (2 * R / P))
      atTop (𝓝 (1 : ℝ)) := by
  have hupper : ∀ᶠ R in atTop,
      (2 * ((⌊(R + c) / P⌋ : ℤ) : ℝ) + 1) / (2 * R / P) ≤
        1 + (2 * c + P) / (2 * R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hden_pos : 0 < 2 * R / P := div_pos (by linarith) hP
    have hfl : ((⌊(R + c) / P⌋ : ℤ) : ℝ) ≤ (R + c) / P := Int.floor_le _
    calc (2 * ((⌊(R + c) / P⌋ : ℤ) : ℝ) + 1) / (2 * R / P)
      _ ≤ (2 * ((R + c) / P) + 1) / (2 * R / P) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
      _ = 1 + (2 * c + P) / (2 * R) := by
          field_simp [hP.ne', hR.ne']
          ring
  have hlower : ∀ᶠ R in atTop,
      1 + (2 * c - P) / (2 * R) ≤
        (2 * ((⌊(R + c) / P⌋ : ℤ) : ℝ) + 1) / (2 * R / P) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hden_pos : 0 < 2 * R / P := div_pos (by linarith) hP
    have hfl : (R + c) / P - 1 < ((⌊(R + c) / P⌋ : ℤ) : ℝ) := by
      linarith [Int.lt_floor_add_one ((R + c) / P)]
    calc 1 + (2 * c - P) / (2 * R)
      _ = (2 * ((R + c) / P - 1) + 1) / (2 * R / P) := by
          field_simp [hP.ne', hR.ne']
          ring
      _ ≤ (2 * ((⌊(R + c) / P⌋ : ℤ) : ℝ) + 1) / (2 * R / P) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have ht_up : Tendsto (fun R : ℝ ↦ 1 + (2 * c + P) / (2 * R)) atTop (𝓝 1) := by
    have ht0 : Tendsto (fun R : ℝ ↦ (2 * c + P) / (2 * R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
    simpa using tendsto_const_nhds.add ht0
  have ht_lo : Tendsto (fun R : ℝ ↦ 1 + (2 * c - P) / (2 * R)) atTop (𝓝 1) := by
    have ht0 : Tendsto (fun R : ℝ ↦ (2 * c - P) / (2 * R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
    simpa using tendsto_const_nhds.add ht0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_up hlower hupper

/-- Exact cardinality of the finite grid box
$\{z : \mathrm{Fin}\,n \to \mathbb{Z} \mid \forall j, |z_j| \le m\}$ for $m \ge 0$ equals
$(2 m.\mathrm{toNat} + 1)^n$. -/
private lemma card_fin_int_box (n : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-m) m).card = (2 * m.toNat + 1) ^ n := by
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

/-- **Exact Normalized Logarithmic Density of `periodicTiling` (`unbdd.tex` lines 12–15)**:
For $n \ge 1$, $K > 0$, $W > 0$, and any finite nonempty $C_0 \subseteq [-K, K]^n$,
$$R(\mathrm{periodicTiling}\,K\,W\,C_0) =
  \frac{1}{n} \ln \frac{|C_0|}{(2(K + W))^n} =
  \frac{1}{n} \ln \frac{|C_0|}{(2K)^n} - \ln \frac{K + W}{K}.$$ -/
theorem cubePackingRate_periodicTiling {n : ℕ} (hn : 1 ≤ n) {K W : ℝ} (hK : 0 < K) (hW : 0 < W)
    {C₀ : Finset (EuclideanSpace ℝ (Fin n))} (hC₀_ne : C₀.Nonempty)
    (hC₀_sub : (C₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ scaledCube n K) :
    cubePackingRate n (periodicTiling K W (C₀ : Set (EuclideanSpace ℝ (Fin n)))) =
      (((n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * (K + W)) ^ n) : ℝ) : EReal) ∧
    cubePackingRate n (periodicTiling K W (C₀ : Set (EuclideanSpace ℝ (Fin n)))) =
      (((n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * K) ^ n) -
        Real.log ((K + W) / K) : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P₀ : ℝ := 2 * (K + W)
  have hP₀ : 0 < P₀ := by dsimp [P₀]; linarith
  let C_inf : Set (EuclideanSpace ℝ (Fin n)) :=
    periodicTiling K W (C₀ : Set (EuclideanSpace ℝ (Fin n)))
  let ratio : ℝ → ℝ := fun R ↦
    ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal / (2 * R) ^ n
  have hrate_eq : cubePackingRate n C_inf =
      limsup (fun R : ℝ ↦ (((n : ℝ)⁻¹ * Real.log (ratio R) : ℝ) : EReal)) atTop := by
    rw [cubePackingRate_eq_limsup_scaledCube]
    refine limsup_congr ((eventually_gt_atTop K).mono fun R hR ↦ ?_)
    have hR_pos : 0 < R := hK.trans hR
    have hvol : volume (scaledCube n R) = ENNReal.ofReal ((2 * R) ^ n) :=
      volume_scaledCube hR_pos.le
    let m_out : ℤ := ⌊(R + K) / P₀⌋
    have hm_out_nn : 0 ≤ m_out := Int.floor_nonneg.mpr (div_nonneg (by linarith) hP₀.le)
    let B_out : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-m_out) m_out
    have hsub_out : C_inf ∩ scaledCube n R ⊆
        ⋃ z ∈ (B_out : Set (Fin n → ℤ)),
          (fun x ↦ x + periodShift K W z) '' (C₀ : Set (EuclideanSpace ℝ (Fin n))) := by
      rintro x ⟨hxC, hxR⟩
      rw [mem_periodicTiling] at hxC
      obtain ⟨c, hc, z, rfl⟩ := hxC
      refine mem_iUnion₂.mpr ⟨z, ?_, c, hc, rfl⟩
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      have hxj : (c + periodShift K W z) j ∈ Icc (-R) R := (mem_scaledCube.mp hxR) j
      have hcj : c j ∈ Icc (-K) K := (mem_scaledCube.mp (hC₀_sub hc)) j
      have hshift_abs : |P₀ * (z j : ℝ)| ≤ R + K := by
        have hpj : (c + periodShift K W z) j = c j + P₀ * (z j : ℝ) := by
          simp [P₀, periodShift_apply]
        rw [hpj] at hxj
        exact abs_le.mpr ⟨by linarith [hxj.1, hcj.2], by linarith [hxj.2, hcj.1]⟩
      have hshift_le : P₀ * |((z j : ℤ) : ℝ)| ≤ R + K := by
        rwa [abs_mul, abs_of_pos hP₀] at hshift_abs
      have hdiv_le : ((|z j| : ℤ) : ℝ) ≤ (R + K) / P₀ := by
        rw [Int.cast_abs]
        exact (le_div_iff₀' hP₀).mpr hshift_le
      have hz_le_floor : |z j| ≤ m_out := Int.le_floor.mpr hdiv_le
      rw [Finset.mem_Icc]
      exact abs_le.mp hz_le_floor
    have hfin_union : (⋃ z ∈ (B_out : Set (Fin n → ℤ)),
        (fun x ↦ x + periodShift K W z) ''
          (C₀ : Set (EuclideanSpace ℝ (Fin n)))).Finite :=
      B_out.finite_toSet.biUnion fun z _ ↦ C₀.finite_toSet.image _
    have henc_ne_top : (C_inf ∩ scaledCube n R).encard ≠ ⊤ :=
      (hfin_union.subset hsub_out).encard_lt_top.ne
    have henc_pos : 0 < (C_inf ∩ scaledCube n R).encard := by
      obtain ⟨c₀, hc₀⟩ := hC₀_ne
      have hc₀_in : c₀ ∈ C_inf ∩ scaledCube n R := by
        refine ⟨mem_periodicTiling.mpr ⟨c₀, hc₀, 0, by simp⟩, ?_⟩
        rw [mem_scaledCube]
        intro j
        have hc₀j := (mem_scaledCube.mp (hC₀_sub hc₀)) j
        exact ⟨by linarith [hc₀j.1], by linarith [hc₀j.2]⟩
      exact Set.encard_pos.mpr ⟨c₀, hc₀_in⟩
    have hratio_pos : 0 < ratio R := by
      refine div_pos ?_ (pow_pos (by linarith) n)
      exact ENNReal.toReal_pos (ENat.toENNReal_eq_zero.not.mpr henc_pos.ne')
        (ENat.toENNReal_ne_top.mpr henc_ne_top)
    rw [hvol]
    have hdiv_eq : ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞) / ENNReal.ofReal ((2 * R) ^ n) =
        ENNReal.ofReal (ratio R) := by
      have henc_toReal : ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞) =
          ENNReal.ofReal ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal :=
        (ENNReal.ofReal_toReal (ENat.toENNReal_ne_top.mpr henc_ne_top)).symm
      rw [henc_toReal, ENNReal.ofReal_div_of_pos (pow_pos (by linarith) n)]
    rw [hdiv_eq, ENNReal.log_ofReal_of_pos hratio_pos]
    norm_cast
  have hr_tendsto :
      Tendsto ratio atTop (𝓝 ((C₀.card : ℝ) / P₀ ^ n)) := by
    have hupper_ev : ∀ᶠ R in atTop,
        ratio R ≤ (C₀.card : ℝ) / P₀ ^ n *
          ((2 * ((⌊(R + K) / P₀⌋ : ℤ) : ℝ) + 1) / (2 * R / P₀)) ^ n := by
      filter_upwards [eventually_gt_atTop K] with R hR
      have hR_pos : 0 < R := hK.trans hR
      let m_out : ℤ := ⌊(R + K) / P₀⌋
      have hm_out_nn : 0 ≤ m_out := Int.floor_nonneg.mpr (div_nonneg (by linarith) hP₀.le)
      let B_out : Finset (Fin n → ℤ) :=
        Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-m_out) m_out
      have hsub_out : C_inf ∩ scaledCube n R ⊆
          (B_out.biUnion fun z ↦ C₀.image (fun x ↦ x + periodShift K W z) :
            Finset (EuclideanSpace ℝ (Fin n))) := by
        rintro x ⟨hxC, hxR⟩
        rw [mem_periodicTiling] at hxC
        obtain ⟨c, hc, z, rfl⟩ := hxC
        rw [Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨z, ?_, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
        rw [Fintype.mem_piFinset]
        intro j
        have hxj : (c + periodShift K W z) j ∈ Icc (-R) R := (mem_scaledCube.mp hxR) j
        have hcj : c j ∈ Icc (-K) K := (mem_scaledCube.mp (hC₀_sub hc)) j
        have hshift_abs : |P₀ * (z j : ℝ)| ≤ R + K := by
          have hpj : (c + periodShift K W z) j = c j + P₀ * (z j : ℝ) := by
            simp [P₀, periodShift_apply]
          rw [hpj] at hxj
          exact abs_le.mpr ⟨by linarith [hxj.1, hcj.2], by linarith [hxj.2, hcj.1]⟩
        have hshift_le : P₀ * |((z j : ℤ) : ℝ)| ≤ R + K := by
          rwa [abs_mul, abs_of_pos hP₀] at hshift_abs
        have hdiv_le : ((|z j| : ℤ) : ℝ) ≤ (R + K) / P₀ := by
          rw [Int.cast_abs]
          exact (le_div_iff₀' hP₀).mpr hshift_le
        have hz_le_floor : |z j| ≤ m_out := Int.le_floor.mpr hdiv_le
        exact Finset.mem_Icc.mpr (abs_le.mp hz_le_floor)
      have henc_le : (C_inf ∩ scaledCube n R).encard ≤
          ((B_out.biUnion fun z ↦ C₀.image (fun x ↦ x + periodShift K W z)).card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact Set.encard_le_encard hsub_out
      have hcard_le : ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal ≤
          (B_out.card : ℝ) * (C₀.card : ℝ) := by
        have hnat_le : ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal ≤
            ((B_out.biUnion fun z ↦ C₀.image (fun x ↦ x + periodShift K W z)).card : ℝ) := by
          have h1 : ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal ≤
              (((B_out.biUnion fun z ↦
                C₀.image (fun x ↦ x + periodShift K W z)).card : ℕ∞) : ℝ≥0∞).toReal :=
            ENNReal.toReal_mono (by simp) (ENat.toENNReal_mono henc_le)
          simpa [ENat.toENNReal_coe, ENNReal.toReal_natCast] using h1
        have hbi : (B_out.biUnion fun z ↦
            C₀.image (fun x ↦ x + periodShift K W z)).card ≤ B_out.card * C₀.card :=
          Finset.card_biUnion_le_card_mul _ _ _ fun z _ ↦ Finset.card_image_le
        exact hnat_le.trans (by exact_mod_cast hbi)
      have hB_card : (B_out.card : ℝ) = (2 * (m_out : ℝ) + 1) ^ n := by
        have h1 := card_fin_int_box n hm_out_nn
        have hm_eq : ((m_out.toNat : ℕ) : ℝ) = (m_out : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hm_out_nn
        have h2 : (B_out.card : ℝ) = (2 * (m_out.toNat : ℝ) + 1) ^ n := by
          exact_mod_cast h1
        rwa [hm_eq] at h2
      dsimp only [ratio]
      calc ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal / (2 * R) ^ n
        _ ≤ ((B_out.card : ℝ) * (C₀.card : ℝ)) / (2 * R) ^ n :=
            div_le_div_of_nonneg_right hcard_le (pow_nonneg (by linarith) n)
        _ = (C₀.card : ℝ) / P₀ ^ n *
              ((2 * (m_out : ℝ) + 1) / (2 * R / P₀)) ^ n := by
            rw [hB_card, div_pow, div_pow]
            field_simp [hP₀.ne', hR_pos.ne']
    have hlower_ev : ∀ᶠ R in atTop,
        (C₀.card : ℝ) / P₀ ^ n *
          ((2 * ((⌊(R - K) / P₀⌋ : ℤ) : ℝ) + 1) / (2 * R / P₀)) ^ n ≤
          ratio R := by
      filter_upwards [eventually_gt_atTop K] with R hR
      have hR_pos : 0 < R := hK.trans hR
      let m_in : ℤ := ⌊(R - K) / P₀⌋
      have hm_in_nn : 0 ≤ m_in := Int.floor_nonneg.mpr (div_nonneg (by linarith) hP₀.le)
      let B_in : Finset (Fin n → ℤ) :=
        Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-m_in) m_in
      let tileFin : Finset (EuclideanSpace ℝ (Fin n)) :=
        B_in.biUnion fun z ↦ C₀.image (fun x ↦ x + periodShift K W z)
      have hsub_in : (tileFin : Set (EuclideanSpace ℝ (Fin n))) ⊆ C_inf ∩ scaledCube n R := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_biUnion] at hx
        obtain ⟨z, hz, hx_img⟩ := hx
        rw [Finset.mem_image] at hx_img
        obtain ⟨c, hc, rfl⟩ := hx_img
        refine ⟨mem_periodicTiling.mpr ⟨c, hc, z, rfl⟩, ?_⟩
        rw [mem_scaledCube]
        intro j
        have hcj : c j ∈ Icc (-K) K := (mem_scaledCube.mp (hC₀_sub hc)) j
        have hzj : z j ∈ Finset.Icc (-m_in) m_in := (Fintype.mem_piFinset.mp hz) j
        have hz_abs : |((z j : ℤ) : ℝ)| ≤ (R - K) / P₀ := by
          have h1 : |z j| ≤ m_in := abs_le.mpr (Finset.mem_Icc.mp hzj)
          have h2 : ((|z j| : ℤ) : ℝ) ≤ (m_in : ℝ) := by exact_mod_cast h1
          rw [Int.cast_abs] at h2
          exact h2.trans (Int.floor_le _)
        have hp_le : |P₀ * (z j : ℝ)| ≤ R - K := by
          have hp_mul : P₀ * |((z j : ℤ) : ℝ)| ≤ R - K := (le_div_iff₀' hP₀).mp hz_abs
          rwa [← abs_of_pos hP₀, ← abs_mul] at hp_mul
        have hp_bound : -R + K ≤ P₀ * (z j : ℝ) ∧ P₀ * (z j : ℝ) ≤ R - K := by
          rw [abs_le] at hp_le
          exact ⟨by linarith [hp_le.1], hp_le.2⟩
        have hpj : (c + periodShift K W z) j = c j + P₀ * (z j : ℝ) := by
          simp [P₀, periodShift_apply]
        rw [hpj, mem_Icc]
        exact ⟨by linarith [hcj.1, hp_bound.1], by linarith [hcj.2, hp_bound.2]⟩
      have htile_card : tileFin.card = B_in.card * C₀.card := by
        have hpw : (B_in : Set (Fin n → ℤ)).PairwiseDisjoint
            fun z ↦ C₀.image (fun x ↦ x + periodShift K W z) := by
          intro z₁ _ z₂ _ hz
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          rw [Finset.mem_image] at hx₁ hx₂
          obtain ⟨c₁, hc₁, rfl⟩ := hx₁
          obtain ⟨c₂, hc₂, heq⟩ := hx₂
          have hsep := norm_sub_ge_of_mem_periodicTiling_ne hK hW hC₀_sub hz.symm hc₂ hc₁
          rw [heq, sub_self, norm_zero] at hsep
          linarith
        rw [Finset.card_biUnion hpw]
        have hconst : ∀ z ∈ B_in,
            (C₀.image (fun x ↦ x + periodShift K W z)).card = C₀.card := fun z _ ↦
          Finset.card_image_of_injective C₀ (add_left_injective _)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hfin_cap : (C_inf ∩ scaledCube n R).Finite := by
        let m_out : ℤ := ⌊(R + K) / P₀⌋
        have hm_out_nn : 0 ≤ m_out := Int.floor_nonneg.mpr (div_nonneg (by linarith) hP₀.le)
        let B_out : Finset (Fin n → ℤ) :=
          Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-m_out) m_out
        refine (B_out.finite_toSet.biUnion fun z _ ↦
          C₀.finite_toSet.image (fun x ↦ x + periodShift K W z)).subset ?_
        rintro x ⟨hxC, hxR⟩
        rw [mem_periodicTiling] at hxC
        obtain ⟨c, hc, z, rfl⟩ := hxC
        refine mem_iUnion₂.mpr ⟨z, ?_, c, hc, rfl⟩
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        have hxj : (c + periodShift K W z) j ∈ Icc (-R) R := (mem_scaledCube.mp hxR) j
        have hcj : c j ∈ Icc (-K) K := (mem_scaledCube.mp (hC₀_sub hc)) j
        have hshift_abs : |P₀ * (z j : ℝ)| ≤ R + K := by
          have hpj : (c + periodShift K W z) j = c j + P₀ * (z j : ℝ) := by
            simp [P₀, periodShift_apply]
          rw [hpj] at hxj
          exact abs_le.mpr ⟨by linarith [hxj.1, hcj.2], by linarith [hxj.2, hcj.1]⟩
        have hshift_le : P₀ * |((z j : ℤ) : ℝ)| ≤ R + K := by
          rwa [abs_mul, abs_of_pos hP₀] at hshift_abs
        have hdiv_le : ((|z j| : ℤ) : ℝ) ≤ (R + K) / P₀ := by
          rw [Int.cast_abs]
          exact (le_div_iff₀' hP₀).mpr hshift_le
        exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr hdiv_le))
      have hcard_ge : (B_in.card : ℝ) * (C₀.card : ℝ) ≤
          ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal := by
        have henc_le : (tileFin.card : ℕ∞) ≤ (C_inf ∩ scaledCube n R).encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard]
          exact Set.encard_le_encard hsub_in
        have hto : (tileFin.card : ℝ) ≤ ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal := by
          have h1 := ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hfin_cap.encard_lt_top.ne)
            (ENat.toENNReal_mono henc_le)
          simpa [ENat.toENNReal_coe, ENNReal.toReal_natCast] using h1
        rw [htile_card, Nat.cast_mul] at hto
        exact hto
      have hB_card : (B_in.card : ℝ) = (2 * (m_in : ℝ) + 1) ^ n := by
        have h1 := card_fin_int_box n hm_in_nn
        have hm_eq : ((m_in.toNat : ℕ) : ℝ) = (m_in : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hm_in_nn
        have h2 : (B_in.card : ℝ) = (2 * (m_in.toNat : ℝ) + 1) ^ n := by
          exact_mod_cast h1
        rwa [hm_eq] at h2
      dsimp only [ratio]
      calc (C₀.card : ℝ) / P₀ ^ n *
            ((2 * (m_in : ℝ) + 1) / (2 * R / P₀)) ^ n
        _ = ((B_in.card : ℝ) * (C₀.card : ℝ)) / (2 * R) ^ n := by
            rw [hB_card, div_pow, div_pow]
            field_simp [hP₀.ne', hR_pos.ne']
        _ ≤ ((C_inf ∩ scaledCube n R).encard : ℝ≥0∞).toReal / (2 * R) ^ n :=
            div_le_div_of_nonneg_right hcard_ge (pow_nonneg (by linarith) n)
    have ht_up : Tendsto (fun R : ℝ ↦ (C₀.card : ℝ) / P₀ ^ n *
        ((2 * ((⌊(R + K) / P₀⌋ : ℤ) : ℝ) + 1) / (2 * R / P₀)) ^ n)
        atTop (𝓝 ((C₀.card : ℝ) / P₀ ^ n)) := by
      simpa using tendsto_const_nhds.mul ((tendsto_tileCount_div_atTop hP₀ K).pow n)
    have ht_lo : Tendsto (fun R : ℝ ↦ (C₀.card : ℝ) / P₀ ^ n *
        ((2 * ((⌊(R - K) / P₀⌋ : ℤ) : ℝ) + 1) / (2 * R / P₀)) ^ n)
        atTop (𝓝 ((C₀.card : ℝ) / P₀ ^ n)) := by
      simpa [sub_eq_add_neg] using
        tendsto_const_nhds.mul ((tendsto_tileCount_div_atTop hP₀ (-K)).pow n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_up hlower_ev hupper_ev
  have hlim_pos : (C₀.card : ℝ) / P₀ ^ n ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr hC₀_ne.card_pos) (pow_pos hP₀ n)).ne'
  have ht_log : Tendsto (fun R : ℝ ↦ (n : ℝ)⁻¹ * Real.log (ratio R))
      atTop (𝓝 ((n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / P₀ ^ n))) :=
    tendsto_const_nhds.mul (hr_tendsto.log hlim_pos)
  have ht_ereal : Tendsto (fun R : ℝ ↦ (((n : ℝ)⁻¹ * Real.log (ratio R) : ℝ) : EReal))
      atTop (𝓝 ((((n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / P₀ ^ n) : ℝ) : EReal))) :=
    EReal.tendsto_coe.mpr ht_log
  have h1 : cubePackingRate n C_inf =
      (((n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * (K + W)) ^ n) : ℝ) : EReal) := by
    rw [hrate_eq]
    exact ht_ereal.limsup_eq
  have hrewrite : (n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * (K + W)) ^ n) =
      (n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * K) ^ n) - Real.log ((K + W) / K) := by
    have hC0_pos : (0 : ℝ) < C₀.card := Nat.cast_pos.mpr hC₀_ne.card_pos
    have h2K_pos : 0 < (2 * K) ^ n := pow_pos (by linarith) n
    have h2KW_pos : 0 < (2 * (K + W)) ^ n := pow_pos hP₀ n
    have hKW_pos : 0 < (K + W) / K := div_pos (by linarith) hK
    rw [Real.log_div hC0_pos.ne' h2KW_pos.ne', Real.log_div hC0_pos.ne' h2K_pos.ne',
      Real.log_pow, Real.log_pow, Real.log_div (by linarith) hK.ne']
    have hlog_mul : Real.log (2 * (K + W)) =
        Real.log (2 * K) + (Real.log (K + W) - Real.log K) := by
      have hmul : 2 * (K + W) = (2 * K) * ((K + W) / K) := by
        field_simp [hK.ne']
      rw [hmul, Real.log_mul (by linarith) hKW_pos.ne', Real.log_div (by linarith) hK.ne']
    rw [hlog_mul]
    field_simp [hn_pos.ne']
    ring
  refine ⟨h1, ?_⟩
  rw [h1, hrewrite]

end PeriodicDensity

/-! ### 4. Preservation of Multiple Packings Under `periodicTiling` (`unbdd.tex`) -/

section PackingPreservation

/-- Translation invariance of `listCentroid`. -/
private lemma listCentroid_add_const {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    listCentroid (fun i ↦ x i + v) = listCentroid x + v := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  ext j
  simp only [listCentroid_apply, PiLp.add_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]

/-- Translation invariance of `listChebyshevRadSq`. -/
private lemma listChebyshevRadSq_add_const {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    listChebyshevRadSq (fun i ↦ x i + v) = listChebyshevRadSq x := by
  by_cases hL : 0 < L
  · have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    rw [listChebyshevRadSq_pos hL, listChebyshevRadSq_pos hL]
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun y ↦ ?_
      refine (ciInf_le ⟨0, ?_⟩ (y + v)).trans_eq ?_
      · rintro _ ⟨z, rfl⟩
        exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hL⟩ (sq_nonneg _)
      · congr 1 with i
        rw [show x i + v - (y + v) = x i - y by abel]
    · refine le_ciInf fun y ↦ ?_
      refine (ciInf_le ⟨0, ?_⟩ (y - v)).trans_eq ?_
      · rintro _ ⟨z, rfl⟩
        exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hL⟩ (sq_nonneg _)
      · congr 1 with i
        rw [show x i - (y - v) = x i + v - y by abel]
  · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
    subst hL0
    simp

/-- Translation invariance of `finsetChebyshevRadSq`. -/
private lemma finsetChebyshevRadSq_image_add {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    finsetChebyshevRadSq (S.image (· + v)) = finsetChebyshevRadSq S := by
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let eImg : S ≃ S.image (· + v) := Equiv.ofBijective
    (fun x ↦ ⟨x.1 + v, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun a b hab ↦ Subtype.ext (add_right_cancel (Subtype.ext_iff.mp hab)),
     fun ⟨y, hy⟩ ↦ by
       obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
       exact ⟨⟨x, hx⟩, rfl⟩⟩
  rw [finsetChebyshevRadSq_eq_of_equiv (S.image (· + v)) (eS.trans eImg),
    finsetChebyshevRadSq_eq_of_equiv S eS]
  have hfun : (fun i : Fin S.card ↦ ((eS.trans eImg) i : EuclideanSpace ℝ (Fin n))) =
      fun i : Fin S.card ↦ (eS i : EuclideanSpace ℝ (Fin n)) + v := rfl
  rw [hfun, listChebyshevRadSq_add_const]

/-- Translation invariance of `finsetAvgRadSq`. -/
private lemma finsetAvgRadSq_image_add {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    finsetAvgRadSq (S.image (· + v)) = finsetAvgRadSq S := by
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let eImg : S ≃ S.image (· + v) := Equiv.ofBijective
    (fun x ↦ ⟨x.1 + v, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun a b hab ↦ Subtype.ext (add_right_cancel (Subtype.ext_iff.mp hab)),
     fun ⟨y, hy⟩ ↦ by
       obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
       exact ⟨⟨x, hx⟩, rfl⟩⟩
  rw [finsetAvgRadSq_eq_of_equiv (S.image (· + v)) (eS.trans eImg),
    finsetAvgRadSq_eq_of_equiv S eS, listAvgRadSq_eq_pairwise_dist_sq,
    listAvgRadSq_eq_pairwise_dist_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have he : ∀ k : Fin S.card,
      ((eS.trans eImg) k : EuclideanSpace ℝ (Fin n)) =
        (eS k : EuclideanSpace ℝ (Fin n)) + v := fun _ ↦ rfl
  rw [he i, he j, add_sub_add_right_eq_sub]

/-- **Standard Chebyshev Multiple Packing Preservation Under `periodicTiling` (`unbdd.tex` lines
17–25)**:
If $L \ge 2$, $N \ge 0$, $K > 0$, $W > 0$, $C_0 \subseteq [-K, K]^n$, `IsMultiplePacking n N L C₀`,
and $n N < W^2$, then `IsMultiplePacking n N L (periodicTiling K W C₀)`. -/
theorem isMultiplePacking_periodicTiling {n L : ℕ} (hL : 2 ≤ L) {N K W : ℝ}
    (hN : 0 ≤ N) (hK : 0 < K) (hW : 0 < W)
    {C₀ : Set (EuclideanSpace ℝ (Fin n))} (hC₀_sub : C₀ ⊆ scaledCube n K)
    (hC₀_pack : IsMultiplePacking n N L C₀)
    (hsep : (n : ℝ) * N < W ^ 2) :
    IsMultiplePacking n N L (periodicTiling K W C₀) := by
  classical
  have hL1 : 1 ≤ L := by omega
  have hL_pos : 0 < L := by omega
  rw [isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt hL1 hN]
  intro S hS_sub hS_card
  have htile : ∀ x ∈ S, ∃ c ∈ C₀, ∃ z : Fin n → ℤ, x = c + periodShift K W z := fun x hx ↦
    mem_periodicTiling.mp (hS_sub (Finset.mem_coe.mpr hx))
  let tileZ : EuclideanSpace ℝ (Fin n) → Fin n → ℤ := fun x ↦
    if hx : x ∈ S then Classical.choose (htile x hx).choose_spec.2 else 0
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hL_pos)
  obtain ⟨x₁, hx₁⟩ := hS_ne
  let z₁ : Fin n → ℤ := tileZ x₁
  by_cases hsame : ∀ x ∈ S, tileZ x = z₁
  · have hpre : ∀ x ∈ S, ∃ c ∈ C₀, x = c + periodShift K W z₁ := fun x hx ↦ by
      have hspec := Classical.choose_spec (htile x hx)
      have hspec2 := Classical.choose_spec hspec.2
      have hzx : Classical.choose hspec.2 = z₁ := by
        simpa [tileZ, hx] using hsame x hx
      exact ⟨Classical.choose (htile x hx), hspec.1, hzx ▸ hspec2⟩
    let S₀ : Finset (EuclideanSpace ℝ (Fin n)) := S.image (· + (-periodShift K W z₁))
    have hS₀_sub : (S₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ C₀ := by
      intro c hc
      rw [Finset.mem_coe, Finset.mem_image] at hc
      obtain ⟨x, hxS, rfl⟩ := hc
      obtain ⟨c', hc', rfl⟩ := hpre x hxS
      simpa using hc'
    have hS₀_card : S₀.card = L := by
      rw [Finset.card_image_of_injective S (add_left_injective _), hS_card]
    have hrad_S₀ : (n : ℝ) * N < finsetChebyshevRadSq S₀ :=
      (isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt hL1 hN C₀).mp hC₀_pack S₀
        hS₀_sub hS₀_card
    have hS_eq : S = S₀.image (· + periodShift K W z₁) := by
      ext y
      simp only [S₀, Finset.mem_image]
      exact ⟨fun hy ↦ ⟨y + (-periodShift K W z₁), ⟨y, hy, rfl⟩, by abel⟩,
        fun ⟨_, ⟨y', hy', rfl⟩, hy_eq⟩ ↦ by
          have : y' = y := by
            rw [← hy_eq]
            abel
          exact this ▸ hy'⟩
    rw [hS_eq, finsetChebyshevRadSq_image_add]
    exact hrad_S₀
  · push Not at hsame
    obtain ⟨x₂, hx₂, hzx₂⟩ := hsame
    have hz_ne : z₁ ≠ tileZ x₂ := fun h ↦ hzx₂ h.symm
    have hspec1 := Classical.choose_spec (htile x₁ hx₁)
    have hx₁_eq : x₁ = Classical.choose (htile x₁ hx₁) + periodShift K W z₁ := by
      simpa [z₁, tileZ, hx₁] using Classical.choose_spec hspec1.2
    have hspec2 := Classical.choose_spec (htile x₂ hx₂)
    have hx₂_eq : x₂ = Classical.choose (htile x₂ hx₂) + periodShift K W (tileZ x₂) := by
      simpa [tileZ, hx₂] using Classical.choose_spec hspec2.2
    have hdist : 2 * W ≤ ‖x₁ - x₂‖ := by
      rw [hx₁_eq, hx₂_eq]
      exact norm_sub_ge_of_mem_periodicTiling_ne hK hW hC₀_sub hz_ne hspec1.1 hspec2.1
    let eS : Fin L ≃ S := (finCongr hS_card.symm).trans S.equivFin.symm
    obtain ⟨y, hy, _⟩ := exists_chebyshevCenter hL_pos
      (fun i : Fin L ↦ (eS i : EuclideanSpace ℝ (Fin n)))
    have hy1 : ‖x₁ - y‖ ^ 2 ≤ finsetChebyshevRadSq S := by
      rw [finsetChebyshevRadSq_eq_of_equiv S eS]
      simpa using hy (eS.symm ⟨x₁, hx₁⟩)
    have hy2 : ‖x₂ - y‖ ^ 2 ≤ finsetChebyshevRadSq S := by
      rw [finsetChebyshevRadSq_eq_of_equiv S eS]
      simpa using hy (eS.symm ⟨x₂, hx₂⟩)
    have htri : 2 * W ≤ ‖x₁ - y‖ + ‖x₂ - y‖ := by
      have h1 : ‖x₁ - x₂‖ ≤ ‖x₁ - y‖ + ‖y - x₂‖ := norm_sub_le_norm_sub_add_norm_sub x₁ y x₂
      rw [norm_sub_rev y x₂] at h1
      exact hdist.trans h1
    have hmax : W ≤ max ‖x₁ - y‖ ‖x₂ - y‖ := by
      rcases le_total ‖x₁ - y‖ ‖x₂ - y‖ with hle | hle
      · rw [max_eq_right hle]
        linarith
      · rw [max_eq_left hle]
        linarith
    have hW_le : W ^ 2 ≤ finsetChebyshevRadSq S := by
      rcases le_total ‖x₁ - y‖ ‖x₂ - y‖ with hle | hle
      · have hW2 : W ≤ ‖x₂ - y‖ := by rwa [max_eq_right hle] at hmax
        exact (sq_le_sq' (by linarith) hW2).trans hy2
      · have hW1 : W ≤ ‖x₁ - y‖ := by rwa [max_eq_left hle] at hmax
        exact (sq_le_sq' (by linarith) hW1).trans hy1
    exact hsep.trans_le hW_le

/-- **Average-Radius Multiple Packing Preservation Under `periodicTiling` (`unbdd.tex`)**:
If $L \ge 2$, $N \ge 0$, $\delta > 0$, $K > 0$, $W > 0$, $C_0 \subseteq [-K, K]^n$, every
$L$-subset $S \subseteq C_0$ satisfies `n * N + δ ≤ finsetAvgRadSq S`, and
`n * N + δ ≤ 4 * (L - 1 : ℝ) / (L : ℝ) ^ 2 * W ^ 2`, then
`IsAvgRadMultiplePacking n N L (periodicTiling K W C₀)`. -/
theorem isAvgRadMultiplePacking_periodicTiling {n L : ℕ} (hL : 2 ≤ L) {N δ K W : ℝ}
    (hN : 0 ≤ N) (hδ : 0 < δ) (hK : 0 < K) (hW : 0 < W)
    {C₀ : Set (EuclideanSpace ℝ (Fin n))} (hC₀_sub : C₀ ⊆ scaledCube n K)
    (hC₀_avg : ∀ S : Finset (EuclideanSpace ℝ (Fin n)),
      (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C₀ → S.card = L →
        (n : ℝ) * N + δ ≤ finsetAvgRadSq S)
    (hsep : (n : ℝ) * N + δ ≤ 4 * (L - 1 : ℝ) / (L : ℝ) ^ 2 * W ^ 2) :
    IsAvgRadMultiplePacking n N L (periodicTiling K W C₀) := by
  classical
  have hL_pos : 0 < L := by omega
  have hL_rpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  refine isAvgRadMultiplePacking_of_forall_ge hN hδ fun S hS_sub hS_card ↦ ?_
  have htile : ∀ x ∈ S, ∃ c ∈ C₀, ∃ z : Fin n → ℤ, x = c + periodShift K W z := fun x hx ↦
    mem_periodicTiling.mp (hS_sub (Finset.mem_coe.mpr hx))
  let tileZ : EuclideanSpace ℝ (Fin n) → Fin n → ℤ := fun x ↦
    if hx : x ∈ S then Classical.choose (htile x hx).choose_spec.2 else 0
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hL_pos)
  obtain ⟨x₁, hx₁⟩ := hS_ne
  let z₁ : Fin n → ℤ := tileZ x₁
  by_cases hsame : ∀ x ∈ S, tileZ x = z₁
  · have hpre : ∀ x ∈ S, ∃ c ∈ C₀, x = c + periodShift K W z₁ := fun x hx ↦ by
      have hspec := Classical.choose_spec (htile x hx)
      have hspec2 := Classical.choose_spec hspec.2
      have hzx : Classical.choose hspec.2 = z₁ := by
        simpa [tileZ, hx] using hsame x hx
      exact ⟨Classical.choose (htile x hx), hspec.1, hzx ▸ hspec2⟩
    let S₀ : Finset (EuclideanSpace ℝ (Fin n)) := S.image (· + (-periodShift K W z₁))
    have hS₀_sub : (S₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ C₀ := by
      intro c hc
      rw [Finset.mem_coe, Finset.mem_image] at hc
      obtain ⟨x, hxS, rfl⟩ := hc
      obtain ⟨c', hc', rfl⟩ := hpre x hxS
      simpa using hc'
    have hS₀_card : S₀.card = L := by
      rw [Finset.card_image_of_injective S (add_left_injective _), hS_card]
    have hS_eq : S = S₀.image (· + periodShift K W z₁) := by
      ext y
      simp only [S₀, Finset.mem_image]
      exact ⟨fun hy ↦ ⟨y + (-periodShift K W z₁), ⟨y, hy, rfl⟩, by abel⟩,
        fun ⟨_, ⟨y', hy', rfl⟩, hy_eq⟩ ↦ by
          have : y' = y := by
            rw [← hy_eq]
            abel
          exact this ▸ hy'⟩
    rw [hS_eq, finsetAvgRadSq_image_add]
    exact hC₀_avg S₀ hS₀_sub hS₀_card
  · push Not at hsame
    obtain ⟨x₂, hx₂, hzx₂⟩ := hsame
    let eS : Fin L ≃ S := (finCongr hS_card.symm).trans S.equivFin.symm
    let x : Fin L → EuclideanSpace ℝ (Fin n) := fun i ↦ (eS i : EuclideanSpace ℝ (Fin n))
    rw [finsetAvgRadSq_eq_of_equiv S eS, listAvgRadSq_eq_pairwise_dist_sq]
    let A : Finset (Fin L) := Finset.univ.filter fun i ↦ tileZ (x i) = z₁
    let B : Finset (Fin L) := Finset.univ.filter fun i ↦ tileZ (x i) ≠ z₁
    have hA_ne : A.Nonempty := ⟨eS.symm ⟨x₁, hx₁⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x, z₁]⟩⟩
    have hB_ne : B.Nonempty := ⟨eS.symm ⟨x₂, hx₂⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [x, z₁] using hzx₂⟩⟩
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      exact (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hiA).2
    have hAB_card : A.card + B.card = L := by
      have hu : A ∪ B = Finset.univ := by
        ext i
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (eq_or_ne (tileZ (x i)) z₁)
      rw [← Finset.card_union_of_disjoint hAB_disj, hu, Finset.card_univ, Fintype.card_fin]
    have hcross_sep : ∀ i ∈ A, ∀ j ∈ B, (2 * W) ^ 2 ≤ ‖x i - x j‖ ^ 2 := by
      intro i hiA j hiB
      have hij_ne : tileZ (x i) ≠ tileZ (x j) := by
        rw [(Finset.mem_filter.mp hiA).2]
        exact (Finset.mem_filter.mp hiB).2.symm
      have hxiS : x i ∈ S := (eS i).2
      have hxjS : x j ∈ S := (eS j).2
      have hsi := Classical.choose_spec (htile (x i) hxiS)
      have hxi_eq : x i = Classical.choose (htile (x i) hxiS) + periodShift K W (tileZ (x i)) := by
        simpa [tileZ, hxiS] using Classical.choose_spec hsi.2
      have hsj := Classical.choose_spec (htile (x j) hxjS)
      have hxj_eq : x j = Classical.choose (htile (x j) hxjS) + periodShift K W (tileZ (x j)) := by
        simpa [tileZ, hxjS] using Classical.choose_spec hsj.2
      rw [hxi_eq, hxj_eq]
      exact norm_sub_sq_ge_of_mem_periodicTiling_ne hK hW hC₀_sub hij_ne hsi.1 hsj.1
    have hsum_lower : (2 * (A.card : ℝ) * (B.card : ℝ)) * (2 * W) ^ 2 ≤
        ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
      have hAB_sum : (A.card : ℝ) * (B.card : ℝ) * (2 * W) ^ 2 ≤
          ∑ i ∈ A, ∑ j ∈ B, ‖x i - x j‖ ^ 2 := by
        calc (A.card : ℝ) * (B.card : ℝ) * (2 * W) ^ 2
          _ = ∑ _ ∈ A, ∑ _ ∈ B, (2 * W) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ ∑ i ∈ A, ∑ j ∈ B, ‖x i - x j‖ ^ 2 :=
              Finset.sum_le_sum fun i hiA ↦ Finset.sum_le_sum fun j hiB ↦ hcross_sep i hiA j hiB
      have hBA_sum : (A.card : ℝ) * (B.card : ℝ) * (2 * W) ^ 2 ≤
          ∑ i ∈ B, ∑ j ∈ A, ‖x i - x j‖ ^ 2 := by
        calc (A.card : ℝ) * (B.card : ℝ) * (2 * W) ^ 2
          _ = ∑ _ ∈ B, ∑ _ ∈ A, (2 * W) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ i ∈ B, ∑ j ∈ A, ‖x i - x j‖ ^ 2 := by
              refine Finset.sum_le_sum fun j hiB ↦ Finset.sum_le_sum fun i hiA ↦ ?_
              rw [norm_sub_rev]
              exact hcross_sep i hiA j hiB
      have hsplit1 : (∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2) =
          (∑ i ∈ A, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2) +
            ∑ i ∈ B, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
        have hu : A ∪ B = Finset.univ := by
          ext i
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (eq_or_ne (tileZ (x i)) z₁)
        rw [← hu, Finset.sum_union hAB_disj]
      have hleA : (∑ i ∈ A, ∑ j ∈ B, ‖x i - x j‖ ^ 2) ≤
          ∑ i ∈ A, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hiA ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ ↦ sq_nonneg _
        intro j hjB
        exact Finset.mem_erase.mpr
          ⟨fun hji ↦ Finset.disjoint_left.mp hAB_disj (hji ▸ hiA) hjB, Finset.mem_univ j⟩
      have hleB : (∑ i ∈ B, ∑ j ∈ A, ‖x i - x j‖ ^ 2) ≤
          ∑ i ∈ B, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hiB ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ ↦ sq_nonneg _
        intro j hjA
        exact Finset.mem_erase.mpr
          ⟨fun hji ↦ Finset.disjoint_left.mp hAB_disj hjA (hji ▸ hiB), Finset.mem_univ j⟩
      linarith
    have hprod_ge : (L : ℝ) - 1 ≤ (A.card : ℝ) * (B.card : ℝ) := by
      have hAB_real : (A.card : ℝ) + (B.card : ℝ) = (L : ℝ) := by exact_mod_cast hAB_card
      have ha1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA_ne.card_pos
      have hb1 : (1 : ℝ) ≤ B.card := by exact_mod_cast hB_ne.card_pos
      nlinarith
    have hfinal : 4 * ((L : ℝ) - 1) / (L : ℝ) ^ 2 * W ^ 2 ≤
        (2 * (L : ℝ) ^ 2)⁻¹ * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
      have hstep1 : 2 * ((L : ℝ) - 1) * (2 * W) ^ 2 ≤
          2 * (A.card : ℝ) * (B.card : ℝ) * (2 * W) ^ 2 := by
        nlinarith [sq_nonneg (2 * W)]
      have hstep2 : (2 * (L : ℝ) ^ 2)⁻¹ * (2 * ((L : ℝ) - 1) * (2 * W) ^ 2) ≤
          (2 * (L : ℝ) ^ 2)⁻¹ * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hstep1.trans hsum_lower) (by positivity)
      have hid : (2 * (L : ℝ) ^ 2)⁻¹ * (2 * ((L : ℝ) - 1) * (2 * W) ^ 2) =
          4 * ((L : ℝ) - 1) / (L : ℝ) ^ 2 * W ^ 2 := by
        field_simp [hL_rpos.ne']
        ring
      exact hid ▸ hstep2
    exact hsep.trans hfinal

end PackingPreservation

/-! ### 5. Erratum Disproof for Un-Doubled Shift Lattice (`unbdd.tex` line 7) -/

section UndoubledShiftErratum

/-- **Erratum Disproof (`unbdd.tex` line 7)**:
Using the literal un-doubled period $n^2 + n^{3/5}$ (without the factor of $2$) on the cube
$[-n^2, n^2]^n$ ($n \ge 2$), distinct shifts $z_1 \ne z_2$ can overlap: in fact, there exist
$u_1, u_2 \in [-n^2, n^2]^n$ and $z_1 \ne z_2 \in \mathbb{Z}^n$ such that
$u_1 + (n^2 + n^{3/5}) z_1 = u_2 + (n^2 + n^{3/5}) z_2$ (hence distance $0 < 2 n^{3/5}$),
refuting the cross-tile separation claim on `unbdd.tex` line 23 for the literal formula on
`unbdd.tex` line 7. -/
theorem exists_overlap_undoubled_tiling_shift {n : ℕ} (hn : 2 ≤ n) :
    let K : ℝ := (n : ℝ) ^ 2
    let W : ℝ := (n : ℝ) ^ (3 / 5 : ℝ)
    let shift : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun z ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ (K + W) * (z j : ℝ))
    ∃ u₁ ∈ scaledCube n K, ∃ u₂ ∈ scaledCube n K, ∃ z₁ z₂ : Fin n → ℤ,
      z₁ ≠ z₂ ∧
        u₁ + shift z₁ = u₂ + shift z₂ ∧
        ‖(u₁ + shift z₁) - (u₂ + shift z₂)‖ < 2 * W := by
  intro K W shift
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hW_pos : 0 < W := Real.rpow_pos_of_pos hn_pos _
  have hW_lt_K : W < K := by
    have h1 : (n : ℝ) ^ (3 / 5 : ℝ) < (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    simpa [W, K, Real.rpow_two] using h1
  let j₀ : Fin n := ⟨0, by omega⟩
  let u₁ : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ if j = j₀ then (K + W) / 2 else 0)
  let u₂ : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ if j = j₀ then -((K + W) / 2) else 0)
  let z₁ : Fin n → ℤ := fun _ ↦ 0
  let z₂ : Fin n → ℤ := fun j ↦ if j = j₀ then 1 else 0
  have hu₁ : u₁ ∈ scaledCube n K := by
    rw [mem_scaledCube]
    intro j
    by_cases hj : j = j₀
    · simp only [u₁, mem_Icc, PiLp.continuousLinearEquiv_symm_apply,
        PiLp.toLp_apply, hj, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [u₁, mem_Icc, PiLp.continuousLinearEquiv_symm_apply,
        PiLp.toLp_apply, hj, ↓reduceIte]
      exact ⟨by nlinarith, by nlinarith⟩
  have hu₂ : u₂ ∈ scaledCube n K := by
    rw [mem_scaledCube]
    intro j
    by_cases hj : j = j₀
    · simp only [u₂, mem_Icc, PiLp.continuousLinearEquiv_symm_apply,
        PiLp.toLp_apply, hj, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [u₂, mem_Icc, PiLp.continuousLinearEquiv_symm_apply,
        PiLp.toLp_apply, hj, ↓reduceIte]
      exact ⟨by nlinarith, by nlinarith⟩
  have hz : z₁ ≠ z₂ := by
    intro h
    have h0 := congrFun h j₀
    simp [z₁, z₂] at h0
  have heq : u₁ + shift z₁ = u₂ + shift z₂ := by
    ext j
    by_cases hj : j = j₀ <;> simp [u₁, u₂, shift, z₁, z₂, hj]; ring
  refine ⟨u₁, hu₁, u₂, hu₂, z₁, z₂, hz, heq, ?_⟩
  rw [heq, sub_self, norm_zero]
  linarith

end UndoubledShiftErratum

end Papers.arxiv_2211_04407
