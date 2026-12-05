module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2211_02446.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discretization and Symmetrization Reductions for Coherent Predictions

This module establishes the finite-value discretization approximation and the product-space
symmetrization reduction for Stanisław Cichomski and Adam Osękowski,
*"Contradictory predictions with multiple agents"* (`arXiv:2211.02446v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».exists_boundedCardCoherent_approx`: uniform `1 / m` almost-everywhere
  approximation of any coherent `n`-tuple by a bounded-cardinality coherent `n`-tuple in
  `\mathcal{C}(n, m)`.
- `Papers.«arxiv-2211.02446».boundedCardProbSup_le_contradictoryProbSup`,
  `Papers.«arxiv-2211.02446».contradictoryProbSup_le_of_boundedCardProbSup`,
  `Papers.«arxiv-2211.02446».prop_discr`: discretization reduction identifying
  `contradictoryProbSup n δ` with the bounded-cardinality supremum `boundedCardProbSup n δ`.
- `Papers.«arxiv-2211.02446».lemma_lemat`,
  `Papers.«arxiv-2211.02446».measureReal_inter_compl_of_ae_condExp`: conditional probability
  complement identity on level sets of conditional expectations.
- `Papers.«arxiv-2211.02446».symmMeasure`, `Papers.«arxiv-2211.02446».symmVar`,
  `Papers.«arxiv-2211.02446».symmEvent`, `Papers.«arxiv-2211.02446».symmSigma`: symmetrization
  construction on `Ω × Bool`.
- `Papers.«arxiv-2211.02446».prop_symm_i`, `Papers.«arxiv-2211.02446».prop_symm_ii`,
  `Papers.«arxiv-2211.02446».prop_symm_iii`, `Papers.«arxiv-2211.02446».prop_symm_iv`,
  `Papers.«arxiv-2211.02446».isSymmCoherent_symm`, `Papers.«arxiv-2211.02446».cor_reduction`:
  symmetrization identities and reduction to `\mathcal{C}'(n, m)`.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`), Section 2:
  - Proposition 2.1 (`\label{DISCR}`, `\eqref{EqNM}`): `exists_boundedCardCoherent_approx`,
    `boundedCardProbSup_le_contradictoryProbSup`,
    `contradictoryProbSup_le_of_boundedCardProbSup`, `prop_discr`.
  - Lemma 2.2 (`\label{lemat}`): `lemma_lemat`, `measureReal_inter_compl_of_ae_condExp`.
  - Proposition 2.3 (`\label{SYM7}`): `symmMeasure`, `symmVar`, `symmEvent`, `symmSigma`,
    `prop_symm_i`, `prop_symm_ii`, `prop_symm_iii`, `prop_symm_iv`, `isSymmCoherent_symm`.
  - Corollary 2.4 (`\label{reduction}`, `\eqref{red-iden}`): `cor_reduction`.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Finite-Value Discretization of Coherent Tuples -/

section Discretization

private noncomputable def quantBin (m : ℕ) (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨min (Nat.floor (x * m)) (m - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm zero_lt_one)⟩

private lemma quantBin_le_and_le {m : ℕ} (hm : 0 < m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((quantBin m hm x : ℕ) : ℝ) / m ≤ x ∧
      x ≤ (((quantBin m hm x : ℕ) : ℝ) + 1) / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hxm0 : 0 ≤ x * m := mul_nonneg hx0 hm_pos.le
  change ((min (Nat.floor (x * m)) (m - 1) : ℕ) : ℝ) / m ≤ x ∧
    x ≤ (((min (Nat.floor (x * m)) (m - 1) : ℕ) : ℝ) + 1) / m
  rcases le_or_gt (Nat.floor (x * m)) (m - 1) with hle | hgt
  · rw [min_eq_left hle, div_le_iff₀ hm_pos, le_div_iff₀ hm_pos]
    exact ⟨Nat.floor_le hxm0, (Nat.lt_floor_add_one (x * m)).le⟩
  · have hm_le : m ≤ Nat.floor (x * m) := by omega
    rw [min_eq_right (le_of_lt hgt)]
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm
      exact_mod_cast hsucc
    rw [hm_sub, div_self hm_pos.ne', div_le_iff₀ hm_pos]
    refine ⟨?_, hx1⟩
    have hcast : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
    exact hcast.trans ((Nat.le_floor_iff hxm0).mp hm_le)

private lemma measurable_quantBin {Ω : Type*} {m₀ : MeasurableSpace Ω} (m : ℕ) (hm : 0 < m)
    {f : Ω → ℝ} (hf : Measurable[m₀] f) :
    @Measurable Ω (Fin m) m₀ ⊤ (fun ω ↦ quantBin m hm (f ω)) := by
  classical
  have hsing : ∀ k : Fin m, MeasurableSet[m₀] ((fun ω ↦ quantBin m hm (f ω)) ⁻¹' {k}) := by
    intro k
    have hg : Measurable[m₀] (fun ω ↦ f ω * (m : ℝ)) := hf.mul_const (m : ℝ)
    by_cases hk0 : k.val = 0
    · by_cases hm1 : m = 1
      · have huniv : (fun ω ↦ quantBin m hm (f ω)) ⁻¹' {k} = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
          exact Fin.ext (by simp [quantBin, hk0, hm1])
        rw [huniv]
        exact MeasurableSet.univ
      · have hlt : (fun ω ↦ quantBin m hm (f ω)) ⁻¹' {k} =
            (fun ω ↦ f ω * (m : ℝ)) ⁻¹' Set.Iio (1 : ℝ) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, quantBin, hk0,
            Set.mem_Iio]
          have hm_sub : 0 < m - 1 := by omega
          have hmin0 : min (Nat.floor (f ω * m)) (m - 1) = 0 ↔ Nat.floor (f ω * m) = 0 := by
            rcases le_total (Nat.floor (f ω * m)) (m - 1) with h | h
            · simp [min_eq_left h]
            · rw [min_eq_right h]
              constructor <;> intro h0 <;> omega
          rw [hmin0, Nat.floor_eq_zero]
        rw [hlt]
        exact hg measurableSet_Iio
    · by_cases hktop : k.val = m - 1
      · have hle : (fun ω ↦ quantBin m hm (f ω)) ⁻¹' {k} =
            (fun ω ↦ f ω * (m : ℝ)) ⁻¹' Set.Ici ((m - 1 : ℕ) : ℝ) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, quantBin, hktop,
            Set.mem_Ici]
          constructor
          · intro h
            have hpos : 0 ≤ f ω * (m : ℝ) := by
              by_contra hneg
              push Not at hneg
              rw [Nat.floor_of_nonpos hneg.le] at h
              have : 0 < k.val := Nat.pos_of_ne_zero hk0
              omega
            have hmin : min (Nat.floor (f ω * (m : ℝ))) (m - 1) ≤ Nat.floor (f ω * (m : ℝ)) :=
              min_le_left _ _
            have hm1 : m - 1 ≤ Nat.floor (f ω * (m : ℝ)) := by omega
            exact (Nat.le_floor_iff hpos).mp hm1
          · intro h
            rw [min_eq_right ((Nat.le_floor_iff ((Nat.cast_nonneg (m - 1)).trans h)).mpr h)]
        rw [hle]
        exact hg measurableSet_Ici
      · have hk_lt : k.val < m - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) hktop
        have hinter : (fun ω ↦ quantBin m hm (f ω)) ⁻¹' {k} =
            (fun ω ↦ f ω * (m : ℝ)) ⁻¹' Set.Ici ((k.val : ℕ) : ℝ) ∩
              (fun ω ↦ f ω * (m : ℝ)) ⁻¹' Set.Iio (((k.val : ℕ) : ℝ) + 1) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, quantBin,
            Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio]
          have hmin : min (Nat.floor (f ω * m)) (m - 1) = k.val ↔ Nat.floor (f ω * m) = k.val := by
            constructor
            · intro h
              rcases le_or_gt (Nat.floor (f ω * m)) (m - 1) with h1 | h2
              · rwa [min_eq_left h1] at h
              · rw [min_eq_right h2.le] at h
                exact absurd h.symm hktop
            · intro h
              rw [h, min_eq_left hk_lt.le]
          rw [hmin]
          constructor
          · intro h
            have hpos : 0 ≤ f ω * (m : ℝ) := by
              by_contra hneg
              push Not at hneg
              rw [Nat.floor_of_nonpos hneg.le] at h
              exact hk0 h.symm
            exact (Nat.floor_eq_iff hpos).mp h
          · rintro ⟨h1, h2⟩
            exact (Nat.floor_eq_iff ((Nat.cast_nonneg k.val).trans h1)).mpr ⟨h1, h2⟩
        rw [hinter]
        exact (hg measurableSet_Ici).inter (hg measurableSet_Iio)
  intro s _
  have hset : (fun ω ↦ quantBin m hm (f ω)) ⁻¹' s =
      ⋃ k ∈ Finset.univ.filter (· ∈ s), (fun ω ↦ quantBin m hm (f ω)) ⁻¹' {k} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨k, hk, h⟩ ↦ h ▸ hk⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ hsing k

/-- Any coherent `n`-tuple on a probability space can be approximated within `1 / m` almost
everywhere by a bounded-cardinality coherent `n`-tuple taking at most `m` values per coordinate. -/
theorem exists_boundedCardCoherent_approx {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : IsCoherent P X)
    (m : ℕ) (hm : 0 < m) :
    ∃ Y : Fin n → Ω → ℝ, IsBoundedCardCoherent P m Y ∧
      ∀ j, ∀ᵐ ω ∂P, |X j ω - Y j ω| ≤ 1 / (m : ℝ) := by
  classical
  obtain ⟨G, A, hW⟩ := hX
  obtain ⟨_, hGm, hAm, hXeq⟩ := hW
  let Z : Fin n → Ω → ℝ := fun j ↦ P[A.indicator (fun _ ↦ (1 : ℝ)) | G j]
  let bin : Fin n → Ω → Fin m := fun j ω ↦ quantBin m hm (Z j ω)
  have hbin : ∀ j, @Measurable Ω (Fin m) (G j) ⊤ (bin j) :=
    fun j ↦ measurable_quantBin m hm stronglyMeasurable_condExp.measurable
  let G' : Fin n → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap (bin j) ⊤
  have hG'G : ∀ j, G' j ≤ G j := fun j ↦ (hbin j).comap_le
  have hG'm : ∀ j, G' j ≤ mΩ := fun j ↦ (hG'G j).trans (hGm j)
  let B : Fin n → Fin m → Set Ω := fun j k ↦ bin j ⁻¹' {k}
  have hBm' : ∀ j k, MeasurableSet[G' j] (B j k) :=
    fun j k ↦ MeasurableSpace.measurableSet_comap.mpr ⟨{k}, trivial, rfl⟩
  have hBmG : ∀ j k, MeasurableSet[G j] (B j k) := fun j k ↦ hG'G j _ (hBm' j k)
  have hBm : ∀ j k, MeasurableSet (B j k) := fun j k ↦ hGm j _ (hBmG j k)
  let c : Fin n → Fin m → ℝ :=
    fun j k ↦ if P (B j k) = 0 then 0 else P.real (A ∩ B j k) / P.real (B j k)
  let Y : Fin n → Ω → ℝ := fun j ω ↦ c j (bin j ω)
  have hc01 : ∀ j k, c j k ∈ Set.Icc (0 : ℝ) 1 := by
    intro j k
    dsimp [c]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < P.real (B j k) := ENNReal.toReal_pos h0 (measure_ne_top P _)
      refine ⟨div_nonneg measureReal_nonneg hpos.le, (div_le_one hpos).mpr ?_⟩
      exact measureReal_mono Set.inter_subset_right
  have hYm' : ∀ j, Measurable[G' j] (Y j) := by
    intro j s _
    exact MeasurableSpace.measurableSet_comap.mpr ⟨c j ⁻¹' s, trivial, rfl⟩
  have hYm : ∀ j, Measurable (Y j) := fun j ↦ (hYm' j).mono (hG'm j) le_rfl
  have hYint : ∀ j, Integrable (Y j) P := by
    intro j
    refine Integrable.of_bound (hYm j).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    have hmem := hc01 j (bin j ω)
    rw [Real.norm_of_nonneg hmem.1]
    exact hmem.2
  have hYcond : ∀ j, Y j =ᵐ[P] P[A.indicator (fun _ ↦ (1 : ℝ)) | G' j] := by
    intro j
    refine ae_eq_condExp_of_forall_setIntegral_eq (hG'm j)
      ((integrable_const (1 : ℝ)).indicator hAm)
      (fun s _ _ ↦ (hYint j).integrableOn) (fun s hs _ ↦ ?_)
      (hYm' j).stronglyMeasurable.aestronglyMeasurable
    obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    let F : Finset (Fin m) := Finset.univ.filter (· ∈ t)
    have hpre : bin j ⁻¹' t = ⋃ k ∈ F, B j k := by
      ext ω
      simp [F, B]
    have hdisj : Set.PairwiseDisjoint (↑F : Set (Fin m)) (B j) := by
      intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    rw [hpre, integral_biUnion_finset F (fun k _ ↦ hBm j k) hdisj
        (fun k _ ↦ (hYint j).integrableOn),
      integral_biUnion_finset F (fun k _ ↦ hBm j k) hdisj
        (fun k _ ↦ ((integrable_const (1 : ℝ)).indicator hAm).integrableOn)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hY_eq : ∫ ω in B j k, Y j ω ∂P = P.real (B j k) * c j k := by
      have hcongr : ∫ ω in B j k, Y j ω ∂P = ∫ _ in B j k, c j k ∂P :=
        setIntegral_congr_fun (hBm j k) fun ω hω ↦ by
          dsimp [Y]
          rw [show bin j ω = k from hω]
      rw [hcongr, setIntegral_const, smul_eq_mul]
    have hA_eq : ∫ ω in B j k, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (A ∩ B j k) := by
      rw [setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    rw [hY_eq, hA_eq]
    dsimp [c]
    split_ifs with h0
    · have h0_inter : P (A ∩ B j k) = 0 :=
        le_antisymm ((measure_mono Set.inter_subset_right).trans h0.le) bot_le
      simp [measureReal_def, h0, h0_inter]
    · have hpos : 0 < P.real (B j k) := ENNReal.toReal_pos h0 (measure_ne_top P _)
      exact mul_div_cancel₀ _ hpos.ne'
  refine ⟨Y, ⟨⟨G', A, hYm, hG'm, hAm, hYcond⟩, fun j ↦ ⟨Finset.univ.image (c j),
    Finset.card_image_le.trans_eq (Finset.card_fin m),
    fun ω ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩, fun j ↦ ?_⟩
  have hZ0 : 0 ≤ᵐ[P] Z j :=
    condExp_nonneg (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hZ1 : Z j ≤ᵐ[P] 1 := by
    have hle : A.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
      ae_of_all P fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
    have hmono : Z j ≤ᵐ[P] P[fun _ ↦ (1 : ℝ) | G j] :=
      condExp_mono ((integrable_const (1 : ℝ)).indicator hAm) (integrable_const 1) hle
    have hconst : P[fun _ : Ω ↦ (1 : ℝ) | G j] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      rw [condExp_const (hGm j) (1 : ℝ)]
    exact hmono.trans hconst.le
  have hPosBin : ∀ᵐ ω ∂P, P (B j (bin j ω)) ≠ 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ k : Fin m, P (B j k) = 0 → ω ∉ B j k := by
      rw [ae_all_iff]
      intro k
      by_cases h0 : P (B j k) = 0
      · have hnull : P {ω | ¬ ω ∉ B j k} = 0 := by simpa using h0
        filter_upwards [ae_iff.mpr hnull] with ω hω _
        exact hω
      · exact ae_of_all P fun _ hk0 ↦ absurd hk0 h0
    filter_upwards [hall] with ω hω h0
    exact hω (bin j ω) h0 rfl
  filter_upwards [hXeq j, hZ0, hZ1, hPosBin] with ω hXZ h0 h1 hpos_bin
  set k := bin j ω
  obtain ⟨hk_lo, hk_hi⟩ := quantBin_le_and_le hm h0 h1
  have hpos_real : 0 < P.real (B j k) := ENNReal.toReal_pos hpos_bin (measure_ne_top P _)
  have hae_B : ∀ᵐ ω' ∂P.restrict (B j k),
      ((k : ℝ) / m ≤ Z j ω') ∧ (Z j ω' ≤ ((k : ℝ) + 1) / m) := by
    have hmem_B : ∀ᵐ ω' ∂P.restrict (B j k), ω' ∈ B j k := ae_restrict_mem (hBm j k)
    filter_upwards [ae_restrict_of_ae hZ0, ae_restrict_of_ae hZ1, hmem_B] with ω' h0' h1' hω'
    have hbin_eq : bin j ω' = k := hω'
    have hq := quantBin_le_and_le hm h0' h1'
    change ((bin j ω' : ℕ) : ℝ) / m ≤ Z j ω' ∧ Z j ω' ≤ (((bin j ω' : ℕ) : ℝ) + 1) / m at hq
    rwa [hbin_eq] at hq
  have hint_Z : ∫ ω' in B j k, Z j ω' ∂P = P.real (A ∩ B j k) := by
    rw [setIntegral_condExp (hGm j) ((integrable_const (1 : ℝ)).indicator hAm) (hBmG j k),
      setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have hlo_int : ((k : ℝ) / m) * P.real (B j k) ≤ P.real (A ∩ B j k) := by
    rw [← hint_Z, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono_ae integrableOn_const integrable_condExp.integrableOn
      (hae_B.mono fun _ h ↦ h.1)
  have hhi_int : P.real (A ∩ B j k) ≤ (((k : ℝ) + 1) / m) * P.real (B j k) := by
    rw [← hint_Z, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono_ae integrable_condExp.integrableOn integrableOn_const
      (hae_B.mono fun _ h ↦ h.2)
  have hc_lo : (k : ℝ) / m ≤ c j k := by
    dsimp [c]
    rw [ite_eq_right hpos_bin]
    exact (le_div_iff₀ hpos_real).mpr hlo_int
  have hc_hi : c j k ≤ ((k : ℝ) + 1) / m := by
    dsimp [c]
    rw [ite_eq_right hpos_bin]
    exact (div_le_iff₀ hpos_real).mpr hhi_int
  have hXZ_eq : X j ω = Z j ω := hXZ
  have hY_eq : Y j ω = c j k := rfl
  rw [hXZ_eq, hY_eq, abs_sub_le_iff]
  have hstep : (((k : ℝ) + 1) / m) - ((k : ℝ) / m) = 1 / (m : ℝ) := by ring
  constructor <;> linarith

/-- The bounded-cardinality coherent supremum is at most the unrestricted coherent supremum. -/
theorem boundedCardProbSup_le_contradictoryProbSup (n : ℕ) (δ : ℝ) :
    boundedCardProbSup n δ ≤ contradictoryProbSup n δ := by
  rw [boundedCardProbSup_def, contradictoryProbSup_def]
  refine csSup_le_csSup (contradictoryProbSup_bddAbove n δ) (boundedCardProbSup_nonempty n δ) ?_
  rintro r ⟨Ω, mΩ, P, hprob, m, _, X, hbc, rfl⟩
  exact ⟨Ω, mΩ, P, hprob, X, hbc.isCoherent, rfl⟩

private lemma prob_maxDiff_le_boundedCardProbSup {Ω : Type} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} (hX : IsCoherent P X) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | δ ≤ maxDiff X ω} ≤ boundedCardProbSup n (δ - ε) := by
  obtain ⟨m, hm_ge⟩ := exists_nat_gt (2 / ε)
  have hm : 0 < m := by
    have hpos : (0 : ℝ) < 2 / ε := div_pos two_pos hε
    exact Nat.cast_pos.mp (hpos.trans hm_ge)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m : 2 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact ((div_lt_iff₀ hε).mp hm_ge).le
  obtain ⟨Y, hYbc, hXY⟩ := exists_boundedCardCoherent_approx P hX m hm
  have hall : ∀ᵐ ω ∂P, ∀ j, |X j ω - Y j ω| ≤ 1 / (m : ℝ) := ae_all_iff.mpr hXY
  have hae_sub : ({ω | δ ≤ maxDiff X ω} : Set Ω) ≤ᵐ[P] {ω | δ - ε ≤ maxDiff Y ω} := by
    filter_upwards [hall] with ω hω hδX
    obtain ⟨i, j, hij, hijX⟩ := (le_maxDiff_iff hn X ω δ).mp hδX
    refine (le_maxDiff_iff hn Y ω (δ - ε)).mpr ⟨i, j, hij, ?_⟩
    have h1 := hω i
    have h2 := hω j
    have htri : |X i ω - X j ω| ≤ |X i ω - Y i ω| + |Y i ω - Y j ω| + |X j ω - Y j ω| := by
      calc |X i ω - X j ω|
          = |(X i ω - Y i ω) + (Y i ω - X j ω)| := by ring_nf
        _ ≤ |X i ω - Y i ω| + |Y i ω - X j ω| := abs_add_le _ _
        _ = |X i ω - Y i ω| + |(Y i ω - Y j ω) + (Y j ω - X j ω)| := by ring_nf
        _ ≤ |X i ω - Y i ω| + (|Y i ω - Y j ω| + |Y j ω - X j ω|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ = |X i ω - Y i ω| + |Y i ω - Y j ω| + |X j ω - Y j ω| := by
            rw [abs_sub_comm (Y j ω) (X j ω)]; ring
    have h12 : (1 / (m : ℝ)) + (1 / (m : ℝ)) = 2 / (m : ℝ) := by ring
    linarith
  have hmeas_le : P {ω | δ ≤ maxDiff X ω} ≤ P {ω | δ - ε ≤ maxDiff Y ω} :=
    measure_mono_ae hae_sub
  have hreal_le : P.real {ω | δ ≤ maxDiff X ω} ≤ P.real {ω | δ - ε ≤ maxDiff Y ω} :=
    ENNReal.toReal_mono (measure_ne_top P _) hmeas_le
  refine hreal_le.trans (le_csSup (boundedCardProbSup_bddAbove n (δ - ε)) ?_)
  exact ⟨Ω, mΩ, P, inferInstance, m, hm, Y, hYbc, rfl⟩

/-- If every shifted bounded-cardinality supremum `boundedCardProbSup n (δ - ε)` for
`ε ∈ (0, δ - 1 / 2)` is at most `M`, then `contradictoryProbSup n δ ≤ M`. -/
theorem contradictoryProbSup_le_of_boundedCardProbSup {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) {M : ℝ}
    (hM : ∀ ε ∈ Set.Ioo (0 : ℝ) (δ - 1 / 2), boundedCardProbSup n (δ - ε) ≤ M) :
    contradictoryProbSup n δ ≤ M := by
  rcases lt_or_eq_of_le hδ2 with hlt | rfl
  · let ε : ℝ := min ((δ - 1 / 2) / 2) (1 - δ)
    have hε0 : 0 < ε := lt_min (by linarith) (sub_pos.mpr hlt)
    have hε_mem : ε ∈ Set.Ioo (0 : ℝ) (δ - 1 / 2) :=
      ⟨hε0, (min_le_left _ _).trans_lt (by linarith)⟩
    refine (csSup_le (contradictoryProbSup_nonempty n δ) ?_).trans (hM ε hε_mem)
    rintro r ⟨Ω, mΩ, P, hprob, X, hX, rfl⟩
    exact prob_maxDiff_le_boundedCardProbSup P hn hX δ hε0
  · have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
    have hε_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 - 1 / 2) := ⟨hε0, by norm_num⟩
    refine (csSup_le (contradictoryProbSup_nonempty n 1) ?_).trans (hM (1 / 4) hε_mem)
    rintro r ⟨Ω, mΩ, P, hprob, X, hX, rfl⟩
    exact prob_maxDiff_le_boundedCardProbSup P hn hX 1 hε0

/-- Discretization reduction: to evaluate `contradictoryProbSup n δ` for `δ ∈ (1 / 2, 1]` and
`n ≥ 2`, it suffices to evaluate the bounded-cardinality supremum `boundedCardProbSup n δ` on
`δ ∈ (1 / 2, 1]`. -/
theorem prop_discr {n : ℕ} (hn : 2 ≤ n)
    (hNM : ∀ δ ∈ Set.Ioc (1 / 2 : ℝ) 1,
      boundedCardProbSup n δ = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1) :
    ∀ δ ∈ Set.Ioc (1 / 2 : ℝ) 1,
      contradictoryProbSup n δ = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 := by
  intro δ hδ
  have hδ1 : 1 / 2 < δ := hδ.1
  have hδ2 : δ ≤ 1 := hδ.2
  refine le_antisymm ?_ ?_
  · let f : ℝ → ℝ := fun t ↦ min ((n : ℝ) * (1 - t) / (2 - t)) 1
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hcont : ContinuousAt f δ := by
      have hne : (2 : ℝ) - δ ≠ 0 := by linarith
      exact (((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.div
        (continuous_const.sub continuous_id).continuousAt hne).min continuousAt_const)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨r, hr0, hr⟩ := hcont η hη
    let ε : ℝ := min (r / 2) ((δ - 1 / 2) / 2)
    have hε0 : 0 < ε := lt_min (by positivity) (by linarith)
    have hε_lt : ε < δ - 1 / 2 := (min_le_right _ _).trans_lt (by linarith)
    have hε_r : dist (δ - ε) δ < r := by
      rw [Real.dist_eq, show (δ - ε) - δ = -ε by ring, abs_neg, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hδ_sub : δ - ε ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine csSup_le (contradictoryProbSup_nonempty n δ) ?_
    rintro s ⟨Ω, mΩ, P, hprob, X, hX, rfl⟩
    have h1 := prob_maxDiff_le_boundedCardProbSup P hn hX δ hε0
    rw [hNM (δ - ε) hδ_sub] at h1
    have h2 : f (δ - ε) ≤ f δ + η := by
      have hdist := hr hε_r
      rw [Real.dist_eq] at hdist
      linarith [le_abs_self (f (δ - ε) - f δ)]
    exact h1.trans h2
  · rw [← hNM δ hδ]
    exact boundedCardProbSup_le_contradictoryProbSup n δ

end Discretization

/-! ### Conditional Expectation Level-Set Complement Identity -/

section CondExpLevel

/-- On a finite measure space, if `X` agrees almost surely with the conditional expectation of
`A.indicator 1` given a sub-`σ`-algebra `m₀ ≤ mΩ`, then for every nonzero real `y`,
`P.real ({X = y} ∩ Aᶜ) = P.real ({X = y} ∩ A) * ((1 - y) / y)`. -/
lemma measureReal_inter_compl_of_ae_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    {A : Set Ω} (hA : @MeasurableSet Ω mΩ A) {X : Ω → ℝ}
    (hX : X =ᵐ[P] P[A.indicator (fun _ ↦ (1 : ℝ)) | m₀]) {y : ℝ} (hy : y ≠ 0) :
    P.real ({ω | X ω = y} ∩ Aᶜ) = P.real ({ω | X ω = y} ∩ A) * ((1 - y) / y) := by
  let Z : Ω → ℝ := P[A.indicator (fun _ ↦ (1 : ℝ)) | m₀]
  let E : Set Ω := {ω | Z ω = y}
  have hEm₀ : MeasurableSet[m₀] E :=
    stronglyMeasurable_condExp.measurable (MeasurableSet.singleton y)
  have hEm : @MeasurableSet Ω mΩ E := hm₀ E hEm₀
  have hcongr_compl : P.real ({ω | X ω = y} ∩ Aᶜ) = P.real (E ∩ Aᶜ) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [hX] with ω hω
    change (X ω = y ∧ ω ∉ A) ↔ (Z ω = y ∧ ω ∉ A)
    rw [hω]
  have hcongr_inter : P.real ({ω | X ω = y} ∩ A) = P.real (E ∩ A) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [hX] with ω hω
    change (X ω = y ∧ ω ∈ A) ↔ (Z ω = y ∧ ω ∈ A)
    rw [hω]
  rw [hcongr_compl, hcongr_inter]
  have hint1 : ∫ ω in E, Z ω ∂P = P.real E * y := by
    have hcongr : ∫ ω in E, Z ω ∂P = ∫ _ in E, y ∂P :=
      setIntegral_congr_fun (mX := mΩ) hEm fun ω hω ↦ hω
    rw [hcongr, setIntegral_const, smul_eq_mul]
  have hint2 : ∫ ω in E, Z ω ∂P = P.real (E ∩ A) := by
    rw [setIntegral_condExp hm₀ ((integrable_const (1 : ℝ)).indicator hA) hEm₀,
      setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hsplit : P.real (E ∩ A) + P.real (E ∩ Aᶜ) = P.real E := by
    have hmeas := measure_inter_add_sdiff (μ := P) E hA
    rw [Set.sdiff_eq] at hmeas
    rw [measureReal_def, measureReal_def, measureReal_def, ← hmeas,
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
  have hprod : (P.real (E ∩ A) + P.real (E ∩ Aᶜ)) * y = P.real (E ∩ A) := by
    rw [hsplit, ← hint1, hint2]
  field_simp
  linarith

private lemma measurableSet_generateFrom_partition {Ω : Type*}
    {m : ℕ} {G : Fin m → Set Ω} (hGd : Pairwise (Disjoint on G))
    (hGu : (⋃ k, G k) = Set.univ) {S : Set Ω}
    (hS : MeasurableSet[MeasurableSpace.generateFrom (Set.range G)] S) :
    ∃ F : Finset (Fin m), S = ⋃ k ∈ F, G k := by
  classical
  induction S, hS using MeasurableSpace.generateFrom_induction with
  | hC s hs =>
      obtain ⟨k, rfl⟩ := hs
      exact ⟨{k}, by ext ω; simp⟩
  | empty =>
      exact ⟨∅, by ext ω; simp⟩
  | compl s _ ih =>
      obtain ⟨F, rfl⟩ := ih
      refine ⟨Finset.univ \ F, ?_⟩
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro h
        have huniv : ω ∈ ⋃ k, G k := hGu.symm ▸ Set.mem_univ ω
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp huniv
        exact ⟨k, fun hkF ↦ h ⟨k, hkF, hk⟩, hk⟩
      · rintro ⟨k, hkF, hk⟩ ⟨k', hk'F, hk'⟩
        by_cases heq : k = k'
        · exact hkF (heq ▸ hk'F)
        · exact Set.disjoint_left.mp (hGd heq) hk hk'
  | iUnion f _ ih =>
      choose F hF using ih
      refine ⟨Finset.univ.filter (fun k ↦ ∃ n, k ∈ F n), ?_⟩
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨n, hω⟩
        rw [hF n] at hω
        obtain ⟨k, hkF, hk⟩ := Set.mem_iUnion₂.mp hω
        exact ⟨k, ⟨n, hkF⟩, hk⟩
      · rintro ⟨k, ⟨n, hkF⟩, hk⟩
        refine ⟨n, ?_⟩
        rw [hF n]
        exact Set.mem_iUnion₂.mpr ⟨k, hkF, hk⟩

/-- Conditional probability complement identity on positive-measure level sets of the conditional
expectation given a finite measurable partition. -/
lemma lemma_lemat {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (G : Fin m → Set Ω)
    (hGm : ∀ k, MeasurableSet (G k))
    (hGd : Pairwise (Disjoint on G)) (hGu : (⋃ k, G k) = Set.univ)
    {A : Set Ω} (hA : MeasurableSet A)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hpos : 0 < P {ω | P[A.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.generateFrom (Set.range G)] ω = y}) :
    P.real ({ω | P[A.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.generateFrom (Set.range G)] ω = y} ∩ Aᶜ) =
      P.real ({ω | P[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.generateFrom (Set.range G)] ω = y} ∩ A) * ((1 - y) / y) := by
  let m₀ := MeasurableSpace.generateFrom (Set.range G)
  let Y : Ω → ℝ := P[A.indicator (fun _ ↦ (1 : ℝ)) | m₀]
  let E : Set Ω := {ω | Y ω = y}
  change P.real (E ∩ Aᶜ) = P.real (E ∩ A) * ((1 - y) / y)
  have hm₀ : m₀ ≤ mΩ := MeasurableSpace.generateFrom_le fun s ⟨k, hk⟩ ↦ hk ▸ hGm k
  have hEm₀ : MeasurableSet[m₀] E :=
    stronglyMeasurable_condExp.measurable (MeasurableSet.singleton y)
  obtain ⟨F, hEF⟩ := measurableSet_generateFrom_partition hGd hGu hEm₀
  have hEm : @MeasurableSet Ω mΩ E := hEF ▸ Finset.measurableSet_biUnion F fun k _ ↦ hGm k
  have hE_pos : 0 < P.real E := ENNReal.toReal_pos hpos.ne' (measure_ne_top P E)
  have hint1 : ∫ ω in E, Y ω ∂P = P.real E * y := by
    have hcongr : ∫ ω in E, Y ω ∂P = ∫ _ in E, y ∂P :=
      setIntegral_congr_fun (mX := mΩ) hEm fun ω hω ↦ hω
    rw [hcongr, setIntegral_const, smul_eq_mul]
  have hint2 : ∫ ω in E, Y ω ∂P = P.real (E ∩ A) := by
    rw [setIntegral_condExp hm₀ ((integrable_const (1 : ℝ)).indicator hA) hEm₀,
      setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hsplit : P.real (E ∩ A) + P.real (E ∩ Aᶜ) = P.real E := by
    have hmeas := measure_inter_add_sdiff (μ := P) E hA
    rw [Set.sdiff_eq] at hmeas
    rw [measureReal_def, measureReal_def, measureReal_def, ← hmeas,
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
  have hEA_eq : P.real (E ∩ A) = P.real E * y := hint2.symm.trans hint1
  rcases lt_or_eq_of_le hy1 with hy_lt | rfl
  · have hEAc_eq : P.real (E ∩ Aᶜ) = P.real E * (1 - y) := by linarith
    have hEAc_pos : 0 < P.real (E ∩ Aᶜ) := by
      rw [hEAc_eq]
      exact mul_pos hE_pos (sub_pos.mpr hy_lt)
    symm
    rw [← div_eq_one_iff_eq hEAc_pos.ne']
    field_simp [hy0.ne', hEAc_pos.ne']
    rw [hEA_eq, hEAc_eq]
    ring
  · have hzero : P.real (E ∩ Aᶜ) = 0 := by linarith
    rw [hzero]
    norm_num

end CondExpLevel

/-! ### Product-Space Symmetrization Construction and Identities -/

section Symmetrization

private lemma isProbabilityMeasure_boolHalf :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) where
  measure_univ := by
    simp only [add_apply, smul_apply, MeasurableSet.univ, Measure.dirac_apply',
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Symmetrized probability measure `P ⊗ (½ δ_true + ½ δ_false)` on `Ω × Bool`. -/
noncomputable def symmMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    Measure (Ω × Bool) :=
  P.prod ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)

/-- Unfolding formula for `Papers.«arxiv-2211.02446».symmMeasure`. -/
lemma symmMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    symmMeasure P =
      P.prod ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
  rfl

instance instIsProbabilityMeasureSymmMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : IsProbabilityMeasure (symmMeasure P) :=
  @Measure.prod.instIsProbabilityMeasure Ω Bool _ _ P
    ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
    inferInstance isProbabilityMeasure_boolHalf

/-- Symmetrized random variables `\widetilde{X}_i` on `Ω × Bool`, equal to `X_i(ω)` on `true`
and `1 - X_i(ω)` on `false`. -/
def symmVar {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (p : Ω × Bool) : ℝ :=
  if p.2 then X i p.1 else 1 - X i p.1

/-- Unfolding formula for `Papers.«arxiv-2211.02446».symmVar`. -/
lemma symmVar_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (p : Ω × Bool) :
    symmVar X i p = if p.2 then X i p.1 else 1 - X i p.1 :=
  rfl

@[simp]
lemma symmVar_true {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    symmVar X i (ω, true) = X i ω :=
  rfl

@[simp]
lemma symmVar_false {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    symmVar X i (ω, false) = 1 - X i ω :=
  rfl

/-- Symmetrized event `\widetilde{A} = (A × {true}) ∪ (Aᶜ × {false})` on `Ω × Bool`. -/
def symmEvent {Ω : Type*} (A : Set Ω) : Set (Ω × Bool) :=
  {p : Ω × Bool | if p.2 then p.1 ∈ A else p.1 ∉ A}

/-- Unfolding formula for `Papers.«arxiv-2211.02446».symmEvent`. -/
lemma symmEvent_def {Ω : Type*} (A : Set Ω) :
    symmEvent A = {p : Ω × Bool | if p.2 then p.1 ∈ A else p.1 ∉ A} :=
  rfl

@[simp]
lemma mk_true_mem_symmEvent {Ω : Type*} (A : Set Ω) (ω : Ω) :
    (ω, true) ∈ symmEvent A ↔ ω ∈ A :=
  Iff.rfl

@[simp]
lemma mk_false_mem_symmEvent {Ω : Type*} (A : Set Ω) (ω : Ω) :
    (ω, false) ∈ symmEvent A ↔ ω ∉ A :=
  Iff.rfl

/-- Symmetrized `σ`-algebras `\widetilde{\mathcal{G}}_i = \mathcal{G}_i \otimes \mathcal{P}(Bool)`
on `Ω × Bool`. -/
@[instance_reducible]
def symmSigma {Ω : Type*} {n : ℕ} (G : Fin n → MeasurableSpace Ω)
    (i : Fin n) : MeasurableSpace (Ω × Bool) :=
  (G i).prod ⊤

/-- Unfolding formula for `Papers.«arxiv-2211.02446».symmSigma`. -/
lemma symmSigma_def {Ω : Type*} {n : ℕ} (G : Fin n → MeasurableSpace Ω) (i : Fin n) :
    symmSigma G i = (G i).prod ⊤ :=
  rfl

private lemma measurableSet_symmEvent {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω}
    (hA : MeasurableSet A) : MeasurableSet (symmEvent A) := by
  have heq : symmEvent A = (A ×ˢ ({true} : Set Bool)) ∪ (Aᶜ ×ˢ ({false} : Set Bool)) := by
    ext ⟨ω, b⟩
    cases b <;> simp [symmEvent]
  rw [heq]
  exact (hA.prod (MeasurableSet.singleton true)).union
    (hA.compl.prod (MeasurableSet.singleton false))

private lemma symmMeasure_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set (Ω × Bool)) :
    symmMeasure P E =
      (1 / 2 : ℝ≥0∞) * P {ω | (ω, true) ∈ E} + (1 / 2 : ℝ≥0∞) * P {ω | (ω, false) ∈ E} := by
  have := isProbabilityMeasure_boolHalf
  let U : Set (Ω × Bool) := Set.univ ×ˢ ({true} : Set Bool)
  have hU : MeasurableSet U := MeasurableSet.univ.prod (MeasurableSet.singleton true)
  have h1 : E ∩ U = {ω | (ω, true) ∈ E} ×ˢ ({true} : Set Bool) := by
    ext ⟨ω, b⟩
    cases b <;> simp [U]
  have h2 : E \ U = {ω | (ω, false) ∈ E} ×ˢ ({false} : Set Bool) := by
    ext ⟨ω, b⟩
    cases b <;> simp [U]
  have hsplit := measure_inter_add_sdiff (μ := symmMeasure P) E hU
  rw [← hsplit, h1, h2, symmMeasure, Measure.prod_prod, Measure.prod_prod]
  simp [mul_comm]

private lemma symmMeasure_real_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Set (Ω × Bool)) :
    (symmMeasure P).real E =
      (1 / 2 : ℝ) * P.real {ω | (ω, true) ∈ E} + (1 / 2 : ℝ) * P.real {ω | (ω, false) ∈ E} := by
  rw [measureReal_def, symmMeasure_apply P E,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top P _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top P _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp [measureReal_def]

private lemma setIntegral_symmMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω × Bool → ℝ} (hf : Integrable f (symmMeasure P))
    {E : Set (Ω × Bool)} (hE : MeasurableSet E) :
    ∫ p in E, f p ∂(symmMeasure P) =
      (1 / 2 : ℝ) * ∫ ω in {ω | (ω, true) ∈ E}, f (ω, true) ∂P +
        (1 / 2 : ℝ) * ∫ ω in {ω | (ω, false) ∈ E}, f (ω, false) ∂P := by
  have := isProbabilityMeasure_boolHalf
  let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprod : ∫ p in E, f p ∂(symmMeasure P) =
      ∫ b : Bool, ∫ ω, E.indicator f (ω, b) ∂P ∂ν := by
    rw [← integral_indicator hE, symmMeasure]
    exact integral_prod_symm (E.indicator f) (hf.indicator hE)
  let g : Bool → ℝ := fun b ↦ ∫ ω, E.indicator f (ω, b) ∂P
  have hg_int : ∀ μ : Measure Bool, [IsFiniteMeasure μ] → Integrable g μ := by
    intro μ _
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (max ‖g true‖ ‖g false‖) (ae_of_all μ fun b ↦ ?_)
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hbool : ∫ b : Bool, g b ∂ν = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
    dsimp [ν]
    rw [integral_add_measure (hg_int _) (hg_int _),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hslice : ∀ b : Bool, g b = ∫ ω in {ω | (ω, b) ∈ E}, f (ω, b) ∂P := by
    intro b
    have hmeas_b : MeasurableSet {ω | (ω, b) ∈ E} := measurable_prodMk_right hE
    rw [← integral_indicator hmeas_b]
    congr 1
  rw [hprod, hbool, hslice true, hslice false]

private lemma isCoherentWitness_symm {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {G : Fin n → MeasurableSpace Ω}
    {A : Set Ω} (hW : IsCoherentWitness P X G A) :
    IsCoherentWitness (symmMeasure P) (symmVar X) (symmSigma G) (symmEvent A) := by
  classical
  obtain ⟨hXm, hGm, hAm, hXeq⟩ := hW
  have hSymmA : MeasurableSet (symmEvent A) := measurableSet_symmEvent hAm
  have hSigmaLe : ∀ i, symmSigma G i ≤ mΩ.prod ⊤ :=
    fun i ↦ MeasurableSpace.prod_mono (hGm i) (le_refl (⊤ : MeasurableSpace Bool))
  let Z : Fin n → Ω → ℝ := fun j ↦ P[A.indicator (fun _ ↦ (1 : ℝ)) | G j]
  refine ⟨fun i ↦ ?_, hSigmaLe, hSymmA, fun i ↦ ?_⟩
  · have hpiece : symmVar X i =
        Set.piecewise (Prod.snd ⁻¹' ({true} : Set Bool))
          (fun p ↦ X i p.1) (fun p ↦ 1 - X i p.1) := by
      ext ⟨ω, b⟩
      cases b <;> simp [symmVar]
    rw [hpiece]
    exact Measurable.piecewise (measurable_snd (MeasurableSet.singleton true))
      ((hXm i).comp measurable_fst) (measurable_const.sub ((hXm i).comp measurable_fst))
  · have hXZ_symm : symmVar X i =ᵐ[symmMeasure P] symmVar Z i := by
      let N : Set Ω := {ω | X i ω ≠ Z i ω}
      have hPN : P N = 0 := ae_iff.mp (hXeq i)
      have hsub : {p : Ω × Bool | symmVar X i p ≠ symmVar Z i p} ⊆ N ×ˢ Set.univ := by
        rintro ⟨ω, b⟩ hp
        refine ⟨?_, Set.mem_univ _⟩
        cases b
        · simp only [Set.mem_ofPred_eq, symmVar_false, ne_eq] at hp
          intro h
          exact hp (by rw [h])
        · exact hp
      have hnull : symmMeasure P {p : Ω × Bool | symmVar X i p ≠ symmVar Z i p} = 0 := by
        refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
        rw [symmMeasure, Measure.prod_prod, hPN, zero_mul]
      exact ae_iff.mpr hnull
    refine hXZ_symm.trans ?_
    have hZ_sm : StronglyMeasurable[symmSigma G i] (symmVar Z i) := by
      have hpiece : symmVar Z i =
          Set.piecewise (Prod.snd ⁻¹' ({true} : Set Bool))
            (fun p ↦ Z i p.1) (fun p ↦ 1 - Z i p.1) := by
        ext ⟨ω, b⟩
        cases b <;> simp [symmVar]
      rw [hpiece]
      have hfst : @Measurable (Ω × Bool) Ω (symmSigma G i) (G i) Prod.fst :=
        @measurable_fst Ω Bool (G i) ⊤
      have hsnd : @Measurable (Ω × Bool) Bool (symmSigma G i) ⊤ Prod.snd :=
        @measurable_snd Ω Bool (G i) ⊤
      exact StronglyMeasurable.piecewise (hsnd (MeasurableSet.singleton true))
        (stronglyMeasurable_condExp.comp_measurable hfst)
        (stronglyMeasurable_const.sub (stronglyMeasurable_condExp.comp_measurable hfst))
    have hZ0 : 0 ≤ᵐ[P] Z i :=
      condExp_nonneg (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have hZ1 : Z i ≤ᵐ[P] 1 := by
      have hle : A.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
        ae_of_all P fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
      have hmono : Z i ≤ᵐ[P] P[fun _ ↦ (1 : ℝ) | G i] :=
        condExp_mono ((integrable_const (1 : ℝ)).indicator hAm) (integrable_const 1) hle
      have hconst : P[fun _ : Ω ↦ (1 : ℝ) | G i] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
        rw [condExp_const (hGm i) (1 : ℝ)]
      exact hmono.trans hconst.le
    have hZ_bdd : ∀ᵐ p ∂(symmMeasure P), ‖symmVar Z i p‖ ≤ 1 := by
      let N : Set Ω := {ω | ¬ (0 ≤ Z i ω ∧ Z i ω ≤ 1)}
      have hPN : P N = 0 := ae_iff.mp (hZ0.and hZ1)
      have hnull : symmMeasure P (N ×ˢ Set.univ) = 0 := by
        rw [symmMeasure, Measure.prod_prod, hPN, zero_mul]
      have hnull' : symmMeasure P {p : Ω × Bool | ¬ p ∉ N ×ˢ Set.univ} = 0 := by
        have hset : {p : Ω × Bool | ¬ p ∉ N ×ˢ Set.univ} = N ×ˢ Set.univ := by
          ext p
          simp
        rw [hset]
        exact hnull
      have hae : ∀ᵐ p ∂(symmMeasure P), p ∉ N ×ˢ Set.univ := ae_iff.mpr hnull'
      filter_upwards [hae] with ⟨ω, b⟩ hp
      have h01 : 0 ≤ Z i ω ∧ Z i ω ≤ 1 := by
        by_contra h
        exact hp ⟨h, Set.mem_univ _⟩
      cases b
      · simp only [symmVar_false, Real.norm_eq_abs, abs_sub_le_iff]
        constructor <;> linarith [h01.1, h01.2]
      · simp only [symmVar_true, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [h01.1], h01.2⟩
    have hZ_int : Integrable (symmVar Z i) (symmMeasure P) :=
      Integrable.of_bound (hZ_sm.mono (hSigmaLe i)).aestronglyMeasurable 1 hZ_bdd
    refine ae_eq_condExp_of_forall_setIntegral_eq (hSigmaLe i)
      ((integrable_const (1 : ℝ)).indicator hSymmA)
      (fun _ _ _ ↦ hZ_int.integrableOn) (fun E hE _ ↦ ?_) hZ_sm.aestronglyMeasurable
    have hEm : MeasurableSet E := hSigmaLe i E hE
    let E₁ : Set Ω := {ω | (ω, true) ∈ E}
    let E₀ : Set Ω := {ω | (ω, false) ∈ E}
    have hE₁ : MeasurableSet[G i] E₁ :=
      hE.preimage ((@measurable_id Ω (G i)).prodMk (@measurable_const Bool Ω ⊤ (G i) true))
    have hE₀ : MeasurableSet[G i] E₀ :=
      hE.preimage ((@measurable_id Ω (G i)).prodMk (@measurable_const Bool Ω ⊤ (G i) false))
    have hE₁m : MeasurableSet E₁ := hGm i E₁ hE₁
    have hE₀m : MeasurableSet E₀ := hGm i E₀ hE₀
    rw [setIntegral_symmMeasure P hZ_int hEm,
      setIntegral_symmMeasure P ((integrable_const (1 : ℝ)).indicator hSymmA) hEm]
    have h1 : ∫ ω in E₁, Z i ω ∂P =
        ∫ ω in E₁, (symmEvent A).indicator (fun _ ↦ (1 : ℝ)) (ω, true) ∂P := by
      rw [setIntegral_condExp (hGm i) ((integrable_const (1 : ℝ)).indicator hAm) hE₁]
      refine setIntegral_congr_fun hE₁m fun ω _ ↦ ?_
      by_cases hω : ω ∈ A <;> simp [hω]
    have h0 : ∫ ω in E₀, (1 - Z i ω) ∂P =
        ∫ ω in E₀, (symmEvent A).indicator (fun _ ↦ (1 : ℝ)) (ω, false) ∂P := by
      rw [integral_sub integrableOn_const integrable_condExp.integrableOn,
        setIntegral_const, smul_eq_mul, mul_one,
        setIntegral_condExp (hGm i) ((integrable_const (1 : ℝ)).indicator hAm) hE₀,
        setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one]
      have hind0 : ∫ ω in E₀, (symmEvent A).indicator (fun _ ↦ (1 : ℝ)) (ω, false) ∂P =
          P.real (E₀ ∩ Aᶜ) := by
        have hcongr : ∫ ω in E₀, (symmEvent A).indicator (fun _ ↦ (1 : ℝ)) (ω, false) ∂P =
            ∫ ω in E₀, Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
          setIntegral_congr_fun hE₀m fun ω _ ↦ by
            by_cases hω : ω ∈ A <;> simp [hω]
        rw [hcongr, setIntegral_indicator hAm.compl, setIntegral_const, smul_eq_mul, mul_one]
      rw [hind0]
      have hmeas := measure_inter_add_sdiff (μ := P) E₀ hAm
      rw [Set.sdiff_eq] at hmeas
      have hreal : P.real (E₀ ∩ A) + P.real (E₀ ∩ Aᶜ) = P.real E₀ := by
        rw [measureReal_def, measureReal_def, measureReal_def, ← hmeas,
          ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      linarith
    simp only [symmVar_true, symmVar_false]
    rw [h1, h0]

/-- Symmetrization properties (part (i)): `\widetilde{A}` has probability `1 / 2`,
`\widetilde{X}` belongs to `\mathcal{C}(n, 2m)`, and `\widetilde{X}` is coherent with
respect to `\widetilde{\mathcal{G}}` and `\widetilde{A}`. -/
lemma prop_symm_i {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n m : ℕ} {X : Fin n → Ω → ℝ} {G : Fin n → MeasurableSpace Ω}
    {A : Set Ω} (hW : IsCoherentWitness P X G A)
    (hCard : ∀ j, ∃ S : Finset ℝ, S.card ≤ m ∧ ∀ ω, X j ω ∈ S) :
    symmMeasure P (symmEvent A) = 1 / 2 ∧
      IsBoundedCardCoherent (symmMeasure P) (2 * m) (symmVar X) ∧
      IsCoherentWitness (symmMeasure P) (symmVar X) (symmSigma G) (symmEvent A) := by
  classical
  have hW' := isCoherentWitness_symm P hW
  have hprobA : symmMeasure P (symmEvent A) = 1 / 2 := by
    rw [symmMeasure_apply P (symmEvent A)]
    have h1 : {ω | (ω, true) ∈ symmEvent A} = A := by ext ω; simp
    have h2 : {ω | (ω, false) ∈ symmEvent A} = Aᶜ := by ext ω; simp
    rw [h1, h2, ← mul_add, measure_add_measure_compl hW.2.2.1, measure_univ, mul_one]
  have hCard' : ∀ j, ∃ S : Finset ℝ, S.card ≤ 2 * m ∧ ∀ p, symmVar X j p ∈ S := by
    intro j
    obtain ⟨S, hS_card, hS_mem⟩ := hCard j
    refine ⟨S ∪ S.image (fun x ↦ 1 - x), ?_, fun ⟨ω, b⟩ ↦ ?_⟩
    · calc
        (S ∪ S.image (fun x ↦ 1 - x)).card ≤ S.card + (S.image (fun x ↦ 1 - x)).card :=
          Finset.card_union_le _ _
        _ ≤ m + m := add_le_add hS_card (Finset.card_image_le.trans hS_card)
        _ = 2 * m := by ring
    · cases b
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hS_mem ω))
      · exact Finset.mem_union_left _ (hS_mem ω)
  exact ⟨hprobA, ⟨⟨symmSigma G, symmEvent A, hW'⟩, hCard'⟩, hW'⟩

/-- Symmetrization properties (part (ii)): reflection symmetry of joint level sets between
`\widetilde{A}` and `\widetilde{A}^c`. -/
lemma prop_symm_ii {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (A : Set Ω) (x : Fin n → ℝ) :
    (symmMeasure P).real ((⋂ i, {p | symmVar X i p = x i}) ∩ symmEvent A) =
      (symmMeasure P).real ((⋂ i, {p | symmVar X i p = 1 - x i}) ∩ (symmEvent A)ᶜ) := by
  rw [symmMeasure_real_apply, symmMeasure_real_apply]
  have h1 : {ω | (ω, true) ∈ (⋂ i, {p | symmVar X i p = x i}) ∩ symmEvent A} =
      {ω | (ω, false) ∈ (⋂ i, {p | symmVar X i p = 1 - x i}) ∩ (symmEvent A)ᶜ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mk_true_mem_symmEvent,
      symmVar_true, Set.mem_compl_iff, mk_false_mem_symmEvent, symmVar_false, not_not]
    refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
    constructor <;> intro h <;> linarith
  have h2 : {ω | (ω, false) ∈ (⋂ i, {p | symmVar X i p = x i}) ∩ symmEvent A} =
      {ω | (ω, true) ∈ (⋂ i, {p | symmVar X i p = 1 - x i}) ∩ (symmEvent A)ᶜ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mk_false_mem_symmEvent,
      symmVar_false, Set.mem_compl_iff, mk_true_mem_symmEvent, symmVar_true]
    refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
    constructor <;> intro h <;> linarith
  rw [h1, h2, add_comm]

/-- Symmetrization properties (part (iii)): marginal level-set balance equation on `\widetilde{A}`
for `y ∈ (0, 1]`. -/
lemma prop_symm_iii {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {G : Fin n → MeasurableSpace Ω}
    {A : Set Ω} (hW : IsCoherentWitness P X G A) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ((1 - y) / y) * ∑ i : Fin n, (symmMeasure P).real ({p | symmVar X i p = y} ∩ symmEvent A) =
      ∑ i : Fin n, (symmMeasure P).real ({p | symmVar X i p = 1 - y} ∩ symmEvent A) := by
  have hW' := isCoherentWitness_symm P hW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcond := measureReal_inter_compl_of_ae_condExp (symmMeasure P) (hW'.2.1 i) hW'.2.2.1
    (hW'.2.2.2 i) hy.1.ne'
  have hii := prop_symm_ii P (fun _ : Fin 1 ↦ X i) A (fun _ ↦ 1 - y)
  have hset1 : (⋂ k : Fin 1, {p | symmVar (fun _ : Fin 1 ↦ X i) k p = 1 - y}) =
      {p | symmVar X i p = 1 - y} := by
    ext ⟨ω, b⟩
    cases b <;> simp [symmVar]
  have hset2 : (⋂ k : Fin 1, {p | symmVar (fun _ : Fin 1 ↦ X i) k p = 1 - (1 - y)}) =
      {p | symmVar X i p = y} := by
    ext ⟨ω, b⟩
    cases b <;> simp [symmVar]
  rw [hset1, hset2] at hii
  linarith

/-- Symmetrization properties (part (iv)): tail probability preservation under symmetrization. -/
lemma prop_symm_iv {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) {A : Set Ω} (hA : MeasurableSet A)
    (δ : ℝ) :
    P.real {ω | δ ≤ maxDiff X ω} =
      2 * (symmMeasure P).real ({p | δ ≤ maxDiff (symmVar X) p} ∩ symmEvent A) := by
  rw [symmMeasure_real_apply]
  have h1 : {ω | (ω, true) ∈ {p | δ ≤ maxDiff (symmVar X) p} ∩ symmEvent A} =
      {ω | δ ≤ maxDiff X ω} ∩ A := rfl
  have h2 : {ω | (ω, false) ∈ {p | δ ≤ maxDiff (symmVar X) p} ∩ symmEvent A} =
      {ω | δ ≤ maxDiff X ω} ∩ Aᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mk_false_mem_symmEvent, Set.mem_compl_iff]
    have hmd : maxDiff (symmVar X) (ω, false) = maxDiff X ω := by
      rw [← maxDiff_comp (symmVar X) (fun ω' ↦ (ω', false)) ω]
      exact maxDiff_one_sub X ω
    rw [hmd]
  rw [h1, h2]
  have hmeas := measure_inter_add_sdiff (μ := P) {ω | δ ≤ maxDiff X ω} hA
  rw [Set.sdiff_eq] at hmeas
  have hreal : P.real ({ω | δ ≤ maxDiff X ω} ∩ A) + P.real ({ω | δ ≤ maxDiff X ω} ∩ Aᶜ) =
      P.real {ω | δ ≤ maxDiff X ω} := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← hmeas,
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
  rw [← hreal]
  ring

/-- Symmetrization places `(symmVar X, symmEvent A)` in the symmetrized coherent family
`\mathcal{C}'(n, 2m)`. -/
lemma isSymmCoherent_symm {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n m : ℕ} {X : Fin n → Ω → ℝ} {G : Fin n → MeasurableSpace Ω}
    {A : Set Ω} (hW : IsCoherentWitness P X G A)
    (hCard : ∀ j, ∃ S : Finset ℝ, S.card ≤ m ∧ ∀ ω, X j ω ∈ S) :
    IsSymmCoherent (symmMeasure P) (2 * m) (symmVar X) (symmEvent A) := by
  obtain ⟨hprob, hbc, hW'⟩ := prop_symm_i P hW hCard
  exact ⟨⟨symmSigma G, hW'⟩, hbc.2, hprob, fun y hy ↦ prop_symm_iii P hW hy⟩

/-- Symmetrization upper bound: `boundedCardProbSup n δ` is bounded above by twice the
symmetrized supremum `symmProbSup n δ`. -/
theorem cor_reduction (n : ℕ) (δ : ℝ) :
    boundedCardProbSup n δ ≤ 2 * symmProbSup n δ := by
  refine csSup_le (boundedCardProbSup_nonempty n δ) ?_
  rintro r ⟨Ω, mΩ, P, hprob, m, hm, X, ⟨⟨G, A, hW⟩, hCard⟩, rfl⟩
  rw [prop_symm_iv P X hW.2.2.1 δ]
  refine mul_le_mul_of_nonneg_left (le_csSup (symmProbSup_bddAbove n δ) ?_) zero_le_two
  exact ⟨Ω × Bool, inferInstance, symmMeasure P, inferInstance, 2 * m, Nat.mul_pos two_pos hm,
    symmVar X, symmEvent A, isSymmCoherent_symm P hW hCard, rfl⟩

end Symmetrization

end Papers.arxiv_2211_02446
