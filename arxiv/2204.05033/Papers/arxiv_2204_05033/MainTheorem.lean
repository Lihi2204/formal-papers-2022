module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lampros Gavalakis, Ioannis Kontoyiannis,
   "Information in probability: Another information-theoretic proof of a finite de Finetti
   theorem", arXiv:2204.05033, https://arxiv.org/abs/2204.05033. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05033.Defs
public import Papers.arxiv_2204_05033.ExchangeableBlocks
public import Papers.arxiv_2204_05033.ConditionalLimit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Main Finite de Finetti Theorems and Non-Vacuity Witness (`arXiv:2204.05033`)

Formalizes Theorem 1 of Gavalakis and Kontoyiannis
(`arXiv:2204.05033`), its total-variation consequences (Remarks 1 and 3), and a finite
exchangeable non-i.i.d. witness:

1. **Divisible proof (`klDiv_prefixLaw_le_epsBound_of_dvd`)**: combines
   `klDiv_prefixLaw_one_eq_zero`, `klDiv_prefixLaw_le_condExp_klDiv`, and
   `condExp_klDiv_le_epsBound` when `k ∣ n`.
2. **Unrestricted proof (`klDiv_prefixLaw_le_epsBound`, Remark 2)**: proves the
   Diaconis–Freedman Radon–Nikodym KL bound (`klDiv_prefixLaw_le_log_descFactorial`), deduces
   `k ^ 2 / n` for `2 * k ≤ n`, and shows `k ^ 2 / n ≤ epsBound |A| n k` for `2 ≤ |A|`.
3. **Total-variation bounds and asymptotics**: applies Pinsker's inequality
   (`etvDist_prefixLaw_le`), shows `epsBound m n k → 0` (`tendsto_epsBound_atTop`), and deduces
   TV convergence for exchangeable sequences (`tendsto_etvDist_prefixLaw_atTop`).
4. **Non-vacuity witness**: constructs `balancedUrnMeasure 400` on `Fin 800 → Bool`, proves
   exchangeability and non-independence at `(0, 1)`, and instantiates Theorem 1 at `(800, 2)`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Theorem 1, Remarks 1–3 (`main.tex:621-693`), and
  Subsection 2.1 (`main.tex:814-892, 1195-1197`) of `main.tex`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2204_05033

section DivisibleTheorem

private lemma isProbabilityMeasure_prefixLaw_of_le {A Ω : Type*} [MeasurableSpace A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {k n : ℕ} (hkn : k ≤ n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    IsProbabilityMeasure (prefixLaw P X k) := by
  rw [← map_prefixLaw_castLE P hkn hX]
  have hpref : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff (AEMeasurable.of_eval hX)).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hkn i)).aemeasurable).mpr hpref

private lemma sum_empiricalLaw_singleton_eq_one_local {A Ω : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → A} {n : ℕ} [NeZero n] (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    ∑ Q ∈ finEmpiricalTypes A n, empiricalLaw P X n {Q} = 1 := by
  classical
  have huniv : (Set.univ : Set (Fin n → A)) = ⋃ Q ∈ finEmpiricalTypes A n, finTypeClass n Q := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, mem_finEmpiricalTypes_iff,
      mem_finTypeClass_iff, true_iff]
    exact ⟨empiricalMeasureOfFintype x, ⟨x, rfl⟩, rfl⟩
  have hdisj : Set.Pairwise (finEmpiricalTypes A n : Set (ProbabilityMeasure A))
      fun Q₁ Q₂ ↦ Disjoint (finTypeClass n Q₁) (finTypeClass n Q₂) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((mem_finTypeClass_iff.mp hx₁).symm.trans (mem_finTypeClass_iff.mp hx₂))
  have hmQ (Q : ProbabilityMeasure A) : MeasurableSet ({Q} : Set (ProbabilityMeasure A)) := by
    rw [show ({Q} : Set (ProbabilityMeasure A)) = ⋂ a : A, (fun R : ProbabilityMeasure A ↦
        (R : Measure A) {a}) ⁻¹' {(Q : Measure A) {a}} from by
      ext R; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h a ↦ by rw [h],
        fun h ↦ ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton h)⟩]
    exact MeasurableSet.iInter fun a ↦ (measurableSet_singleton _).preimage
      ((Measure.measurable_coe (measurableSet_singleton a)).comp measurable_subtype_coe)
  have hsing (Q : ProbabilityMeasure A) :
      empiricalLaw P X n {Q} = prefixLaw P X n (finTypeClass n Q) := by
    rw [empiricalLaw_def, Measure.map_apply measurable_empiricalMeasureOfFintype (hmQ Q),
      finTypeClass_def]; rfl
  simp_rw [hsing]
  rw [← measure_biUnion_finset hdisj fun Q _ ↦ measurableSet_finTypeClass n Q, ← huniv]
  have _ := isProbabilityMeasure_prefixLaw_of_le (le_refl n) hX
  exact measure_univ

private lemma klDiv_prefixLaw_le_epsBound_of_mul
    {A Ω : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {l k : ℕ} [NeZero l] [NeZero k] (hk : 2 ≤ k)
    (hkn : (k : ℝ) ≤ (((l * k : ℕ) : ℝ) / 100) ^ (1 / 3 : ℝ))
    (hexch : ExchangeableAt P X (l * k)) (hX : ∀ i : Fin (l * k), AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X (l * k))) ≤
      ENNReal.ofReal (epsBound (Fintype.card A) (l * k) k) := by
  have hkl : (k : ℝ) ≤ Real.sqrt l / 10 := (le_rpow_mul_iff_le_sqrt_div_ten (by omega)).mp hkn
  refine (klDiv_prefixLaw_le_condExp_klDiv (P := P) (X := X) (l := l) (k := k)
    hexch hX).trans ?_
  calc ∑ Q ∈ finEmpiricalTypes A (l * k), empiricalLaw P X (l * k) {Q} *
          ∑ W ∈ avgMarginalTypes A l k Q, (iidBlockCondProb A l k Q W : ℝ≥0∞) *
            klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A))
        ≤ ∑ Q ∈ finEmpiricalTypes A (l * k), empiricalLaw P X (l * k) {Q} *
            ENNReal.ofReal (epsBound (Fintype.card A) (l * k) k) :=
          Finset.sum_le_sum fun Q hQ ↦ mul_le_mul_of_nonneg_left
            (condExp_klDiv_le_epsBound hk hkl (mem_finEmpiricalTypes_iff.mp hQ)) bot_le
    _ = (∑ Q ∈ finEmpiricalTypes A (l * k), empiricalLaw P X (l * k) {Q}) *
          ENNReal.ofReal (epsBound (Fintype.card A) (l * k) k) := by rw [← Finset.sum_mul]
    _ = ENNReal.ofReal (epsBound (Fintype.card A) (l * k) k) := by
          rw [sum_empiricalLaw_singleton_eq_one_local hX, one_mul]

/-- **Theorem 1 (Divisible Case, , )**: for a finite
exchangeable sequence `X` of length `n` valued in a nonempty finite alphabet `A`, and any
`1 ≤ k ≤ (n / 100) ^ (1 / 3)` dividing `n`, the relative entropy between the `k`-prefix law and
the `k`-fold empirical mixture-of-i.i.d.s distribution is bounded above by `epsBound |A| n k`. -/
theorem klDiv_prefixLaw_le_epsBound_of_dvd
    {A Ω : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ))
    (hdvd : k ∣ n) (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) ≤
      ENNReal.ofReal (epsBound (Fintype.card A) n k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [klDiv_prefixLaw_one_eq_zero hexch hX]; exact bot_le
  · obtain ⟨l, hnl⟩ := hdvd
    have hn_eq : n = l * k := hnl.trans (mul_comm k l)
    have : NeZero l := ⟨fun hl0 ↦ NeZero.ne n (by simp [hn_eq, hl0])⟩
    have : NeZero k := ⟨by omega⟩
    subst hn_eq
    exact klDiv_prefixLaw_le_epsBound_of_mul hk2 hkn hexch hX

end DivisibleTheorem

section DiaconisFreedmanAndUnrestricted

private lemma exists_perm_comp_castLE_eq {n k : ℕ} (hkn : k ≤ n) {f : Fin k → Fin n}
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin k, σ (Fin.castLE hkn i) = f i := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.image (Fin.castLE hkn)
  let S₂ : Finset (Fin n) := Finset.univ.image f
  have hS₁ : S₁.card = k := by
    simp [S₁, Finset.card_image_of_injective _ (Fin.castLE_injective hkn)]
  have hS₂ : S₂.card = k := by simp [S₂, Finset.card_image_of_injective _ hf]
  have hcompl : Fintype.card {x : Fin n // x ∉ S₁} = Fintype.card {x : Fin n // x ∉ S₂} := by
    simp [Fintype.card_subtype_compl, hS₁, hS₂]
  let e₁ : Fin k ≃ {x : Fin n // x ∈ S₁} := Equiv.ofBijective
    (fun i ↦ ⟨Fin.castLE hkn i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ Fin.castLE_injective hkn (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; ⟨i, Subtype.ext hi⟩⟩
  let e₂ : Fin k ≃ {x : Fin n // x ∈ S₂} := Equiv.ofBijective
    (fun i ↦ ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; ⟨i, Subtype.ext hi⟩⟩
  let σ : Equiv.Perm (Fin n) := (Equiv.sumCompl (· ∈ S₁)).symm.trans
    ((Equiv.sumCongr (e₁.symm.trans e₂) (Fintype.equivOfCardEq hcompl)).trans
      (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨σ, fun i ↦ ?_⟩
  have hsymm : (Equiv.sumCompl (· ∈ S₁)).symm (Fin.castLE hkn i) = Sum.inl (e₁ i) :=
    (Equiv.sumCompl (· ∈ S₁)).injective (by simp; rfl)
  have he_in : (e₁.symm.trans e₂) (e₁ i) = e₂ i := by simp
  simp only [σ, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl, he_in,
    Equiv.sumCompl_apply_inl]; rfl

/-- Under `ExchangeableAt P X n` and `k ≤ n`, `prefixLaw P X k` equals sampling `k` coordinates
without replacement from `prefixLaw P X n`. -/
theorem prefixLaw_eq_sampleWithoutReplacement {A Ω : Type*} [MeasurableSpace A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {n k : ℕ} (hkn : k ≤ n) (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    prefixLaw P X k = sampleWithoutReplacement (ι := Fin k) (prefixLaw P X n) := by
  let E : Set (Fin k → Fin n) := {f | Function.Injective f}
  have hE_fin : E.Finite := Set.toFinite E
  have _ : IsProbabilityMeasure (uniformOn E) :=
    isProbabilityMeasure_uniformOn hE_fin ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [sampleWithoutReplacement_def, samplePopulation_apply hs]
  have hae : ∀ᵐ f ∂(uniformOn E),
      (prefixLaw P X n) ((fun (y : Fin n → A) (i : Fin k) ↦ y (f i)) ⁻¹' s) =
        prefixLaw P X k s := by
    filter_upwards [ae_cond_mem hE_fin.measurableSet] with f hf
    obtain ⟨σ, hσ⟩ := exists_perm_comp_castLE_eq hkn hf
    have hm : Measurable (fun (y : Fin n → A) (i : Fin k) ↦ y (f i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (f i)
    rw [← Measure.map_apply hm hs, prefixLaw_def,
      map_blockLaw_reindex P (fun j : Fin n ↦ j.val) f hX]
    have hcomp : (fun j : Fin n ↦ j.val) ∘ f = (fun j : Fin n ↦ (σ j).val) ∘ Fin.castLE hkn :=
      funext fun i ↦ congrArg Fin.val (hσ i).symm
    rw [hcomp, ← map_blockLaw_reindex P (fun j : Fin n ↦ (σ j).val) (Fin.castLE hkn)
        fun j ↦ hX (σ j), hexch σ, map_prefixLaw_castLE P hkn hX]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- **Diaconis–Freedman Radon–Nikodym inequality (singleton form)**: under `ExchangeableAt P X n`
and `k ≤ n`, every tuple `x : Fin k → A` satisfies
`(Nat.descFactorial n k) * P_k({x}) ≤ n ^ k * M_{μ_n, k}({x})`. -/
theorem descFactorial_mul_prefixLaw_singleton_le_pow_mul_mixtureIID
    {A Ω : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {n k : ℕ} [NeZero n] (hkn : k ≤ n) (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) (x : Fin k → A) :
    (Nat.descFactorial n k : ℝ≥0∞) * prefixLaw P X k {x} ≤
      (n : ℝ≥0∞) ^ k * mixtureIID k (empiricalLaw P X n) {x} := by
  classical
  rw [prefixLaw_eq_sampleWithoutReplacement hkn hexch hX,
    mixtureIID_empiricalLaw_eq_sampleWithReplacement P X k n,
    sampleWithoutReplacement_def, sampleWithReplacement_eq_samplePopulation_uniformOn,
    samplePopulation_apply_population (measurableSet_singleton x),
    samplePopulation_apply_population (measurableSet_singleton x)]
  have hm : Measurable (fun y : Fin n → A ↦
      uniformOn {f : Fin k → Fin n | Function.Injective f}
        ((fun (f : Fin k → Fin n) (i : Fin k) ↦ y (f i)) ⁻¹' {x})) :=
    measurable_measure_prodMk_right (measurable_reindexPopulation (measurableSet_singleton x))
  have hmu : Measurable (fun y : Fin n → A ↦
      uniformOn (Set.univ : Set (Fin k → Fin n))
        ((fun (f : Fin k → Fin n) (i : Fin k) ↦ y (f i)) ⁻¹' {x})) :=
    measurable_measure_prodMk_right (measurable_reindexPopulation (measurableSet_singleton x))
  rw [← lintegral_const_mul _ hm, ← lintegral_const_mul _ hmu]
  refine lintegral_mono fun y ↦ ?_
  let E : Set (Fin k → Fin n) := {f | Function.Injective f}
  let S : Set (Fin k → Fin n) := (fun (f : Fin k → Fin n) (i : Fin k) ↦ y (f i)) ⁻¹' {x}
  have hE_fin : E.Finite := Set.toFinite E
  have hcardE : Fintype.card {f : Fin k → Fin n // Function.Injective f} =
      Nat.descFactorial n k := by
    simpa using (Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n))).trans
      Fintype.card_embedding_eq
  have hcountE : Measure.count E = (Nat.descFactorial n k : ℝ≥0∞) := by
    rw [Measure.count_apply_finite E hE_fin, ← Set.ncard_eq_toFinset_card E hE_fin,
      ← Set.fintypeCard_eq_ncard]; exact congrArg Nat.cast hcardE
  have hdesc_ne0 : (Nat.descFactorial n k : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
  have huniv_ne0 : (n : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hLHS : (Nat.descFactorial n k : ℝ≥0∞) * uniformOn E S = Measure.count (E ∩ S) := by
    rw [uniformOn, cond_apply hE_fin.measurableSet, hcountE, ← mul_assoc,
      ENNReal.mul_inv_cancel hdesc_ne0 (ENNReal.natCast_ne_top _), one_mul]
  have hRHS : (n : ℝ≥0∞) ^ k * uniformOn Set.univ S = Measure.count S := by
    rw [uniformOn_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      div_eq_mul_inv, mul_comm (Measure.count S), ← mul_assoc,
      ENNReal.mul_inv_cancel huniv_ne0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)), one_mul]
  rw [hLHS, hRHS]
  exact measure_mono Set.inter_subset_right

/-- **Diaconis–Freedman KL divergence bound**: under `ExchangeableAt P X n` and `k ≤ n`,
`klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n))` is at most
`log (n ^ k / descFactorial n k)`. -/
theorem klDiv_prefixLaw_le_log_descFactorial
    {A Ω : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {n k : ℕ} [NeZero n] (hkn : k ≤ n) (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) ≤
      ENNReal.ofReal (Real.log ((n : ℝ) ^ k / Nat.descFactorial n k)) := by
  cases nonempty_fintype A
  let μ : Measure (Fin k → A) := prefixLaw P X k
  let ν : Measure (Fin k → A) := mixtureIID k (empiricalLaw P X n)
  have _ := isProbabilityMeasure_prefixLaw_of_le hkn hX
  have _ := isProbabilityMeasure_empiricalLaw P X n hX
  have hdesc_pos_nat : 0 < Nat.descFactorial n k := Nat.descFactorial_pos.mpr hkn
  have hdesc_ne0 : (Nat.descFactorial n k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hdesc_pos_nat.ne'
  have hrn := descFactorial_mul_prefixLaw_singleton_le_pow_mul_mixtureIID hkn hexch hX
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hν0 : ν {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    have hle0 := hrn x; rw [hν0, mul_zero] at hle0
    exact (mul_eq_zero.mp (le_antisymm hle0 bot_le)).resolve_left hdesc_ne0
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdesc_pos : (0 : ℝ) < Nat.descFactorial n k := Nat.cast_pos.mpr hdesc_pos_nat
  have hterm : ∀ x : Fin k → A,
      μ.real {x} • llr μ ν x ≤ μ.real {x} * Real.log ((n : ℝ) ^ k / Nat.descFactorial n k) := by
    intro x
    by_cases hμ0 : μ {x} = 0
    · simp [measureReal_def, hμ0]
    · have hν_ne : ν {x} ≠ 0 := fun h0 ↦ hμ0 (hac h0)
      have hμ_pos : 0 < μ.real {x} := ENNReal.toReal_pos hμ0 (measure_ne_top _ _)
      have hν_pos : 0 < ν.real {x} := ENNReal.toReal_pos hν_ne (measure_ne_top _ _)
      have hratio : μ.real {x} / ν.real {x} ≤ (n : ℝ) ^ k / Nat.descFactorial n k := by
        have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top
          (ENNReal.natCast_ne_top n)) (measure_ne_top _ _)) (hrn x)
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_pow, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def] at hle
        rw [div_le_div_iff₀ hν_pos hdesc_pos]; linarith
      rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton μ ν x hν_ne
        (measure_ne_top _ _)]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hμ_pos hν_pos) hratio) hμ_pos.le
  have hsum1 : ∑ x : Fin k → A, μ.real {x} = 1 := by
    have h1 : ∑ x : Fin k → A, μ {x} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  calc ∑ x : Fin k → A, μ.real {x} • llr μ ν x
        ≤ ∑ x : Fin k → A, μ.real {x} * Real.log ((n : ℝ) ^ k / Nat.descFactorial n k) :=
          Finset.sum_le_sum fun x _ ↦ hterm x
    _ = Real.log ((n : ℝ) ^ k / Nat.descFactorial n k) := by
          rw [← Finset.sum_mul, hsum1, one_mul]

private lemma sum_two_mul_range_le_sq (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 * (i : ℝ)) ≤ (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.cast_succ]; nlinarith

private lemma log_pow_div_descFactorial_le_sq_div {n k : ℕ} [NeZero n] (h2kn : 2 * k ≤ n) :
    Real.log ((n : ℝ) ^ k / Nat.descFactorial n k) ≤ (k : ℝ) ^ 2 / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hkn : k ≤ n := by omega
  have hprod_eq : ((n : ℝ) ^ k / Nat.descFactorial n k) =
      ∏ i ∈ Finset.range k, ((n : ℝ) / ((n : ℝ) - (i : ℝ))) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    rw [Finset.prod_congr rfl fun i hi ↦ Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hkn),
      show (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) by
        rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
  have hterm_pos : ∀ i ∈ Finset.range k, (0 : ℝ) < (n : ℝ) / ((n : ℝ) - (i : ℝ)) := fun i hi ↦ by
    have : (i : ℝ) < n := by exact_mod_cast (Finset.mem_range.mp hi).trans_le hkn
    exact div_pos hn_pos (by linarith)
  have hterm_le : ∀ i ∈ Finset.range k,
      Real.log ((n : ℝ) / ((n : ℝ) - (i : ℝ))) ≤ 2 * (i : ℝ) / n := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hni : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < n := by exact_mod_cast hik.trans_le hkn
      linarith
    have h2ni : (n : ℝ) ≤ 2 * ((n : ℝ) - (i : ℝ)) := by
      have : (i : ℝ) ≤ k := by exact_mod_cast hik.le
      have : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2kn
      linarith
    have hlog := Real.log_le_sub_one_of_pos (hterm_pos i hi)
    have hsub : (n : ℝ) / ((n : ℝ) - (i : ℝ)) - 1 = (i : ℝ) / ((n : ℝ) - (i : ℝ)) := by
      field_simp [hni.ne']; ring
    have hdiv : (i : ℝ) / ((n : ℝ) - (i : ℝ)) ≤ 2 * (i : ℝ) / n := by
      rw [div_le_div_iff₀ hni hn_pos]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith
    linarith
  rw [hprod_eq, Real.log_prod fun i hi ↦ (hterm_pos i hi).ne']
  calc ∑ i ∈ Finset.range k, Real.log ((n : ℝ) / ((n : ℝ) - (i : ℝ)))
        ≤ (∑ i ∈ Finset.range k, 2 * (i : ℝ)) / n := by
          rw [Finset.sum_div]; exact Finset.sum_le_sum hterm_le
    _ ≤ (k : ℝ) ^ 2 / n := div_le_div_of_nonneg_right (sum_two_mul_range_le_sq k) hn_pos.le

/-- **Diaconis–Freedman `k^2 / n` KL divergence bound**: when `2 * k ≤ n`,
`klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) ≤ ENNReal.ofReal (k ^ 2 / n)`. -/
theorem klDiv_prefixLaw_le_sq_div_of_two_mul_le
    {A Ω : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {n k : ℕ} [NeZero n] (h2kn : 2 * k ≤ n) (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) ≤
      ENNReal.ofReal ((k : ℝ) ^ 2 / n) :=
  (klDiv_prefixLaw_le_log_descFactorial (by omega) hexch hX).trans
    (ENNReal.ofReal_le_ofReal (log_pow_div_descFactorial_le_sq_div h2kn))

private lemma sq_div_le_epsBound {m n k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ)) :
    (k : ℝ) ^ 2 / n ≤ epsBound m n k := by
  have hkpos : 0 < k := by omega
  have hn_ge : 100 * k ^ 3 ≤ n := mul_pow_three_le_of_le_rpow hkn
  have hn100 : 100 ≤ n := by nlinarith [pow_pos hkpos 3]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_ge : (10 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn100)
  have h10sq_le_n : 10 * Real.sqrt n ≤ (n : ℝ) := by
    have := Real.mul_self_sqrt hn_pos.le; nlinarith
  have hk3_le : (k : ℝ) ^ 3 / n ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : ((100 * k ^ 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn_ge
    push_cast at this; linarith
  have hk_div_le : (k : ℝ) / n ≤ (k : ℝ) / (10 * Real.sqrt n) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity) h10sq_le_n
  have hsq_le : ((k : ℝ) ^ 2 / n) ^ 2 ≤ (alphaParam n k) ^ 2 := by
    have h2 : ((k : ℝ) ^ 3 / n) * ((k : ℝ) / n) ≤ (1 / 100) * ((k : ℝ) / (10 * Real.sqrt n)) :=
      mul_le_mul hk3_le hk_div_le (by positivity) (by norm_num)
    have h3 : (1 / 100 : ℝ) * ((k : ℝ) / (10 * Real.sqrt n)) ≤ 2 * (k : ℝ) / Real.sqrt n := by
      have : 0 ≤ (k : ℝ) / Real.sqrt n := by positivity
      linarith [show (1 / 100 : ℝ) * ((k : ℝ) / (10 * Real.sqrt n)) =
        (1 / 1000 : ℝ) * ((k : ℝ) / Real.sqrt n) by ring,
        show 2 * (k : ℝ) / Real.sqrt n = 2 * ((k : ℝ) / Real.sqrt n) by ring]
    have h4 : 2 * (k : ℝ) / Real.sqrt n ≤ (alphaParam n k) ^ 2 := by
      have hpos : 0 ≤ (1 + 2 * (k : ℝ)) / Real.sqrt n := by positivity
      rw [alphaParam_def, Real.sq_sqrt (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith [show ((k : ℝ) ^ 2 / n) ^ 2 = ((k : ℝ) ^ 3 / n) * ((k : ℝ) / n) by ring]
  obtain ⟨ha_pos, ha_lt⟩ := alphaParam_pos_and_lt_one hk hkn
  have hk2n_le_a : (k : ℝ) ^ 2 / n ≤ alphaParam n k := by nlinarith
  have hm2 : (2 : ℝ) ≤ (m : ℝ) ^ k :=
    le_trans (by exact_mod_cast hm) (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
      (by omega))
  have hlog_gt : Real.log 2 < Real.log ((m : ℝ) ^ k / alphaParam n k) :=
    Real.log_lt_log (by norm_num) ((lt_div_iff₀ ha_pos).mpr (by linarith))
  have hdelta_ge : alphaParam n k ≤ 2 * deltaParam m n k := by
    rw [deltaParam_def]
    have h2log2 : 1 ≤ 2 * Real.log ((m : ℝ) ^ k / alphaParam n k) := by
      linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left h2log2 ha_pos.le]
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrem_nn : 0 ≤ (k : ℝ) * Real.exp (-((n : ℝ) / k) * deltaParam m n k) *
      ((n : ℝ) / k + 1) ^ (2 * m ^ k) * Real.log n := by positivity
  rw [epsBound_def]; linarith

/-- **Theorem 1 (Unrestricted, , , resolving Remark 2)**:
for a finite exchangeable sequence `X` of length `n` valued in a nonempty finite alphabet `A`,
and **any** `1 ≤ k ≤ (n / 100) ^ (1 / 3)` (without assuming `k ∣ n`), `klDiv` between
`prefixLaw P X k` and `mixtureIID k (empiricalLaw P X n)` is at most `epsBound |A| n k`. -/
theorem klDiv_prefixLaw_le_epsBound
    {A Ω : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ))
    (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) ≤
      ENNReal.ofReal (epsBound (Fintype.card A) n k) := by
  have hn_ge : 100 * k ^ 3 ≤ n := mul_pow_three_le_of_le_rpow hkn
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := A))) with h1 | hm2
  · have _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have _ := isProbabilityMeasure_prefixLaw_of_le
      (by nlinarith [pow_pos (by omega : 0 < k) 2] : k ≤ n) hX
    have _ := isProbabilityMeasure_empiricalLaw P X n hX
    have heq : prefixLaw P X k = mixtureIID k (empiricalLaw P X n) := by
      refine Measure.ext_of_singleton fun x ↦ ?_
      have huniv : ({x} : Set (Fin k → A)) = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x
      rw [huniv, measure_univ, measure_univ]
    rw [heq, klDiv_self]; exact bot_le
  · have h2kn : 2 * k ≤ n := by nlinarith [pow_pos (by omega : 0 < k) 2]
    exact (klDiv_prefixLaw_le_sq_div_of_two_mul_le h2kn hexch hX).trans
      (ENNReal.ofReal_le_ofReal (sq_div_le_epsBound hm2 hk hkn))

end DiaconisFreedmanAndUnrestricted

section TotalVariationAndAsymptotics

/-- **Pinsker Total-Variation Bound (Remarks 1 and 3)**: under the hypotheses of Theorem 1,
`etvDist (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) ≤ √(2 * epsBound |A| n k)`. -/
theorem etvDist_prefixLaw_le
    {A Ω : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ))
    (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    etvDist (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) ≤
      ENNReal.ofReal (Real.sqrt (2 * epsBound (Fintype.card A) n k)) := by
  have hn_ge : 100 * k ^ 3 ≤ n := mul_pow_three_le_of_le_rpow hkn
  have _ := isProbabilityMeasure_prefixLaw_of_le
    (by nlinarith [pow_pos (by omega : 0 < k) 2] : k ≤ n) hX
  have _ := isProbabilityMeasure_empiricalLaw P X n hX
  have heps_pos : 0 < epsBound (Fintype.card A) n k := epsBound_pos Fintype.card_pos hk hkn
  have hsq_le : (etvDist (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n))) ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * epsBound (Fintype.card A) n k) := by
    rw [ENNReal.rpow_two]
    calc etvDist (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) ^ 2
        ≤ 2 * klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X n)) :=
          TauCeti.etvDist_sq_le_two_mul_klDiv
      _ ≤ 2 * ENNReal.ofReal (epsBound (Fintype.card A) n k) :=
          mul_le_mul_of_nonneg_left (klDiv_prefixLaw_le_epsBound hk hkn hexch hX) bot_le
      _ = ENNReal.ofReal (2 * epsBound (Fintype.card A) n k) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), one_div]
  exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).mpr hsq_le

private lemma tendsto_alphaParam_atTop (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ alphaParam n k) Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have harg : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 2 * (k : ℝ)).div_atTop hsqrt).mul
      ((tendsto_const_nhds (x := 1 + 2 * (k : ℝ)).div_atTop hsqrt).add tendsto_const_nhds)
  simpa [alphaParam_def, Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp harg

private lemma tendsto_deltaParam_atTop {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ deltaParam m n k) Filter.atTop (nhds 0) := by
  have ha := tendsto_alphaParam_atTop k
  have hdiff : Filter.Tendsto (fun n ↦ alphaParam n k * Real.log ((m : ℝ) ^ k) -
      alphaParam n k * Real.log (alphaParam n k)) Filter.atTop (nhds 0) := by
    have h2 := (Real.continuous_mul_log.tendsto 0).comp ha
    simpa [Function.comp_def] using (ha.mul tendsto_const_nhds).sub h2
  have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  refine hdiff.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have ha_pos : 0 < alphaParam n k := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [alphaParam_def]; exact Real.sqrt_pos.mpr (by positivity)
  dsimp only; rw [deltaParam_def, Real.log_div hmk_pos.ne' ha_pos.ne', mul_sub]

/-- **Asymptotic vanishing of `epsBound` (Remark 1)**: for fixed `m ≥ 1` and `k ≥ 1`,
`epsBound m n k → 0` as `n → ∞`. -/
theorem tendsto_epsBound_atTop (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ epsBound m n k) Filter.atTop (nhds 0) := by
  have ha := tendsto_alphaParam_atTop k
  have h2delta : Filter.Tendsto (fun n : ℕ ↦ 2 * deltaParam m n k) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_deltaParam_atTop hm hk)
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
  have hu : Filter.Tendsto u Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_exp : Filter.Tendsto
      (fun n : ℕ ↦ (k : ℝ) * 2 ^ (2 * m ^ k) * (u n ^ (4 * m ^ k + 2) * Real.exp (-u n)))
      Filter.atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * m ^ k + 2)).comp hu
    simpa [Function.comp_def] using tendsto_const_nhds.mul h0
  have ha_ev : ∀ᶠ n : ℕ in Filter.atTop, alphaParam n k ≤ Real.exp (-1) :=
    ha.eventually (Iic_mem_nhds (Real.exp_pos (-1)))
  have hn_ev : ∀ᶠ n : ℕ in Filter.atTop, max 1 (k ^ 2) ≤ n :=
    Filter.eventually_atTop.mpr ⟨max 1 (k ^ 2), fun _ h ↦ h⟩
  have hrem_nn : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) ≤ (k : ℝ) * Real.exp (-((n : ℝ) / k) *
      deltaParam m n k) * ((n : ℝ) / k + 1) ^ (2 * m ^ k) * Real.log n := by
    filter_upwards [hn_ev] with n hn
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast le_trans (le_max_left 1 _) hn)
    positivity
  have hrem_ub : ∀ᶠ n : ℕ in Filter.atTop,
      (k : ℝ) * Real.exp (-((n : ℝ) / k) * deltaParam m n k) *
        ((n : ℝ) / k + 1) ^ (2 * m ^ k) * Real.log n ≤
        (k : ℝ) * 2 ^ (2 * m ^ k) * (u n ^ (4 * m ^ k + 2) * Real.exp (-u n)) := by
    filter_upwards [ha_ev, hn_ev] with n ha_le hn
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
    have hk2_le : k ^ 2 ≤ n := le_trans (le_max_right 1 _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hu_pos : 0 < u n := Real.sqrt_pos.mpr hn_pos
    have hu_sq : u n ^ 2 = n := Real.sq_sqrt hn_pos.le
    have ha_pos : 0 < alphaParam n k := by
      rw [alphaParam_def]; exact Real.sqrt_pos.mpr (by positivity)
    have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm)
    have hlog_ge1 : 1 ≤ Real.log ((m : ℝ) ^ k / alphaParam n k) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) <|
        (show Real.exp 1 = 1 / Real.exp (-1) by rw [one_div, Real.exp_neg, inv_inv]).trans_le
          (div_le_div₀ (by positivity) hmk1 ha_pos ha_le)
    have hdelta_ge_a : alphaParam n k ≤ deltaParam m n k := by
      rw [deltaParam_def]; exact le_mul_of_one_le_right ha_pos.le hlog_ge1
    have ha_ge : Real.sqrt (2 * (k : ℝ) / u n) ≤ alphaParam n k := by
      have hpos : 0 ≤ (1 + 2 * (k : ℝ)) / u n := by positivity
      rw [alphaParam_def]; exact Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity)
        (by linarith))
    have hnk_delta_ge_u : u n ≤ ((n : ℝ) / k) * deltaParam m n k := by
      have h1 : u n ≤ ((n : ℝ) / k) * Real.sqrt (2 * (k : ℝ) / u n) := by
        have hsq : u n ^ 2 ≤ (((n : ℝ) / k) * Real.sqrt (2 * (k : ℝ) / u n)) ^ 2 := by
          conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
          rw [hu_sq, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
          have hk_le_u : (k : ℝ) ≤ u n := by
            rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hk2_le)
          have hku : (k : ℝ) * u n ≤ 2 * (n : ℝ) := by nlinarith
          calc (n : ℝ) * ((k : ℝ) ^ 2 * u n) = (n : ℝ) * (k : ℝ) * ((k : ℝ) * u n) := by ring
            _ ≤ (n : ℝ) * (k : ℝ) * (2 * (n : ℝ)) := by gcongr
            _ = (n : ℝ) ^ 2 * (2 * (k : ℝ)) := by ring
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
      exact h1.trans (mul_le_mul_of_nonneg_left (ha_ge.trans hdelta_ge_a) (by positivity))
    have hexp_le : Real.exp (-((n : ℝ) / k) * deltaParam m n k) ≤ Real.exp (-u n) := by
      rw [neg_mul]; exact Real.exp_le_exp.mpr (neg_le_neg hnk_delta_ge_u)
    have hlog_le_u2 : Real.log n ≤ u n ^ 2 := by
      rw [hu_sq]; exact (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hnk1_le : (n : ℝ) / k + 1 ≤ 2 * u n ^ 2 := by
      rw [hu_sq]; linarith [div_le_self hn_pos.le (by exact_mod_cast hk : (1 : ℝ) ≤ k),
        (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]
    have hpow_le : ((n : ℝ) / k + 1) ^ (2 * m ^ k) ≤ 2 ^ (2 * m ^ k) * u n ^ (4 * m ^ k) := by
      calc ((n : ℝ) / k + 1) ^ (2 * m ^ k) ≤ (2 * u n ^ 2) ^ (2 * m ^ k) :=
            pow_le_pow_left₀ (by positivity) hnk1_le _
        _ = 2 ^ (2 * m ^ k) * u n ^ (4 * m ^ k) := by
            rw [mul_pow, ← pow_mul, show 2 * (2 * m ^ k) = 4 * m ^ k by ring]
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    calc (k : ℝ) * Real.exp (-((n : ℝ) / k) * deltaParam m n k) *
            ((n : ℝ) / k + 1) ^ (2 * m ^ k) * Real.log n
        ≤ (k : ℝ) * Real.exp (-u n) * (2 ^ (2 * m ^ k) * u n ^ (4 * m ^ k)) * u n ^ 2 := by gcongr
      _ = (k : ℝ) * 2 ^ (2 * m ^ k) * (u n ^ (4 * m ^ k + 2) * Real.exp (-u n)) := by
            rw [pow_add]; ring
  have hrem :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_exp hrem_nn hrem_ub
  simpa [epsBound_def, add_zero] using h2delta.add hrem

/-- **Asymptotic total-variation convergence (Remark 3)**: for an exchangeable sequence `X`
valued in a nonempty finite alphabet `A` and fixed `k ≥ 1`, the total-variation distance between
`prefixLaw P X k` and `mixtureIID k (empiricalLaw P X (n + 1))` converges to `0` as `n → ∞`. -/
theorem tendsto_etvDist_prefixLaw_atTop
    {A Ω : Type*} [Finite A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A}
    {k : ℕ} (hk : 1 ≤ k) (hexch : Exchangeable P X) (hX : ∀ i : ℕ, AEMeasurable (X i) P) :
    Filter.Tendsto (fun n : ℕ ↦ (etvDist (prefixLaw P X k)
      (mixtureIID k (empiricalLaw P X (n + 1)))).toReal) Filter.atTop (nhds 0) := by
  cases nonempty_fintype A
  have heps : Filter.Tendsto (fun n : ℕ ↦ epsBound (Fintype.card A) (n + 1) k)
      Filter.atTop (nhds 0) :=
    (tendsto_epsBound_atTop (Fintype.card A) k Fintype.card_pos hk).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (2 * epsBound (Fintype.card A) (n + 1) k))
      Filter.atTop (nhds 0) := by
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul heps; rw [mul_zero] at h2
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2
  have hub : ∀ᶠ n : ℕ in Filter.atTop,
      (etvDist (prefixLaw P X k) (mixtureIID k (empiricalLaw P X (n + 1)))).toReal ≤
        Real.sqrt (2 * epsBound (Fintype.card A) (n + 1) k) := by
    refine Filter.eventually_atTop.mpr ⟨100 * k ^ 3, fun n hn ↦ ?_⟩
    have hcube : (k : ℝ) ^ 3 ≤ (((n + 1 : ℕ) : ℝ) / 100) := by
      have hreal : ((100 * k ^ 3 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 100 * k ^ 3 ≤ n + 1)
      push_cast at hreal ⊢; linarith
    have hkn : (k : ℝ) ≤ (((n + 1 : ℕ) : ℝ) / 100) ^ (1 / 3 : ℝ) := by
      rw [show (k : ℝ) = ((k : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) by
        rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul (by positivity)]; norm_num]
      exact Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _)
      (etvDist_prefixLaw_le hk hkn (hexch.exchangeableAt (n + 1)) (fun i ↦ hX i.val))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hub

end TotalVariationAndAsymptotics

section NonVacuityWitness

/-- Uniform distribution on balanced binary vectors of length `2 * h` having exactly `h` ones
(`true` entries). -/
def balancedUrnMeasure (h : ℕ) : Measure (Fin (2 * h) → Bool) :=
  uniformOn {ω : Fin (2 * h) → Bool | (Finset.univ.filter fun i ↦ ω i = true).card = h}

/-- Definitional unfolding of `balancedUrnMeasure`. -/
lemma balancedUrnMeasure_def (h : ℕ) :
    balancedUrnMeasure h =
      uniformOn {ω : Fin (2 * h) → Bool | (Finset.univ.filter fun i ↦ ω i = true).card = h} := by
  rfl

/-- Coordinate process on `Fin N → Bool` padded by `false` beyond index `N`. -/
def urnCoord (N : ℕ) : ℕ → (Fin N → Bool) → Bool :=
  fun i ω ↦ if hi : i < N then ω ⟨i, hi⟩ else false

/-- Definitional unfolding of `urnCoord`. -/
lemma urnCoord_def (N : ℕ) :
    urnCoord N = fun i ω ↦ if hi : i < N then ω ⟨i, hi⟩ else false := by
  rfl

/-- Coordinate evaluation of `urnCoord N` below `N`. -/
@[simp]
lemma urnCoord_apply_lt {N i : ℕ} (hi : i < N) (ω : Fin N → Bool) :
    urnCoord N i ω = ω ⟨i, hi⟩ := by
  rw [urnCoord_def]; exact dite_eq_left hi

private def balancedUrnSet (h : ℕ) : Set (Fin (2 * h) → Bool) :=
  {ω | (Finset.univ.filter fun i ↦ ω i = true).card = h}

private lemma balancedUrnMeasure_eq_uniformOn (h : ℕ) :
    balancedUrnMeasure h = uniformOn (balancedUrnSet h) := by rfl

private lemma balancedUrnSet_nonempty (h : ℕ) : (balancedUrnSet h).Nonempty := by
  refine ⟨fun i : Fin (2 * h) ↦ decide (i.val < h), ?_⟩
  have hlt : h ≤ 2 * h := by omega
  have heq : (Finset.univ.filter fun i : Fin (2 * h) ↦ decide (i.val < h) = true) =
      Finset.univ.image (Fin.castLE hlt) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [balancedUrnSet, Set.mem_ofPred_eq, heq,
    Finset.card_image_of_injective _ (Fin.castLE_injective hlt),
    Finset.card_univ, Fintype.card_fin]

/-- `balancedUrnMeasure h` is a probability measure for every `h : ℕ`. -/
instance isProbabilityMeasure_balancedUrnMeasure (h : ℕ) :
    IsProbabilityMeasure (balancedUrnMeasure h) := by
  rw [balancedUrnMeasure_def]
  exact isProbabilityMeasure_uniformOn (Set.toFinite _) (balancedUrnSet_nonempty h)

private lemma balancedUrnMeasure_map_perm (h : ℕ) (σ : Equiv.Perm (Fin (2 * h))) :
    (balancedUrnMeasure h).map (fun ω i ↦ ω (σ i)) = balancedUrnMeasure h := by
  classical
  let e : (Fin (2 * h) → Bool) ≃ (Fin (2 * h) → Bool) :=
    Equiv.piCongrLeft' (fun _ ↦ Bool) σ.symm
  have he_apply (ω : Fin (2 * h) → Bool) (i : Fin (2 * h)) : e ω i = ω (σ i) := by simp [e]
  have he_eq : (fun (ω : Fin (2 * h) → Bool) (i : Fin (2 * h)) ↦ ω (σ i)) = e :=
    funext fun ω ↦ funext (he_apply ω)
  have he_meas : Measurable e :=
    Measurable.of_eval fun i ↦ by simp_rw [he_apply]; exact measurable_pi_apply (σ i)
  have h_mem (ω : Fin (2 * h) → Bool) : e.symm ω ∈ balancedUrnSet h ↔ ω ∈ balancedUrnSet h := by
    have hcard : (Finset.univ.filter fun i : Fin (2 * h) ↦ e.symm ω i = true).card =
        (Finset.univ.filter fun j : Fin (2 * h) ↦ ω j = true).card := by
      have hsymm : ∀ i : Fin (2 * h), e.symm ω i = ω (σ.symm i) := fun i ↦ by simp [e]
      simp_rw [Finset.card_filter, hsymm]
      exact Equiv.sum_comp σ.symm fun j ↦ if ω j = true then 1 else 0
    simp only [balancedUrnSet, Set.mem_ofPred_eq, hcard]
  have hS_fin : (balancedUrnSet h).Finite := Set.toFinite _
  rw [he_eq]
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [Measure.map_apply he_meas (measurableSet_singleton ω),
    show e ⁻¹' {ω} = {e.symm ω} from by ext x; simp [Equiv.eq_symm_apply],
    balancedUrnMeasure_eq_uniformOn, ← hS_fin.coe_toFinset]
  by_cases hω : ω ∈ balancedUrnSet h
  · rw [← Finset.coe_singleton (e.symm ω), uniformOn_apply_finset,
      ← Finset.coe_singleton ω, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr
        (hS_fin.mem_toFinset.mpr ((h_mem ω).mpr hω))),
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr (hS_fin.mem_toFinset.mpr hω)),
      Finset.card_singleton, Finset.card_singleton]
  · rw [hS_fin.coe_toFinset, (uniformOn_eq_zero_iff hS_fin).mpr
        (Set.inter_singleton_eq_empty.mpr fun hs ↦ hω ((h_mem ω).mp hs)),
      (uniformOn_eq_zero_iff hS_fin).mpr (Set.inter_singleton_eq_empty.mpr hω)]

/-- `urnCoord (2 * h)` is finite-exchangeable at length `2 * h` under `balancedUrnMeasure h`. -/
theorem exchangeableAt_balancedUrnMeasure (h : ℕ) :
    ExchangeableAt (balancedUrnMeasure h) (urnCoord (2 * h)) (2 * h) := by
  intro σ
  have hblock :
      blockLaw (balancedUrnMeasure h) (urnCoord (2 * h)) (fun i : Fin (2 * h) ↦ (σ i).val) =
        (balancedUrnMeasure h).map (fun ω i ↦ ω (σ i)) := by
    rw [blockLaw_def]; congr 1; funext ω i; exact urnCoord_apply_lt (σ i).isLt ω
  have hpref : prefixLaw (balancedUrnMeasure h) (urnCoord (2 * h)) (2 * h) =
      balancedUrnMeasure h := by
    rw [prefixLaw_def, blockLaw_def, show
      (fun (ω : Fin (2 * h) → Bool) (i : Fin (2 * h)) ↦ urnCoord (2 * h) i.val ω) = id from
        funext fun ω ↦ funext fun i ↦ urnCoord_apply_lt i.isLt ω, Measure.map_id]
  rw [hblock, hpref, balancedUrnMeasure_map_perm]

private lemma balancedUrnMeasure_400_ae_mem :
    ∀ᵐ ω ∂(balancedUrnMeasure 400), ω ∈ balancedUrnSet 400 :=
  ae_cond_mem (Set.toFinite _).measurableSet

private lemma balancedUrnMeasure_400_eval_eq (i : Fin (2 * 400)) :
    balancedUrnMeasure 400 {ω | ω i = true} = balancedUrnMeasure 400 {ω | ω 0 = true} := by
  let σ : Equiv.Perm (Fin (2 * 400)) := Equiv.swap 0 i
  have hm : MeasurableSet ({ω : Fin (2 * 400) → Bool | ω 0 = true}) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  conv_rhs => rw [← balancedUrnMeasure_map_perm 400 σ]
  rw [Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)) hm,
    show {ω : Fin (2 * 400) → Bool | ω i = true} = (fun ω j ↦ ω (σ j)) ⁻¹' {ω | ω 0 = true}
      from by ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, σ, Equiv.swap_apply_left]]

private lemma balancedUrnMeasure_400_pair_eq {i j : Fin (2 * 400)} (hij : i ≠ j) :
    balancedUrnMeasure 400 {ω | ω i = true ∧ ω j = true} =
      balancedUrnMeasure 400 {ω | ω 0 = true ∧ ω 1 = true} := by
  let σ₁ : Equiv.Perm (Fin (2 * 400)) := Equiv.swap 0 i
  let k : Fin (2 * 400) := σ₁.symm j
  have hk0 : k ≠ 0 := fun h0 ↦ hij.symm <| by
    simpa [k, σ₁] using congrArg σ₁ h0
  let σ : Equiv.Perm (Fin (2 * 400)) := σ₁ * Equiv.swap 1 k
  have hσ0 : σ 0 = i := by
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin (2 * 400)) ≠ 1) hk0.symm,
      σ₁, Equiv.swap_apply_left]
  have hσ1 : σ 1 = j := by simp [σ, k]
  have hm : MeasurableSet ({ω : Fin (2 * 400) → Bool | ω 0 = true ∧ ω 1 = true}) :=
    ((measurableSet_singleton true).preimage (measurable_pi_apply 0)).inter
      ((measurableSet_singleton true).preimage (measurable_pi_apply 1))
  conv_rhs => rw [← balancedUrnMeasure_map_perm 400 σ]
  rw [Measure.map_apply (Measurable.of_eval fun r ↦ measurable_pi_apply (σ r)) hm,
    show {ω : Fin (2 * 400) → Bool | ω i = true ∧ ω j = true} =
      (fun ω r ↦ ω (σ r)) ⁻¹' {ω | ω 0 = true ∧ ω 1 = true} from by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hσ0, hσ1]]

private lemma balancedUrnMeasure_400_single_toReal :
    (balancedUrnMeasure 400).real {ω | ω 0 = true} = 1 / 2 := by
  classical
  let P := balancedUrnMeasure 400
  let s1 : Fin (2 * 400) → Set (Fin (2 * 400) → Bool) := fun i ↦ {ω | ω i = true}
  let g : Fin (2 * 400) → (Fin (2 * 400) → Bool) → ℝ≥0∞ :=
    fun i ω ↦ (s1 i).indicator (1 : (Fin (2 * 400) → Bool) → ℝ≥0∞) ω
  have hs1 (i : Fin (2 * 400)) : MeasurableSet (s1 i) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply i)
  have hae : ∀ᵐ ω ∂P, (∑ i : Fin (2 * 400), g i ω) = 400 := by
    filter_upwards [balancedUrnMeasure_400_ae_mem] with ω hω
    have hfilter : (Finset.univ.filter fun i : Fin (2 * 400) ↦ ω i = true).card = 400 := hω
    rw [Finset.card_filter] at hfilter
    rw [show (∑ i : Fin (2 * 400), g i ω) =
        ∑ i : Fin (2 * 400), ((if ω i = true then 1 else 0 : ℕ) : ℝ≥0∞) from
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : ω i = true <;> simp [g, s1, hi],
      ← Nat.cast_sum, hfilter]; norm_num
  have hlint : ∫⁻ ω, (∑ i : Fin (2 * 400), g i ω) ∂P = 400 := by
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  rw [lintegral_finsetSum (f := g) Finset.univ fun i _ ↦
    measurable_const.indicator (hs1 i)] at hlint
  have hterm (i : Fin (2 * 400)) : ∫⁻ ω, g i ω ∂P = P {ω | ω 0 = true} := by
    rw [show g i = (s1 i).indicator (1 : (Fin (2 * 400) → Bool) → ℝ≥0∞) from rfl,
      lintegral_indicator_one (hs1 i), balancedUrnMeasure_400_eval_eq i]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlint
  have hreal := congrArg ENNReal.toReal hlint
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hreal
  norm_num at hreal; rw [measureReal_def]; linarith

private lemma balancedUrnMeasure_400_pair_toReal :
    (balancedUrnMeasure 400).real {ω | ω 0 = true ∧ ω 1 = true} = 399 / 1598 := by
  classical
  let P := balancedUrnMeasure 400
  let s2 : Fin (2 * 400) → Fin (2 * 400) → Set (Fin (2 * 400) → Bool) :=
    fun i j ↦ {ω | ω i = true ∧ ω j = true}
  let f : Fin (2 * 400) → Fin (2 * 400) → (Fin (2 * 400) → Bool) → ℝ≥0∞ :=
    fun i j ω ↦ (s2 i j).indicator (1 : (Fin (2 * 400) → Bool) → ℝ≥0∞) ω
  have hs2 (i j : Fin (2 * 400)) : MeasurableSet (s2 i j) :=
    ((measurableSet_singleton true).preimage (measurable_pi_apply i)).inter
      ((measurableSet_singleton true).preimage (measurable_pi_apply j))
  have hf_meas (i j : Fin (2 * 400)) : Measurable (f i j) :=
    measurable_const.indicator (hs2 i j)
  have hae : ∀ᵐ ω ∂P, (∑ i : Fin (2 * 400), ∑ j : Fin (2 * 400), f i j ω) = 160000 := by
    filter_upwards [balancedUrnMeasure_400_ae_mem] with ω hω
    have hcard : (Finset.univ.filter fun i : Fin (2 * 400) ↦ ω i = true).card = 400 := hω
    rw [Finset.card_filter] at hcard
    have hprod : (∑ i : Fin (2 * 400), ∑ j : Fin (2 * 400), f i j ω) =
        (∑ i : Fin (2 * 400), ((if ω i = true then 1 else 0 : ℕ) : ℝ≥0∞)) *
          (∑ j : Fin (2 * 400), ((if ω j = true then 1 else 0 : ℕ) : ℝ≥0∞)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hi : ω i = true <;> by_cases hj : ω j = true <;> simp [f, s2, hi, hj]
    rw [hprod, ← Nat.cast_sum, hcard]; norm_num
  have hlint : ∫⁻ ω, (∑ i : Fin (2 * 400), ∑ j : Fin (2 * 400), f i j ω) ∂P = 160000 := by
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  rw [lintegral_finsetSum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hf_meas i j]
    at hlint
  have hinner (i : Fin (2 * 400)) : (∫⁻ ω, (∑ j : Fin (2 * 400), f i j ω) ∂P) =
      P {ω | ω 0 = true} + 799 * P {ω | ω 0 = true ∧ ω 1 = true} := by
    rw [lintegral_finsetSum Finset.univ fun j _ ↦ hf_meas i j,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ ∫⁻ ω, f i j ω ∂P) (Finset.mem_univ i)]
    have hdiag : ∫⁻ ω, f i i ω ∂P = P {ω | ω 0 = true} := by
      rw [show f i i = (s2 i i).indicator (1 : (Fin (2 * 400) → Bool) → ℝ≥0∞) from rfl,
        lintegral_indicator_one (hs2 i i), show s2 i i = {ω | ω i = true} by ext ω; simp [s2],
        balancedUrnMeasure_400_eval_eq i]
    have hterm (j : Fin (2 * 400)) (hj : j ∈ Finset.univ.erase i) :
        ∫⁻ ω, f i j ω ∂P = P {ω | ω 0 = true ∧ ω 1 = true} := by
      rw [show f i j = (s2 i j).indicator (1 : (Fin (2 * 400) → Bool) → ℝ≥0∞) from rfl,
        lintegral_indicator_one (hs2 i j)]
      exact balancedUrnMeasure_400_pair_eq (Finset.ne_of_mem_erase hj).symm
    rw [hdiag, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlint
  have hreal := congrArg ENNReal.toReal hlint
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at hreal
  norm_num at hreal
  have h1 := balancedUrnMeasure_400_single_toReal
  rw [measureReal_def] at h1 ⊢; linarith

/-- The balanced binary urn process `urnCoord 800` at `(0, 1)` under `balancedUrnMeasure 400`
is **not** independent: joint probability `399 / 1598` differs from `(1 / 2) * (1 / 2)`. -/
theorem balancedUrnMeasure_400_coord_not_indep :
    balancedUrnMeasure 400 {ω | urnCoord 800 0 ω = true ∧ urnCoord 800 1 ω = true} ≠
      balancedUrnMeasure 400 {ω | urnCoord 800 0 ω = true} *
        balancedUrnMeasure 400 {ω | urnCoord 800 1 ω = true} := by
  intro heq
  rw [show {ω : Fin (2 * 400) → Bool | urnCoord 800 0 ω = true ∧ urnCoord 800 1 ω = true} =
      {ω | ω 0 = true ∧ ω 1 = true} by ext ω; simp,
    show {ω : Fin (2 * 400) → Bool | urnCoord 800 0 ω = true} = {ω | ω 0 = true} by ext ω; simp,
    show {ω : Fin (2 * 400) → Bool | urnCoord 800 1 ω = true} = {ω | ω 1 = true} by ext ω; simp,
    balancedUrnMeasure_400_eval_eq 1] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul] at hreal
  have hs := balancedUrnMeasure_400_single_toReal
  have hp := balancedUrnMeasure_400_pair_toReal
  rw [measureReal_def] at hs hp; rw [hs, hp] at hreal; norm_num at hreal

private lemma urnCoord_800_aemeasurable (i : Fin 800) :
    AEMeasurable (urnCoord 800 i.val) (balancedUrnMeasure 400) := by
  rw [show urnCoord 800 i.val = fun ω : Fin (2 * 400) → Bool ↦ ω ⟨i.val, i.isLt⟩ from
    funext fun ω ↦ urnCoord_apply_lt i.isLt ω]
  exact (measurable_pi_apply (⟨i.val, by omega⟩ : Fin (2 * 400))).aemeasurable

private lemma two_le_eight_hundred_div_rpow : (2 : ℝ) ≤ ((800 : ℝ) / 100) ^ (1 / 3 : ℝ) := by
  rw [show (800 : ℝ) / 100 = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Instantiation of the divisible Theorem 1 (`klDiv_prefixLaw_le_epsBound_of_dvd`) on the
non-i.i.d. witness `(balancedUrnMeasure 400, urnCoord 800, 800, 2)`. -/
theorem klDiv_prefixLaw_balancedUrn_400_of_dvd :
    klDiv (prefixLaw (balancedUrnMeasure 400) (urnCoord 800) 2)
        (mixtureIID 2 (empiricalLaw (balancedUrnMeasure 400) (urnCoord 800) 800)) ≤
      ENNReal.ofReal (epsBound (Fintype.card Bool) 800 2) :=
  klDiv_prefixLaw_le_epsBound_of_dvd (by norm_num) two_le_eight_hundred_div_rpow (by norm_num)
    (exchangeableAt_balancedUrnMeasure 400) urnCoord_800_aemeasurable

/-- Instantiation of the unrestricted Theorem 1 (`klDiv_prefixLaw_le_epsBound`) on the
non-i.i.d. witness `(balancedUrnMeasure 400, urnCoord 800, 800, 2)`. -/
theorem klDiv_prefixLaw_balancedUrn_400 :
    klDiv (prefixLaw (balancedUrnMeasure 400) (urnCoord 800) 2)
        (mixtureIID 2 (empiricalLaw (balancedUrnMeasure 400) (urnCoord 800) 800)) ≤
      ENNReal.ofReal (epsBound (Fintype.card Bool) 800 2) :=
  klDiv_prefixLaw_le_epsBound (by norm_num) two_le_eight_hundred_div_rpow
    (exchangeableAt_balancedUrnMeasure 400) urnCoord_800_aemeasurable

end NonVacuityWitness

end Papers.arxiv_2204_05033
