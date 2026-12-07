module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf Ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Information-Energy Regions in the Finite Block-Length Regime
   with Finite Channel Inputs", arXiv:2211.05873 (v2), https://arxiv.org/abs/2211.05873.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05873.CircleGeometryRates
public import Papers.arxiv_2211_05873.CircleConstellation

import Mathlib.Data.Finset.Sort

/-!
# Achievability Energy Bounds, Phase Invariance, and Region Theorem

This module completes the finite block-length SIET achievability formalization over concentric
circular constellations under standard Lean axioms, re-exporting all declarations from
`CircleConstellation` and `CircleGeometryRates` and adding EOP bounds, sharp energy-threshold
bounds, outer-layer energy dominance, phase-shift invariance, and the achievable region theorem.

## Main declarations

- `Papers.arxiv_2211_05873.avgEOP_circle_eq`,
  `Papers.arxiv_2211_05873.lemma_achievable_EOP`,
  `Papers.arxiv_2211_05873.lemma_amplitude_c`,
  `Papers.arxiv_2211_05873.lemma_amplitude_c_eq_of_avgEOP_eq`,
  `Papers.arxiv_2211_05873.exists_counterexample_amplitudeC_strict`: circular EOP evaluation
  and constant-composition amplitude-energy bounds.
- `Papers.arxiv_2211_05873.CircleEDCode.energyImage`,
  `Papers.arxiv_2211_05873.CircleEDCode.numEnergyLevels`,
  `Papers.arxiv_2211_05873.CircleEDCode.energyLevel`,
  `Papers.arxiv_2211_05873.CircleEDCode.energyLevelCount`,
  `Papers.arxiv_2211_05873.lemma_B_achievable`,
  `Papers.arxiv_2211_05873.exists_counterexample_B_achievable_boundary`: sorted distinct
  codeword energy levels and sharp harvested-energy threshold bounds.
- `Papers.arxiv_2211_05873.lemma_max_energy_family`,
  `Papers.arxiv_2211_05873.lemma_max_energy`,
  `Papers.arxiv_2211_05873.lemma_alpha_immaterial_strong`,
  `Papers.arxiv_2211_05873.lemma_alpha_immaterial`: outer-layer energy dominance and
  phase-shift invariance of DEP, EOP, and rate.
- `Papers.arxiv_2211_05873.theorem_achievable_region`,
  `Papers.arxiv_2211_05873.exists_circleCode_achieving`: achievable information-energy region
  theorem and concrete tuple realizability.

## Source correspondence

`SIETjournalv10_nocolor.tex` ( and
Appendices B, C, and E, `arXiv:2211.05873v2`):
- , , ,
  , : `lemma_achievable_EOP`, `lemma_amplitude_c`,
  `lemma_B_achievable`, `lemma_max_energy`.
- , , ,
  : `lemma_alpha_immaterial`, `lemma_alpha_immaterial_strong`.
- : `theorem_achievable_region`.

## Formalization Notes

In `SIETjournalv10_nocolor.tex` (`arXiv:2211.05873v2`):
-  claims `δ = 1_{e_𝒞 < B}` whereas `θ(𝒞, B) ≤ δ` only yields `≤`
  (`exists_counterexample_amplitudeC_strict`).
-  claims `B ≤ \bar{e}_j` under
  `δ ≤ (∑_{k=1}^j y_k) / M`, which fails at equality `δ = (∑_{k=1}^j y_k) / M`
  (`exists_counterexample_B_achievable_boundary`); the sharp threshold is strict `<`.
-/

public section

noncomputable section

open Real
open scoped BigOperators

namespace Papers.arxiv_2211_05873

/-! ### Energy outage probability bounds and errata -/

/-- Exact evaluation of `avgEOP` for a `CircleCodeFamily` in terms of codeword symbol types and
layer amplitudes. -/
theorem avgEOP_circle_eq {K : CircleConstellation} (F : CircleCodeFamily K) (k₁ k₂ B : ℝ) :
    avgEOP F.toNmCode k₁ k₂ B =
      (∑ i : Fin F.M,
        if k₁ * (∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
            (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ 2) +
          k₂ * (∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
            (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ 4) < B
        then (1 : ℝ) else 0) / F.M := by
  classical
  rw [avgEOP_eq_sum_ite]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [codewordEnergy_eq_sum_type F.toNmCode k₁ k₂ i, F.toNmCode_X, K.sum_alphabet, K.sum_alphabet]
  simp_rw [CircleConstellation.norm_symbol]

/-- EOP upper bound for any `CircleEDCode` in terms of codeword types and layer amplitudes. -/
theorem lemma_achievable_EOP (E : CircleEDCode) :
    (∑ i : Fin E.F.M,
      if E.k₁ * (∑ c : Fin E.K.C, ∑ ℓ : Fin (E.K.L c),
          (E.F.n : ℝ) * codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ) * E.K.A c ^ 2) +
        E.k₂ * (∑ c : Fin E.K.C, ∑ ℓ : Fin (E.K.L c),
          (E.F.n : ℝ) * codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ) * E.K.A c ^ 4) < E.B
      then (1 : ℝ) else 0) / E.F.M ≤ E.δ := by
  rw [← avgEOP_circle_eq]
  exact E.avgEOP_le

private lemma constComp_energy_eq (E : CircleEDCode) (hCC : IsConstantComposition E.F.toNmCode)
    (i : Fin E.F.M) :
    (E.k₁ * (∑ c : Fin E.K.C, ∑ ℓ : Fin (E.K.L c),
        (E.F.n : ℝ) * codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ) * E.K.A c ^ 2) +
      E.k₂ * (∑ c : Fin E.K.C, ∑ ℓ : Fin (E.K.L c),
        (E.F.n : ℝ) * codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ) * E.K.A c ^ 4)) =
      E.k₁ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 2) +
        E.k₂ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 4) := by
  have hs : ∀ p : ℕ, (∑ c : Fin E.K.C, ∑ ℓ : Fin (E.K.L c),
        (E.F.n : ℝ) * codewordTypeReal E.F.toNmCode i (E.K.symbol c ℓ) * E.K.A c ^ p) =
      ∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ p := fun p ↦
    Finset.sum_congr rfl fun c _ ↦ by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      rw [CircleCodeFamily.layerProb_def]
      congr 1
      exact Finset.sum_congr rfl fun ℓ _ ↦ hCC i _ (E.K.symbol_mem_alphabet c ℓ)
  rw [hs 2, hs 4]

/-- Repaired amplitude-energy EOP bound for constant-composition circular codes (fixing the
source `=` claim to `≤`). -/
theorem lemma_amplitude_c (E : CircleEDCode) (hCC : IsConstantComposition E.F.toNmCode) :
    (if E.k₁ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 2) +
        E.k₂ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 4) < E.B
      then (1 : ℝ) else 0) ≤ E.δ := by
  have h := lemma_achievable_EOP E
  simp_rw [constComp_energy_eq E hCC, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
  rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr E.F.M_pos.ne')] at h

/-- Conditional equality in `lemma_amplitude_c` when `avgEOP E.F.toNmCode E.k₁ E.k₂ E.B = E.δ`. -/
theorem lemma_amplitude_c_eq_of_avgEOP_eq (E : CircleEDCode)
    (hCC : IsConstantComposition E.F.toNmCode)
    (heq : avgEOP E.F.toNmCode E.k₁ E.k₂ E.B = E.δ) :
    E.δ =
      if E.k₁ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 2) +
          E.k₂ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 4) < E.B
      then (1 : ℝ) else 0 := by
  have h := lemma_amplitude_c E hCC
  have hle : E.δ ≤
      if E.k₁ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 2) +
          E.k₂ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 4) < E.B
      then (1 : ℝ) else 0 := by
    rw [← heq, avgEOP_circle_eq]
    simp_rw [constComp_energy_eq E hCC, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr E.F.M_pos.ne')]
    exact le_rfl
  exact le_antisymm hle h

private abbrev ampStrict_K : CircleConstellation where
  C := 2
  C_pos := by norm_num
  P := 2
  P_pos := by norm_num
  A := ![2, 1]
  A_pos c := by fin_cases c <;> norm_num
  A_le_P c := by fin_cases c <;> norm_num
  A_strictAnti := by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  L := fun _ ↦ 2
  L_pos _ := by norm_num
  α := ![0, 0]
  α_mem c := by fin_cases c <;> exact ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
  r := ![1 / 4, 1 / 4]
  r_pos c := by fin_cases c <;> norm_num
  interLayer_sep := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢ ; norm_num
  intraLayer_sep := by
    intro c _; fin_cases c <;> simp [Real.sin_pi_div_two] <;> norm_num

private def ampStrict_w : Fin 2 → Fin 4 → Σ _c : Fin 2, Fin 2
  | 0 => ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩]
  | 1 => ![⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩]

private abbrev ampStrict_F : CircleCodeFamily ampStrict_K where
  n := 4
  n_pos := by norm_num
  M := 2
  M_pos := by norm_num
  wordIndex := ampStrict_w
  wordIndex_inj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrFun hij 0; simp [ampStrict_w] at h0
    · have h0 := congrFun hij 0; simp [ampStrict_w] at h0
    · rfl

/-- Counterexample showing strict `<` in `lemma_amplitude_c` when `E.δ` is chosen strictly above
`avgEOP` (`C = 2`, `L = ![2, 2]`, `n = 4`, `M = 2`, `A = ![2, 1]`, `0 < ε < 1`, `B = 1`,
`δ = 1/2`). -/
theorem exists_counterexample_amplitudeC_strict :
    ∃ E : CircleEDCode,
      E.K.C = 2 ∧ (∀ c : Fin E.K.C, E.K.L c = 2) ∧
        E.F.n = 4 ∧ E.F.M = 2 ∧
        0 < E.ε ∧ E.ε < 1 ∧ E.δ = 1 / 2 ∧
        IsConstantComposition E.F.toNmCode ∧ E.F.IsLayerUniform ∧
        (if E.k₁ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 2) +
            E.k₂ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 4) < E.B
          then (1 : ℝ) else 0) < E.δ := by
  have hcount : ∀ (i : Fin 2) (c : Fin 2) (ℓ : Fin 2),
      codewordCount ampStrict_F.toNmCode i (ampStrict_K.symbol c ℓ) = 1 := by
    intro i c ℓ
    classical
    rw [codewordCount_def]
    have heq : (Finset.univ.filter fun m : Fin 4 ↦
          ampStrict_F.toNmCode.codeword i m = ampStrict_K.symbol c ℓ) =
        Finset.univ.filter fun m : Fin 4 ↦ ampStrict_w i m = ⟨c, ℓ⟩ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ampStrict_K.symbol_injective.eq_iff (a := ampStrict_w i m) (b := ⟨c, ℓ⟩)
    rw [heq]
    fin_cases i <;> fin_cases c <;> fin_cases ℓ <;> decide
  have hct : ∀ (c : Fin 2) (ℓ : Fin 2),
      codeTypeReal ampStrict_F.toNmCode (ampStrict_K.symbol c ℓ) = 1 / 4 := by
    intro c ℓ
    rw [codeTypeReal_def]
    simp_rw [codewordTypeReal_def, hcount]
    norm_num
  have hCC : IsConstantComposition ampStrict_F.toNmCode := by
    intro i x hx
    rw [CircleCodeFamily.toNmCode_X, CircleConstellation.mem_alphabet_iff] at hx
    rcases hx with ⟨c, ℓ, rfl⟩
    rw [codewordTypeReal_def, hcount i c ℓ, hct c ℓ]
    norm_num
  have hLU : ampStrict_F.IsLayerUniform := by
    intro c ℓ
    rw [CircleCodeFamily.layerProb_def]
    change codeTypeReal ampStrict_F.toNmCode (ampStrict_K.symbol c ℓ) =
      (∑ ℓ' : Fin 2, codeTypeReal ampStrict_F.toNmCode (ampStrict_K.symbol c ℓ')) / 2
    rw [Fin.sum_univ_two, hct c ℓ, hct c 0, hct c 1]
    norm_num
  have heop0 : avgEOP ampStrict_F.toNmCode 1 1 1 = 0 := by
    classical
    rw [avgEOP_eq_sum_ite]
    have hzero : ∀ i : Fin 2,
        (if codewordEnergy ampStrict_F.toNmCode 1 1 i < 1 then (1 : ℝ) else 0) = 0 := by
      intro i
      refine ite_eq_right ?_
      rw [codewordEnergy_def]
      simp_rw [CircleConstellation.norm_symbol]
      fin_cases i <;> simp [Fin.sum_univ_four, ampStrict_w] <;> norm_num
    simp_rw [hzero]
    norm_num
  let E0 : CircleEDCode :=
    { K := ampStrict_K
      F := ampStrict_F
      σ := 1
      σ_pos := one_pos
      k₁ := 1
      k₁_pos := one_pos
      k₂ := 1
      k₂_pos := one_pos
      ε := avgDEP ampStrict_F.toNmCode 1
      ε_nonneg := avgDEP_nonneg _ _
      ε_le_one := avgDEP_le_one _ _
      B := 1
      δ := 0
      δ_nonneg := le_rfl
      δ_le_one := zero_le_one
      avgDEP_le := le_rfl
      avgEOP_le := heop0.le }
  let E : CircleEDCode :=
    { K := ampStrict_K
      F := ampStrict_F
      σ := 1
      σ_pos := one_pos
      k₁ := 1
      k₁_pos := one_pos
      k₂ := 1
      k₂_pos := one_pos
      ε := avgDEP ampStrict_F.toNmCode 1
      ε_nonneg := avgDEP_nonneg _ _
      ε_le_one := avgDEP_le_one _ _
      B := 1
      δ := 1 / 2
      δ_nonneg := by norm_num
      δ_le_one := by norm_num
      avgDEP_le := le_rfl
      avgEOP_le := le_trans heop0.le (by norm_num) }
  have h0 : (if E.k₁ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 2) +
        E.k₂ * (∑ c : Fin E.K.C, (E.F.n : ℝ) * E.F.layerProb c * E.K.A c ^ 4) < E.B
      then (1 : ℝ) else 0) = 0 :=
    (lemma_amplitude_c_eq_of_avgEOP_eq E0 hCC heop0).symm
  refine ⟨E, rfl, fun _ ↦ rfl, rfl, rfl,
    zero_lt_avgDEP_circle ampStrict_F one_pos, avgDEP_circle_lt_one ampStrict_F one_pos,
    rfl, hCC, hLU, ?_⟩
  rw [h0]
  norm_num [E]

namespace CircleEDCode

/-- The finite set of distinct harvested codeword energies of `E`. -/
@[expose] def energyImage (E : CircleEDCode) : Finset ℝ :=
  let _ := Classical.decEq ℝ
  Finset.univ.image (fun i : Fin E.F.M ↦ codewordEnergy E.F.toNmCode E.k₁ E.k₂ i)

/-- Definitional equation for `CircleEDCode.energyImage`. -/
theorem energyImage_def (E : CircleEDCode) :
    E.energyImage =
      let _ := Classical.decEq ℝ
      Finset.univ.image (fun i : Fin E.F.M ↦ codewordEnergy E.F.toNmCode E.k₁ E.k₂ i) :=
  rfl

/-- Number `M'` of distinct codeword energy levels of `E`. -/
@[expose] def numEnergyLevels (E : CircleEDCode) : ℕ :=
  E.energyImage.card

/-- Definitional equation for `CircleEDCode.numEnergyLevels`. -/
theorem numEnergyLevels_def (E : CircleEDCode) :
    E.numEnergyLevels = E.energyImage.card :=
  rfl

/-- Every `CircleEDCode` has at least one energy level (`0 < M'`). -/
theorem numEnergyLevels_pos (E : CircleEDCode) : 0 < E.numEnergyLevels := by
  classical
  rw [numEnergyLevels_def, energyImage_def, Finset.card_pos]
  exact ⟨codewordEnergy E.F.toNmCode E.k₁ E.k₂ ⟨0, E.F.M_pos⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The `j`-th sorted distinct codeword energy level `ē_j` (`0 < ē_0 < ... < ē_{M'-1}`). -/
@[expose] def energyLevel (E : CircleEDCode) (j : Fin E.numEnergyLevels) : ℝ :=
  (E.energyImage.orderIsoOfFin rfl j).1

/-- Definitional equation for `CircleEDCode.energyLevel`. -/
theorem energyLevel_def (E : CircleEDCode) (j : Fin E.numEnergyLevels) :
    E.energyLevel j = (E.energyImage.orderIsoOfFin rfl j).1 :=
  rfl

/-- Sorted energy levels are strictly increasing. -/
theorem energyLevel_strictMono (E : CircleEDCode) : StrictMono E.energyLevel := by
  intro a b hab
  exact (E.energyImage.orderIsoOfFin rfl).strictMono hab

/-- Every energy level belongs to `E.energyImage`. -/
theorem energyLevel_mem (E : CircleEDCode) (j : Fin E.numEnergyLevels) :
    E.energyLevel j ∈ E.energyImage :=
  (E.energyImage.orderIsoOfFin rfl j).2

/-- Every energy level is strictly positive. -/
theorem energyLevel_pos (E : CircleEDCode) (j : Fin E.numEnergyLevels) :
    0 < E.energyLevel j := by
  classical
  have hmem := E.energyLevel_mem j
  rw [energyImage_def, Finset.mem_image] at hmem
  rcases hmem with ⟨i, _, hi⟩
  rw [← hi, codewordEnergy_def]
  have hm0 : 0 < ‖E.F.toNmCode.codeword i ⟨0, E.F.n_pos⟩‖ := by
    rw [CircleCodeFamily.toNmCode_codeword, CircleConstellation.norm_symbol]
    exact E.K.A_pos _
  have hsum2 : 0 < ∑ m : Fin E.F.n, ‖E.F.toNmCode.codeword i m‖ ^ 2 :=
    Finset.sum_pos' (fun m _ ↦ sq_nonneg _)
      ⟨⟨0, E.F.n_pos⟩, Finset.mem_univ _, sq_pos_of_pos hm0⟩
  have hsum4 : 0 ≤ ∑ m : Fin E.F.n, ‖E.F.toNmCode.codeword i m‖ ^ 4 :=
    Finset.sum_nonneg fun m _ ↦ pow_nonneg (norm_nonneg _) 4
  nlinarith [E.k₁_pos, E.k₂_pos]

/-- Number `y_j` of codewords whose energy equals `E.energyLevel j`. -/
@[expose] def energyLevelCount (E : CircleEDCode) (j : Fin E.numEnergyLevels) : ℕ :=
  let _ := Classical.decPred fun i : Fin E.F.M ↦
    codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel j
  (Finset.univ.filter fun i : Fin E.F.M ↦
    codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel j).card

/-- Definitional equation for `CircleEDCode.energyLevelCount`. -/
theorem energyLevelCount_def (E : CircleEDCode) (j : Fin E.numEnergyLevels) :
    E.energyLevelCount j =
      let _ := Classical.decPred fun i : Fin E.F.M ↦
        codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel j
      (Finset.univ.filter fun i : Fin E.F.M ↦
        codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel j).card :=
  rfl

/-- Each distinct energy level is realized by at least one codeword (`0 < y_j`). -/
theorem energyLevelCount_pos (E : CircleEDCode) (j : Fin E.numEnergyLevels) :
    0 < E.energyLevelCount j := by
  classical
  have hmem := E.energyLevel_mem j
  rw [energyImage_def, Finset.mem_image] at hmem
  rcases hmem with ⟨i, _, hi⟩
  rw [energyLevelCount_def, Finset.card_pos]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- Sum of energy level multiplicities equals `E.F.M`. -/
theorem sum_energyLevelCount (E : CircleEDCode) :
    ∑ j : Fin E.numEnergyLevels, E.energyLevelCount j = E.F.M := by
  classical
  have hpart : (Finset.univ : Finset (Fin E.F.M)) =
      Finset.univ.biUnion fun j : Fin E.numEnergyLevels ↦
        Finset.univ.filter fun i : Fin E.F.M ↦
          codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel j := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    have himg : codewordEnergy E.F.toNmCode E.k₁ E.k₂ i ∈ E.energyImage := by
      rw [energyImage_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    let j : Fin E.numEnergyLevels :=
      (E.energyImage.orderIsoOfFin rfl).symm ⟨_, himg⟩
    refine ⟨j, ?_⟩
    exact congrArg Subtype.val ((E.energyImage.orderIsoOfFin rfl).apply_symm_apply ⟨_, himg⟩).symm
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin E.numEnergyLevels))
      (fun j ↦ Finset.univ.filter fun i : Fin E.F.M ↦
        codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel j) := by
    intro j₁ _ j₂ _ hj
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hj (E.energyLevel_strictMono.injective (h1.symm.trans h2))
  calc
    ∑ j : Fin E.numEnergyLevels, E.energyLevelCount j
        = ∑ j : Fin E.numEnergyLevels, (Finset.univ.filter fun i : Fin E.F.M ↦
            codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel j).card := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [energyLevelCount_def]
    _ = (Finset.univ.biUnion fun j : Fin E.numEnergyLevels ↦
            Finset.univ.filter fun i : Fin E.F.M ↦
              codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel j).card :=
            (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (Fin E.F.M)).card := by rw [← hpart]
    _ = E.F.M := Finset.card_fin E.F.M

end CircleEDCode

/-- Repaired harvested-energy threshold bound: when `δ < (∑_{k ≤ j} y_k) / M`, we have
`B ≤ ē_j` (fixing the source `≤` condition to strict `<`). -/
theorem lemma_B_achievable (E : CircleEDCode) (j : Fin E.numEnergyLevels)
    (hδ : E.δ < (∑ k ∈ Finset.Iic j, (E.energyLevelCount k : ℝ)) / E.F.M) :
    E.B ≤ E.energyLevel j := by
  classical
  by_contra hlt
  push Not at hlt
  have hsub : (Finset.Iic j).biUnion (fun k ↦ Finset.univ.filter fun i : Fin E.F.M ↦
        codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel k) ⊆
      Finset.univ.filter fun i : Fin E.F.M ↦
        codewordEnergy E.F.toNmCode E.k₁ E.k₂ i < E.B := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    rcases hi with ⟨k, hkj, hk⟩
    have hle : E.energyLevel k ≤ E.energyLevel j := E.energyLevel_strictMono.monotone hkj
    linarith
  have hdisj : Set.PairwiseDisjoint (Finset.Iic j)
      (fun k ↦ Finset.univ.filter fun i : Fin E.F.M ↦
        codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel k) := by
    intro k₁ _ k₂ _ hk
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hk (E.energyLevel_strictMono.injective (h1.symm.trans h2))
  have hcard_le : ∑ k ∈ Finset.Iic j, E.energyLevelCount k ≤
      (Finset.univ.filter fun i : Fin E.F.M ↦
        codewordEnergy E.F.toNmCode E.k₁ E.k₂ i < E.B).card := by
    have hsum : ∑ k ∈ Finset.Iic j, E.energyLevelCount k =
        ((Finset.Iic j).biUnion (fun k ↦ Finset.univ.filter fun i : Fin E.F.M ↦
          codewordEnergy E.F.toNmCode E.k₁ E.k₂ i = E.energyLevel k)).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [CircleEDCode.energyLevelCount_def]
    rw [hsum]
    exact Finset.card_le_card hsub
  have heop_ge : (∑ k ∈ Finset.Iic j, (E.energyLevelCount k : ℝ)) / E.F.M ≤
      avgEOP E.F.toNmCode E.k₁ E.k₂ E.B := by
    rw [avgEOP_eq_sum_ite]
    have hsum_ite : ∑ i : Fin E.F.M,
        (if codewordEnergy E.F.toNmCode E.k₁ E.k₂ i < E.B then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : Fin E.F.M ↦
          codewordEnergy E.F.toNmCode E.k₁ E.k₂ i < E.B).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_ite]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
  linarith [E.avgEOP_le]

private abbrev bnd_K : CircleConstellation where
  C := 2
  C_pos := by norm_num
  P := 2
  P_pos := by norm_num
  A := ![2, 1]
  A_pos c := by fin_cases c <;> norm_num
  A_le_P c := by fin_cases c <;> norm_num
  A_strictAnti := by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  L := fun _ ↦ 2
  L_pos _ := by norm_num
  α := ![0, 0]
  α_mem c := by fin_cases c <;> exact ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
  r := ![1 / 4, 1 / 4]
  r_pos c := by fin_cases c <;> norm_num
  interLayer_sep := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢ ; norm_num
  intraLayer_sep := by
    intro c _; fin_cases c <;> simp [Real.sin_pi_div_two] <;> norm_num

private def bnd_w : Fin 2 → Fin 2 → Σ _c : Fin 2, Fin 2
  | 0 => ![⟨1, 0⟩, ⟨1, 1⟩]
  | 1 => ![⟨0, 0⟩, ⟨0, 1⟩]

private abbrev bnd_F : CircleCodeFamily bnd_K where
  n := 2
  n_pos := by norm_num
  M := 2
  M_pos := by norm_num
  wordIndex := bnd_w
  wordIndex_inj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrFun hij 0; simp [bnd_w] at h0
    · have h0 := congrFun hij 0; simp [bnd_w] at h0
    · rfl

/-- Counterexample showing `lemma_B_achievable` fails at the equality boundary
`δ = (∑_{k ≤ 0} y_k) / M` (`C = 2`, `L = ![2, 2]`, `n = 2`, `M = 2`, `0 < ε < 1`,
`δ = 1/2 = y_0 / M`, `ē_0 = 4 < 10 = B`). -/
theorem exists_counterexample_B_achievable_boundary :
    ∃ (E : CircleEDCode) (j : Fin E.numEnergyLevels),
      E.K.C = 2 ∧ (∀ c : Fin E.K.C, E.K.L c = 2) ∧
        E.F.n = 2 ∧ E.F.M = 2 ∧
        0 < E.ε ∧ E.ε < 1 ∧
        E.δ = (∑ k ∈ Finset.Iic j, (E.energyLevelCount k : ℝ)) / E.F.M ∧
        E.energyLevel j < E.B := by
  classical
  have he0 : codewordEnergy bnd_F.toNmCode 1 1 0 = 4 := by
    rw [codewordEnergy_def]; simp [Fin.sum_univ_two, CircleConstellation.norm_symbol, bnd_w]
    norm_num
  have he1 : codewordEnergy bnd_F.toNmCode 1 1 1 = 40 := by
    rw [codewordEnergy_def]; simp [Fin.sum_univ_two, CircleConstellation.norm_symbol, bnd_w]
    norm_num
  have heop : avgEOP bnd_F.toNmCode 1 1 10 = 1 / 2 := by
    rw [avgEOP_eq_sum_ite, Fin.sum_univ_two, he0, he1]; norm_num
  let E : CircleEDCode :=
    { K := bnd_K
      F := bnd_F
      σ := 1
      σ_pos := one_pos
      k₁ := 1
      k₁_pos := one_pos
      k₂ := 1
      k₂_pos := one_pos
      ε := avgDEP bnd_F.toNmCode 1
      ε_nonneg := avgDEP_nonneg _ _
      ε_le_one := avgDEP_le_one _ _
      B := 10
      δ := 1 / 2
      δ_nonneg := by norm_num
      δ_le_one := by norm_num
      avgDEP_le := le_rfl
      avgEOP_le := heop.le }
  have himg : E.energyImage = {4, 40} := by
    rw [CircleEDCode.energyImage_def]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.exists_fin_two, E]
    rw [he0, he1]
    tauto
  have hcard : E.numEnergyLevels = 2 := by
    rw [CircleEDCode.numEnergyLevels_def, himg]
    exact Finset.card_pair (by norm_num)
  let j0 : Fin E.numEnergyLevels := ⟨0, E.numEnergyLevels_pos⟩
  have hj0_val : E.energyLevel j0 = 4 := by
    have hmem0 := E.energyLevel_mem j0
    let hj1 : Fin E.numEnergyLevels := ⟨1, by omega⟩
    have hmem1 := E.energyLevel_mem hj1
    have hlt_idx : j0 < hj1 := by change (0 : ℕ) < 1; exact one_pos
    have hlt : E.energyLevel j0 < E.energyLevel hj1 := E.energyLevel_strictMono hlt_idx
    rw [himg, Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1 <;> linarith
  have hcnt0 : E.energyLevelCount j0 = 1 := by
    rw [CircleEDCode.energyLevelCount_def, Finset.card_filter, Fin.sum_univ_two]
    simp only [E, he0, he1, hj0_val]
    norm_num
  have hIic : Finset.Iic j0 = {j0} := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, j0]; omega
  refine ⟨E, j0, rfl, fun _ ↦ rfl, rfl, rfl,
    zero_lt_avgDEP_circle bnd_F one_pos, avgDEP_circle_lt_one bnd_F one_pos, ?_, ?_⟩
  · rw [hIic, Finset.sum_singleton, hcnt0]
    norm_num [E]
  · rw [hj0_val]
    norm_num [E]

/-! ### Outer-layer energy dominance and phase-shift invariance -/

/-- Outer-layer energy dominance for code families over the same constellation: concentrating all
mass on layer `0` (maximal amplitude `A_0`) maximizes energy and minimizes EOP among codes of the
same block length. -/
theorem lemma_max_energy_family {K : CircleConstellation} (F F' : CircleCodeFamily K)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (B : ℝ)
    (hF : ∀ c : Fin K.C, c.val ≠ 0 → F.layerProb c = 0) (hn : F'.n = F.n) :
    avgEOP F.toNmCode k₁ k₂ B ≤ avgEOP F'.toNmCode k₁ k₂ B := by
  classical
  let c₀ : Fin K.C := ⟨0, K.C_pos⟩
  let E_max : ℝ := k₁ * (F.n : ℝ) * K.A c₀ ^ 2 + k₂ * (F.n : ℝ) * K.A c₀ ^ 4
  have hF_const : ∀ i : Fin F.M, codewordEnergy F.toNmCode k₁ k₂ i = E_max := by
    intro i
    have hzero : ∀ c : Fin K.C, c.val ≠ 0 → ∀ ℓ : Fin (K.L c),
        codewordTypeReal F.toNmCode i (K.symbol c ℓ) = 0 := by
      intro c hc ℓ
      have hct0 : codeTypeReal F.toNmCode (K.symbol c ℓ) = 0 := by
        have hsum0 := hF c hc
        rw [CircleCodeFamily.layerProb_def] at hsum0
        have := Finset.sum_eq_zero_iff_of_nonneg
          (fun ℓ' _ ↦ codeTypeReal_nonneg F.toNmCode (K.symbol c ℓ')) |>.mp hsum0
        exact this ℓ (Finset.mem_univ ℓ)
      rw [codeTypeReal_def] at hct0
      have hMpos : (0 : ℝ) < F.M := Nat.cast_pos.mpr F.M_pos
      have hsum := div_eq_zero_iff.mp hct0 |>.resolve_right hMpos.ne'
      exact Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ codewordTypeReal_nonneg F.toNmCode j (K.symbol c ℓ)) |>.mp hsum i
        (Finset.mem_univ i)
    have hsum_c0 : ∑ ℓ : Fin (K.L c₀), codewordTypeReal F.toNmCode i (K.symbol c₀ ℓ) = 1 := by
      have htot := sum_codewordTypeReal F.toNmCode i
      rw [F.toNmCode_X, K.sum_alphabet] at htot
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)] at htot
      have hrest : ∑ c ∈ Finset.univ.erase c₀,
          ∑ ℓ : Fin (K.L c), codewordTypeReal F.toNmCode i (K.symbol c ℓ) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun ℓ _ ↦ hzero c ?_ ℓ
        intro hval
        exact (Finset.mem_erase.mp hc).1 (Fin.ext hval)
      linarith
    rw [codewordEnergy_eq_sum_type, F.toNmCode_X, K.sum_alphabet, K.sum_alphabet]
    simp_rw [CircleConstellation.norm_symbol]
    have hsum_pow : ∀ p : ℕ, (∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
          (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ p) =
        (F.n : ℝ) * K.A c₀ ^ p := fun p ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
      have hrest : ∑ c ∈ Finset.univ.erase c₀, ∑ ℓ : Fin (K.L c),
            (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ p = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hval : c.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
        simp [hzero c hval ℓ]
      rw [hrest, add_zero]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_c0, mul_one]
    rw [hsum_pow 2, hsum_pow 4]
    dsimp only [E_max]
    ring
  have hF'_le : ∀ i' : Fin F'.M, codewordEnergy F'.toNmCode k₁ k₂ i' ≤ E_max := by
    intro i'
    rw [codewordEnergy_def]
    simp_rw [CircleConstellation.norm_symbol]
    have hA_le : ∀ m : Fin F'.n, K.A (F'.wordIndex i' m).1 ≤ K.A c₀ := fun m ↦ by
      rcases eq_or_lt_of_le (show c₀ ≤ (F'.wordIndex i' m).1 from Nat.zero_le _) with h0 | hlt
      · exact (congrArg K.A h0.symm).le
      · exact (K.A_strictAnti hlt).le
    have h2 : ∑ m : Fin F'.n, K.A (F'.wordIndex i' m).1 ^ 2 ≤ (F.n : ℝ) * K.A c₀ ^ 2 := by
      calc
        ∑ m : Fin F'.n, K.A (F'.wordIndex i' m).1 ^ 2
            ≤ ∑ _m : Fin F'.n, K.A c₀ ^ 2 := Finset.sum_le_sum fun m _ ↦
              pow_le_pow_left₀ (K.A_pos _).le (hA_le m) 2
        _ = (F.n : ℝ) * K.A c₀ ^ 2 := by simp [hn]
    have h4 : ∑ m : Fin F'.n, K.A (F'.wordIndex i' m).1 ^ 4 ≤ (F.n : ℝ) * K.A c₀ ^ 4 := by
      calc
        ∑ m : Fin F'.n, K.A (F'.wordIndex i' m).1 ^ 4
            ≤ ∑ _m : Fin F'.n, K.A c₀ ^ 4 := Finset.sum_le_sum fun m _ ↦
              pow_le_pow_left₀ (K.A_pos _).le (hA_le m) 4
        _ = (F.n : ℝ) * K.A c₀ ^ 4 := by simp [hn]
    have hk2_part : k₂ * ∑ m : Fin F'.n, K.A (F'.wordIndex i' m).1 ^ 4 ≤
        k₂ * ((F.n : ℝ) * K.A c₀ ^ 4) := mul_le_mul_of_nonneg_left h4 hk₂.le
    have hk1_part : k₁ * ∑ m : Fin F'.n, K.A (F'.wordIndex i' m).1 ^ 2 ≤
        k₁ * ((F.n : ℝ) * K.A c₀ ^ 2) := mul_le_mul_of_nonneg_left h2 hk₁.le
    linarith
  by_cases hlt : E_max < B
  · have hlhs : avgEOP F.toNmCode k₁ k₂ B = 1 := by
      rw [avgEOP_eq_sum_ite]
      have hite : ∀ i : Fin F.M,
          (if codewordEnergy F.toNmCode k₁ k₂ i < B then (1 : ℝ) else 0) = 1 := fun i ↦ by
        rw [hF_const i]; simp [hlt]
      simp_rw [hite, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        div_self (Nat.cast_ne_zero (R := ℝ).mpr F.M_pos.ne')]
    have hrhs : avgEOP F'.toNmCode k₁ k₂ B = 1 := by
      rw [avgEOP_eq_sum_ite]
      have hall : ∀ i' : Fin F'.M,
          (if codewordEnergy F'.toNmCode k₁ k₂ i' < B then (1 : ℝ) else 0) = 1 := fun i' ↦ by
        simp [lt_of_le_of_lt (hF'_le i') hlt]
      simp_rw [hall, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        div_self (Nat.cast_ne_zero (R := ℝ).mpr F'.M_pos.ne')]
    rw [hlhs, hrhs]
  · have hlhs : avgEOP F.toNmCode k₁ k₂ B = 0 := by
      rw [avgEOP_eq_sum_ite]
      have hite : ∀ i : Fin F.M,
          (if codewordEnergy F.toNmCode k₁ k₂ i < B then (1 : ℝ) else 0) = 0 := fun i ↦ by
        rw [hF_const i]; simp [hlt]
      simp_rw [hite]
      simp
    rw [hlhs]
    exact avgEOP_nonneg F'.toNmCode k₁ k₂ B

/-- Outer-layer energy dominance for `CircleEDCode`: concentrating all mass on layer `0`
yields EOP at most that of any other `CircleEDCode` on the same constellation with the same
block length and energy constants. -/
theorem lemma_max_energy (E E' : CircleEDCode) (hK : E'.K = E.K)
    (hF : ∀ c : Fin E.K.C, c.val ≠ 0 → E.F.layerProb c = 0)
    (hn : E'.F.n = E.F.n) (hk₁ : E'.k₁ = E.k₁) (hk₂ : E'.k₂ = E.k₂) (hB : E'.B = E.B) :
    avgEOP E.toNmCode E.k₁ E.k₂ E.B ≤ avgEOP E'.toNmCode E'.k₁ E'.k₂ E'.B := by
  rcases E' with ⟨K', F', σ', hσ', k₁', hk₁', k₂', hk₂', ε', hε0', hε1', B', δ', hδ0', hδ1',
    hdep', heop'⟩
  dsimp only at hK hn hk₁ hk₂ hB
  subst hK hk₁ hk₂ hB
  exact lemma_max_energy_family E.F F' E.k₁_pos E.k₂_pos E.B hF hn

private lemma codewordTypeReal_withPhase {K : CircleConstellation} (F : CircleCodeFamily K)
    (α' : Fin K.C → ℝ) (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi))
    (i : Fin F.M) (c : Fin K.C) (ℓ : Fin (K.L c)) :
    codewordTypeReal (F.withPhase α' hα').toNmCode i ((K.withPhase α' hα').symbol c ℓ) =
      codewordTypeReal F.toNmCode i (K.symbol c ℓ) := by
  classical
  rw [codewordTypeReal_def, codewordTypeReal_def, codewordCount_def, codewordCount_def]
  have hset : (Finset.univ.filter fun m : Fin F.n ↦
        (F.withPhase α' hα').toNmCode.codeword i m = (K.withPhase α' hα').symbol c ℓ) =
      Finset.univ.filter fun m : Fin F.n ↦ F.toNmCode.codeword i m = K.symbol c ℓ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CircleCodeFamily.withPhase_wordIndex]
    rw [(K.withPhase α' hα').symbol_injective.eq_iff (a := F.wordIndex i m) (b := ⟨c, ℓ⟩),
      K.symbol_injective.eq_iff (a := F.wordIndex i m) (b := ⟨c, ℓ⟩)]
  rw [hset]

/-- Strong phase-shift invariance: arbitrary per-layer phase shifts leave average DEP, average
EOP, and information rate unchanged. -/
theorem lemma_alpha_immaterial_strong {K : CircleConstellation} (F : CircleCodeFamily K)
    (α' : Fin K.C → ℝ) (hα' : ∀ c, α' c ∈ Set.Icc 0 (2 * Real.pi))
    {σ : ℝ} (hσ : 0 < σ) (k₁ k₂ B : ℝ) :
    avgDEP (F.withPhase α' hα').toNmCode σ = avgDEP F.toNmCode σ ∧
      avgEOP (F.withPhase α' hα').toNmCode k₁ k₂ B = avgEOP F.toNmCode k₁ k₂ B ∧
      infoRate (F.withPhase α' hα').toNmCode = infoRate F.toNmCode := by
  refine ⟨?_, ?_, ?_⟩
  · rw [avgDEP_circle (F.withPhase α' hα') hσ, avgDEP_circle F hσ]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun c _ ↦ by
      congr 2
      refine Finset.sum_congr rfl fun ℓ _ ↦ codewordTypeReal_withPhase F α' hα' i c ℓ
  · rw [avgEOP_circle_eq (F.withPhase α' hα') k₁ k₂ B, avgEOP_circle_eq F k₁ k₂ B]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : ∀ p : ℕ, (∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
          (F.n : ℝ) * codewordTypeReal (F.withPhase α' hα').toNmCode i
            ((K.withPhase α' hα').symbol c ℓ) * K.A c ^ p) =
        ∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
          (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ p := fun p ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [codewordTypeReal_withPhase]
    simp only [CircleConstellation.withPhase_C, CircleConstellation.withPhase_L]
    rw [hs 2, hs 4]
  · simp [infoRate_def]

/-- Wrapped phase offsets for a global constellation rotation by `ω`. -/
@[expose] def rotatedPhase (K : CircleConstellation) (ω : ℝ) (c : Fin K.C) : ℝ :=
  Int.fract ((K.α c + ω) / (2 * Real.pi)) * (2 * Real.pi)

/-- Wrapped rotated phases lie in `[0, 2π]`. -/
theorem rotatedPhase_mem (K : CircleConstellation) (ω : ℝ) (c : Fin K.C) :
    rotatedPhase K ω c ∈ Set.Icc 0 (2 * Real.pi) := by
  rw [rotatedPhase, Set.mem_Icc]
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact ⟨mul_nonneg (Int.fract_nonneg _) h2pi.le,
    mul_le_of_le_one_left h2pi.le (Int.fract_lt_one _).le⟩

/-- Rotate every symbol of `K` by `exp (I * ω)`. -/
@[expose, reducible] def CircleConstellation.rotate (K : CircleConstellation) (ω : ℝ) :
    CircleConstellation :=
  K.withPhase (rotatedPhase K ω) (rotatedPhase_mem K ω)

/-- Rotating `K` multiplies every symbol by `exp (I * ω)`. -/
theorem CircleConstellation.rotate_symbol (K : CircleConstellation) (ω : ℝ)
    (c : Fin K.C) (ℓ : Fin (K.L c)) :
    (K.rotate ω).symbol c ℓ = Complex.exp (Complex.I * (ω : ℂ)) * K.symbol c ℓ := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrot : rotatedPhase K ω c =
      (K.α c + ω) - (⌊(K.α c + ω) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
    rw [rotatedPhase, Int.fract]
    field_simp [h2pi]
  rw [CircleConstellation.symbol_def, CircleConstellation.symbol_def]
  simp only [CircleConstellation.rotate, CircleConstellation.withPhase_L, hrot]
  set k : ℤ := ⌊(K.α c + ω) / (2 * Real.pi)⌋
  have hexp_eq :
      Complex.I * (((2 * Real.pi / K.L c) * (ℓ : ℝ) +
          ((K.α c + ω) - (k : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) =
        Complex.I * (ω : ℂ) +
          Complex.I * (((2 * Real.pi / K.L c) * (ℓ : ℝ) + K.α c : ℝ) : ℂ) -
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp_eq, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.exp_add]
  ring

/-- Global rotation invariance: rotating all symbols by `exp (I * ω)` preserves average DEP,
average EOP, and information rate. -/
theorem lemma_alpha_immaterial {K : CircleConstellation} (F : CircleCodeFamily K)
    (ω : ℝ) {σ : ℝ} (hσ : 0 < σ) (k₁ k₂ B : ℝ) :
    (∀ (c : Fin K.C) (ℓ : Fin (K.L c)),
        (K.rotate ω).symbol c ℓ = Complex.exp (Complex.I * (ω : ℂ)) * K.symbol c ℓ) ∧
      avgDEP (F.withPhase (rotatedPhase K ω) (rotatedPhase_mem K ω)).toNmCode σ =
        avgDEP F.toNmCode σ ∧
      avgEOP (F.withPhase (rotatedPhase K ω) (rotatedPhase_mem K ω)).toNmCode k₁ k₂ B =
        avgEOP F.toNmCode k₁ k₂ B ∧
      infoRate (F.withPhase (rotatedPhase K ω) (rotatedPhase_mem K ω)).toNmCode =
        infoRate F.toNmCode :=
  ⟨K.rotate_symbol ω,
    lemma_alpha_immaterial_strong F (rotatedPhase K ω) (rotatedPhase_mem K ω) hσ k₁ k₂ B⟩

/-! ### Achievable region theorem -/

/-- Construct a `CircleEDCode` from a `CircleCodeFamily K` satisfying the DEP and EOP
threshold inequalities. -/
@[expose, reducible] def CircleCodeFamily.toCircleEDCode {K : CircleConstellation}
    (F : CircleCodeFamily K) {σ k₁ k₂ ε B δ : ℝ} (hσ : 0 < σ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hDEP : 1 - (∑ i : Fin F.M, ∏ c : Fin K.C, (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
        ((F.n : ℝ) * ∑ ℓ : Fin (K.L c),
          codewordTypeReal F.toNmCode i (K.symbol c ℓ))) / F.M ≤ ε)
    (hEOP : (∑ i : Fin F.M,
        if k₁ * (∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
            (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ 2) +
          k₂ * (∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
            (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ 4) < B
        then (1 : ℝ) else 0) / F.M ≤ δ) : CircleEDCode where
  K := K
  F := F
  σ := σ
  σ_pos := hσ
  k₁ := k₁
  k₁_pos := hk₁
  k₂ := k₂
  k₂_pos := hk₂
  ε := ε
  ε_nonneg := hε0
  ε_le_one := hε1
  B := B
  δ := δ
  δ_nonneg := hδ0
  δ_le_one := hδ1
  avgDEP_le := by rw [avgDEP_circle F hσ]; exact hDEP
  avgEOP_le := by rw [avgEOP_circle_eq F k₁ k₂ B]; exact hEOP

/-- Achievable information-energy region theorem: any `CircleCodeFamily K` satisfying the DEP
inequality (`hDEP`), EOP inequality (`hEOP`), and single-symbol layer domain guard (`h1`)
yields a valid `CircleEDCode` (and `NmEDCode`) and automatically satisfies the per-layer symbol
bounds and rate upper bound. -/
theorem theorem_achievable_region {K : CircleConstellation} (F : CircleCodeFamily K)
    {σ k₁ k₂ ε B δ : ℝ} (hσ : 0 < σ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : ∀ c : Fin K.C, K.L c = 1 → K.r c ≤ 2 * K.A c)
    (hDEP : 1 - (∑ i : Fin F.M, ∏ c : Fin K.C, (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
        ((F.n : ℝ) * ∑ ℓ : Fin (K.L c),
          codewordTypeReal F.toNmCode i (K.symbol c ℓ))) / F.M ≤ ε)
    (hEOP : (∑ i : Fin F.M,
        if k₁ * (∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
            (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ 2) +
          k₂ * (∑ c : Fin K.C, ∑ ℓ : Fin (K.L c),
            (F.n : ℝ) * codewordTypeReal F.toNmCode i (K.symbol c ℓ) * K.A c ^ 4) < B
        then (1 : ℝ) else 0) / F.M ≤ δ) :
    (∃ E : CircleEDCode, E.toNmEDCode.toNmCode = F.toNmCode ∧
        E.σ = σ ∧ E.k₁ = k₁ ∧ E.k₂ = k₂ ∧ E.ε = ε ∧ E.B = B ∧ E.δ = δ) ∧
      (∀ c : Fin K.C, K.L c ≤ ⌊Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c)))⌋₊) ∧
      infoRate F.toNmCode ≤
        Real.logb 2 (∑ c : Fin K.C,
          (⌊Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c)))⌋₊ : ℝ)) :=
  ⟨⟨F.toCircleEDCode hσ hk₁ hk₂ hε0 hε1 hδ0 hδ1 hDEP hEOP, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun c ↦ lemma_lc K c (h1 c), lemma_achievable_R_new F h1⟩

/-- Realizability of any admissible target tuple `(R, B, ε, δ)` with `0 ≤ R`, `0 < ε ≤ 1`,
`0 ≤ δ ≤ 1` by a concrete single-layer `CircleEDCode` for any channel parameters
`σ, k₁, k₂ > 0`. -/
theorem exists_circleCode_achieving {R B ε δ σ k₁ k₂ : ℝ} (hR : 0 ≤ R)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hσ : 0 < σ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ∃ E : CircleEDCode,
      R ≤ infoRate E.F.toNmCode ∧
        E.B = B ∧ E.ε = ε ∧ E.δ = δ ∧ E.σ = σ ∧ E.k₁ = k₁ ∧ E.k₂ = k₂ := by
  let L₀ : ℕ := Nat.ceil ((2 : ℝ) ^ R) + 1
  have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR
  have hceil_ge1 : 1 ≤ Nat.ceil ((2 : ℝ) ^ R) := by
    have : (1 : ℝ) ≤ Nat.ceil ((2 : ℝ) ^ R) := le_trans h2R_ge1 (Nat.le_ceil _)
    exact_mod_cast this
  have hL₀_ge2 : 2 ≤ L₀ := by omega
  have hL₀_pos : 0 < L₀ := by omega
  have hsin_pos : 0 < Real.sin (Real.pi / L₀) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.mpr hL₀_pos)) ?_
    have hL₀_real : (2 : ℝ) ≤ L₀ := by exact_mod_cast hL₀_ge2
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hL₀_pos)]
    nlinarith [Real.pi_pos]
  let r₀ : ℝ := Real.sqrt (σ ^ 2 * Real.log (1 / ε)) + 1
  have hlog_nn : 0 ≤ σ ^ 2 * Real.log (1 / ε) :=
    mul_nonneg (sq_nonneg σ) (Real.log_nonneg ((one_le_div hε0).mpr hε1))
  have hr₀_pos : 0 < r₀ := by
    have : 0 ≤ Real.sqrt (σ ^ 2 * Real.log (1 / ε)) := Real.sqrt_nonneg _
    linarith
  let A₀ : ℝ := max 1 (max (r₀ / Real.sin (Real.pi / L₀) + 1) (B / k₁ + 1))
  have hA₀_ge1 : 1 ≤ A₀ := le_max_left _ _
  have hA₀_pos : 0 < A₀ := by linarith
  have hA₀_sep : r₀ < A₀ * Real.sin (Real.pi / L₀) := by
    have h1 : r₀ / Real.sin (Real.pi / L₀) + 1 ≤ A₀ :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    rw [← div_lt_iff₀ hsin_pos]
    linarith
  have hA₀_en : B < k₁ * A₀ ^ 2 + k₂ * A₀ ^ 4 := by
    have h1 : B / k₁ + 1 ≤ A₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hk1A : B < k₁ * A₀ := by rw [mul_comm k₁ A₀, ← div_lt_iff₀ hk₁]; linarith
    have hA2 : A₀ ≤ A₀ ^ 2 := by nlinarith
    have hk2 : 0 < k₂ * A₀ ^ 4 := mul_pos hk₂ (pow_pos hA₀_pos 4)
    nlinarith
  let K : CircleConstellation :=
    { C := 1
      C_pos := one_pos
      P := A₀
      P_pos := hA₀_pos
      A := fun _ ↦ A₀
      A_pos := fun _ ↦ hA₀_pos
      A_le_P := fun _ ↦ le_rfl
      A_strictAnti := fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
      L := fun _ ↦ L₀
      L_pos := fun _ ↦ hL₀_pos
      α := fun _ ↦ 0
      α_mem := fun _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
      r := fun _ ↦ r₀
      r_pos := fun _ ↦ hr₀_pos
      interLayer_sep := fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
      intraLayer_sep := fun _ _ ↦ hA₀_sep }
  let F : CircleCodeFamily K :=
    { n := 1
      n_pos := one_pos
      M := L₀
      M_pos := hL₀_pos
      wordIndex := fun i _ ↦ ⟨⟨0, one_pos⟩, i⟩
      wordIndex_inj := fun i j hij ↦ by
        have h := congrFun hij ⟨0, one_pos⟩
        exact Fin.ext (by simpa using congrArg (fun p ↦ p.2.1) h) }
  have hDEP : avgDEP F.toNmCode σ ≤ ε := by
    rw [avgDEP_circle F hσ]
    have hsum : ∀ i : Fin F.M, (∑ ℓ : Fin (K.L ⟨0, one_pos⟩),
        codewordTypeReal F.toNmCode i (K.symbol ⟨0, one_pos⟩ ℓ)) = 1 := fun i ↦ by
      have htot := sum_codewordTypeReal F.toNmCode i
      rw [F.toNmCode_X, K.sum_alphabet, Fintype.sum_unique] at htot
      exact htot
    have hprod : ∀ i : Fin F.M,
        (∏ c : Fin K.C, (1 - Real.exp (-(K.r c) ^ 2 / σ ^ 2)) ^
          ((F.n : ℝ) * ∑ ℓ : Fin (K.L c), codewordTypeReal F.toNmCode i (K.symbol c ℓ))) =
        1 - Real.exp (-r₀ ^ 2 / σ ^ 2) := fun i ↦ by
      have hc : (default : Fin K.C) = ⟨0, one_pos⟩ := Subsingleton.elim _ _
      rw [Fintype.prod_unique, hc, hsum i]
      dsimp only [F, K]
      simp
    simp_rw [hprod, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr F.M_pos.ne')]
    have hr₀_sq : σ ^ 2 * Real.log (1 / ε) < r₀ ^ 2 := by
      dsimp only [r₀]
      have hsq := Real.sq_sqrt hlog_nn
      have hnn := Real.sqrt_nonneg (σ ^ 2 * Real.log (1 / ε))
      nlinarith
    have hexp : Real.exp (-r₀ ^ 2 / σ ^ 2) ≤ ε := by
      have hlt : -r₀ ^ 2 / σ ^ 2 < Real.log ε := by
        rw [one_div, Real.log_inv] at hr₀_sq
        have hs2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
        rw [neg_div, neg_lt, lt_div_iff₀' hs2]
        linarith
      have := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log hε0] at this
      exact this.le
    linarith
  have hEOP : avgEOP F.toNmCode k₁ k₂ B ≤ δ := by
    classical
    rw [avgEOP_eq_sum_ite]
    have hzero : ∀ i : Fin F.M,
        (if codewordEnergy F.toNmCode k₁ k₂ i < B then (1 : ℝ) else 0) = 0 := fun i ↦ by
      refine ite_eq_right ?_
      rw [codewordEnergy_def]
      simp only [F, K, CircleConstellation.norm_symbol, Fintype.sum_unique]
      linarith [hA₀_en]
    simp_rw [hzero]
    simpa using hδ0
  refine ⟨{
    K := K
    F := F
    σ := σ
    σ_pos := hσ
    k₁ := k₁
    k₁_pos := hk₁
    k₂ := k₂
    k₂_pos := hk₂
    ε := ε
    ε_nonneg := hε0.le
    ε_le_one := hε1
    B := B
    δ := δ
    δ_nonneg := hδ0
    δ_le_one := hδ1
    avgDEP_le := hDEP
    avgEOP_le := hEOP }, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [infoRate_def]
  simp only [F, Nat.cast_one, div_one]
  have h2R_le : (2 : ℝ) ^ R ≤ (L₀ : ℝ) := by
    have := Nat.le_ceil ((2 : ℝ) ^ R)
    push_cast [L₀]
    linarith
  calc
    R = Real.logb 2 ((2 : ℝ) ^ R) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ ≤ Real.logb 2 (L₀ : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2R_le

end Papers.arxiv_2211_05873

end
