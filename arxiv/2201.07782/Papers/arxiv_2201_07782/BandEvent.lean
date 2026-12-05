module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07782.Policy

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Separated Gaussian Fluctuation Bands for GP-C-OCBA

This module proves Kolmogorov's maximal inequality for independent centered `L²` random variables
and constructs the full-measure separated Gaussian fluctuation-band event `gpCOcbaGoodEvent`
supporting the unconditional infinite-sampling proofs for GP-C-OCBA in
Sait Cakmak, Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with Gaussian Processes*
(`arXiv:2201.07782v1`, Section 6.1) in Lean with standard axioms.

## Main declarations

- **Block geometry and fluctuation margins**: `bandStart`, `bandMid`, `four_le_bandStart`,
  `bandStart_strictMono`, `tendsto_bandStart_atTop`, `bandDelta`, `bandDeltaMax`, `bandAlpha`,
  `bandDelta_pos`, `le_bandDeltaMax`, `bandAlpha_lower`, `bandAlpha_gap`.
- **Separated-band event**: `bandEvent`, `gpCOcbaGoodEvent`, `gpCOcbaGoodEvent_def`,
  `mem_sllnEvent_of_mem_gpCOcbaGoodEvent`, `frequently_bandEvent_of_mem_gpCOcbaGoodEvent`,
  `ae_gpCOcbaGoodEvent`.

## Source correspondence

- Section 6.1: disjoint-block Borel–Cantelli
  fluctuation bands resolving the tied-mean crossing gap in Appendix B without extra hypotheses.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2201_07782

/-! ### 1. Kolmogorov Maximal Inequality and Disjoint-Block Independence -/

section MaximalInequalityAndBlocks

private lemma measurable_abs_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω ↦ |f ω|) := continuous_abs.measurable.comp hf

private lemma kolmogorov_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Fin m → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) {v : ℝ} (hv0 : 0 ≤ v)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P ≤ v) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ j : Fin m, ε ≤ |∑ i ∈ Finset.Iic j, X i ω|} ≤ (m : ℝ) * v / ε ^ 2 := by
  rcases m with _ | n
  · have heq : {ω | ∃ j : Fin 0, ε ≤ |∑ i ∈ Finset.Iic j, X i ω|} = ∅ := by ext ω; simp
    rw [heq, measureReal_empty]; positivity
  let S (j : Fin (n + 1)) (ω : Ω) : ℝ := ∑ i ∈ Finset.Iic j, X i ω
  let R (j : Fin (n + 1)) (ω : Ω) : ℝ := ∑ i ∈ Finset.Ioi j, X i ω
  let S_top (ω : Ω) : ℝ := ∑ i : Fin (n + 1), X i ω
  have hsplit : ∀ j ω, S_top ω = S j ω + R j ω := fun j ω ↦ by
    have hu : Finset.Iic j ∪ Finset.Ioi j = Finset.univ := by ext i; simp [le_or_gt]
    have hd : Disjoint (Finset.Iic j) (Finset.Ioi j) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ (Finset.mem_Iic.mp h1).not_gt (Finset.mem_Ioi.mp h2)
    dsimp [S_top, S, R]; rw [← Finset.sum_union hd, hu]
  have hsum_L2 : ∀ s : Finset (Fin (n + 1)), MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 P := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      simp only [Finset.sum_cons]
      change MemLp (X i + fun ω ↦ ∑ k ∈ s, X k ω) 2 P; exact (hL2 i).add ih
  have hStop_int : Integrable (fun ω ↦ (S_top ω) ^ 2) P := (hsum_L2 Finset.univ).integrable_sq
  have hmul_int : ∀ i k : Fin (n + 1), Integrable (fun ω ↦ X i ω * X k ω) P :=
    fun i k ↦ (hL2 i).integrable_mul (hL2 k)
  have hStop_var : ∫ ω, (S_top ω) ^ 2 ∂P ≤ ((n + 1 : ℕ) : ℝ) * v := by
    have hsq_exp : (fun ω ↦ (S_top ω) ^ 2) =
        fun ω ↦ ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), X i ω * X k ω := by
      ext ω; simp [S_top, sq, Finset.sum_mul_sum]
    rw [hsq_exp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hmul_int i k]
    have hrow : ∀ i : Fin (n + 1), (∫ ω, ∑ k : Fin (n + 1), X i ω * X k ω ∂P) ≤ v := fun i ↦ by
      rw [integral_finsetSum _ fun k _ ↦ hmul_int i k,
        Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      · simpa [sq] using hvar i
      · have h0 := (hind.indepFun (Ne.symm hki)).integral_mul_eq_mul_integral
          (hmeas i).aestronglyMeasurable (hmeas k).aestronglyMeasurable
        change ∫ ω, X i ω * X k ω ∂P = (∫ ω, X i ω ∂P) * (∫ ω, X k ω ∂P) at h0
        rw [h0, hmean i, zero_mul]
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans (by simp)
  let B (j : Fin (n + 1)) : Set Ω :=
    {ω | ε ≤ |S j ω|} ∩ ⋂ i : {i : Fin (n + 1) // i < j}, {ω | |S i.1 ω| < ε}
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦ Finset.measurable_sum _ fun i _ ↦ hmeas i
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦ MeasurableSet.inter
    (measurableSet_le measurable_const (measurable_abs_comp (hS_meas j)))
    (MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_abs_comp (hS_meas i.1)) measurable_const)
  have hB_disj : ∀ {j₁ j₂ : Fin (n + 1)}, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := fun {j₁ j₂} hne ↦ by
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have h1' : ε ≤ |S j₁ ω| := h1.1; have h2' : ε ≤ |S j₂ ω| := h2.1
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact (Set.mem_iInter.mp h2.2 ⟨j₁, hlt⟩).not_ge h1'
    · exact hne rfl
    · exact (Set.mem_iInter.mp h1.2 ⟨j₂, hgt⟩).not_ge h2'
  let E : Set Ω := {ω | ∃ j : Fin (n + 1), ε ≤ |S j ω|}
  have hE_sub : E ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), B j := by
    intro ω ⟨j, hj⟩
    let cand := (Finset.univ : Finset (Fin (n + 1))).filter fun i ↦ ε ≤ |S i ω|
    have hne : cand.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    refine Set.mem_biUnion (Finset.mem_univ (cand.min' hne))
      ⟨(Finset.mem_filter.mp (Finset.min'_mem cand hne)).2, Set.mem_iInter.mpr fun ⟨i, hi⟩ ↦ ?_⟩
    by_contra hnot; exact hi.not_ge (Finset.min'_le cand i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hnot⟩))
  have hB_bound : ∀ j : Fin (n + 1),
      ε ^ 2 * P.real (B j) ≤ ∫ ω, (B j).indicator (fun ω' ↦ (S_top ω') ^ 2) ω ∂P := fun j ↦ by
    let U : Set (Fin (n + 1)) := {i | i ≤ j}; let V : Set (Fin (n + 1)) := {i | j < i}
    have hUV : Disjoint U V := Set.disjoint_left.mpr fun i h1 h2 ↦ by
      change i ≤ j at h1; change j < i at h2; exact h1.not_gt h2
    have hSU_blk : ∀ {i : Fin (n + 1)}, i ≤ j →
        Measurable[TauCeti.Probability.blockSigma X U] (S i) := fun {i} hi ↦ by
      let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma X U
      exact Finset.measurable_sum _ fun u hu ↦
        TauCeti.Probability.measurable_blockSigma_of_mem ((Finset.mem_Iic.mp hu).trans hi)
    have hBj_blk : Measurable[TauCeti.Probability.blockSigma X U] ((B j).indicator (S j)) := by
      let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma X U
      exact (hSU_blk le_rfl).indicator (MeasurableSet.inter
        (measurableSet_le measurable_const (measurable_abs_comp (hSU_blk le_rfl)))
        (MeasurableSet.iInter fun i ↦
          measurableSet_lt (measurable_abs_comp (hSU_blk i.2.le)) measurable_const))
    have hRj_blk : Measurable[TauCeti.Probability.blockSigma X V] (R j) := by
      let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma X V
      exact Finset.measurable_sum _ fun v_idx hv_idx ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_Ioi.mp hv_idx)
    have hind_UV : (B j).indicator (S j) ⟂ᵢ[P] R j := (IndepFun_iff _ _ P).mpr fun t1 t2 ht1 ht2 ↦
      ((TauCeti.Probability.indep_blockSigma_of_disjoint hind hmeas hUV).indepSet_of_measurableSet
        (hBj_blk.comap_le _ ht1) (hRj_blk.comap_le _ ht2)).measure_inter_eq_mul
    have hR_mean : ∫ ω, R j ω ∂P = 0 := by
      dsimp [R]; rw [integral_finsetSum _ fun i _ ↦ (hL2 i).integrable one_le_two]; simp [hmean]
    have hcross_zero : ∫ ω, (B j).indicator (S j) ω * R j ω ∂P = 0 := by
      have hprod := hind_UV.integral_mul_eq_mul_integral
        ((hS_meas j).indicator (hB_meas j)).aestronglyMeasurable
        (Finset.measurable_sum _ fun i _ ↦ hmeas i).aestronglyMeasurable
      change ∫ ω, (B j).indicator (S j) ω * R j ω ∂P =
        (∫ ω, (B j).indicator (S j) ω ∂P) * (∫ ω, R j ω ∂P) at hprod
      rw [hprod, hR_mean, mul_zero]
    have hBj_L2 : MemLp ((B j).indicator (S j)) 2 P := by
      refine (memLp_two_iff_integrable_sq
        ((hS_meas j).indicator (hB_meas j)).aestronglyMeasurable).mpr ?_
      have heq_sq : (fun ω ↦ ((B j).indicator (S j) ω) ^ 2) =
          (B j).indicator (fun ω ↦ (S j ω) ^ 2) := by ext ω; by_cases hω : ω ∈ B j <;> simp [hω]
      rw [heq_sq]; exact (hsum_L2 (Finset.Iic j)).integrable_sq.indicator (hB_meas j)
    have hcross_int : Integrable (fun ω ↦ 2 * ((B j).indicator (S j) ω * R j ω)) P :=
      (hBj_L2.integrable_mul (hsum_L2 (Finset.Ioi j))).const_mul 2
    have hconst_int : Integrable ((B j).indicator fun _ ↦ ε ^ 2) P :=
      (integrable_const (ε ^ 2)).indicator (hB_meas j)
    have hpt : ∀ ω, (B j).indicator (fun _ ↦ ε ^ 2) ω + 2 * ((B j).indicator (S j) ω * R j ω) ≤
        (B j).indicator (fun ω' ↦ (S_top ω') ^ 2) ω := fun ω ↦ by
      by_cases hω : ω ∈ B j
      · simp only [Set.indicator_of_mem hω, hsplit j ω]
        have h1 : ε ^ 2 ≤ (S j ω) ^ 2 := (pow_le_pow_left₀ hε.le hω.1 2).trans_eq (sq_abs _)
        nlinarith [sq_nonneg (R j ω)]
      · simp [Set.indicator_of_notMem hω]
    have hint_le := integral_mono
      (f := fun ω ↦ (B j).indicator (fun _ ↦ ε ^ 2) ω + 2 * ((B j).indicator (S j) ω * R j ω))
      (hconst_int.add hcross_int) (hStop_int.indicator (hB_meas j)) hpt
    rw [integral_add hconst_int hcross_int, integral_indicator_const _ (hB_meas j),
      smul_eq_mul, mul_comm _ (ε ^ 2), integral_const_mul, hcross_zero, mul_zero,
      add_zero] at hint_le
    exact hint_le
  have hsum_ind_le : ∀ ω, (∑ j : Fin (n + 1),
      (B j).indicator (fun ω' ↦ (S_top ω') ^ 2) ω) ≤ (S_top ω) ^ 2 := fun ω ↦ by
    by_cases hex : ∃ j₀ : Fin (n + 1), ω ∈ B j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hB_disj hne.symm) hj₀) (fun ω' ↦ (S_top ω') ^ 2))
        (fun h ↦ (h (Finset.mem_univ j₀)).elim), Set.indicator_of_mem hj₀]
    · push Not at hex; simp [Set.indicator_of_notMem (hex _), sq_nonneg]
  have hE_le : ε ^ 2 * P.real E ≤ ((n + 1 : ℕ) : ℝ) * v :=
    calc ε ^ 2 * P.real E
        ≤ ε ^ 2 * ∑ j : Fin (n + 1), P.real (B j) := by
          gcongr; exact (measureReal_mono hE_sub (measure_ne_top P _)).trans
            (measureReal_biUnion_finset_le Finset.univ B)
      _ = ∑ j : Fin (n + 1), ε ^ 2 * P.real (B j) := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin (n + 1), ∫ ω, (B j).indicator (fun ω' ↦ (S_top ω') ^ 2) ω ∂P :=
          Finset.sum_le_sum fun j _ ↦ hB_bound j
      _ = ∫ ω, (∑ j : Fin (n + 1), (B j).indicator (fun ω' ↦ (S_top ω') ^ 2) ω) ∂P :=
          (integral_finsetSum _ fun j _ ↦ hStop_int.indicator (hB_meas j)).symm
      _ ≤ ∫ ω, (S_top ω) ^ 2 ∂P :=
          integral_mono (integrable_finsetSum _ fun j _ ↦ hStop_int.indicator (hB_meas j))
            hStop_int hsum_ind_le
      _ ≤ ((n + 1 : ℕ) : ℝ) * v := hStop_var
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)

private lemma iIndepSet_of_measurableSet_blockSigma {Ω ι α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ i, Measurable (Z i)) {S : α → Set ι}
    (hdisj : ∀ {a₁ a₂}, a₁ ≠ a₂ → Disjoint (S a₁) (S a₂)) {E : α → Set Ω}
    (hE : ∀ a, MeasurableSet[TauCeti.Probability.blockSigma Z (S a)] (E a)) :
    iIndepSet E P := by
  classical
  have hE_amb : ∀ a, MeasurableSet (E a) := fun a ↦
    TauCeti.Probability.blockSigma_le (S a) (fun i _ ↦ hZ i) _ (hE a)
  rw [iIndepSet_iff_meas_biInter hE_amb]
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a₀ s ha₀ ih =>
    let T : Set ι := ⋃ a ∈ s, S a
    have hST : Disjoint (S a₀) T := Set.disjoint_left.mpr fun i hi hT ↦ by
      rcases Set.mem_iUnion₂.mp hT with ⟨a, ha, hia⟩
      exact Set.disjoint_left.mp (hdisj fun h : a₀ = a ↦ ha₀ (h.symm ▸ ha)) hi hia
    have hind_blk := TauCeti.Probability.indep_blockSigma_of_disjoint hind hZ hST
    have hT_meas : MeasurableSet[TauCeti.Probability.blockSigma Z T] (⋂ a ∈ s, E a) := by
      let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma Z T
      exact MeasurableSet.biInter s.countable_toSet fun a ha ↦
        TauCeti.Probability.blockSigma_mono
          (S := S a) (T := T) (Set.subset_biUnion_of_mem ha) _ (hE a)
    have hind_set := hind_blk.indepSet_of_measurableSet (hE a₀) hT_meas
    rw [Finset.set_biInter_insert, hind_set.measure_inter_eq_mul, ih, Finset.prod_insert ha₀]

end MaximalInequalityAndBlocks

/-! ### 2. Separated-Band Borel–Cantelli Event -/

section SeparatedBandEvent

/-- Starting index `A_r` of the `r`-th disjoint fluctuation block for multiplier `C_mult`. -/
def bandStart (C_mult : ℕ) : ℕ → ℕ
  | 0 => 4
  | r + 1 => C_mult * (bandStart C_mult r + (bandStart C_mult r) ^ 2) + 1

/-- Midpoint index `B_r = A_r + A_r^2` separating the head and tail of block `r`. -/
def bandMid (C_mult r : ℕ) : ℕ := bandStart C_mult r + (bandStart C_mult r) ^ 2

/-- Definitional unfolding of `bandMid`. -/
lemma bandMid_def (C_mult r : ℕ) :
    bandMid C_mult r = bandStart C_mult r + (bandStart C_mult r) ^ 2 := rfl

/-- Every block start index satisfies `4 ≤ bandStart C_mult r` when `1 ≤ C_mult`. -/
lemma four_le_bandStart {C_mult : ℕ} (hC : 1 ≤ C_mult) (r : ℕ) :
    4 ≤ bandStart C_mult r := by
  induction r with
  | zero => exact le_rfl
  | succ r _ =>
    dsimp [bandStart]; have : 4 ≤ bandStart C_mult r + (bandStart C_mult r) ^ 2 := by omega
    nlinarith

/-- `bandStart C_mult r ≤ bandMid C_mult r`. -/
lemma bandStart_le_bandMid (C_mult r : ℕ) : bandStart C_mult r ≤ bandMid C_mult r :=
  Nat.le_add_right _ _

/-- `(bandStart C_mult r) ^ 2 ≤ bandMid C_mult r`. -/
lemma sq_le_bandMid (C_mult r : ℕ) : (bandStart C_mult r) ^ 2 ≤ bandMid C_mult r :=
  Nat.le_add_left _ _

/-- `bandMid C_mult r ≤ 2 * (bandStart C_mult r) ^ 2` when `1 ≤ C_mult`. -/
lemma bandMid_le_two_sq {C_mult : ℕ} (hC : 1 ≤ C_mult) (r : ℕ) :
    bandMid C_mult r ≤ 2 * (bandStart C_mult r) ^ 2 := by
  have := four_le_bandStart hC r; dsimp [bandMid]; nlinarith

/-- `bandStart C_mult` is strictly increasing when `1 ≤ C_mult`. -/
lemma bandStart_strictMono {C_mult : ℕ} (hC : 1 ≤ C_mult) :
    StrictMono (bandStart C_mult) :=
  strictMono_nat_of_lt_succ fun r ↦ by dsimp [bandStart]; have := four_le_bandStart hC r; nlinarith

/-- `bandStart C_mult r → ∞` as `r → ∞` when `1 ≤ C_mult`. -/
lemma tendsto_bandStart_atTop {C_mult : ℕ} (hC : 1 ≤ C_mult) :
    Tendsto (bandStart C_mult) atTop atTop := (bandStart_strictMono hC).tendsto_atTop

/-- `bandMid C_mult r → ∞` as `r → ∞` when `1 ≤ C_mult`. -/
lemma tendsto_bandMid_atTop {C_mult : ℕ} (hC : 1 ≤ C_mult) :
    Tendsto (bandMid C_mult) atTop atTop :=
  tendsto_atTop_mono (fun r ↦ bandStart_le_bandMid C_mult r) (tendsto_bandStart_atTop hC)

private lemma disjoint_bandBlock {C_mult : ℕ} (hC : 1 ≤ C_mult) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (Set.Ico (bandStart C_mult r₁) (C_mult * bandMid C_mult r₁))
      (Set.Ico (bandStart C_mult r₂) (C_mult * bandMid C_mult r₂)) := by
  have hlt_ord : ∀ {a b : ℕ}, a < b → C_mult * bandMid C_mult a < bandStart C_mult b :=
    fun {a b} hab ↦ (by dsimp [bandStart, bandMid]; omega :
      C_mult * bandMid C_mult a < bandStart C_mult (a + 1)).trans_le
      ((bandStart_strictMono hC).monotone (Nat.succ_le_of_lt hab))
  refine Set.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (hj₁.2.trans (hlt_ord hlt)).not_ge hj₂.1
  · exact hne rfl
  · exact (hj₂.2.trans (hlt_ord hgt)).not_ge hj₁.1

/-- Tail-fluctuation amplitude `Δ_k` controlling Kolmogorov's maximal inequality on block `r`. -/
def bandDelta {K C : Type*} (σSq : K → C → ℝ) (c : C) (C_mult : ℕ) (k : K) : ℝ :=
  2 * Real.sqrt (2 * (C_mult : ℝ)) * Real.sqrt (σSq k c)

/-- Maximum tail-fluctuation amplitude across all alternatives at context `c`. -/
def bandDeltaMax {K C : Type*} [Fintype K] [Nonempty K] (σSq : K → C → ℝ) (c : C)
    (C_mult : ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (bandDelta σSq c C_mult)

/-- Recursively separated drift levels `α_i` forcing ordered mean separation across alternatives. -/
def bandAlpha {K C : Type*} [Fintype K] [Nonempty K] (σSq : K → C → ℝ) (c : C)
    (C_mult M_gap : ℕ) : ℕ → ℝ
  | 0 => (C_mult : ℝ) * (3 * bandDeltaMax σSq c C_mult + (M_gap : ℝ) + 4) +
      bandDeltaMax σSq c C_mult + 1
  | i + 1 => 2 * (C_mult : ℝ) * (bandAlpha σSq c C_mult M_gap i +
      3 * bandDeltaMax σSq c C_mult + (M_gap : ℝ) + 2) + bandDeltaMax σSq c C_mult + 1

/-- Positivity of `bandDelta`. -/
lemma bandDelta_pos {K C : Type*} {σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c)
    (c : C) {C_mult : ℕ} (hC : 1 ≤ C_mult) (k : K) : 0 < bandDelta σSq c C_mult k := by
  dsimp [bandDelta]; have : (0 : ℝ) < 2 * (C_mult : ℝ) := by positivity
  have := hσ k c; positivity

/-- Pointwise upper bound `bandDelta ≤ bandDeltaMax`. -/
lemma le_bandDeltaMax {K C : Type*} [Fintype K] [Nonempty K] (σSq : K → C → ℝ)
    (c : C) (C_mult : ℕ) (k : K) : bandDelta σSq c C_mult k ≤ bandDeltaMax σSq c C_mult :=
  Finset.le_sup' (bandDelta σSq c C_mult) (Finset.mem_univ k)

private lemma bandAlpha_mono {K C : Type*} [Fintype K] [Nonempty K] {σSq : K → C → ℝ}
    (hσ : ∀ k c, 0 < σSq k c) (c : C) {C_mult : ℕ} (hC : 1 ≤ C_mult) (M_gap : ℕ) :
    Monotone (bandAlpha σSq c C_mult M_gap) := by
  have hΔ : 0 < bandDeltaMax σSq c C_mult :=
    (bandDelta_pos hσ c hC (Classical.arbitrary K)).trans_le (le_bandDeltaMax σSq c C_mult _)
  have hC1 : (1 : ℝ) ≤ (C_mult : ℝ) := Nat.one_le_cast.mpr hC
  have hpos : ∀ i, 0 < bandAlpha σSq c C_mult M_gap i := fun i ↦ by
    induction i <;> (dsimp [bandAlpha]; positivity)
  refine monotone_nat_of_le_succ fun i ↦ ?_
  dsimp [bandAlpha]; have := hpos i; have := Nat.cast_nonneg (α := ℝ) M_gap; nlinarith

/-- Lower bound on every level `bandAlpha`. -/
lemma bandAlpha_lower {K C : Type*} [Fintype K] [Nonempty K] {σSq : K → C → ℝ}
    (hσ : ∀ k c, 0 < σSq k c) (c : C) {C_mult : ℕ} (hC : 1 ≤ C_mult) (M_gap i : ℕ) :
    bandDeltaMax σSq c C_mult + (M_gap : ℝ) + 3 ≤ bandAlpha σSq c C_mult M_gap i := by
  have hΔ : 0 < bandDeltaMax σSq c C_mult :=
    (bandDelta_pos hσ c hC (Classical.arbitrary K)).trans_le (le_bandDeltaMax σSq c C_mult _)
  have hC1 : (1 : ℝ) ≤ (C_mult : ℝ) := Nat.one_le_cast.mpr hC
  exact (by dsimp [bandAlpha]; have := Nat.cast_nonneg (α := ℝ) M_gap; nlinarith :
    bandDeltaMax σSq c C_mult + (M_gap : ℝ) + 3 ≤ bandAlpha σSq c C_mult M_gap 0).trans
    (bandAlpha_mono hσ c hC M_gap (Nat.zero_le i))

/-- Multiplicative separation gap between distinct levels `i < j` of `bandAlpha`. -/
lemma bandAlpha_gap {K C : Type*} [Fintype K] [Nonempty K] {σSq : K → C → ℝ}
    (hσ : ∀ k c, 0 < σSq k c) (c : C) {C_mult : ℕ} (hC : 1 ≤ C_mult) (M_gap : ℕ) {i j : ℕ}
    (hij : i < j) :
    bandAlpha σSq c C_mult M_gap i + 3 * bandDeltaMax σSq c C_mult + 1 + ((M_gap : ℝ) + 3) ≤
      (bandAlpha σSq c C_mult M_gap j - bandDeltaMax σSq c C_mult - 1) / (C_mult : ℝ) := by
  have hC_pos : (0 : ℝ) < (C_mult : ℝ) := Nat.cast_pos.mpr hC
  have hΔ : 0 < bandDeltaMax σSq c C_mult :=
    (bandDelta_pos hσ c hC (Classical.arbitrary K)).trans_le (le_bandDeltaMax σSq c C_mult _)
  have hmono := bandAlpha_mono hσ c hC M_gap (Nat.succ_le_of_lt hij)
  have hpos_i : 0 < bandAlpha σSq c C_mult M_gap i := lt_of_lt_of_le
    (by have := Nat.cast_nonneg (α := ℝ) M_gap; positivity) (bandAlpha_lower hσ c hC M_gap i)
  rw [le_div_iff₀ hC_pos]; dsimp [bandAlpha] at hmono
  have := Nat.cast_nonneg (α := ℝ) M_gap; nlinarith

/-- Separated Gaussian fluctuation event on block `r` at context `c`: each alternative's head sum
over `[A_r, B_r)` lands in its designated separated interval and all tail partial sums over
`[B_r, B_r + m)` remain bounded by `Δ_k * A_r`. -/
def bandEvent {K C : Type*} [Fintype K] [Nonempty K] (F σSq : K → C → ℝ) (c : C)
    (C_mult M_gap : ℕ) (idx : K ≃ Fin (Fintype.card K)) (r : ℕ) : Set (ObsSpace K C) :=
  let A_r := bandStart C_mult r; let B_r := bandMid C_mult r
  let α := bandAlpha σSq c C_mult M_gap; let Δ := bandDelta σSq c C_mult
  {ω | ∀ k : K, (∑ j ∈ Finset.Ico A_r B_r, (ω j (k, c) - F k c) ∈
      Set.Icc (α (idx k).1 * (A_r : ℝ)) ((α (idx k).1 + 2 * Δ k) * (A_r : ℝ))) ∧
    (∀ m ≤ (C_mult - 1) * B_r,
      |∑ j ∈ Finset.Ico B_r (B_r + m), (ω j (k, c) - F k c)| ≤ Δ k * (A_r : ℝ))}

/-- Membership characterization of `bandEvent`. -/
lemma mem_bandEvent_iff {K C : Type*} [Fintype K] [Nonempty K] {F σSq : K → C → ℝ} {c : C}
    {C_mult M_gap : ℕ} {idx : K ≃ Fin (Fintype.card K)} {r : ℕ} {ω : ObsSpace K C} :
    ω ∈ bandEvent F σSq c C_mult M_gap idx r ↔
      ∀ k : K,
        (∑ j ∈ Finset.Ico (bandStart C_mult r) (bandMid C_mult r), (ω j (k, c) - F k c) ∈
          Set.Icc (bandAlpha σSq c C_mult M_gap (idx k).1 * (bandStart C_mult r : ℝ))
            ((bandAlpha σSq c C_mult M_gap (idx k).1 + 2 * bandDelta σSq c C_mult k) *
              (bandStart C_mult r : ℝ))) ∧
        (∀ m ≤ (C_mult - 1) * bandMid C_mult r,
          |∑ j ∈ Finset.Ico (bandMid C_mult r) (bandMid C_mult r + m), (ω j (k, c) - F k c)| ≤
            bandDelta σSq c C_mult k * (bandStart C_mult r : ℝ)) := Iff.rfl

private lemma ae_frequently_bandEvent {K C : Type*} [Fintype K] [Nonempty K] [Fintype C]
    (F σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c) (c : C) {C_mult : ℕ} (hC : 4 ≤ C_mult)
    (idx : K ≃ Fin (Fintype.card K)) (M_gap : ℕ) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ, ∃ᶠ r in atTop, ω ∈ bandEvent F σSq c C_mult M_gap idx r := by
  let P := obsMeasure F σSq hσ; let Z (p : ℕ × K × C) (ω : ObsSpace K C) : ℝ := ω p.1 (p.2.1, p.2.2)
  have hZ_ind : iIndepFun Z P := iIndepFun_obsMeasure F σSq hσ
  have hZ_meas : ∀ p, Measurable (Z p) :=
    fun p ↦ (measurable_pi_apply _).comp (measurable_pi_apply p.1)
  have hC1 : 1 ≤ C_mult := by omega
  let α := bandAlpha σSq c C_mult M_gap; let Δ := bandDelta σSq c C_mult
  let p_head (k : K) : ℝ := (gaussianReal 0 1).real
    (Set.Icc (α (idx k).1 / Real.sqrt (σSq k c)) ((α (idx k).1 + 2 * Δ k) / Real.sqrt (σSq k c)))
  have hp_head_pos : ∀ k : K, 0 < p_head k := fun k ↦ by
    have hΔk := bandDelta_pos hσ c hC1 k
    have hlt : α (idx k).1 / Real.sqrt (σSq k c) <
        (α (idx k).1 + 2 * Δ k) / Real.sqrt (σSq k c) :=
      div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr (hσ k c))
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (EReal.coe_lt_coe_iff.mpr hlt) ?_
    rw [EReal.preimage_coe_Ioo]; exact Set.Ioo_subset_Icc_self
  let p_min : ℝ≥0∞ := ∏ k : K, (ENNReal.ofReal (p_head k) * ENNReal.ofReal (3 / 4))
  have hp_min_ne : p_min ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero
    (ENNReal.ofReal_pos.mpr (hp_head_pos k)).ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  let S_r (r : ℕ) : Set (ℕ × K × C) :=
    {p | p.1 ∈ Set.Ico (bandStart C_mult r) (C_mult * bandMid C_mult r)}
  have hSr_disj : ∀ {r₁ r₂ : ℕ}, r₁ ≠ r₂ → Disjoint (S_r r₁) (S_r r₂) := fun {r₁ r₂} hne ↦
    Set.disjoint_left.mpr fun p h1 h2 ↦ Set.disjoint_left.mp (disjoint_bandBlock hC1 hne) h1 h2
  let H_ev (r : ℕ) (k : K) : Set (ObsSpace K C) :=
    {ω | ∑ j ∈ Finset.Ico (bandStart C_mult r) (bandMid C_mult r), (ω j (k, c) - F k c) ∈
      Set.Icc (α (idx k).1 * (bandStart C_mult r : ℝ))
        ((α (idx k).1 + 2 * Δ k) * (bandStart C_mult r : ℝ))}
  let T_ev (r : ℕ) (k : K) : Set (ObsSpace K C) :=
    ⋂ m : {m : ℕ // m ≤ (C_mult - 1) * bandMid C_mult r},
      {ω | |∑ j ∈ Finset.Ico (bandMid C_mult r) (bandMid C_mult r + m.1),
        (ω j (k, c) - F k c)| ≤ Δ k * (bandStart C_mult r : ℝ)}
  have hband_eq : ∀ r, bandEvent F σSq c C_mult M_gap idx r =
      ⋂ k : K, (H_ev r k ∩ T_ev r k) := fun r ↦ by
    ext ω; dsimp only [bandEvent, H_ev, T_ev, α, Δ]
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Subtype.forall]
  let S_H (r : ℕ) (k : K) : Set (ℕ × K × C) :=
    {p | p.1 ∈ Set.Ico (bandStart C_mult r) (bandMid C_mult r) ∧ p.2 = (k, c)}
  let S_T (r : ℕ) (k : K) : Set (ℕ × K × C) :=
    {p | p.1 ∈ Set.Ico (bandMid C_mult r) (C_mult * bandMid C_mult r) ∧ p.2 = (k, c)}
  have hH_blk : ∀ r k, MeasurableSet[TauCeti.Probability.blockSigma Z (S_H r k)]
      (H_ev r k) := fun r k ↦ by
    let _ : MeasurableSpace (ObsSpace K C) := TauCeti.Probability.blockSigma Z (S_H r k)
    exact measurableSet_Icc.preimage (Finset.measurable_sum _ fun j hj ↦
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S_H r k) (i := (j, k, c))
        ⟨Finset.mem_Ico.mp hj, rfl⟩).sub measurable_const)
  have hT_blk : ∀ r k, MeasurableSet[TauCeti.Probability.blockSigma Z (S_T r k)]
      (T_ev r k) := fun r k ↦ by
    let _ : MeasurableSpace (ObsSpace K C) := TauCeti.Probability.blockSigma Z (S_T r k)
    refine MeasurableSet.iInter fun m ↦ measurableSet_le (measurable_abs_comp ?_) measurable_const
    refine Finset.measurable_sum _ fun j hj ↦ ?_
    have hj' := Finset.mem_Ico.mp hj
    have hlt : j < C_mult * bandMid C_mult r := by
      have hm := m.2; have h1 : 1 + (C_mult - 1) = C_mult := by omega
      have hmul : bandMid C_mult r + (C_mult - 1) * bandMid C_mult r = C_mult * bandMid C_mult r :=
        by calc bandMid C_mult r + (C_mult - 1) * bandMid C_mult r
              = (1 + (C_mult - 1)) * bandMid C_mult r := by ring
            _ = C_mult * bandMid C_mult r := by rw [h1]
      omega
    exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S_T r k)
      (i := (j, k, c)) ⟨⟨hj'.1, hlt⟩, rfl⟩).sub measurable_const
  have hE_blk : ∀ r, MeasurableSet[TauCeti.Probability.blockSigma Z (S_r r)]
      (bandEvent F σSq c C_mult M_gap idx r) := fun r ↦ by
    rw [hband_eq r]
    let _ : MeasurableSpace (ObsSpace K C) := TauCeti.Probability.blockSigma Z (S_r r)
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.inter
      (TauCeti.Probability.blockSigma_mono (S := S_H r k) (T := S_r r)
        (fun p hp ↦ ⟨hp.1.1, hp.1.2.trans_le (Nat.le_mul_of_pos_left _ (by omega))⟩)
        _ (hH_blk r k))
      (TauCeti.Probability.blockSigma_mono (S := S_T r k) (T := S_r r)
        (fun p hp ↦ ⟨(Nat.le_add_right _ _).trans hp.1.1, hp.1.2⟩) _ (hT_blk r k))
  have hind_r : iIndepSet (fun r ↦ bandEvent F σSq c C_mult M_gap idx r) P :=
    iIndepSet_of_measurableSet_blockSigma hZ_ind hZ_meas hSr_disj hE_blk
  have hE_meas : ∀ r, MeasurableSet (bandEvent F σSq c C_mult M_gap idx r) := fun r ↦
    TauCeti.Probability.blockSigma_le (S_r r) (fun p _ ↦ hZ_meas p) _ (hE_blk r)
  have hprob_ge : ∀ r : ℕ, p_min ≤ P (bandEvent F σSq c C_mult M_gap idx r) := fun r ↦ by
    let A_r := bandStart C_mult r; let B_r := bandMid C_mult r
    have hAr_ge : 4 ≤ A_r := four_le_bandStart hC1 r
    have hAr_pos : (0 : ℝ) < (A_r : ℝ) := by positivity
    have hH_prob : ∀ k : K, ENNReal.ofReal (p_head k) ≤ P (H_ev r k) := fun k ↦ by
      let L := A_r ^ 2; have hL_pos : 0 < L := by positivity
      let scale := (A_r : ℝ) * Real.sqrt (σSq k c)
      have hsc_pos : 0 < scale := mul_pos hAr_pos (Real.sqrt_pos.mpr (hσ k c))
      let v_nn : ℝ≥0 := ⟨σSq k c, (hσ k c).le⟩
      let X_h (i : Fin L) (ω : ObsSpace K C) : ℝ := ω (A_r + i.1) (k, c)
      have hX_ind : iIndepFun X_h P := hZ_ind.precomp (g := fun i : Fin L ↦ (A_r + i.1, k, c))
        (fun i₁ i₂ h ↦ Fin.ext (Nat.add_left_cancel (Prod.mk.inj h).1))
      have hlin0 := hasLaw_const_add_sum_of_iIndepFun hX_ind
        (fun i ↦ hasLaw_coord_obsMeasure F σSq hσ (A_r + i.1) k c)
        (-(L : ℝ) * F k c / scale) (fun _ ↦ 1 / scale)
      have hgauss : gaussianReal (-(L : ℝ) * F k c / scale + ∑ _i : Fin L, 1 / scale * F k c)
          ⟨∑ _i : Fin L, (1 / scale) ^ 2 * (v_nn : ℝ),
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) v_nn.2⟩ =
          gaussianReal 0 (1 : ℝ≥0) := by
        congr 1
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hsc_pos.ne']; ring
        · refine NNReal.eq ?_; change (∑ _i : Fin L, (1 / scale) ^ 2 * σSq k c) = 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsq : scale ^ 2 = (L : ℝ) * σSq k c := by
            dsimp [scale, L]; rw [mul_pow, Real.sq_sqrt (hσ k c).le]; push_cast; ring
          rw [one_div, inv_pow, hsq]; field_simp [(Nat.cast_pos.mpr hL_pos).ne', (hσ k c).ne']
      let W (ω : ObsSpace K C) : ℝ := -(L : ℝ) * F k c / scale + ∑ i : Fin L, 1 / scale * X_h i ω
      have hlin : HasLaw W (gaussianReal 0 (1 : ℝ≥0)) P := hgauss ▸ hlin0
      have hW_eq : ∀ ω, W ω = (∑ j ∈ Finset.Ico A_r B_r, (ω j (k, c) - F k c)) / scale := fun ω ↦ by
        dsimp only [W, X_h, B_r, bandMid, A_r, L]
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ ω (bandStart C_mult r + i) (k, c)),
          Finset.sum_sub_distrib, Finset.sum_Ico_eq_sum_range, Finset.sum_const, Nat.card_Ico,
          Nat.add_sub_cancel_left, nsmul_eq_mul]
        field_simp [hsc_pos.ne']; ring
      have hHeq : H_ev r k = W ⁻¹' Set.Icc (α (idx k).1 / Real.sqrt (σSq k c))
          ((α (idx k).1 + 2 * Δ k) / Real.sqrt (σSq k c)) := by
        ext ω; simp only [H_ev, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, hW_eq ω,
          le_div_iff₀ hsc_pos, div_le_iff₀ hsc_pos]
        have hsq_ne := (Real.sqrt_pos.mpr (hσ k c)).ne'
        have h1 : α (idx k).1 / Real.sqrt (σSq k c) * scale = α (idx k).1 * (A_r : ℝ) := by
          dsimp [scale]; field_simp [hsq_ne]
        have h2 : (α (idx k).1 + 2 * Δ k) / Real.sqrt (σSq k c) * scale =
            (α (idx k).1 + 2 * Δ k) * (A_r : ℝ) := by dsimp [scale]; field_simp [hsq_ne]
        rw [h1, h2]
      have hmap_eq : P (H_ev r k) = ENNReal.ofReal (p_head k) := by
        rw [hHeq, ← Measure.map_apply_of_aemeasurable hlin.aemeasurable measurableSet_Icc,
          hlin.map_eq]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      exact hmap_eq.ge
    have hT_prob : ∀ k : K, ENNReal.ofReal (3 / 4) ≤ P (T_ev r k) := fun k ↦ by
      let M_tail := (C_mult - 1) * B_r
      let Y (i : Fin M_tail) (ω : ObsSpace K C) : ℝ := ω (B_r + i.1) (k, c) - F k c
      have hY_ind : iIndepFun Y P :=
        (hZ_ind.precomp (g := fun i : Fin M_tail ↦ (B_r + i.1, k, c))
          (fun i₁ i₂ h ↦ Fin.ext (Nat.add_left_cancel (Prod.mk.inj h).1))).comp
          (fun _ x ↦ x - F k c) (fun _ ↦ measurable_id.sub measurable_const)
      have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
        (hZ_meas (B_r + i.1, k, c)).sub measurable_const
      let v_nn : ℝ≥0 := ⟨σSq k c, (hσ k c).le⟩
      have hY_law : ∀ i, HasLaw (Y i) (gaussianReal 0 v_nn) P := fun i ↦ by
        simpa [Y, v_nn] using
          gaussianReal_sub_const (hasLaw_coord_obsMeasure F σSq hσ (B_r + i.1) k c) (F k c)
      have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i ↦
        (memLp_map_measure_iff aestronglyMeasurable_id (hY_meas i).aemeasurable).mp
          (by rw [(hY_law i).map_eq]; exact memLp_id_gaussianReal 2)
      have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
        have hmap : ∫ x : ℝ, x ∂(P.map (Y i)) = ∫ ω, Y i ω ∂P :=
          integral_map (hY_meas i).aemeasurable aestronglyMeasurable_id
        rw [← hmap, (hY_law i).map_eq, integral_id_gaussianReal]
      have hY_var : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂P ≤ σSq k c := fun i ↦ by
        have hmap : ∫ x : ℝ, x ^ 2 ∂(P.map (Y i)) = ∫ ω, (Y i ω) ^ 2 ∂P :=
          integral_map (hY_meas i).aemeasurable (continuous_pow 2).aestronglyMeasurable
        rw [← hmap, (hY_law i).map_eq]
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := v_nn)
        rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
        simp_rw [sub_zero] at hv; rw [hv]; exact le_rfl
      let ε := Δ k * (A_r : ℝ); have hε : 0 < ε := mul_pos (bandDelta_pos hσ c hC1 k) hAr_pos
      have hT_meas : MeasurableSet (T_ev r k) :=
        TauCeti.Probability.blockSigma_le _ (fun p _ ↦ hZ_meas p) _ (hT_blk r k)
      have hT_compl : (T_ev r k)ᶜ ⊆
          {ω | ∃ j : Fin M_tail, ε ≤ |∑ i ∈ Finset.Iic j, Y i ω|} := by
        intro ω hω; simp only [T_ev, Set.mem_compl_iff, Set.mem_iInter, Subtype.forall, not_forall,
          Set.mem_ofPred_eq, not_le] at hω
        rcases hω with ⟨m, hm, hgt⟩; rcases eq_or_ne m 0 with rfl | hm0
        · simp at hgt; linarith
        · refine ⟨⟨m - 1, by dsimp [M_tail, B_r] at hm ⊢; omega⟩, ?_⟩
          have hsum_eq : (∑ i ∈ Finset.Iic ⟨m - 1, by dsimp [M_tail, B_r] at hm ⊢; omega⟩,
              Y i ω) = ∑ l ∈ Finset.Ico B_r (B_r + m), (ω l (k, c) - F k c) :=
            Finset.sum_bij (fun (i : Fin M_tail) _ ↦ B_r + i.1)
              (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,
                by have := Finset.mem_Iic.mp hi; change i.1 ≤ m - 1 at this; omega⟩)
              (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel h))
              (fun l hl ↦ ⟨⟨l - B_r, by
                  have hl' := Finset.mem_Ico.mp hl; dsimp [M_tail, B_r] at hm hl' ⊢; omega⟩,
                Finset.mem_Iic.mpr (by
                  change l - B_r ≤ m - 1; have := Finset.mem_Ico.mp hl; omega),
                Nat.add_sub_of_le (Finset.mem_Ico.mp hl).1⟩) (fun _ _ ↦ rfl)
          rw [hsum_eq]; exact hgt.le
      have hkol := kolmogorov_maximal_ineq hY_ind hY_meas hY_L2 hY_mean (hσ k c).le hY_var hε
      have hcompl_le : P.real (T_ev r k)ᶜ ≤ 1 / 4 := by
        have hM_le : (M_tail : ℝ) ≤ 2 * (C_mult : ℝ) * (A_r : ℝ) ^ 2 := by
          have hBr : B_r ≤ 2 * A_r ^ 2 := by dsimp [B_r, bandMid]; nlinarith
          exact_mod_cast (Nat.mul_le_mul (Nat.sub_le _ _) hBr).trans_eq (by ring)
        have hε_sq : ε ^ 2 = 8 * (C_mult : ℝ) * σSq k c * (A_r : ℝ) ^ 2 := by
          dsimp [ε, Δ, bandDelta]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (hσ k c).le]; ring
        have hσ0 : 0 ≤ σSq k c := (hσ k c).le
        have hden_pos : 0 < 8 * (C_mult : ℝ) * σSq k c * (A_r : ℝ) ^ 2 := by
          have : (0 : ℝ) < C_mult := by positivity
          have : 0 < σSq k c := hσ k c
          positivity
        calc P.real (T_ev r k)ᶜ
            ≤ P.real {ω | ∃ j : Fin M_tail, ε ≤ |∑ i ∈ Finset.Iic j, Y i ω|} :=
              measureReal_mono hT_compl (measure_ne_top P _)
          _ ≤ (M_tail : ℝ) * σSq k c / ε ^ 2 := hkol
          _ ≤ (2 * (C_mult : ℝ) * (A_r : ℝ) ^ 2) * σSq k c /
              (8 * (C_mult : ℝ) * σSq k c * (A_r : ℝ) ^ 2) := by rw [hε_sq]; gcongr
          _ = 1 / 4 := by
              have hC_ne : (C_mult : ℝ) ≠ 0 := by positivity
              field_simp [hC_ne, (hσ k c).ne', hAr_pos.ne']; ring
      have hreal_ge : 3 / 4 ≤ P.real (T_ev r k) := by
        have := probReal_compl_eq_one_sub (μ := P) hT_meas; linarith
      exact (ENNReal.ofReal_le_ofReal hreal_ge).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top P _))
    let S_kb : K × Bool → Set (ℕ × K × C) := fun ⟨k, b⟩ ↦ if b then S_H r k else S_T r k
    let E_kb : K × Bool → Set (ObsSpace K C) := fun ⟨k, b⟩ ↦ if b then H_ev r k else T_ev r k
    have hind_kb : iIndepSet E_kb P := by
      refine iIndepSet_of_measurableSet_blockSigma hZ_ind hZ_meas (S := S_kb)
        (fun {x₁ x₂} hne ↦ Set.disjoint_left.mpr fun p h1 h2 ↦ ?_)
        (fun ⟨k, b⟩ ↦ by cases b <;> [exact hT_blk r k; exact hH_blk r k])
      rcases x₁ with ⟨k₁, b₁⟩; rcases x₂ with ⟨k₂, b₂⟩
      by_cases hk : k₁ = k₂
      · subst hk; cases b₁ <;> cases b₂
        · exact hne rfl
        · exact h2.1.2.not_ge h1.1.1
        · exact h1.1.2.not_ge h2.1.1
        · exact hne rfl
      · cases b₁ <;> cases b₂ <;> exact hk (Prod.mk.inj (h1.2.symm.trans h2.2)).1
    have hiInter : (⋂ k : K, H_ev r k ∩ T_ev r k) =
        ⋂ x ∈ (Finset.univ : Finset (K × Bool)), E_kb x := by
      ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_univ, true_imp_iff,
        Prod.forall, Bool.forall_bool, E_kb, ↓reduceIte]
      exact ⟨fun h k ↦ ⟨(h k).2, (h k).1⟩, fun h k ↦ ⟨(h k).2, (h k).1⟩⟩
    rw [hband_eq r, hiInter, hind_kb.meas_biInter Finset.univ, Fintype.prod_prod_type]
    refine Finset.prod_le_prod fun k _ ↦ ?_
    rw [Fintype.prod_bool]; exact mul_le_mul' (hH_prob k) (hT_prob k)
  have htsum_top : (∑' r : ℕ, P (bandEvent F σSq c C_mult M_gap idx r)) = ∞ :=
    top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hp_min_ne).symm.trans_le
      (tsum_le_tsum hprob_ge))
  have hlim1 := measure_limsup_eq_one hE_meas hind_r htsum_top
  have hlim_meas : MeasurableSet (limsup (fun r ↦ bandEvent F σSq c C_mult M_gap idx r) atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun r ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas r
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup (fun r ↦ bandEvent F σSq c C_mult M_gap idx r) atTop := by
    rw [ae_iff]; change P (limsup (fun r ↦ bandEvent F σSq c C_mult M_gap idx r) atTop)ᶜ = 0
    rw [measure_compl hlim_meas (measure_ne_top P _), hlim1]; simp
  filter_upwards [hae] with ω hω using mem_limsup_iff_frequently_mem.mp hω

/-- Full-measure sample-path event combining the strong law of large numbers across all
alternative-context pairs with infinitely recurring separated Gaussian fluctuation bands for every
context, growth multiplier `4 ≤ C_mult`, and separation margin `M_gap`. -/
def gpCOcbaGoodEvent {K C : Type*} [Fintype K] [Nonempty K] (F σSq : K → C → ℝ) :
    Set (ObsSpace K C) :=
  sllnEvent F ∩
    {ω | ∀ (c : C) (C_mult : ℕ), 4 ≤ C_mult → ∀ (M_gap : ℕ),
      ∃ᶠ r in atTop, ω ∈ bandEvent F σSq c C_mult M_gap (Fintype.equivFin K) r}

/-- Definitional unfolding of `gpCOcbaGoodEvent`. -/
lemma gpCOcbaGoodEvent_def {K C : Type*} [Fintype K] [Nonempty K] (F σSq : K → C → ℝ) :
    gpCOcbaGoodEvent F σSq = sllnEvent F ∩
      {ω | ∀ (c : C) (C_mult : ℕ), 4 ≤ C_mult → ∀ (M_gap : ℕ),
        ∃ᶠ r in atTop, ω ∈ bandEvent F σSq c C_mult M_gap (Fintype.equivFin K) r} := rfl

/-- Every sample path in `gpCOcbaGoodEvent F σSq` satisfies the strong law of large numbers
`sllnEvent F`. -/
theorem mem_sllnEvent_of_mem_gpCOcbaGoodEvent {K C : Type*} [Fintype K] [Nonempty K]
    {F σSq : K → C → ℝ} {ω : ObsSpace K C} (hω : ω ∈ gpCOcbaGoodEvent F σSq) :
    ω ∈ sllnEvent F := hω.1

/-- Every sample path in `gpCOcbaGoodEvent F σSq` hits the separated fluctuation band infinitely
often for every context `c`, multiplier `4 ≤ C_mult`, and margin `M_gap`. -/
theorem frequently_bandEvent_of_mem_gpCOcbaGoodEvent {K C : Type*} [Fintype K] [Nonempty K]
    {F σSq : K → C → ℝ} {ω : ObsSpace K C} (hω : ω ∈ gpCOcbaGoodEvent F σSq)
    (c : C) {C_mult : ℕ} (hC : 4 ≤ C_mult) (M_gap : ℕ) :
    ∃ᶠ r in atTop, ω ∈ bandEvent F σSq c C_mult M_gap (Fintype.equivFin K) r :=
  hω.2 c C_mult hC M_gap

/-- Under `obsMeasure F σSq hσ`, almost every observation path lies in `gpCOcbaGoodEvent F σSq`. -/
theorem ae_gpCOcbaGoodEvent {K C : Type*} [Fintype K] [Nonempty K] [Fintype C]
    (F σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ, ω ∈ gpCOcbaGoodEvent F σSq := by
  have hbands : ∀ᵐ ω ∂obsMeasure F σSq hσ,
      ∀ (c : C) (C_mult : {m : ℕ // 4 ≤ m}) (M_gap : ℕ),
        ∃ᶠ r in atTop, ω ∈ bandEvent F σSq c C_mult.1 M_gap (Fintype.equivFin K) r := by
    rw [ae_all_iff]; intro c; rw [ae_all_iff]; intro C_mult; rw [ae_all_iff]; intro M_gap
    exact ae_frequently_bandEvent F σSq hσ c C_mult.2 (Fintype.equivFin K) M_gap
  filter_upwards [ae_tendsto_sampleMean_obsMeasure F σSq hσ, hbands] with ω hslln hb
  exact ⟨hslln, fun c C_mult hC M_gap ↦ hb c ⟨C_mult, hC⟩ M_gap⟩

end SeparatedBandEvent

end Papers.arxiv_2201_07782
