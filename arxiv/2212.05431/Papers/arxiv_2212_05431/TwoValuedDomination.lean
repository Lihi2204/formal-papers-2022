/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05431.StepFunctions

/-!
# Canonical Sign Table and Two-Valued Convex Domination

Canonical binary sign tables on `Fin (2 ^ n) × Fin n` and two-valued `{A_k, B_k}` step-function
domination for separately convex functions on `[0, 1)`:

1. **Canonical sign table**: `canonicalSignTable`, `signPatternIndex`, and mutual inverse
   lemmas `signPatternIndex_canonicalSignTable` and `canonicalSignTable_signPatternIndex`.
2. **Two-valued convex domination**: `exists_twoValued_step_dominating`, replacing
   bounded step functions `f_k` on `[0, 1)` by `{A_k, B_k}`-valued step functions `ξ_k` adapted to
   a canonical `2^n`-interval partition with identical multilinear moments and dominating
   separately convex expectations.

## Source correspondence

- Specification file: `main.tex`.
- Section 2: `canonicalSignTable`, `signPatternIndex`,
  `exists_twoValued_step_dominating`.

## Formalization Notes

None.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2212_05431

/-! ### Canonical sign table and two-valued convex domination -/

/-- Canonical boolean sign table on `Fin (2 ^ n) × Fin n`, assigning to pattern index `r` and
coordinate `k` the `k`-th binary bit of `r`. -/
def canonicalSignTable (n : ℕ) (r : Fin (2 ^ n)) (k : Fin n) : Bool :=
  r.1.testBit k.1

/-- Encode a boolean sign pattern `ε : Fin n → Bool` as an index in `Fin (2 ^ n)`. -/
def signPatternIndex {n : ℕ} (ε : Fin n → Bool) : Fin (2 ^ n) :=
  ⟨∑ k : Fin n, if ε k then 2 ^ k.1 else 0, by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ i : Fin n, if ε i.castSucc then 2 ^ i.1 else 0) < 2 ^ n :=
        ih (fun i ↦ ε i.castSucc)
      cases ε (Fin.last n) <;> simp [pow_succ'] <;> omega⟩

private lemma testBit_sum_two_pow {n : ℕ} (ε : Fin n → Bool) (k : Fin n) :
    (∑ i : Fin n, if ε i then 2 ^ i.1 else 0).testBit k.1 = ε k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt_sum : (∑ i : Fin n, if ε i.castSucc then 2 ^ i.1 else 0) < 2 ^ n :=
      (signPatternIndex (fun i : Fin n ↦ ε i.castSucc)).2
    cases k using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      cases hlast : ε (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlt_sum
      · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt_sum]
        simp
    | cast k =>
      simp only [Fin.val_castSucc]
      have hdiv : ((∑ i : Fin n, if ε i.castSucc then 2 ^ i.1 else 0) +
          if ε (Fin.last n) then 2 ^ n else 0).testBit k.1 =
          (∑ i : Fin n, if ε i.castSucc then 2 ^ i.1 else 0).testBit k.1 := by
        cases ε (Fin.last n)
        · simp
        · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ n = (2 * 2 ^ (n - k.1 - 1)) * 2 ^ k.1 := by
            calc 2 ^ n = 2 ^ ((n - k.1 - 1) + 1 + k.1) := by congr 1; omega
              _ = (2 * 2 ^ (n - k.1 - 1)) * 2 ^ k.1 := by rw [Nat.pow_add, pow_succ', mul_comm 2]
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k.1),
            Nat.add_mul_mod_self_left]
      rw [hdiv]
      exact ih (fun i ↦ ε i.castSucc) k

/-- `signPatternIndex` is a left inverse to `canonicalSignTable n`. -/
@[simp]
theorem signPatternIndex_canonicalSignTable {n : ℕ} (r : Fin (2 ^ n)) :
    signPatternIndex (canonicalSignTable n r) = r := by
  ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact testBit_sum_two_pow (canonicalSignTable n r) ⟨k, hk⟩
  · have hr_false : r.1.testBit k = false :=
      Nat.testBit_lt_two_pow (r.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hs_false : (signPatternIndex (canonicalSignTable n r)).1.testBit k = false :=
      Nat.testBit_lt_two_pow
        ((signPatternIndex (canonicalSignTable n r)).2.trans_le
          (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hs_false, hr_false]

/-- `canonicalSignTable n` is a left inverse to `signPatternIndex`. -/
@[simp]
theorem canonicalSignTable_signPatternIndex {n : ℕ} (ε : Fin n → Bool) :
    canonicalSignTable n (signPatternIndex ε) = ε := by
  ext k
  exact testBit_sum_two_pow ε k

private lemma integral_comp_step_partition {n : ℕ} {f : Fin n → ℝ → ℝ}
    {m : ℕ} {x : Fin (m + 1) → ℝ} {v : Fin n → Fin m → ℝ}
    (hx0 : x 0 = 0) (hxlast : x (Fin.last m) = 1) (hmono : Monotone x)
    (hval : ∀ k : Fin n, ∀ j : Fin m, ∀ t ∈ Set.Ico (x j.castSucc) (x j.succ), f k t = v k j)
    (H : (Fin n → ℝ) → ℝ) :
    ∫ t in Set.Ico (0 : ℝ) 1, H (fun k ↦ f k t) =
      ∑ j : Fin m, H (fun k ↦ v k j) * (x j.succ - x j.castSucc) := by
  have heq : Set.EqOn (fun t ↦ H (fun k ↦ f k t))
      (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then H (fun k ↦ f k t) else 0) (Set.Ico (0 : ℝ) 1) :=
    fun _ ht ↦ (ite_mem_pos ht _ _).symm
  rw [setIntegral_congr_fun measurableSet_Ico heq]
  exact IsStepFunOn.integral_Ico hx0 hxlast hmono (fun j t ht ↦ by
    rw [ite_mem_pos (subinterval_subset_Ico hx0 hxlast hmono j ht)]
    congr 1
    ext k
    exact hval k j t ht)

private lemma replace_one_coord_step {n : ℕ} {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) {f : Fin n → ℝ → ℝ}
    (hf_step : ∀ k, IsStepFunOn 0 1 (f k))
    (hf_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, f k x ∈ Set.Icc (A k) (B k))
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (k₀ : Fin n) :
    ∃ f' : Fin n → ℝ → ℝ,
      (∀ k, IsStepFunOn 0 1 (f' k)) ∧
      (∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, f' k x ∈ Set.Icc (A k) (B k)) ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, f' k₀ x ∈ ({A k₀, B k₀} : Set ℝ)) ∧
      (∀ k ≠ k₀, ∀ x ∈ Set.Ico (0 : ℝ) 1, f' k x = f k x) ∧
      (∀ S : Finset (Fin n),
        ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, f' j x =
          ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, f j x) ∧
      ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ f k x) ≤
        ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ f' k x) := by
  classical
  obtain ⟨m, x, v, hx0, hxlast, hmono, hval⟩ := IsStepFunOn.commonPartition zero_le_one hf_step
  have hBA_pos : 0 < B k₀ - A k₀ := by linarith [(hAB k₀).1, (hAB k₀).2]
  let c_val : Fin m → ℝ := fun j ↦ max (A k₀) (min (B k₀) (v k₀ j))
  have hc_mem : ∀ j : Fin m, c_val j ∈ Set.Icc (A k₀) (B k₀) := fun j ↦
    ⟨le_max_left _ _, max_le (by linarith [(hAB k₀).1, (hAB k₀).2]) (min_le_left _ _)⟩
  have hc_eq_v : ∀ j : Fin m, x j.castSucc < x j.succ → c_val j = v k₀ j := by
    intro j hlt
    have hmem_x : x j.castSucc ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨hx0 ▸ hmono (Fin.zero_le _), hlt.trans_le (hxlast ▸ hmono (Fin.le_last _))⟩
    have hv_mem := hf_mem k₀ (x j.castSucc) hmem_x
    rw [hval k₀ j (x j.castSucc) ⟨le_rfl, hlt⟩] at hv_mem
    dsimp only [c_val]
    rw [min_eq_right hv_mem.2, max_eq_right hv_mem.1]
  let c_pt : Fin m → ℝ := fun j ↦
    ((B k₀ - c_val j) * x j.castSucc + (c_val j - A k₀) * x j.succ) / (B k₀ - A k₀)
  have hc_pt_between : ∀ j : Fin m, x j.castSucc ≤ c_pt j ∧ c_pt j ≤ x j.succ := by
    intro j
    have hαβ : x j.castSucc ≤ x j.succ := hmono (Fin.castSucc_le_succ j)
    have h1 : 0 ≤ B k₀ - c_val j := sub_nonneg.mpr (hc_mem j).2
    have h2 : 0 ≤ c_val j - A k₀ := sub_nonneg.mpr (hc_mem j).1
    dsimp only [c_pt]
    refine ⟨(le_div_iff₀ hBA_pos).mpr ?_, (div_le_iff₀ hBA_pos).mpr ?_⟩ <;> nlinarith
  have hc_pt_moment : ∀ j : Fin m,
      B k₀ * (c_pt j - x j.castSucc) + A k₀ * (x j.succ - c_pt j) =
        c_val j * (x j.succ - x j.castSucc) := by
    intro j
    dsimp only [c_pt]
    field_simp [hBA_pos.ne']
    ring
  let g₀ : ℝ → ℝ := fun t ↦ ∑ j : Fin m,
    (B k₀ * (Set.Ico (x j.castSucc) (c_pt j)).indicator 1 t +
      A k₀ * (Set.Ico (c_pt j) (x j.succ)).indicator 1 t)
  let f' : Fin n → ℝ → ℝ := fun k ↦ if k = k₀ then g₀ else f k
  have hg₀_step : IsStepFunOn 0 1 g₀ := by
    refine IsStepFunOn.finset_sum Finset.univ zero_le_one fun j _ ↦ ?_
    have h0x : 0 ≤ x j.castSucc := hx0 ▸ hmono (Fin.zero_le _)
    have hx1 : x j.succ ≤ 1 := hxlast ▸ hmono (Fin.le_last _)
    have h1 := isStepFunOn_indicator (h0x.trans (hc_pt_between j).1)
      (hc_pt_between j).2 hx1 (A k₀)
    have h2 := isStepFunOn_indicator h0x
      (hc_pt_between j).1 ((hc_pt_between j).2.trans hx1) (B k₀)
    exact h2.add h1
  have hg₀_twoVal : ∀ t ∈ Set.Ico (0 : ℝ) 1, g₀ t ∈ ({A k₀, B k₀} : Set ℝ) := by
    intro t ht
    have ht' : t ∈ Set.Ico (x 0) (x (Fin.last m)) := by rwa [hx0, hxlast]
    obtain ⟨j₀, hj₀, hj₀_uniq⟩ := exists_unique_subinterval hmono ht'
    have hg₀t : g₀ t = B k₀ * (Set.Ico (x j₀.castSucc) (c_pt j₀)).indicator 1 t +
        A k₀ * (Set.Ico (c_pt j₀) (x j₀.succ)).indicator 1 t := by
      dsimp only [g₀]
      rw [Finset.sum_eq_single j₀]
      · intro j _ hne
        have hnot : t ∉ Set.Ico (x j.castSucc) (x j.succ) := fun h ↦ hne (hj₀_uniq j h)
        have hnot1 : t ∉ Set.Ico (x j.castSucc) (c_pt j) :=
          fun h ↦ hnot ⟨h.1, h.2.trans_le (hc_pt_between j).2⟩
        have hnot2 : t ∉ Set.Ico (c_pt j) (x j.succ) :=
          fun h ↦ hnot ⟨(hc_pt_between j).1.trans h.1, h.2⟩
        simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    rw [hg₀t]
    by_cases hlt : t < c_pt j₀
    · have h1 : t ∈ Set.Ico (x j₀.castSucc) (c_pt j₀) := ⟨hj₀.1, hlt⟩
      have h2 : t ∉ Set.Ico (c_pt j₀) (x j₀.succ) := fun h ↦ not_lt_of_ge h.1 hlt
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · push Not at hlt
      have h1 : t ∉ Set.Ico (x j₀.castSucc) (c_pt j₀) := fun h ↦ not_lt_of_ge hlt h.2
      have h2 : t ∈ Set.Ico (c_pt j₀) (x j₀.succ) := ⟨hlt, hj₀.2⟩
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
  have hf'_step : ∀ k, IsStepFunOn 0 1 (f' k) := fun k ↦ by
    dsimp only [f']
    split_ifs
    · exact hg₀_step
    · exact hf_step k
  have hf'_mem : ∀ k, ∀ t ∈ Set.Ico (0 : ℝ) 1, f' k t ∈ Set.Icc (A k) (B k) := by
    intro k t ht
    dsimp only [f']
    split_ifs with hk
    · subst hk
      rcases hg₀_twoVal t ht with hA | hB
      · rw [hA]; exact ⟨le_rfl, (hAB k).1.le.trans (hAB k).2.le⟩
      · rw [hB]; exact ⟨(hAB k).1.le.trans (hAB k).2.le, le_rfl⟩
    · exact hf_mem k t ht
  refine ⟨f', hf'_step, hf'_mem, fun t ht ↦ by simpa [f'] using hg₀_twoVal t ht,
    fun k hk t _ ↦ by simp [f', hk], ?_, ?_⟩
  · intro S
    by_cases hk₀S : k₀ ∈ S
    · let S' : Finset (Fin n) := S.erase k₀
      have hS_insert : insert k₀ S' = S := Finset.insert_erase hk₀S
      have hk₀_notMem : k₀ ∉ S' := Finset.notMem_erase k₀ S
      have hrhs : ∫ t in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, f j t =
          ∑ j : Fin m, (∏ i ∈ S, v i j) * (x j.succ - x j.castSucc) :=
        integral_comp_step_partition hx0 hxlast hmono hval (fun u ↦ ∏ i ∈ S, u i)
      have hlhs : ∫ t in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, f' j t =
          ∑ j : Fin m, (∏ i ∈ S, v i j) * (x j.succ - x j.castSucc) := by
        rw [integral_Ico_partition hx0 hxlast hmono
          (integrableOn_Ico_prod hAB S (fun j ↦ (hf'_step j).measurable) hf'_mem)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq_j : Set.EqOn (fun t ↦ ∏ i ∈ S, f' i t)
            (fun t ↦ (∏ i ∈ S', v i j) *
              (B k₀ * (Set.Ico (x j.castSucc) (c_pt j)).indicator 1 t +
                A k₀ * (Set.Ico (c_pt j) (x j.succ)).indicator 1 t))
            (Set.Ico (x j.castSucc) (x j.succ)) := by
          intro t ht
          dsimp only
          rw [← hS_insert, Finset.prod_insert hk₀_notMem, mul_comm (f' k₀ t)]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : i ≠ k₀ := Finset.ne_of_mem_erase hi
            simp [f', hne, hval i j t ht]
          · simp only [f', ↓reduceIte, g₀]
            rw [Finset.sum_eq_single j]
            · intro j' _ hne
              have hdisj := pairwiseDisjoint_Ico_partition hmono hne
              rw [Function.onFun, Set.disjoint_left] at hdisj
              have hnot1 : t ∉ Set.Ico (x j'.castSucc) (c_pt j') :=
                fun h ↦ hdisj ⟨h.1, h.2.trans_le (hc_pt_between j').2⟩ ht
              have hnot2 : t ∉ Set.Ico (c_pt j') (x j'.succ) :=
                fun h ↦ hdisj ⟨(hc_pt_between j').1.trans h.1, h.2⟩ ht
              simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
            · intro hmem
              exact absurd (Finset.mem_univ j) hmem
        have hsub1 : Set.Ico (x j.castSucc) (c_pt j) ⊆ Set.Ico (x j.castSucc) (x j.succ) :=
          Set.Ico_subset_Ico_right (hc_pt_between j).2
        have hsub2 : Set.Ico (c_pt j) (x j.succ) ⊆ Set.Ico (x j.castSucc) (x j.succ) :=
          Set.Ico_subset_Ico_left (hc_pt_between j).1
        rw [setIntegral_congr_fun measurableSet_Ico heq_j, integral_const_mul,
          integral_add
            ((Integrable.integrableOn (by
              rw [integrable_indicator_iff measurableSet_Ico]
              exact integrableOn_const (hs := measure_Ico_lt_top.ne))).const_mul (B k₀))
            ((Integrable.integrableOn (by
              rw [integrable_indicator_iff measurableSet_Ico]
              exact integrableOn_const (hs := measure_Ico_lt_top.ne))).const_mul (A k₀)),
          setIntegral_const_mul_indicator_Ico hsub1 (hc_pt_between j).1 (B k₀),
          setIntegral_const_mul_indicator_Ico hsub2 (hc_pt_between j).2 (A k₀),
          hc_pt_moment j, ← hS_insert, Finset.prod_insert hk₀_notMem]
        by_cases hlen0 : x j.castSucc = x j.succ
        · simp [hlen0]
        · have hlt : x j.castSucc < x j.succ :=
            lt_of_le_of_ne (hmono (Fin.castSucc_le_succ j)) hlen0
          rw [hc_eq_v j hlt]
          ring
      rw [hlhs, hrhs]
    · refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k₀ := fun h ↦ hk₀S (h ▸ hj)
      simp [f', hne]
  · have hrhs_eq : ∫ t in Set.Ico (0 : ℝ) 1, G (fun k ↦ f k t) =
        ∑ j : Fin m, G (fun k ↦ v k j) * (x j.succ - x j.castSucc) :=
      integral_comp_step_partition hx0 hxlast hmono hval G
    have hint_G_f' : IntegrableOn (fun t ↦ G (fun k ↦ f' k t)) (Set.Ico (0 : ℝ) 1) := by
      obtain ⟨m', x', v', hx'0, hx'last, hmono', hval'⟩ :=
        IsStepFunOn.commonPartition zero_le_one hf'_step
      have hstep_G : IsStepFunOn 0 1
          (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then G (fun k ↦ f' k t) else 0) :=
        isStepFunOn_def.mpr ⟨m', x', fun j ↦ G (fun k ↦ v' k j), hx'0, hx'last, hmono',
          fun _ ht ↦ ite_mem_neg ht _ _, fun j t ht ↦ by
            dsimp only
            rw [ite_mem_pos (subinterval_subset_Ico hx'0 hx'last hmono' j ht)]
            congr 1; ext k; exact hval' k j t ht⟩
      exact (hstep_G.integrableOn (Set.Ico (0 : ℝ) 1)).congr_fun
        (fun _ ht ↦ ite_mem_pos ht _ _) measurableSet_Ico
    rw [hrhs_eq, integral_Ico_partition hx0 hxlast hmono hint_G_f']
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hlen0 : x j.castSucc = x j.succ
    · simp [hlen0]
    · have hlt : x j.castSucc < x j.succ :=
        lt_of_le_of_ne (hmono (Fin.castSucc_le_succ j)) hlen0
      have hlen_pos : 0 < x j.succ - x j.castSucc := sub_pos.mpr hlt
      let base : Fin n → ℝ := fun k ↦ v k j
      let φ₁ : ℝ → ℝ := fun u ↦ G (Function.update base k₀ u)
      have hφ₁_conv : ConvexOn ℝ Set.univ φ₁ :=
        (Convex.isSeparatelyConvex_iff.mp hG_conv) base k₀
      have hG_f'_eq : Set.EqOn (fun t ↦ G (fun k ↦ f' k t))
          (fun t ↦ φ₁ (B k₀) * (Set.Ico (x j.castSucc) (c_pt j)).indicator 1 t +
            φ₁ (A k₀) * (Set.Ico (c_pt j) (x j.succ)).indicator 1 t)
          (Set.Ico (x j.castSucc) (x j.succ)) := by
        intro t ht
        dsimp only
        have hvec : (fun k ↦ f' k t) = Function.update base k₀ (g₀ t) := by
          ext k
          by_cases hk : k = k₀
          · subst hk; simp [f']
          · simp [f', hk, base, hval k j t ht]
        rw [hvec]
        have hg₀t : g₀ t = B k₀ * (Set.Ico (x j.castSucc) (c_pt j)).indicator 1 t +
            A k₀ * (Set.Ico (c_pt j) (x j.succ)).indicator 1 t := by
          dsimp only [g₀]
          rw [Finset.sum_eq_single j]
          · intro j' _ hne
            have hdisj := pairwiseDisjoint_Ico_partition hmono hne
            rw [Function.onFun, Set.disjoint_left] at hdisj
            have hnot1 : t ∉ Set.Ico (x j'.castSucc) (c_pt j') :=
              fun h ↦ hdisj ⟨h.1, h.2.trans_le (hc_pt_between j').2⟩ ht
            have hnot2 : t ∉ Set.Ico (c_pt j') (x j'.succ) :=
              fun h ↦ hdisj ⟨(hc_pt_between j').1.trans h.1, h.2⟩ ht
            simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem
        rw [hg₀t]
        by_cases hlt_c : t < c_pt j
        · have h1 : t ∈ Set.Ico (x j.castSucc) (c_pt j) := ⟨ht.1, hlt_c⟩
          have h2 : t ∉ Set.Ico (c_pt j) (x j.succ) := fun h ↦ not_lt_of_ge h.1 hlt_c
          simp [φ₁, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
        · push Not at hlt_c
          have h1 : t ∉ Set.Ico (x j.castSucc) (c_pt j) := fun h ↦ not_lt_of_ge hlt_c h.2
          have h2 : t ∈ Set.Ico (c_pt j) (x j.succ) := ⟨hlt_c, ht.2⟩
          simp [φ₁, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
      have hsub1 : Set.Ico (x j.castSucc) (c_pt j) ⊆ Set.Ico (x j.castSucc) (x j.succ) :=
        Set.Ico_subset_Ico_right (hc_pt_between j).2
      have hsub2 : Set.Ico (c_pt j) (x j.succ) ⊆ Set.Ico (x j.castSucc) (x j.succ) :=
        Set.Ico_subset_Ico_left (hc_pt_between j).1
      have hint_j : ∫ t in Set.Ico (x j.castSucc) (x j.succ), G (fun k ↦ f' k t) =
          φ₁ (B k₀) * (c_pt j - x j.castSucc) + φ₁ (A k₀) * (x j.succ - c_pt j) := by
        rw [setIntegral_congr_fun measurableSet_Ico hG_f'_eq,
          integral_add
            ((Integrable.integrableOn (by
              rw [integrable_indicator_iff measurableSet_Ico]
              exact integrableOn_const (hs := measure_Ico_lt_top.ne))).const_mul (φ₁ (B k₀)))
            ((Integrable.integrableOn (by
              rw [integrable_indicator_iff measurableSet_Ico]
              exact integrableOn_const (hs := measure_Ico_lt_top.ne))).const_mul (φ₁ (A k₀))),
          setIntegral_const_mul_indicator_Ico hsub1 (hc_pt_between j).1 (φ₁ (B k₀)),
          setIntegral_const_mul_indicator_Ico hsub2 (hc_pt_between j).2 (φ₁ (A k₀))]
      rw [hint_j]
      let w₁ : ℝ := (c_pt j - x j.castSucc) / (x j.succ - x j.castSucc)
      let w₂ : ℝ := (x j.succ - c_pt j) / (x j.succ - x j.castSucc)
      have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr (hc_pt_between j).1) hlen_pos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr (hc_pt_between j).2) hlen_pos.le
      have hw_sum : w₁ + w₂ = 1 := by
        dsimp only [w₁, w₂]
        rw [← add_div]
        field_simp [hlen_pos.ne']
        ring
      have hw_comb : w₁ * B k₀ + w₂ * A k₀ = v k₀ j := by
        have hm := hc_pt_moment j
        rw [hc_eq_v j hlt] at hm
        dsimp only [w₁, w₂]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_comm _ (B k₀),
          mul_comm _ (A k₀), hm, mul_div_cancel_right₀ _ hlen_pos.ne']
      have hjensen := hφ₁_conv.2 (Set.mem_univ (B k₀)) (Set.mem_univ (A k₀)) hw₁ hw₂ hw_sum
      simp only [smul_eq_mul, hw_comb] at hjensen
      have hG_base : G (fun k ↦ v k j) = φ₁ (v k₀ j) := by
        dsimp only [φ₁, base]
        rw [Function.update_eq_self]
      rw [hG_base]
      have hmul := mul_le_mul_of_nonneg_left hjensen hlen_pos.le
      have hsimp1 : (x j.succ - x j.castSucc) * (w₁ * φ₁ (B k₀)) =
          φ₁ (B k₀) * (c_pt j - x j.castSucc) := by
        dsimp only [w₁]
        rw [← mul_assoc, mul_div_cancel₀ _ hlen_pos.ne', mul_comm]
      have hsimp2 : (x j.succ - x j.castSucc) * (w₂ * φ₁ (A k₀)) =
          φ₁ (A k₀) * (x j.succ - c_pt j) := by
        dsimp only [w₂]
        rw [← mul_assoc, mul_div_cancel₀ _ hlen_pos.ne', mul_comm]
      linarith

/-- **Lemma 2.4**: Given step functions `f_1, ..., f_n` on `[0, 1)` taking values in
`[A_k, B_k]` (`A_k < 0 < B_k`) and a nonnegative separately convex function
`G : (Fin n → ℝ) → ℝ`, there exist `{A_k, B_k}`-valued step functions `ξ_1, ..., ξ_n` on `[0, 1)`
adapted to a canonical `2^n`-interval partition `0 = p_0 ≤ p_1 ≤ ... ≤ p_{2^n} = 1` with fixed sign
table `canonicalSignTable n` that preserve all multilinear integrals `∫_{[0, 1)} ∏_{j ∈ S} ξ_j` and
satisfy `∫_{[0, 1)} G(f_1, ..., f_n) ≤ ∫_{[0, 1)} G(ξ_1, ..., ξ_n)`. -/
theorem exists_twoValued_step_dominating {n : ℕ} {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) {f : Fin n → ℝ → ℝ}
    (hf_step : ∀ k, IsStepFunOn 0 1 (f k))
    (hf_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, f k x ∈ Set.Icc (A k) (B k))
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) :
    ∃ (ξ : Fin n → ℝ → ℝ) (p : Fin (2 ^ n + 1) → ℝ),
      p 0 = 0 ∧ p (Fin.last (2 ^ n)) = 1 ∧ Monotone p ∧
      (∀ r : Fin (2 ^ n), ∀ x ∈ Set.Ico (p r.castSucc) (p r.succ), ∀ k : Fin n,
        ξ k x = if canonicalSignTable n r k then B k else A k) ∧
      (∀ k, IsStepFunOn 0 1 (ξ k)) ∧
      (∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, ξ k x ∈ ({A k, B k} : Set ℝ)) ∧
      (∀ S : Finset (Fin n),
        ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, ξ j x =
          ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, f j x) ∧
      ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ f k x) ≤
        ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ ξ k x) := by
  classical
  have hex_subset : ∀ s : Finset (Fin n), ∃ g : Fin n → ℝ → ℝ,
      (∀ k, IsStepFunOn 0 1 (g k)) ∧
      (∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, g k x ∈ Set.Icc (A k) (B k)) ∧
      (∀ k ∈ s, ∀ x ∈ Set.Ico (0 : ℝ) 1, g k x ∈ ({A k, B k} : Set ℝ)) ∧
      (∀ S : Finset (Fin n),
        ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, g j x =
          ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, f j x) ∧
      ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ f k x) ≤
        ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ g k x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨f, hf_step, hf_mem, fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ ↦ rfl, le_rfl⟩
    | insert k₀ s hk₀ ih =>
      obtain ⟨g, hg_step, hg_mem, hg_twoVal, hg_mom, hg_dom⟩ := ih
      obtain ⟨g', hg'_step, hg'_mem, hg'_k₀, hg'_other, hg'_mom, hg'_dom⟩ :=
        replace_one_coord_step hAB hg_step hg_mem hG_conv k₀
      refine ⟨g', hg'_step, hg'_mem, ?_, fun S ↦ (hg'_mom S).trans (hg_mom S),
        hg_dom.trans hg'_dom⟩
      intro k hk x hx
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hg'_k₀ x hx
      · have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hks)
        rw [hg'_other k hne x hx]
        exact hg_twoVal k hks x hx
  obtain ⟨ξ₀, hξ₀_step, _, hξ₀_twoVal, hξ₀_mom, hξ₀_dom⟩ := hex_subset Finset.univ
  obtain ⟨m, y, w, hy0, hylast, hymono, hval_y⟩ := IsStepFunOn.commonPartition zero_le_one hξ₀_step
  let pat : Fin m → Fin (2 ^ n) := fun j ↦ signPatternIndex (fun k ↦ decide (w k j = B k))
  have hw_eq_pat : ∀ j : Fin m, y j.castSucc < y j.succ → ∀ k : Fin n,
      w k j = if canonicalSignTable n (pat j) k then B k else A k := by
    intro j hlt k
    dsimp only [pat]
    rw [canonicalSignTable_signPatternIndex]
    have hx_mem : y j.castSucc ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨hy0 ▸ hymono (Fin.zero_le _), hlt.trans_le (hylast ▸ hymono (Fin.le_last _))⟩
    have htwo := hξ₀_twoVal k (Finset.mem_univ k) (y j.castSucc) hx_mem
    rw [hval_y k j (y j.castSucc) ⟨le_rfl, hlt⟩] at htwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htwo
    rcases htwo with hA | hB
    · have hne : A k ≠ B k := (hAB k).1.trans (hAB k).2 |>.ne
      simp [hA, hne]
    · simp [hB]
  let L : Fin (2 ^ n) → ℝ := fun r ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ pat j = r), (y j.succ - y j.castSucc)
  have hL_nonneg : ∀ r : Fin (2 ^ n), 0 ≤ L r := fun r ↦
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hymono (Fin.castSucc_le_succ j))
  have hL_sum : ∑ r : Fin (2 ^ n), L r = 1 := by
    dsimp only [L]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := pat) (f := fun j : Fin m ↦ y j.succ - y j.castSucc)
      (fun _ _ ↦ Finset.mem_univ _)]
    have htele : ∀ (m₀ : ℕ) (z : Fin (m₀ + 1) → ℝ),
        ∑ j : Fin m₀, (z j.succ - z j.castSucc) = z (Fin.last m₀) - z 0 := by
      intro m₀
      induction m₀ with
      | zero => intro z; simp
      | succ m₀ ih =>
        intro z
        rw [Fin.sum_univ_castSucc]
        have hstep : ∀ i : Fin m₀, z i.castSucc.succ = z i.succ.castSucc :=
          fun i ↦ congrArg z (Fin.ext rfl)
        simp_rw [hstep]
        have h0 : (0 : Fin (m₀ + 1)).castSucc = (0 : Fin (m₀ + 1 + 1)) := rfl
        rw [ih (fun i ↦ z i.castSucc), Fin.succ_last, h0]
        ring
    rw [htele m y, hylast, hy0, sub_zero]
  let p : Fin (2 ^ n + 1) → ℝ := fun s ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ n) ↦ r.1 < s.1), L r
  have hp0 : p 0 = 0 := by simp [p]
  have hplast : p (Fin.last (2 ^ n)) = 1 := by
    dsimp only [p, Fin.val_last]
    have hfilt : Finset.univ.filter (fun r : Fin (2 ^ n) ↦ r.1 < 2 ^ n) = Finset.univ := by
      ext r; simp
    rw [hfilt, hL_sum]
  have hp_mono : Monotone p := by
    intro s₁ s₂ hs
    dsimp only [p]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) (fun r _ _ ↦ hL_nonneg r)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact Nat.lt_of_lt_of_le hr hs
  have hp_diff : ∀ r : Fin (2 ^ n), p r.succ - p r.castSucc = L r := by
    intro r
    dsimp only [p, Fin.val_succ, Fin.val_castSucc]
    have hfilt : Finset.univ.filter (fun q : Fin (2 ^ n) ↦ q.1 < r.1 + 1) =
        insert r (Finset.univ.filter (fun q : Fin (2 ^ n) ↦ q.1 < r.1)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : r ∉ Finset.univ.filter (fun q : Fin (2 ^ n) ↦ q.1 < r.1) := by simp
    rw [hfilt, Finset.sum_insert hnot]
    ring
  let ξ : Fin n → ℝ → ℝ := fun k x ↦
    ∑ r : Fin (2 ^ n), (if canonicalSignTable n r k then B k else A k) *
      (Set.Ico (p r.castSucc) (p r.succ)).indicator 1 x
  have hξ_on_Ico : ∀ r : Fin (2 ^ n), ∀ x ∈ Set.Ico (p r.castSucc) (p r.succ), ∀ k : Fin n,
      ξ k x = if canonicalSignTable n r k then B k else A k := by
    intro r x hx k
    dsimp only [ξ]
    rw [Finset.sum_eq_single r]
    · simp [Set.indicator_of_mem hx]
    · intro r' _ hne
      have hdisj := pairwiseDisjoint_Ico_partition hp_mono hne
      rw [Function.onFun, Set.disjoint_left] at hdisj
      simp [Set.indicator_of_notMem (fun h ↦ hdisj h hx)]
    · intro hmem
      exact absurd (Finset.mem_univ r) hmem
  have hξ_step : ∀ k : Fin n, IsStepFunOn 0 1 (ξ k) := by
    intro k
    refine isStepFunOn_iff_sum_indicator.mpr ⟨zero_le_one, 2 ^ n,
      fun r ↦ if canonicalSignTable n r k then B k else A k,
      fun r ↦ p r.castSucc, fun r ↦ p r.succ, ?_, fun _ ↦ rfl⟩
    intro r
    exact ⟨hp0 ▸ hp_mono (Fin.zero_le _), hp_mono (Fin.castSucc_le_succ r),
      hplast ▸ hp_mono (Fin.le_last _)⟩
  have hξ_twoVal : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, ξ k x ∈ ({A k, B k} : Set ℝ) := by
    intro k x hx
    have hx' : x ∈ Set.Ico (p 0) (p (Fin.last (2 ^ n))) := by rwa [hp0, hplast]
    obtain ⟨r, hr, _⟩ := exists_unique_subinterval hp_mono hx'
    rw [hξ_on_Ico r x hr k]
    cases canonicalSignTable n r k
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_or]
    · simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
  have hint_same : ∀ H : (Fin n → ℝ) → ℝ,
      ∫ x in Set.Ico (0 : ℝ) 1, H (fun k ↦ ξ k x) =
        ∫ x in Set.Ico (0 : ℝ) 1, H (fun k ↦ ξ₀ k x) := by
    intro H
    rw [integral_comp_step_partition hp0 hplast hp_mono (fun k r x hx ↦ hξ_on_Ico r x hx k) H,
      integral_comp_step_partition hy0 hylast hymono hval_y H]
    simp_rw [hp_diff, L, Finset.mul_sum]
    have hsubst : ∑ x : Fin (2 ^ n),
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ pat i = x),
          (H fun k ↦ if canonicalSignTable n x k = true then B k else A k) *
            (y i.succ - y i.castSucc) =
        ∑ x : Fin (2 ^ n),
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ pat i = x),
          (H fun k ↦ if canonicalSignTable n (pat i) k = true then B k else A k) *
            (y i.succ - y i.castSucc) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hsubst, Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := pat)
      (f := fun j : Fin m ↦
        (H fun k ↦ if canonicalSignTable n (pat j) k = true then B k else A k) *
          (y j.succ - y j.castSucc))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlen0 : y j.castSucc = y j.succ
    · rw [hlen0]
      ring
    · have hlt : y j.castSucc < y j.succ :=
        lt_of_le_of_ne (hymono (Fin.castSucc_le_succ j)) hlen0
      congr 2
      ext k
      exact (hw_eq_pat j hlt k).symm
  refine ⟨ξ, p, hp0, hplast, hp_mono, hξ_on_Ico, hξ_step, hξ_twoVal, ?_, ?_⟩
  · intro S
    rw [hint_same (fun u ↦ ∏ j ∈ S, u j)]
    exact hξ₀_mom S
  · rw [hint_same G]
    exact hξ₀_dom

end Papers.arxiv_2212_05431

end
