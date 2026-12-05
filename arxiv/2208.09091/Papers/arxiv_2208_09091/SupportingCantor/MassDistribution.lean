module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.CriticalExponents.Defs
public import Papers.arxiv_2208_09091.SupportingCantor.CantorSet
public import Papers.arxiv_2208_09091.SupportingCantor.ProductMeasure

import Papers.arxiv_2208_09091.SupportingCantor.Gaps

/-!
# Sparsity Predicate and Basic-Cylinder Hölder Bounds (`arXiv:2208.09091v1`)

Sparsity predicate `IsSparseSeq`, recursive extraction `exists_isSparseSeq_of_frequently` along
any frequent index predicate `P : ℕ → Prop`, dual-measure basic-cylinder wrappers, and the uniform
basic-cylinder Hölder exponent bound `sparseDualMeasure_basicCylinder_holder` (`\eqref{g1}`) for
`arXiv:2208.09091v1` (Section 3.4, lines 1285–1363). Re-exports `ProductMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 3: Sparsity Predicate and Basic-Cylinder Hölder Exponent Bound -/

section SparsityAndHolder

/-- Deterministic uniform upper bound on `cfDenSeq (cfDigit x) (sparseBlockStart nSeq k)` for
`x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂`. -/
noncomputable def sparseMaxDen (nSeq : ℕ → ℕ) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (k : ℕ) : ℝ :=
  ∏ t ∈ Finset.range k, ((M : ℝ) + 2) ^ sparseGapLen nSeq t *
    (3 * c₁ * A₁ ^ nSeq t) * (3 * c₂ * A₂ ^ nSeq t)

theorem sparseMaxDen_def (nSeq : ℕ → ℕ) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (k : ℕ) :
    sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k =
      ∏ t ∈ Finset.range k, ((M : ℝ) + 2) ^ sparseGapLen nSeq t *
        (3 * c₁ * A₁ ^ nSeq t) * (3 * c₂ * A₂ ^ nSeq t) := rfl

@[simp] theorem sparseMaxDen_zero (nSeq : ℕ → ℕ) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparseMaxDen nSeq M c₁ c₂ A₁ A₂ 0 = 1 := by
  simp [sparseMaxDen_def]

theorem sparseMaxDen_succ (nSeq : ℕ → ℕ) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (k : ℕ) :
    sparseMaxDen nSeq M c₁ c₂ A₁ A₂ (k + 1) =
      sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k * (((M : ℝ) + 2) ^ sparseGapLen nSeq k *
        (3 * c₁ * A₁ ^ nSeq k) * (3 * c₂ * A₂ ^ nSeq k)) := by
  simp [sparseMaxDen_def, Finset.prod_range_succ]

/-- `1 ≤ sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k` whenever the burst lower bounds `≥ 1` hold. -/
theorem one_le_sparseMaxDen {nSeq : ℕ → ℕ} {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) (k : ℕ) :
    1 ≤ sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k := by
  rw [sparseMaxDen_def]
  have h1 : (1 : ℝ) = ∏ _t ∈ Finset.range k, (1 : ℝ) := by simp
  rw [h1]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun t _ ↦ ?_
  have ha : (1 : ℝ) ≤ ((M : ℝ) + 2) ^ sparseGapLen nSeq t :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hb : (1 : ℝ) ≤ 3 * c₁ * A₁ ^ nSeq t := by rw [mul_assoc]; linarith [hc₁ t]
  have hc : (1 : ℝ) ≤ 3 * c₂ * A₂ ^ nSeq t := by rw [mul_assoc]; linarith [hc₂ t]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc

/-- Uniform denominator upper bound at every block start `sparseBlockStart nSeq k`. -/
theorem cfDenSeq_sparseBlockStart_le_sparseMaxDen {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    {k : ℕ} {a : ℕ → ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (sparseBlockStart nSeq k)) :
    (cfDenSeq a (sparseBlockStart nSeq k) : ℝ) ≤ sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k := by
  refine (show (cfDenSeq a (sparseBlockStart nSeq k) : ℝ) ≤
      ∏ m ∈ Finset.Icc 1 (sparseBlockStart nSeq k), ((a m : ℝ) + 1) by
    exact_mod_cast cfDenSeq_le_prod_Icc_add_one a (sparseBlockStart nSeq k)).trans ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := sparseBlockStart_lt_nSeq h0 hstep k
    have hgap := sparseBlockStart_add_sparseGapLen_add_one h0 hstep k
    have ha_k : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (sparseBlockStart nSeq k) :=
      fun m h1 h2 ↦ ha m h1 (by simp only [sparseBlockStart_succ]; omega)
    have hsplit1 : Finset.Icc 1 (nSeq k + 1) =
        insert (nSeq k + 1) (insert (nSeq k) (Finset.Icc 1 (nSeq k - 1))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 1 (nSeq k - 1) =
        Finset.Icc 1 (sparseBlockStart nSeq k) ∪
          Finset.Icc (sparseBlockStart nSeq k + 1) (nSeq k - 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (sparseBlockStart nSeq k))
        (Finset.Icc (sparseBlockStart nSeq k + 1) (nSeq k - 1)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2; omega
    have hnot1 : nSeq k + 1 ∉ insert (nSeq k) (Finset.Icc 1 (nSeq k - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : nSeq k ∉ Finset.Icc 1 (nSeq k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [sparseBlockStart_succ, hsplit1, Finset.prod_insert hnot1, Finset.prod_insert hnot2,
      hsplit2, Finset.prod_union hdisj, sparseMaxDen_succ]
    have hnonburst : ∏ m ∈ Finset.Icc (sparseBlockStart nSeq k + 1) (nSeq k - 1),
        ((a m : ℝ) + 1) ≤ ((M : ℝ) + 2) ^ sparseGapLen nSeq k := by
      have hcard : (Finset.Icc (sparseBlockStart nSeq k + 1) (nSeq k - 1)).card =
          sparseGapLen nSeq k := by
        rw [Nat.card_Icc]; omega
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m hm ↦ ?_
      simp only [Finset.mem_Icc] at hm
      have hmem := ha m (by omega) (by rw [sparseBlockStart_succ]; omega)
      rcases le_or_gt m (sparsePadStart nSeq N k) with hle | hgt
      · rw [sparseDigitFinset_of_word h0 hstep N M c₁ c₂ A₁ A₂ (by omega) hle,
          Finset.mem_Icc] at hmem
        have : (a m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmem.2
        linarith
      · rw [sparseDigitFinset_of_pad h0 hstep N M c₁ c₂ A₁ A₂ hgt (by omega),
          Finset.mem_singleton] at hmem
        rw [hmem]; have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM; norm_num; linarith
    have hb1 : (a (nSeq k) : ℝ) + 1 ≤ 3 * c₁ * A₁ ^ nSeq k := by
      have hm := ha (nSeq k) (by omega) (by rw [sparseBlockStart_succ]; omega)
      rw [sparseDigitFinset_nSeq, mem_sparseBurstRange_iff] at hm
      rw [mul_assoc]; linarith [hm.2, hc₁ k]
    have hb2 : (a (nSeq k + 1) : ℝ) + 1 ≤ 3 * c₂ * A₂ ^ nSeq k := by
      have hm := ha (nSeq k + 1) (by omega) (by rw [sparseBlockStart_succ])
      rw [sparseDigitFinset_nSeq_add_one h0 hstep, mem_sparseBurstRange_iff] at hm
      rw [mul_assoc]; linarith [hm.2, hc₂ k]
    have hgap_nn : 0 ≤ ∏ m ∈ Finset.Icc (sparseBlockStart nSeq k + 1) (nSeq k - 1),
        ((a m : ℝ) + 1) := Finset.prod_nonneg fun _ _ ↦ by positivity
    have hM_nn : 0 ≤ ((M : ℝ) + 2) ^ sparseGapLen nSeq k := by positivity
    have hD_nn : 0 ≤ sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k :=
      (zero_le_one.trans (one_le_sparseMaxDen hc₁ hc₂ k))
    have hstep_mul := mul_le_mul (ih ha_k) hnonburst hgap_nn hD_nn
    have hstep_b1 := mul_le_mul hstep_mul hb1 (by positivity) (mul_nonneg hD_nn hM_nn)
    have hstep_b2 := mul_le_mul hstep_b1 hb2 (by positivity)
      (mul_nonneg (mul_nonneg hD_nn hM_nn) (by rw [mul_assoc]; linarith [hc₁ k]))
    linarith [show ((a (nSeq k + 1) : ℝ) + 1) * (((a (nSeq k) : ℝ) + 1) *
        ((∏ m ∈ Finset.Icc 1 (sparseBlockStart nSeq k), ((a m : ℝ) + 1)) *
          ∏ m ∈ Finset.Icc (sparseBlockStart nSeq k + 1) (nSeq k - 1), ((a m : ℝ) + 1))) =
        ((∏ m ∈ Finset.Icc 1 (sparseBlockStart nSeq k), ((a m : ℝ) + 1)) *
          ∏ m ∈ Finset.Icc (sparseBlockStart nSeq k + 1) (nSeq k - 1), ((a m : ℝ) + 1)) *
          ((a (nSeq k) : ℝ) + 1) * ((a (nSeq k + 1) : ℝ) + 1) by ring,
      show sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k * (((M : ℝ) + 2) ^ sparseGapLen nSeq k *
          (3 * c₁ * A₁ ^ nSeq k) * (3 * c₂ * A₂ ^ nSeq k)) =
        sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k * ((M : ℝ) + 2) ^ sparseGapLen nSeq k *
          (3 * c₁ * A₁ ^ nSeq k) * (3 * c₂ * A₂ ^ nSeq k) by ring]

/-- Rapid-sparsity predicate on a burst index sequence `nSeq : ℕ → ℕ` ensuring the basic-cylinder
Hölder estimate for `sparseDualMeasure` with exponent `min s g / (1 + ε)`. -/
structure IsSparseSeq (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ ε : ℝ) : Prop where
  one_le_zero : 1 ≤ nSeq 0
  step_two : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)
  one_le_wordCount : ∀ k, 1 ≤ sparseWordCount nSeq N k
  two_le_burst₁ : ∀ k, 2 ≤ c₁ * A₁ ^ nSeq k
  one_le_burst₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k
  start_add_N_le : ∀ k,
    ((sparseBlockStart nSeq k + N : ℕ) : ℝ) ≤ (ε / 2) * ((sparseWordCount nSeq N k * N : ℕ) : ℝ)
  maxDen_le : ∀ k,
    (4 * (9 : ℝ) ^ N) * (sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k) ^ 2 ≤
      ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ ((ε / 2) * (sparseWordCount nSeq N k : ℝ))

theorem IsSparseSeq.one_le_burst₁ {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε : ℝ}
    (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε) (k : ℕ) : 1 ≤ c₁ * A₁ ^ nSeq k :=
  (by norm_num : (1 : ℝ) ≤ 2).trans (hs.two_le_burst₁ k)

/-- Existence of a sparse sequence `nSeq` inside any frequent predicate `P : ℕ → Prop` on `ℕ`. -/
theorem exists_isSparseSeq_of_frequently {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n)
    {N M : ℕ} (hN : 2 ≤ N) {c₁ c₂ A₁ A₂ ε : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂)
    (hband : A₂ = 1 → 1 ≤ c₂) (hε : 0 < ε) :
    ∃ nSeq : ℕ → ℕ, IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε ∧ ∀ k, P (nSeq k) := by
  have hstep_ex : ∀ (S : ℕ) (D : ℝ), ∃ m : ℕ, P m ∧ S + N + 1 ≤ m ∧
      2 ≤ c₁ * A₁ ^ m ∧ 1 ≤ c₂ * A₂ ^ m ∧
      ((S + N : ℕ) : ℝ) ≤ (ε / 2) * (((m - 1 - S) / N * N : ℕ) : ℝ) ∧
      (4 * (9 : ℝ) ^ N) * D ^ 2 ≤
        ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ ((ε / 2) * (((m - 1 - S) / N : ℕ) : ℝ)) := by
    intro S D
    have hev1 : ∀ᶠ m : ℕ in atTop, S + N + 1 ≤ m := Filter.eventually_ge_atTop _
    have hev2 : ∀ᶠ m : ℕ in atTop, 2 ≤ c₁ * A₁ ^ m := by
      have ht := (tendsto_pow_atTop_atTop_of_one_lt hA₁).const_mul_atTop hc₁
      exact ht.eventually_ge_atTop 2
    have hev3 : ∀ᶠ m : ℕ in atTop, 1 ≤ c₂ * A₂ ^ m := by
      rcases eq_or_lt_of_le hA₂ with rfl | hlt
      · exact Filter.Eventually.of_forall fun m ↦ by simpa using hband rfl
      · exact ((tendsto_pow_atTop_atTop_of_one_lt hlt).const_mul_atTop hc₂).eventually_ge_atTop 1
    have hdiv_top : Filter.Tendsto (fun m : ℕ ↦ (((m - 1 - S) / N : ℕ) : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨S + 1 + (⌈max b 0⌉₊ + 1) * N, fun m hm ↦ ?_⟩
      have hge : ⌈max b 0⌉₊ + 1 ≤ (m - 1 - S) / N :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hb : b ≤ (⌈max b 0⌉₊ : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
      have hcast : ((⌈max b 0⌉₊ : ℕ) : ℝ) ≤ (((m - 1 - S) / N : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      linarith
    have hev4 : ∀ᶠ m : ℕ in atTop,
        ((S + N : ℕ) : ℝ) ≤ (ε / 2) * (((m - 1 - S) / N * N : ℕ) : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht := ((hdiv_top.atTop_mul_const hNpos).const_mul_atTop (half_pos hε))
      exact (ht.eventually_ge_atTop ((S + N : ℕ) : ℝ)).mono fun m hm ↦ by
        simpa [Nat.cast_mul] using hm
    have hev5 : ∀ᶠ m : ℕ in atTop,
        (4 * (9 : ℝ) ^ N) * D ^ 2 ≤
          ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ ((ε / 2) * (((m - 1 - S) / N : ℕ) : ℝ)) := by
      have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbase_gt : (1 : ℝ) < ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ (ε / 2) := by
        have h2 : (1 : ℝ) < (2 : ℝ) ^ ((N - 1 : ℕ) : ℝ) :=
          Real.one_lt_rpow (by norm_num) hNm1
        exact Real.one_lt_rpow h2 (half_pos hε)
      have hdiv_nat : Filter.Tendsto (fun m : ℕ ↦ (m - 1 - S) / N) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun K ↦
          ⟨S + 1 + K * N, fun m hm ↦ (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)⟩
      have ht := (tendsto_pow_atTop_atTop_of_one_lt hbase_gt).comp hdiv_nat
      exact (ht.eventually_ge_atTop ((4 * (9 : ℝ) ^ N) * D ^ 2)).mono fun m hm ↦ by
        refine hm.trans_eq ?_
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hall := hev1.and (hev2.and (hev3.and (hev4.and hev5)))
    rcases (hP.and_eventually hall).exists with ⟨m, hPm, hm1, hm2, hm3, hm4, hm5⟩
    exact ⟨m, hPm, hm1, hm2, hm3, hm4, hm5⟩
  let pick : ℕ → ℝ → ℕ := fun S D ↦ Classical.choose (hstep_ex S D)
  let state : ℕ → ℕ × ℝ := fun k ↦ Nat.rec (0, 1)
    (fun _ p ↦ let m := pick p.1 p.2
      (m + 1, p.2 * (((M : ℝ) + 2) ^ (m - 1 - p.1) * (3 * c₁ * A₁ ^ m) * (3 * c₂ * A₂ ^ m)))) k
  let nSeq : ℕ → ℕ := fun k ↦ pick (state k).1 (state k).2
  have hstate : ∀ k, (state k).1 = sparseBlockStart nSeq k ∧
      (state k).2 = sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k := by
    intro k; induction k with
    | zero => simp [state]
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · change pick (state k).1 (state k).2 + 1 = sparseBlockStart nSeq (k + 1)
        simp [nSeq]
      · change (state k).2 * (((M : ℝ) + 2) ^ (nSeq k - 1 - (state k).1) *
            (3 * c₁ * A₁ ^ nSeq k) * (3 * c₂ * A₂ ^ nSeq k)) =
          sparseMaxDen nSeq M c₁ c₂ A₁ A₂ (k + 1)
        rw [ih.1, ih.2, sparseMaxDen_succ, sparseGapLen_def]
  have hspec : ∀ k, P (nSeq k) ∧ sparseBlockStart nSeq k + N + 1 ≤ nSeq k ∧
      2 ≤ c₁ * A₁ ^ nSeq k ∧ 1 ≤ c₂ * A₂ ^ nSeq k ∧
      ((sparseBlockStart nSeq k + N : ℕ) : ℝ) ≤
        (ε / 2) * ((sparseWordCount nSeq N k * N : ℕ) : ℝ) ∧
      (4 * (9 : ℝ) ^ N) * (sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k) ^ 2 ≤
        ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ ((ε / 2) * (sparseWordCount nSeq N k : ℝ)) := by
    intro k
    have hs := Classical.choose_spec (hstep_ex (state k).1 (state k).2)
    change P (nSeq k) ∧ (state k).1 + N + 1 ≤ nSeq k ∧ 2 ≤ c₁ * A₁ ^ nSeq k ∧
      1 ≤ c₂ * A₂ ^ nSeq k ∧
      (((state k).1 + N : ℕ) : ℝ) ≤ (ε / 2) * (((nSeq k - 1 - (state k).1) / N * N : ℕ) : ℝ) ∧
      (4 * (9 : ℝ) ^ N) * (state k).2 ^ 2 ≤
        ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^
          ((ε / 2) * (((nSeq k - 1 - (state k).1) / N : ℕ) : ℝ)) at hs
    rw [(hstate k).1, (hstate k).2] at hs
    simpa only [sparseWordCount_def, sparseGapLen_def] using hs
  refine ⟨nSeq, ⟨?_, ?_, ?_, fun k ↦ (hspec k).2.2.1, fun k ↦ (hspec k).2.2.2.1,
      fun k ↦ (hspec k).2.2.2.2.1, fun k ↦ (hspec k).2.2.2.2.2⟩, fun k ↦ (hspec k).1⟩
  · have := (hspec 0).2.1; simp at this; omega
  · intro k; have := (hspec (k + 1)).2.1; simp at this; omega
  · intro k; rw [sparseWordCount_def, sparseGapLen_def]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by have := (hspec k).2.1; omega)

/-- Monotonicity of `sparseDualMeasure` along nested basic cylinders. -/
theorem sparseDualMeasure_basicCylinder_mono {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) {c₁ c₂ A₁ A₂ : ℝ}
    (a : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ≤
      sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a m) := by
  rw [sparseDualMeasure_def, sparseMeasureOne_def, sparseMeasureTwo_def]
  split_ifs
  · exact sparsePushforwardMeasure_basicCylinder_mono h0 hstep hN M _ a hmn
  · exact sparsePushforwardMeasure_basicCylinder_mono h0 hstep hN M _ a hmn

/-- Equal `sparseDualMeasure` across all first-burst children `d ∈ sparseBurstRange c₁ A₁ (nSeq k)`.
-/
theorem sparseDualMeasure_nSeq_update {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {c₁ c₂ A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k)
    (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {k d : ℕ} {a : ℕ → ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k - 1))
    (hd : d ∈ sparseBurstRange c₁ A₁ (nSeq k)) :
    sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update a (nSeq k) d) (nSeq k)) =
      ((sparseBurstRange c₁ A₁ (nSeq k)).card : ℝ≥0∞)⁻¹ *
        sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) := by
  rw [sparseDualMeasure_def, sparseMeasureOne_def, sparseMeasureTwo_def]
  split_ifs
  · have := isProbabilityMeasure_wordMeasureOne N hM hA₁
    exact sparsePushforwardMeasure_nSeq_update h0 hstep hN hc₁ hc₂ _ ha hd
  · have := isProbabilityMeasure_wordMeasureTwo N hM hA₁ hA₂
    exact sparsePushforwardMeasure_nSeq_update h0 hstep hN hc₁ hc₂ _ ha hd

/-- Equal `sparseDualMeasure` across all second-burst children
`d ∈ sparseBurstRange c₂ A₂ (nSeq k)`. -/
theorem sparseDualMeasure_nSeq_add_one_update {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {c₁ c₂ A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k)
    (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {k d : ℕ} {a : ℕ → ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k))
    (hd : d ∈ sparseBurstRange c₂ A₂ (nSeq k)) :
    sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update a (nSeq k + 1) d)
          (nSeq k + 1)) =
      ((sparseBurstRange c₂ A₂ (nSeq k)).card : ℝ≥0∞)⁻¹ *
        sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) := by
  rw [sparseDualMeasure_def, sparseMeasureOne_def, sparseMeasureTwo_def]
  split_ifs
  · have := isProbabilityMeasure_wordMeasureOne N hM hA₁
    exact sparsePushforwardMeasure_nSeq_add_one_update h0 hstep hN hc₁ hc₂ _ ha hd
  · have := isProbabilityMeasure_wordMeasureTwo N hM hA₁ hA₂
    exact sparsePushforwardMeasure_nSeq_add_one_update h0 hstep hN hc₁ hc₂ _ ha hd

/-- Uniform one-step lower bound for `sparseDualMeasure` at all non-burst slots. -/
theorem exists_pos_mul_le_sparseDualMeasure_succ_of_nonburst {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {c₁ c₂ A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k)
    (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) :
    ∃ c_min : ℝ≥0∞, 0 < c_min ∧ ∀ {n : ℕ} {a : ℕ → ℕ},
      (∀ k, n + 1 ≠ nSeq k) → (∀ k, n + 1 ≠ nSeq k + 1) →
      a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (n + 1) →
      c_min * sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ≤
        sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1)) := by
  rw [sparseDualMeasure_def, sparseMeasureOne_def, sparseMeasureTwo_def]
  split_ifs
  · have := isProbabilityMeasure_wordMeasureOne N hM hA₁
    obtain ⟨c, hc0, hc⟩ := exists_pos_le_wordMeasureOne_singleton N hM hA₁
    exact ⟨c, hc0, fun h1 h2 ha ↦
      mul_le_sparsePushforwardMeasure_succ_of_nonburst h0 hstep hN hM hc₁ hc₂ _ hc h1 h2 ha⟩
  · have := isProbabilityMeasure_wordMeasureTwo N hM hA₁ hA₂
    obtain ⟨c, hc0, hc⟩ := exists_pos_le_wordMeasureTwo_singleton N hM hA₁ hA₂
    exact ⟨c, hc0, fun h1 h2 ha ↦
      mul_le_sparsePushforwardMeasure_succ_of_nonburst h0 hstep hN hM hc₁ hc₂ _ hc h1 h2 ha⟩

private lemma finset_prod_rpow_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s)).le
        (Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).le),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cfDenSeq_wordBoundary_bounds {a : ℕ → ℕ} {S N ℓ : ℕ} (hN : 1 ≤ N)
    (ha : ∀ m, 1 ≤ m → m ≤ S + ℓ * N → 1 ≤ a m) :
    let Q : ℝ := ∏ i : Fin ℓ,
      (cfDenSeq (gaussWordSeq fun j : Fin N ↦ a (S + i.1 * N + j.1 + 1)) N : ℝ) ^ 2
    ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ ℓ ≤ Q ∧
      (cfDenSeq a (S + ℓ * N) : ℝ) ^ 2 ≤ 4 ^ ℓ * (cfDenSeq a S : ℝ) ^ 2 * Q := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have ha' : ∀ m, 1 ≤ m → m ≤ S + ℓ * N → 1 ≤ a m := fun m h1 h2 ↦
      ha m h1 (by have : ℓ * N ≤ (ℓ + 1) * N := Nat.mul_le_mul_right N (Nat.le_succ ℓ); omega)
    obtain ⟨ih1, ih2⟩ := ih ha'
    dsimp only at ih1 ih2 ⊢
    rw [Fin.prod_univ_castSucc]
    set qLast : ℝ :=
      (cfDenSeq (gaussWordSeq fun j : Fin N ↦ a (S + ℓ * N + j.1 + 1)) N : ℝ)
    have hgw : ∀ r, 1 ≤ r → r ≤ N →
        1 ≤ gaussWordSeq (fun j : Fin N ↦ a (S + ℓ * N + j.1 + 1)) r := fun r h1 h2 ↦
      one_le_gaussWordSeq (fun j ↦ ha _ (by omega) (by
        have := j.2; rw [Nat.succ_mul]; omega)) r
    have hq_lo : (2 : ℝ) ^ ((N - 1 : ℕ) : ℝ) ≤ qLast ^ 2 := by
      have h2 := two_rpow_sub_one_div_two_le_cfDenSeq hgw
      have hsq : ((2 : ℝ) ^ (((N : ℝ) - 1) / 2)) ^ 2 ≤ qLast ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      refine hsq.trans_eq' ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1; rw [Nat.cast_sub hN]; push_cast; ring
    have hq_pos : 0 < qLast := Nat.cast_pos.mpr (cfDenSeq_pos hgw)
    have hQ_nn : 0 ≤ ∏ i : Fin ℓ,
        (cfDenSeq (gaussWordSeq fun j : Fin N ↦ a (S + i.1 * N + j.1 + 1)) N : ℝ) ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      exact mul_le_mul ih1 hq_lo (by positivity) hQ_nn
    · have hadd : S + (ℓ + 1) * N = (S + ℓ * N) + N := by ring
      rw [hadd]
      have hbd := (cfDenSeq_add_div_mul_bounds (n := S + ℓ * N) (m := N)
        (fun m h1 h2 ↦ ha m h1 (by omega))).2
      have hcongr : cfDenSeq (fun i ↦ a (S + ℓ * N + i)) N =
          cfDenSeq (gaussWordSeq fun j : Fin N ↦ a (S + ℓ * N + j.1 + 1)) N :=
        cfDenSeq_congr fun r h1 h2 ↦ by
          rw [gaussWordSeq_of_mem _ h1 h2]; dsimp only; congr 1; omega
      have hqprev_pos : (0 : ℝ) < cfDenSeq a (S + ℓ * N) :=
        Nat.cast_pos.mpr (cfDenSeq_pos ha')
      have hmul : (cfDenSeq a (S + ℓ * N + N) : ℝ) ≤ 2 * (cfDenSeq a (S + ℓ * N) : ℝ) * qLast := by
        rw [hcongr] at hbd
        have hden : 0 < (cfDenSeq a (S + ℓ * N) : ℝ) * qLast := mul_pos hqprev_pos hq_pos
        have := (div_le_iff₀ hden).mp hbd; linarith
      have hsq : (cfDenSeq a (S + ℓ * N + N) : ℝ) ^ 2 ≤
          4 * (cfDenSeq a (S + ℓ * N) : ℝ) ^ 2 * qLast ^ 2 := by
        calc (cfDenSeq a (S + ℓ * N + N) : ℝ) ^ 2
            ≤ (2 * (cfDenSeq a (S + ℓ * N) : ℝ) * qLast) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hmul 2
          _ = 4 * (cfDenSeq a (S + ℓ * N) : ℝ) ^ 2 * qLast ^ 2 := by ring
      calc (cfDenSeq a (S + ℓ * N + N) : ℝ) ^ 2
          ≤ 4 * (cfDenSeq a (S + ℓ * N) : ℝ) ^ 2 * qLast ^ 2 := hsq
        _ ≤ 4 * (4 ^ ℓ * (cfDenSeq a S : ℝ) ^ 2 *
              ∏ i : Fin ℓ, (cfDenSeq (gaussWordSeq fun j : Fin N ↦
                a (S + i.1 * N + j.1 + 1)) N : ℝ) ^ 2) * qLast ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ih2 (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)
        _ = 4 ^ (ℓ + 1) * (cfDenSeq a S : ℝ) ^ 2 *
              ((∏ i : Fin ℓ, (cfDenSeq (gaussWordSeq fun j : Fin N ↦
                a (S + i.1 * N + j.1 + 1)) N : ℝ) ^ 2) * qLast ^ 2) := by ring

private lemma prod_wordMeasureOne_eq (N M : ℕ) {A₁ : ℝ} (hA₁ : 1 < A₁) (ℓ : ℕ)
    (w : Fin ℓ → {u : Fin N → ℕ // ∀ j, u j ∈ Set.Icc 1 M}) :
    (∏ i : Fin ℓ, wordMeasureOne N M A₁ {w i}) = ENNReal.ofReal
      ((A₁ ^ (ℓ * N) * ∏ i : Fin ℓ, (cfDenSeq (gaussWordSeq (w i).1) N : ℝ) ^ 2) ^
        (-(singleTruncStageExp N M A₁))) := by
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  simp only [wordMeasureOne_singleton, wordWeightOne_def]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
    ← finset_prod_rpow_pos Finset.univ _ _ (fun i _ ↦ by
      have hq : 0 < cfDenSeq (gaussWordSeq (w i).1) N :=
        cfDenSeq_pos fun r _ _ ↦ one_le_gaussWordSeq (fun j ↦ (Set.mem_Icc.mp ((w i).2 j)).1) r
      positivity)]
  congr 2; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm N ℓ]

private lemma prod_wordMeasureTwo_eq (N M : ℕ) {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (ℓ : ℕ)
    (w : Fin ℓ → {u : Fin N → ℕ // ∀ j, u j ∈ Set.Icc 1 M}) :
    (∏ i : Fin ℓ, wordMeasureTwo N M A₁ A₂ {w i}) = ENNReal.ofReal
      (A₁ ^ (ℓ * N) / (((A₁ ^ 2 * A₂) ^ (ℓ * N) *
        ∏ i : Fin ℓ, (cfDenSeq (gaussWordSeq (w i).1) N : ℝ) ^ 2) ^
          mixedTruncStageExp N M (A₁ * A₂) A₁)) := by
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hA₂0 : 0 < A₂ := zero_lt_one.trans_le hA₂
  simp only [wordMeasureTwo_singleton, wordWeightTwo_def]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity), Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm N ℓ,
    ← finset_prod_rpow_pos Finset.univ _ _ (fun i _ ↦ by
      have hq : 0 < cfDenSeq (gaussWordSeq (w i).1) N :=
        cfDenSeq_pos fun r _ _ ↦ one_le_gaussWordSeq (fun j ↦ (Set.mem_Icc.mp ((w i).2 j)).1) r
      positivity)]
  congr 3; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm N ℓ]

private lemma cfDenSeq_pred_nSeq_sq_le_rpow {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε : ℝ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hε : 0 < ε)
    (hN_eps : 4 ≤ ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ (ε / 2))
    (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε) (k : ℕ) {a : ℕ → ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k - 1)) :
    let Q : ℝ := ∏ i : Fin (sparseWordCount nSeq N k),
      (cfDenSeq (gaussWordSeq fun j : Fin N ↦
        a (sparseBlockStart nSeq k + i.1 * N + j.1 + 1)) N : ℝ) ^ 2
    (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2 ≤ Q ^ (1 + ε) := by
  intro Q
  have hN1 : 1 ≤ N := by omega
  have hpad_eq := sparsePadStart_add_sparseRemLen_add_one hs.one_le_zero hs.step_two N k
  have hrem_lt := sparseRemLen_lt nSeq hN1 k
  have hpad_lt := sparsePadStart_lt_nSeq hs.one_le_zero hs.step_two N k
  have ha1 : ∀ m, 1 ≤ m → m ≤ nSeq k - 1 → 1 ≤ a m := fun m h1 h2 ↦
    one_le_of_mem_sparseDigitFinset (ha m h1 h2)
  have hnk_sub : nSeq k - 1 = sparsePadStart nSeq N k + sparseRemLen nSeq N k := by omega
  have hrem_den : (cfDenSeq (fun r ↦ a (sparsePadStart nSeq N k + r))
      (sparseRemLen nSeq N k) : ℝ) ≤ (3 : ℝ) ^ N := by
    have h1 : (cfDenSeq (fun r ↦ a (sparsePadStart nSeq N k + r)) (sparseRemLen nSeq N k) : ℝ) ≤
        ∏ r ∈ Finset.Icc 1 (sparseRemLen nSeq N k),
          ((a (sparsePadStart nSeq N k + r) : ℝ) + 1) := by
      exact_mod_cast cfDenSeq_le_prod_Icc_add_one _ _
    have h2 : ∏ r ∈ Finset.Icc 1 (sparseRemLen nSeq N k),
        ((a (sparsePadStart nSeq N k + r) : ℝ) + 1) = (3 : ℝ) ^ sparseRemLen nSeq N k := by
      have hEq : ∀ r ∈ Finset.Icc 1 (sparseRemLen nSeq N k),
          (a (sparsePadStart nSeq N k + r) : ℝ) + 1 = 3 := fun r hr ↦ by
        simp only [Finset.mem_Icc] at hr
        have hm := ha (sparsePadStart nSeq N k + r) (by omega) (by omega)
        rw [sparseDigitFinset_of_pad (k := k) hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂
          (by omega) (by omega), Finset.mem_singleton] at hm
        rw [hm]; norm_num
      rw [Finset.prod_congr rfl hEq, Finset.prod_const, Nat.card_Icc]; simp
    exact h1.trans (h2.le.trans (pow_le_pow_right₀ (by norm_num) hrem_lt.le))
  have hstep_pad : (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2 ≤
      4 * (9 : ℝ) ^ N * (cfDenSeq a (sparsePadStart nSeq N k) : ℝ) ^ 2 := by
    rw [hnk_sub]
    have hbd := (cfDenSeq_add_div_mul_bounds (a := a) (n := sparsePadStart nSeq N k)
      (m := sparseRemLen nSeq N k) (fun m h1 h2 ↦ ha1 m h1 (by omega))).2
    have hq1 : (0 : ℝ) < cfDenSeq a (sparsePadStart nSeq N k) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun m h1 h2 ↦ ha1 m h1 (by omega))
    have hq2 : (0 : ℝ) < cfDenSeq (fun r ↦ a (sparsePadStart nSeq N k + r))
        (sparseRemLen nSeq N k) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun r h1 h2 ↦ ha1 _ (by omega) (by omega))
    have hmul : (cfDenSeq a (sparsePadStart nSeq N k + sparseRemLen nSeq N k) : ℝ) ≤
        2 * (3 : ℝ) ^ N * (cfDenSeq a (sparsePadStart nSeq N k) : ℝ) := by
      have := (div_le_iff₀ (mul_pos hq1 hq2)).mp hbd
      nlinarith [mul_le_mul_of_nonneg_left hrem_den hq1.le]
    calc (cfDenSeq a (sparsePadStart nSeq N k + sparseRemLen nSeq N k) : ℝ) ^ 2
        ≤ (2 * (3 : ℝ) ^ N * (cfDenSeq a (sparsePadStart nSeq N k) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hmul 2
      _ = 4 * (9 : ℝ) ^ N * (cfDenSeq a (sparsePadStart nSeq N k) : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm N 2, pow_mul]; norm_num
  have hwb := cfDenSeq_wordBoundary_bounds (a := a) (S := sparseBlockStart nSeq k)
    (ℓ := sparseWordCount nSeq N k) hN1 (fun m h1 h2 ↦
      ha1 m h1 (by rw [← sparsePadStart_def] at h2; omega))
  dsimp only at hwb
  rw [← sparsePadStart_def] at hwb
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hwb.1
  have hS_le : (cfDenSeq a (sparseBlockStart nSeq k) : ℝ) ^ 2 ≤
      (sparseMaxDen nSeq M c₁ c₂ A₁ A₂ k) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _)
      (cfDenSeq_sparseBlockStart_le_sparseMaxDen hs.one_le_zero hs.step_two hM
        hs.one_le_burst₁ hs.one_le_burst₂ fun m h1 h2 ↦
          ha m h1 (by have := sparseBlockStart_lt_nSeq hs.one_le_zero hs.step_two k; omega)) 2
  have hfac1 : (4 * (9 : ℝ) ^ N) * (cfDenSeq a (sparseBlockStart nSeq k) : ℝ) ^ 2 ≤
      Q ^ (ε / 2) := by
    refine (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans ((hs.maxDen_le k).trans ?_)
    rw [mul_comm (ε / 2), Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) hwb.1 (half_pos hε).le
  have hfac2 : (4 : ℝ) ^ sparseWordCount nSeq N k ≤ Q ^ (ε / 2) := by
    have h4 : (4 : ℝ) ^ sparseWordCount nSeq N k ≤
        (((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ (ε / 2)) ^ sparseWordCount nSeq N k :=
      pow_le_pow_left₀ (by norm_num) hN_eps _
    refine h4.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (ε / 2),
      Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) hwb.1 (half_pos hε).le
  calc (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2
      ≤ 4 * (9 : ℝ) ^ N * (4 ^ sparseWordCount nSeq N k *
          (cfDenSeq a (sparseBlockStart nSeq k) : ℝ) ^ 2 * Q) :=
        hstep_pad.trans (mul_le_mul_of_nonneg_left hwb.2 (by positivity))
    _ = ((4 * (9 : ℝ) ^ N) * (cfDenSeq a (sparseBlockStart nSeq k) : ℝ) ^ 2) *
          (4 : ℝ) ^ sparseWordCount nSeq N k * Q := by ring
    _ ≤ Q ^ (ε / 2) * Q ^ (ε / 2) * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
          hQ_pos.le
    _ = Q ^ (1 + ε) := by
        rw [← Real.rpow_add hQ_pos, show ε / 2 + ε / 2 = ε by ring,
          show Q ^ ε * Q = Q ^ (1 : ℝ) * Q ^ ε by rw [Real.rpow_one, mul_comm],
          ← Real.rpow_add hQ_pos]

/-- Basic-cylinder Hölder exponent bound: for a sparse sequence `nSeq` and sufficiently large `N`,
the dual probability measure `sparseDualMeasure` satisfies `μ (J_n(x)) ≤ C₃ * |J_n(x)| ^ τ` with
`τ = min s g / (1 + ε)` uniformly over all `x ∈ sparseCantorSet` and all `n : ℕ`, together with the
explicit burst-level forms used by the general-ball Frostman estimate. -/
theorem sparseDualMeasure_basicCylinder_holder {nSeq : ℕ → ℕ} {N M : ℕ}
    {c₁ c₂ A₁ A₂ ε : ℝ} (hN : 2 ≤ N) (hM : 1 ≤ M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (hε : 0 < ε) (hA₁_pow : 2 ≤ A₁ ^ N)
    (hN_eps : 4 ≤ ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ (ε / 2))
    (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε) :
    let τ := min (singleTruncStageExp N M A₁) (mixedTruncStageExp N M (A₁ * A₂) A₁) / (1 + ε)
    let μ := sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂,
      (∀ k, μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (nSeq k - 1)) ≤
        ENNReal.ofReal (C₃ * (1 / (c₁ * A₁ ^ nSeq k *
          (cfDenSeq (cfDigit x) (nSeq k - 1) : ℝ) ^ 2)) ^ τ)) ∧
      (∀ k, μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (nSeq k)) ≤
        ENNReal.ofReal (C₃ * (1 / (c₂ * A₂ ^ nSeq k *
          (cfDenSeq (cfDigit x) (nSeq k) : ℝ) ^ 2)) ^ τ)) ∧
      (∀ n, μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n) ≤
        ENNReal.ofReal (C₃ *
          (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n)) ^ τ)) := by
  intro τ μ
  set s := singleTruncStageExp N M A₁
  set g := mixedTruncStageExp N M (A₁ * A₂) A₁
  have hN1 : 1 ≤ N := by omega
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hA₂0 : 0 < A₂ := zero_lt_one.trans_le hA₂
  have h12 : 1 < A₁ * A₂ := one_lt_mul_of_lt_of_le hA₁ hA₂
  have hs0 : 0 ≤ s := singleTruncStageExp_nonneg N M A₁
  have hg0 : 0 ≤ g := mixedTruncStageExp_nonneg N M (A₁ * A₂) A₁
  have hs1 : s ≤ 1 := singleTruncStageExp_le_one_of_two_le_pow M hA₁0 hA₁_pow
  have hg1 : g ≤ 1 := mixedTruncStageExp_le_one_of_two_le_pow M hA₁0 hA₂0
    (hA₁_pow.trans (pow_le_pow_left₀ hA₁0.le (le_mul_of_one_le_right hA₁0.le hA₂) N))
  have hτ0 : 0 ≤ τ := div_nonneg (le_min hs0 hg0) (by linarith)
  have hτ_le_min : τ ≤ min s g := div_le_self (le_min hs0 hg0) (by linarith)
  have hτ1 : τ ≤ 1 := hτ_le_min.trans (min_le_of_left_le hs1)
  have hτ_mul : τ * (1 + ε) = min s g := div_mul_cancel₀ _ (by linarith)
  have hnk_le_mul : ∀ k, (nSeq k : ℝ) ≤ (1 + ε) * ((sparseWordCount nSeq N k * N : ℕ) : ℝ) := by
    intro k
    have h1 := sparsePadStart_add_sparseRemLen_add_one hs.one_le_zero hs.step_two N k
    have h2 := sparseRemLen_lt nSeq hN1 k
    rw [sparsePadStart_def] at h1
    have h3 : (nSeq k : ℝ) ≤ ((sparseBlockStart nSeq k + N : ℕ) : ℝ) +
        ((sparseWordCount nSeq N k * N : ℕ) : ℝ) := by exact_mod_cast (by omega :
          nSeq k ≤ sparseBlockStart nSeq k + N + sparseWordCount nSeq N k * N)
    linarith [hs.start_add_N_le k, (show 0 ≤ ε / 2 * ((sparseWordCount nSeq N k * N : ℕ) : ℝ) by
      positivity)]
  set C_nSeq : ℝ := (2 / c₁) * (576 * c₁ ^ 2 * c₂) ^ τ
  set C_start : ℝ := max 1 (2 * C_nSeq * (9 : ℝ) ^ τ)
  set C₃ : ℝ := max (max ((64 * c₁) ^ τ) C_nSeq) (C_start * (48 * ((M : ℝ) + 2) ^ (2 * N)) ^ τ)
  have hC_nSeq_pos : 0 < C_nSeq := by positivity
  have hC_start_pos : 0 < C_start := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₃_pos : 0 < C₃ :=
    lt_of_lt_of_le (by positivity : 0 < C_start * (48 * ((M : ℝ) + 2) ^ (2 * N)) ^ τ)
      (le_max_right _ _)
  refine ⟨C₃, hC₃_pos, fun x hx ↦ ?_⟩
  set a := cfDigit x
  have ha_all : ∀ n, a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n :=
    fun n ↦ (mem_sparseBasicCylinder_cfDigit hx n).1
  have ha1 : ∀ m, 1 ≤ m → 1 ≤ a m := fun m hm ↦
    one_le_of_mem_sparseDigitFinset (ha_all m m hm le_rfl)
  -- Region 1 & Region 2: `n = nSeq k - 1` and `n = nSeq k`
  have hReg12 : ∀ k,
      μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) ≤
        ENNReal.ofReal ((1 / (A₁ ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)) ^ τ) ∧
      μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) ≤
        ENNReal.ofReal ((2 / c₁) * (1 / ((A₁ ^ 2 * A₂) ^ nSeq k *
          (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)) ^ τ) := by
    intro k
    set L := sparseWordCount nSeq N k
    set Q : ℝ := ∏ i : Fin L, (cfDenSeq (gaussWordSeq fun j : Fin N ↦
      a (sparseBlockStart nSeq k + i.1 * N + j.1 + 1)) N : ℝ) ^ 2
    have hwb := cfDenSeq_wordBoundary_bounds (a := a) (S := sparseBlockStart nSeq k) (ℓ := L) hN1
      (fun m h1 _ ↦ ha1 m h1)
    dsimp only at hwb
    have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hwb.1
    have hq_pred_le : (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2 ≤ Q ^ (1 + ε) :=
      cfDenSeq_pred_nSeq_sq_le_rpow hN hM hε hN_eps hs k (ha_all (nSeq k - 1))
    have hq_pred_pos : (0 : ℝ) < cfDenSeq a (nSeq k - 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun m h1 _ ↦ ha1 m h1)
    have hcard1 : ((sparseBurstRange c₁ A₁ (nSeq k)).card : ℝ≥0∞)⁻¹ ≤
        ENNReal.ofReal (2 / (c₁ * A₁ ^ nSeq k)) := by
      have hcard := div_two_le_card_sparseBurstRange (hs.one_le_burst₁ k)
      have hpos : (0 : ℝ) < c₁ * A₁ ^ nSeq k / 2 := by positivity
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (lt_of_lt_of_le hpos hcard)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [show 2 / (c₁ * A₁ ^ nSeq k) = (c₁ * A₁ ^ nSeq k / 2)⁻¹ by field_simp]
        exact inv_anti₀ hpos hcard)
    have hLN_le : L * N ≤ nSeq k := by
      have := sparsePadStart_lt_nSeq hs.one_le_zero hs.step_two N k
      rw [sparsePadStart_def] at this; dsimp [L]; omega
    have hpred_eq_pad : ∀ (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M})
        [IsProbabilityMeasure ν],
        sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
            (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) ≤
          ∏ i : Fin L, ν (singleton (sparseExtractedTruncWord hs.one_le_zero hs.step_two
            (ha_all (sparseBlockStart nSeq k + L * N)) i
            (Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)) _))) := by
      intro ν _
      rw [sparsePushforwardMeasure_pred_nSeq hs.one_le_zero hs.step_two hN1 ν
          (ha_all (nSeq k - 1)), sparsePadStart_def]
      exact sparsePushforwardMeasure_wordBoundary_le hs.one_le_zero hs.step_two hN1
        hs.one_le_burst₁ hs.one_le_burst₂ ν le_rfl (ha_all _)
    have hQ_inv_le : ∀ {e : ℝ}, τ * (1 + ε) = e →
        (Q ^ e)⁻¹ ≤ ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ (-τ) := by
      intro e he
      rw [Real.rpow_neg (sq_nonneg _), ← he, mul_comm τ, Real.rpow_mul hQ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hq_pred_pos) τ)
        (Real.rpow_le_rpow (sq_nonneg _) hq_pred_le hτ0)
    have hpow_le : ∀ {B e : ℝ}, 1 < B → τ * (1 + ε) = e →
        (B ^ (L * N)) ^ (-e) ≤ (B ^ nSeq k) ^ (-τ) := by
      intro B e hB he
      have hB0 : 0 < B := zero_lt_one.trans hB
      rw [← Real.rpow_natCast B (L * N), ← Real.rpow_mul hB0.le,
        ← Real.rpow_natCast B (nSeq k), ← Real.rpow_mul hB0.le]
      refine Real.rpow_le_rpow_of_exponent_le hB.le ?_
      have hmul := mul_le_mul_of_nonneg_left (hnk_le_mul k) hτ0
      have : τ * ((1 + ε) * ((L * N : ℕ) : ℝ)) = e * ((L * N : ℕ) : ℝ) := by rw [← mul_assoc, he]
      linarith
    -- Case split on `s ≤ g` vs `g < s`
    dsimp only [μ]; rw [sparseDualMeasure_def, sparseMeasureOne_def, sparseMeasureTwo_def]
    split_ifs with hsg
    · have := isProbabilityMeasure_wordMeasureOne N hM hA₁
      have hmin : min s g = s := min_eq_left hsg
      have hτe : τ * (1 + ε) = s := by rw [hτ_mul, hmin]
      have h1 : sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂
            (wordMeasureOne N M A₁)
            (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) ≤
          ENNReal.ofReal ((1 / (A₁ ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)) ^ τ) := by
        refine (hpred_eq_pad (wordMeasureOne N M A₁)).trans ?_
        rw [prod_wordMeasureOne_eq N M hA₁ L]
        refine ENNReal.ofReal_le_ofReal ?_
        change (A₁ ^ (L * N) * Q) ^ (-s) ≤ _
        rw [Real.mul_rpow (pow_nonneg hA₁0.le _) hQ_pos.le,
          Real.rpow_neg hQ_pos.le, one_div, Real.inv_rpow (by positivity),
          Real.mul_rpow (pow_nonneg hA₁0.le _) (sq_nonneg _), mul_inv,
          ← Real.rpow_neg (pow_nonneg hA₁0.le _), ← Real.rpow_neg (sq_nonneg _)]
        exact mul_le_mul (hpow_le hA₁ hτe) (hQ_inv_le hτe) (by positivity) (by positivity)
      refine ⟨h1, ?_⟩
      rw [sparsePushforwardMeasure_nSeq hs.one_le_zero hs.step_two hN1 hs.one_le_burst₁
        hs.one_le_burst₂ _ (ha_all (nSeq k))]
      refine (mul_le_mul' hcard1 h1).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_A₁ : (A₁ * A₂) ^ τ ≤ A₁ := by
        have h1s := (singleTruncStageExp_le_mixedTruncStageExp_iff hN1 hM hA₁ hA₂0 h12).mp hsg
        exact (Real.rpow_le_rpow_of_exponent_le h12.le (hτ_le_min.trans (min_le_left _ _))).trans
          h1s
      have hpow_A : ((A₁ ^ 2 * A₂) ^ nSeq k) ^ τ ≤ A₁ ^ nSeq k * (A₁ ^ nSeq k) ^ τ := by
        rw [show A₁ ^ 2 * A₂ = A₁ * (A₁ * A₂) by ring, mul_pow,
          Real.mul_rpow (pow_nonneg hA₁0.le _) (pow_nonneg (by positivity) _),
          ← Real.rpow_natCast (A₁ * A₂), ← Real.rpow_mul (by positivity), mul_comm (nSeq k : ℝ),
          Real.rpow_mul (by positivity), Real.rpow_natCast, mul_comm (A₁ ^ nSeq k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle_A₁ _) (by positivity)
      rw [one_div, Real.inv_rpow (by positivity), one_div, Real.inv_rpow (by positivity),
        Real.mul_rpow (pow_nonneg hA₁0.le _) (sq_nonneg _),
        Real.mul_rpow (pow_nonneg (by positivity) _) (sq_nonneg _)]
      have hden_le : ((A₁ ^ 2 * A₂) ^ nSeq k) ^ τ * ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ τ ≤
          A₁ ^ nSeq k * ((A₁ ^ nSeq k) ^ τ * ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ τ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow_A (by positivity)
      have hinv := inv_anti₀ (by positivity) hden_le
      calc 2 / (c₁ * A₁ ^ nSeq k) *
            ((A₁ ^ nSeq k) ^ τ * ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ τ)⁻¹
          = (2 / c₁) * (A₁ ^ nSeq k * ((A₁ ^ nSeq k) ^ τ *
              ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ τ))⁻¹ := by field_simp
        _ ≤ (2 / c₁) * (((A₁ ^ 2 * A₂) ^ nSeq k) ^ τ *
              ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ τ)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
    · have := isProbabilityMeasure_wordMeasureTwo N hM hA₁ hA₂
      have hgs : g ≤ s := (not_le.mp hsg).le
      have hmin : min s g = g := min_eq_right hgs
      have hτe : τ * (1 + ε) = g := by rw [hτ_mul, hmin]
      have hA₁_le : A₁ ≤ (A₁ * A₂) ^ g :=
        le_rpow_mixedTruncStageExp_of_le hN1 hM hA₁ hA₂0 h12 hgs
      have hword2_eq := prod_wordMeasureTwo_eq N M hA₁ hA₂ L
      have hbase2_gt : 1 < A₁ ^ 2 * A₂ := by nlinarith
      have h1 : sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂
            (wordMeasureTwo N M A₁ A₂)
            (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) ≤
          ENNReal.ofReal ((1 / (A₁ ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)) ^ τ) := by
        refine (hpred_eq_pad (wordMeasureTwo N M A₁ A₂)).trans ?_
        rw [hword2_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        change A₁ ^ (L * N) / (((A₁ ^ 2 * A₂) ^ (L * N) * Q) ^ g) ≤ _
        have hratio : A₁ ^ (L * N) / ((A₁ ^ 2 * A₂) ^ (L * N)) ^ g ≤ (A₁ ^ (L * N)) ^ (-g) := by
          rw [show A₁ ^ 2 * A₂ = A₁ * (A₁ * A₂) by ring, mul_pow,
            Real.mul_rpow (pow_nonneg hA₁0.le _) (pow_nonneg (by positivity) _),
            Real.rpow_neg (pow_nonneg hA₁0.le _)]
          have hle_pow : A₁ ^ (L * N) ≤ ((A₁ * A₂) ^ (L * N)) ^ g := by
            rw [← Real.rpow_natCast (A₁ * A₂), ← Real.rpow_mul (by positivity),
              mul_comm ((L * N : ℕ) : ℝ) g, Real.rpow_mul (by positivity), Real.rpow_natCast]
            exact pow_le_pow_left₀ hA₁0.le hA₁_le _
          rw [div_le_iff₀ (by positivity)]
          calc A₁ ^ (L * N) ≤ ((A₁ * A₂) ^ (L * N)) ^ g := hle_pow
            _ = ((A₁ ^ (L * N)) ^ g)⁻¹ * ((A₁ ^ (L * N)) ^ g * ((A₁ * A₂) ^ (L * N)) ^ g) := by
                field_simp
        rw [Real.mul_rpow (pow_nonneg (by positivity) _) hQ_pos.le, div_mul_eq_div_div,
          div_eq_mul_inv _ (Q ^ g), one_div, Real.inv_rpow (by positivity),
          Real.mul_rpow (pow_nonneg hA₁0.le _) (sq_nonneg _), mul_inv,
          ← Real.rpow_neg (pow_nonneg hA₁0.le _), ← Real.rpow_neg (sq_nonneg _)]
        exact mul_le_mul (hratio.trans (hpow_le hA₁ hτe)) (hQ_inv_le hτe)
          (by positivity) (by positivity)
      refine ⟨h1, ?_⟩
      rw [sparsePushforwardMeasure_nSeq hs.one_le_zero hs.step_two hN1 hs.one_le_burst₁
        hs.one_le_burst₂ _ (ha_all (nSeq k))]
      refine (mul_le_mul' hcard1 (hpred_eq_pad (wordMeasureTwo N M A₁ A₂))).trans ?_
      rw [hword2_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      change 2 / (c₁ * A₁ ^ nSeq k) * (A₁ ^ (L * N) / (((A₁ ^ 2 * A₂) ^ (L * N) * Q) ^ g)) ≤ _
      rw [Real.mul_rpow (pow_nonneg (by positivity) _) hQ_pos.le,
        one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.mul_rpow (pow_nonneg (by positivity) _) (sq_nonneg _)]
      have hA_cancel : A₁ ^ (L * N) / A₁ ^ nSeq k ≤ 1 :=
        (div_le_one (pow_pos hA₁0 _)).mpr (pow_le_pow_right₀ hA₁.le hLN_le)
      have hstep : ((A₁ ^ 2 * A₂) ^ (L * N)) ^ (-g) * (Q ^ g)⁻¹ ≤
          ((A₁ ^ 2 * A₂) ^ nSeq k) ^ (-τ) * ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ (-τ) :=
        mul_le_mul (hpow_le hbase2_gt hτe) (hQ_inv_le hτe) (by positivity) (by positivity)
      calc 2 / (c₁ * A₁ ^ nSeq k) * (A₁ ^ (L * N) / (((A₁ ^ 2 * A₂) ^ (L * N)) ^ g * Q ^ g))
          = (2 / c₁) * (A₁ ^ (L * N) / A₁ ^ nSeq k) *
              (((A₁ ^ 2 * A₂) ^ (L * N)) ^ (-g) * (Q ^ g)⁻¹) := by
            rw [Real.rpow_neg (pow_nonneg (by positivity) _)]; field_simp
        _ ≤ (2 / c₁) * 1 *
              (((A₁ ^ 2 * A₂) ^ nSeq k) ^ (-τ) * ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ (-τ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA_cancel (by positivity)) hstep
              (by positivity) (by positivity)
        _ = (2 / c₁) * (((A₁ ^ 2 * A₂) ^ nSeq k) ^ (-τ) *
              ((cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ^ (-τ)) := by ring
  -- Derived explicit burst bounds for `n = nSeq k - 1` and `n = nSeq k`
  have hB1 : ∀ k, μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) ≤
      ENNReal.ofReal ((64 * c₁) ^ τ *
        (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1))) ^ τ) ∧
      μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) ≤
      ENNReal.ofReal (c₁ ^ τ * (1 / (c₁ * A₁ ^ nSeq k *
        (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)) ^ τ) := by
    intro k
    have hdiam := (diam_sparseBasicCylinder_pred_nSeq_bounds hs.one_le_zero hs.step_two N hM
      hs.one_le_burst₁ hs.one_le_burst₂ (k := k) fun j h1 _ ↦ ha1 j h1).1
    have hq_pos : (0 : ℝ) < cfDenSeq a (nSeq k - 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 _ ↦ ha1 j h1)
    refine ⟨(hReg12 k).1.trans (ENNReal.ofReal_le_ofReal ?_),
      (hReg12 k).1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hτ0
      calc 1 / (A₁ ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)
          = (64 * c₁) * (1 / (64 * (c₁ * A₁ ^ nSeq k) * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)) := by
            field_simp
        _ ≤ (64 * c₁) * Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) :=
            mul_le_mul_of_nonneg_left hdiam (by positivity)
    · rw [← Real.mul_rpow hc₁.le (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hτ0
      rw [show c₁ * (1 / (c₁ * A₁ ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)) =
        1 / (A₁ ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) by field_simp]
  have hB2 : ∀ k, μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) ≤
      ENNReal.ofReal (C_nSeq *
        (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k))) ^ τ) ∧
      μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) ≤
      ENNReal.ofReal (C_nSeq * (1 / (c₂ * A₂ ^ nSeq k * (cfDenSeq a (nSeq k) : ℝ) ^ 2)) ^ τ) := by
    intro k
    have hdiam_lo := (diam_sparseBasicCylinder_nSeq_expanded_bounds hs.one_le_zero hs.step_two N hM
      hs.one_le_burst₁ hs.one_le_burst₂ (ha_all (nSeq k))).1
    have hdiam_hi := (diam_sparseBasicCylinder_nSeq_bounds hs.one_le_zero hs.step_two N hM
      hs.one_le_burst₁ hs.one_le_burst₂ (k := k) fun j h1 _ ↦ ha1 j h1).2
    have hq_pos : (0 : ℝ) < cfDenSeq a (nSeq k - 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 _ ↦ ha1 j h1)
    have hd : μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) ≤
        ENNReal.ofReal (C_nSeq *
          (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k))) ^ τ) := by
      refine (hReg12 k).2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show C_nSeq * (Metric.diam _) ^ τ =
        (2 / c₁) * ((576 * c₁ ^ 2 * c₂) ^ τ * (Metric.diam _) ^ τ) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.mul_rpow (by positivity) Metric.diam_nonneg]
      refine Real.rpow_le_rpow (by positivity) ?_ hτ0
      calc 1 / ((A₁ ^ 2 * A₂) ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)
          = (576 * c₁ ^ 2 * c₂) * (1 / (576 * c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂) ^ nSeq k *
              (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2)) := by field_simp
        _ ≤ (576 * c₁ ^ 2 * c₂) *
              Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) :=
            mul_le_mul_of_nonneg_left hdiam_lo (by positivity)
    exact ⟨hd, hd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow Metric.diam_nonneg hdiam_hi hτ0) hC_nSeq_pos.le))⟩
  -- Region 3: block start `S_k = sparseBlockStart nSeq k` (`k = 0` or `k = j + 1`)
  have hStart : ∀ k, μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k)) ≤
      ENNReal.ofReal (C_start * (1 / (cfDenSeq a (sparseBlockStart nSeq k) : ℝ) ^ 2) ^ τ) := by
    intro k; cases k with
    | zero =>
      have := isProbabilityMeasure_sparseDualMeasure nSeq N hM hA₁ hA₂
        hs.one_le_burst₁ hs.one_le_burst₂
      calc μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a 0) ≤ μ Set.univ := measure_mono (by simp)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (C_start * (1 / (cfDenSeq a 0 : ℝ) ^ 2) ^ τ) :=
            ENNReal.ofReal_le_ofReal (by simp [C_start])
    | succ j =>
      rw [sparseBlockStart_succ]
      have hcard2 : ((sparseBurstRange c₂ A₂ (nSeq j)).card : ℝ≥0∞)⁻¹ ≤
          ENNReal.ofReal (2 / (c₂ * A₂ ^ nSeq j)) := by
        have hcard := div_two_le_card_sparseBurstRange (hs.one_le_burst₂ j)
        have hpos : (0 : ℝ) < c₂ * A₂ ^ nSeq j / 2 := by positivity
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (lt_of_lt_of_le hpos hcard)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [show 2 / (c₂ * A₂ ^ nSeq j) = (c₂ * A₂ ^ nSeq j / 2)⁻¹ by field_simp]
          exact inv_anti₀ hpos hcard)
      have hstep2 : μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq j + 1)) =
          ((sparseBurstRange c₂ A₂ (nSeq j)).card : ℝ≥0∞)⁻¹ *
            μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq j)) := by
        have hup := sparseDualMeasure_nSeq_add_one_update (d := a (nSeq j + 1)) hs.one_le_zero
          hs.step_two hN1 hM hA₁ hA₂ hs.one_le_burst₁ hs.one_le_burst₂ (ha_all (nSeq j)) (by
            have hm := ha_all (nSeq j + 1) (nSeq j + 1) (by omega) le_rfl
            rwa [sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two] at hm)
        simpa only [Function.update_eq_self] using hup
      rw [hstep2]
      refine (mul_le_mul' hcard2 (hB2 j).2).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set X₂ : ℝ := c₂ * A₂ ^ nSeq j
      have hX₂ : 1 ≤ X₂ := hs.one_le_burst₂ j
      have hq_succ : (cfDenSeq a (nSeq j + 1) : ℝ) ≤ 3 * X₂ * (cfDenSeq a (nSeq j) : ℝ) := by
        have hrec := cfDenSeq_succ_eq_mul_add_prev a (nSeq j)
        have hprev : cfDenPrev a (nSeq j) ≤ cfDenSeq a (nSeq j) :=
          cfDenPrev_le_cfDenSeq fun m h1 _ ↦ ha1 m h1
        have ha2 : (a (nSeq j + 1) : ℝ) < 2 * X₂ := by
          have hm := ha_all (nSeq j + 1) (nSeq j + 1) (by omega) le_rfl
          rw [sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two,
            mem_sparseBurstRange_iff] at hm
          simpa [X₂, mul_assoc] using hm.2
        have hcast : (cfDenSeq a (nSeq j + 1) : ℝ) ≤
            ((a (nSeq j + 1) : ℝ) + 1) * (cfDenSeq a (nSeq j) : ℝ) := by
          have : cfDenSeq a (nSeq j + 1) ≤ (a (nSeq j + 1) + 1) * cfDenSeq a (nSeq j) := by
            rw [hrec, add_mul, one_mul]; exact Nat.add_le_add_left hprev _
          exact_mod_cast this
        exact hcast.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      have hq_pos : (0 : ℝ) < cfDenSeq a (nSeq j) :=
        Nat.cast_pos.mpr (cfDenSeq_pos fun m h1 _ ↦ ha1 m h1)
      have hq_succ_pos : (0 : ℝ) < cfDenSeq a (nSeq j + 1) :=
        Nat.cast_pos.mpr (cfDenSeq_pos fun m h1 _ ↦ ha1 m h1)
      have hX_pow : X₂ ^ τ ≤ X₂ := (Real.rpow_le_rpow_of_exponent_le hX₂ hτ1).trans_eq
        (Real.rpow_one X₂)
      have hden_le : (cfDenSeq a (nSeq j + 1) : ℝ) ^ 2 ≤
          9 * (X₂ ^ 2 * (cfDenSeq a (nSeq j) : ℝ) ^ 2) := by
        calc (cfDenSeq a (nSeq j + 1) : ℝ) ^ 2
            ≤ (3 * X₂ * (cfDenSeq a (nSeq j) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hq_succ 2
          _ = 9 * (X₂ ^ 2 * (cfDenSeq a (nSeq j) : ℝ) ^ 2) := by ring
      have h1 : (1 / X₂) * (1 / (X₂ * (cfDenSeq a (nSeq j) : ℝ) ^ 2)) ^ τ ≤
          (9 : ℝ) ^ τ * (1 / (cfDenSeq a (nSeq j + 1) : ℝ) ^ 2) ^ τ := by
        have hinv1 : 1 / X₂ ≤ (1 / X₂) ^ τ := by
          rw [one_div, Real.inv_rpow (by positivity)]
          exact inv_anti₀ (by positivity) hX_pow
        refine (mul_le_mul_of_nonneg_right hinv1 (by positivity)).trans ?_
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by norm_num) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hτ0
        rw [show 1 / X₂ * (1 / (X₂ * (cfDenSeq a (nSeq j) : ℝ) ^ 2)) =
          1 / (X₂ ^ 2 * (cfDenSeq a (nSeq j) : ℝ) ^ 2) by field_simp,
          show (9 : ℝ) * (1 / (cfDenSeq a (nSeq j + 1) : ℝ) ^ 2) =
            9 / (cfDenSeq a (nSeq j + 1) : ℝ) ^ 2 by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc 2 / X₂ * (C_nSeq * (1 / (X₂ * (cfDenSeq a (nSeq j) : ℝ) ^ 2)) ^ τ)
          = 2 * C_nSeq * ((1 / X₂) * (1 / (X₂ * (cfDenSeq a (nSeq j) : ℝ) ^ 2)) ^ τ) := by ring
        _ ≤ 2 * C_nSeq * ((9 : ℝ) ^ τ * (1 / (cfDenSeq a (nSeq j + 1) : ℝ) ^ 2) ^ τ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * C_nSeq * (9 : ℝ) ^ τ) * (1 / (cfDenSeq a (nSeq j + 1) : ℝ) ^ 2) ^ τ := by ring
        _ ≤ C_start * (1 / (cfDenSeq a (nSeq j + 1) : ℝ) ^ 2) ^ τ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- Region 4: word boundary `S_k + ℓ * N` (`0 ≤ ℓ ≤ L_k`)
  have hWord : ∀ k ℓ, ℓ ≤ sparseWordCount nSeq N k →
      μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k + ℓ * N)) ≤
        ENNReal.ofReal (C_start *
          (1 / (cfDenSeq a (sparseBlockStart nSeq k + ℓ * N) : ℝ) ^ 2) ^ τ) := by
    intro k ℓ hℓ
    set S := sparseBlockStart nSeq k
    set Q : ℝ := ∏ i : Fin ℓ, (cfDenSeq (gaussWordSeq fun j : Fin N ↦
      a (S + i.1 * N + j.1 + 1)) N : ℝ) ^ 2
    have hwb := cfDenSeq_wordBoundary_bounds (a := a) (S := S) (ℓ := ℓ) hN1
      (fun m h1 _ ↦ ha1 m h1)
    dsimp only at hwb
    have hQ_ge1 : 1 ≤ Q := (one_le_pow₀ (Real.one_le_rpow (by norm_num) (by positivity))).trans
      hwb.1
    have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ_ge1
    have hmul_word : μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (S + ℓ * N)) ≤
        μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a S) *
          ENNReal.ofReal ((1 / Q) ^ (min s g)) := by
      dsimp only [μ]; rw [sparseDualMeasure_def, sparseMeasureOne_def, sparseMeasureTwo_def]
      split_ifs with hsg
      · have := isProbabilityMeasure_wordMeasureOne N hM hA₁
        rw [sparsePushforwardMeasure_wordBoundary hs.one_le_zero hs.step_two hN1 hs.one_le_burst₁
          hs.one_le_burst₂ _ hℓ (ha_all (S + ℓ * N)), prod_wordMeasureOne_eq N M hA₁ ℓ,
          min_eq_left hsg]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        change (A₁ ^ (ℓ * N) * Q) ^ (-s) ≤ (1 / Q) ^ s
        rw [Real.mul_rpow (pow_nonneg hA₁0.le _) hQ_pos.le, one_div,
          Real.inv_rpow hQ_pos.le, Real.rpow_neg hQ_pos.le, Real.rpow_neg (pow_nonneg hA₁0.le _)]
        exact mul_le_of_le_one_left (by positivity)
          (inv_le_one_of_one_le₀ (Real.one_le_rpow (one_le_pow₀ hA₁.le) hs0))
      · have := isProbabilityMeasure_wordMeasureTwo N hM hA₁ hA₂
        have hgs : g ≤ s := (not_le.mp hsg).le
        have hA₁_le : A₁ ≤ (A₁ * A₂) ^ g :=
          le_rpow_mixedTruncStageExp_of_le hN1 hM hA₁ hA₂0 h12 hgs
        rw [sparsePushforwardMeasure_wordBoundary hs.one_le_zero hs.step_two hN1 hs.one_le_burst₁
          hs.one_le_burst₂ _ hℓ (ha_all (S + ℓ * N)), prod_wordMeasureTwo_eq N M hA₁ hA₂ ℓ,
          min_eq_right hgs]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        change A₁ ^ (ℓ * N) / (((A₁ ^ 2 * A₂) ^ (ℓ * N) * Q) ^ g) ≤ (1 / Q) ^ g
        rw [Real.mul_rpow (pow_nonneg (by positivity) _) hQ_pos.le, div_mul_eq_div_div,
          div_eq_mul_inv _ (Q ^ g), one_div, Real.inv_rpow hQ_pos.le]
        have hle_den : A₁ ^ (ℓ * N) ≤ ((A₁ ^ 2 * A₂) ^ (ℓ * N)) ^ g := by
          rw [show A₁ ^ 2 * A₂ = A₁ * (A₁ * A₂) by ring, mul_pow,
            Real.mul_rpow (pow_nonneg hA₁0.le _) (pow_nonneg (by positivity) _)]
          have h1 : A₁ ^ (ℓ * N) ≤ ((A₁ * A₂) ^ (ℓ * N)) ^ g := by
            rw [← Real.rpow_natCast (A₁ * A₂), ← Real.rpow_mul (by positivity),
              mul_comm ((ℓ * N : ℕ) : ℝ) g, Real.rpow_mul (by positivity), Real.rpow_natCast]
            exact pow_le_pow_left₀ hA₁0.le hA₁_le _
          exact h1.trans (le_mul_of_one_le_left (by positivity)
            (Real.one_le_rpow (one_le_pow₀ hA₁.le) hg0))
        exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hle_den)
    refine (hmul_word.trans (mul_le_mul_left (hStart k) _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4Q : (4 : ℝ) ^ ℓ ≤ Q ^ ε := by
      have h4 : (4 : ℝ) ^ ℓ ≤ (((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ (ε / 2)) ^ ℓ :=
        pow_le_pow_left₀ (by norm_num) hN_eps ℓ
      refine h4.trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (ε / 2),
        Real.rpow_mul (by positivity), Real.rpow_natCast]
      exact (Real.rpow_le_rpow (by positivity) hwb.1 (half_pos hε).le).trans
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith))
    have hden_le : (cfDenSeq a (S + ℓ * N) : ℝ) ^ 2 ≤ (cfDenSeq a S : ℝ) ^ 2 * Q ^ (1 + ε) := by
      calc (cfDenSeq a (S + ℓ * N) : ℝ) ^ 2
          ≤ 4 ^ ℓ * (cfDenSeq a S : ℝ) ^ 2 * Q := hwb.2
        _ = (cfDenSeq a S : ℝ) ^ 2 * (4 ^ ℓ * Q) := by ring
        _ ≤ (cfDenSeq a S : ℝ) ^ 2 * (Q ^ ε * Q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4Q hQ_pos.le) (sq_nonneg _)
        _ = (cfDenSeq a S : ℝ) ^ 2 * Q ^ (1 + ε) := by
            rw [show Q ^ ε * Q = Q ^ (1 : ℝ) * Q ^ ε by rw [Real.rpow_one, mul_comm],
              ← Real.rpow_add hQ_pos]
    have hqS_pos : (0 : ℝ) < cfDenSeq a S := Nat.cast_pos.mpr (cfDenSeq_pos fun m h1 _ ↦ ha1 m h1)
    have hqN_pos : (0 : ℝ) < cfDenSeq a (S + ℓ * N) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun m h1 _ ↦ ha1 m h1)
    rw [mul_assoc, ← hτ_mul, mul_comm τ, Real.rpow_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hτ0) hC_start_pos.le
    rw [one_div Q, Real.inv_rpow hQ_pos.le, one_div, one_div, ← mul_inv]
    exact inv_anti₀ (sq_pos_of_pos hqN_pos) hden_le
  -- Combine all cases for the three headline assertions
  refine ⟨fun k ↦ (hB1 k).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (((Real.rpow_le_rpow hc₁.le (by linarith) hτ0).trans (le_max_left _ _)).trans
        (le_max_left _ _)) (by positivity))),
    fun k ↦ (hB2 k).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))),
    fun n ↦ ?_⟩
  have hmono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun j ↦ by have := hs.step_two j; omega
  have hk_ex : ∃ k, sparseBlockStart nSeq k ≤ n ∧ n ≤ nSeq k + 1 := by
    rcases eq_or_ne n 0 with rfl | hne
    · exact ⟨0, le_rfl, Nat.zero_le _⟩
    · have hspec := sparseBlockIdx_spec hmono (Nat.pos_of_ne_zero hne)
      exact ⟨sparseBlockIdx nSeq n, hspec.1.le, hspec.2⟩
  rcases hk_ex with ⟨k, hS_le, hn_le⟩
  rcases eq_or_lt_of_le hn_le with rfl | hlt1
  · -- `n = nSeq k + 1`
    have hdiam := (diam_sparseBasicCylinder_nSeq_add_one_bounds hs.one_le_zero hs.step_two hM
      hs.one_le_burst₁ hs.one_le_burst₂ (hs.one_le_wordCount (k + 1)) (ha_all (nSeq k + 1))).1
    refine (hStart (k + 1)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h6_le : (6 : ℝ) ^ τ ≤ (48 * ((M : ℝ) + 2) ^ (2 * N)) ^ τ :=
      Real.rpow_le_rpow (by norm_num) (by
        have h1 : (1 : ℝ) ≤ ((M : ℝ) + 2) ^ (2 * N) :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
        linarith) hτ0
    have hC_le : C_start * (6 : ℝ) ^ τ ≤ C₃ :=
      (mul_le_mul_of_nonneg_left h6_le hC_start_pos.le).trans (le_max_right _ _)
    have hq_pos : (0 : ℝ) < cfDenSeq a (nSeq k + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun m h1 _ ↦ ha1 m h1)
    calc C_start * (1 / (cfDenSeq a (nSeq k + 1) : ℝ) ^ 2) ^ τ
        = C_start * (6 : ℝ) ^ τ * (1 / (6 * (cfDenSeq a (nSeq k + 1) : ℝ) ^ 2)) ^ τ := by
          rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
          congr 2; field_simp
      _ ≤ C₃ * (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k + 1))) ^ τ :=
          mul_le_mul hC_le (Real.rpow_le_rpow (by positivity) hdiam hτ0)
            (by positivity) hC₃_pos.le
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt1) with rfl | hlt2
    · -- `n = nSeq k`
      exact (hB2 k).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)))
    · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt2) with rfl | hlt3
      · -- `n = nSeq k - 1`
        exact (hB1 k).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)))
      · -- `sparseBlockStart nSeq k ≤ n < nSeq k - 1`
        have hnot1 : ∀ j, n + 1 ≠ nSeq j := fun j hj ↦ by
          rcases lt_or_ge j k with hjk | hkj
          · rcases k with _ | k'
            · omega
            · rw [sparseBlockStart_succ] at hS_le
              have := hmono.monotone (Nat.le_of_lt_succ hjk); omega
          · have := hmono.monotone hkj; omega
        have hnot2 : ∀ j, n + 1 ≠ nSeq j + 1 := fun j hj ↦ by
          rcases lt_or_ge j k with hjk | hkj
          · rcases k with _ | k'
            · omega
            · rw [sparseBlockStart_succ] at hS_le
              have := hmono.monotone (Nat.le_of_lt_succ hjk); omega
          · have := hmono.monotone hkj; omega
        have hdiam := (diam_sparseBasicCylinder_nonburst_bounds hs.one_le_zero hs.step_two N hM
          hs.one_le_burst₁ hs.one_le_burst₂ hnot1 hnot2 fun j h1 _ ↦ ha1 j h1).1
        -- Pick word boundary `m = S_k + ℓ * N ≤ n` with `n - m < N`
        let ℓ := min ((n - sparseBlockStart nSeq k) / N) (sparseWordCount nSeq N k)
        let m := sparseBlockStart nSeq k + ℓ * N
        have hℓ_le : ℓ ≤ sparseWordCount nSeq N k := min_le_right _ _
        have hm_le : m ≤ n := by
          have h1 : ℓ * N ≤ ((n - sparseBlockStart nSeq k) / N) * N :=
            Nat.mul_le_mul_right N (min_le_left _ _)
          have h2 : ((n - sparseBlockStart nSeq k) / N) * N ≤ n - sparseBlockStart nSeq k :=
            Nat.div_mul_le_self _ _
          omega
        have hnm_lt : n - m < N := by
          rcases le_or_gt ((n - sparseBlockStart nSeq k) / N) (sparseWordCount nSeq N k) with h | h
          · have hℓ_eq : ℓ = (n - sparseBlockStart nSeq k) / N := min_eq_left h
            have hdiv := Nat.div_add_mod (n - sparseBlockStart nSeq k) N
            have hmod := Nat.mod_lt (n - sparseBlockStart nSeq k) (by omega : 0 < N)
            dsimp [m]; rw [hℓ_eq, mul_comm]; omega
          · have hℓ_eq : ℓ = sparseWordCount nSeq N k := min_eq_right h.le
            have hpad := sparsePadStart_add_sparseRemLen_add_one hs.one_le_zero hs.step_two N k
            have hrem := sparseRemLen_lt nSeq hN1 k
            rw [sparsePadStart_def] at hpad
            dsimp [m]; rw [hℓ_eq]; omega
        have hμ_le : μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ≤
            ENNReal.ofReal (C_start * (1 / (cfDenSeq a m : ℝ) ^ 2) ^ τ) :=
          (sparseDualMeasure_basicCylinder_mono hs.one_le_zero hs.step_two hN1 M a hm_le).trans
            (hWord k ℓ hℓ_le)
        have hq_ratio : (cfDenSeq a n : ℝ) ^ 2 ≤
            4 * ((M : ℝ) + 2) ^ (2 * N) * (cfDenSeq a m : ℝ) ^ 2 := by
          have hnm_eq : n = m + (n - m) := by omega
          have htail : (cfDenSeq (fun r ↦ a (m + r)) (n - m) : ℝ) ≤ ((M : ℝ) + 2) ^ N := by
            have h1 : (cfDenSeq (fun r ↦ a (m + r)) (n - m) : ℝ) ≤
                ∏ r ∈ Finset.Icc 1 (n - m), ((a (m + r) : ℝ) + 1) := by
              exact_mod_cast cfDenSeq_le_prod_Icc_add_one _ _
            have h2 : ∏ r ∈ Finset.Icc 1 (n - m), ((a (m + r) : ℝ) + 1) ≤
                ((M : ℝ) + 2) ^ (n - m) := by
              have hcard : (Finset.Icc 1 (n - m)).card = n - m := by simp
              conv_rhs => rw [← hcard, ← Finset.prod_const]
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦ ?_
              simp only [Finset.mem_Icc] at hr
              have hmem := ha_all n (m + r) (by omega) (by omega)
              rcases le_or_gt (m + r) (sparsePadStart nSeq N k) with hw | hp
              · rw [sparseDigitFinset_of_word (k := k) hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂
                  (by omega) hw, Finset.mem_Icc] at hmem
                have : (a (m + r) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmem.2; linarith
              · rw [sparseDigitFinset_of_pad (k := k) hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂
                  hp (by omega), Finset.mem_singleton] at hmem
                rw [hmem]; have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
                norm_num; linarith
            exact h1.trans (h2.trans (pow_le_pow_right₀
              (by linarith [Nat.cast_nonneg (α := ℝ) M]) hnm_lt.le))
          have hbd := (cfDenSeq_add_div_mul_bounds (a := a) (n := m) (m := n - m)
            (fun j h1 _ ↦ ha1 j h1)).2
          have hqm : (0 : ℝ) < cfDenSeq a m :=
            Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 _ ↦ ha1 j h1)
          have hqt : (0 : ℝ) < cfDenSeq (fun r ↦ a (m + r)) (n - m) :=
            Nat.cast_pos.mpr (cfDenSeq_pos fun r h1 _ ↦ ha1 _ (by omega))
          have hmul : (cfDenSeq a n : ℝ) ≤ 2 * ((M : ℝ) + 2) ^ N * (cfDenSeq a m : ℝ) := by
            rw [hnm_eq]
            have := (div_le_iff₀ (mul_pos hqm hqt)).mp hbd
            nlinarith [mul_le_mul_of_nonneg_left htail hqm.le]
          calc (cfDenSeq a n : ℝ) ^ 2
              ≤ (2 * ((M : ℝ) + 2) ^ N * (cfDenSeq a m : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hmul 2
            _ = 4 * ((M : ℝ) + 2) ^ (2 * N) * (cfDenSeq a m : ℝ) ^ 2 := by
                rw [mul_pow, mul_pow, ← pow_mul, mul_comm N 2]; ring
        refine hμ_le.trans (ENNReal.ofReal_le_ofReal ?_)
        have hqm_pos : (0 : ℝ) < cfDenSeq a m :=
          Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 _ ↦ ha1 j h1)
        have hqn_pos : (0 : ℝ) < cfDenSeq a n :=
          Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 _ ↦ ha1 j h1)
        have h1 : 1 / (cfDenSeq a m : ℝ) ^ 2 ≤
            (48 * ((M : ℝ) + 2) ^ (2 * N)) * (1 / (12 * (cfDenSeq a n : ℝ) ^ 2)) := by
          rw [show (48 * ((M : ℝ) + 2) ^ (2 * N)) * (1 / (12 * (cfDenSeq a n : ℝ) ^ 2)) =
            (4 * ((M : ℝ) + 2) ^ (2 * N)) / (cfDenSeq a n : ℝ) ^ 2 by field_simp; norm_num,
            div_le_div_iff₀ (sq_pos_of_pos hqm_pos) (sq_pos_of_pos hqn_pos)]
          linarith
        calc C_start * (1 / (cfDenSeq a m : ℝ) ^ 2) ^ τ
            ≤ C_start * ((48 * ((M : ℝ) + 2) ^ (2 * N)) *
                Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)) ^ τ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
                (h1.trans (mul_le_mul_of_nonneg_left hdiam (by positivity))) hτ0) hC_start_pos.le
          _ = C_start * (48 * ((M : ℝ) + 2) ^ (2 * N)) ^ τ *
                (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)) ^ τ := by
              rw [Real.mul_rpow (by positivity) Metric.diam_nonneg, mul_assoc]
          _ ≤ C₃ * (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)) ^ τ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SparsityAndHolder

end Papers.arxiv_2208_09091
