module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.MixedSobolevBasis2

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hyperbolic Cross Approximation and 3D Cardinalities for `H¹_mix` and `H²_mix`

This module formalizes the hyperbolic cross index sets `I_R(H¹_mix)` and `I_R(H²_mix)`, the
repaired `L₂((0, 1)^d)` truncation and best-approximation bounds `e(f, V_m, L₂)² ≤ R ‖f‖_{H^s_mix}²`
(`paper_expand.tex`, line 987, which omitted the square on `e`), and the exact 3-dimensional
frequency counts `|I_{5.3e-5}(H¹_mix)| = 254` and `|I_{8.3e-8}(H²_mix)| = 254` from Figure `fig:hc`
of Felix Bartel, *Error Guarantees for Least Squares Approximation with Noisy Samples in Domain
Adaptation* (`arXiv:2204.04436v1`, Subsection 4.4, lines 980–1014), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.hyperbolicCrossH1`,
  `Papers.arxiv_2204_04436.mem_hyperbolicCrossH1_iff`: hyperbolic cross index finset `I_R(H¹_mix)`
  in `Fin d → ℕ`.
* `Papers.arxiv_2204_04436.hyperbolicCrossH2`,
  `Papers.arxiv_2204_04436.mem_hyperbolicCrossH2_iff`: hyperbolic cross index finset `I_R(H²_mix)`
  in `Fin d → ℕ`.
* `Papers.arxiv_2204_04436.h1Mix_hyperbolicCross_truncation_bound`,
  `Papers.arxiv_2204_04436.h1Mix_hyperbolicCross_bestApprox_bound`: repaired `L₂` truncation and
  best-approximation bounds for `H¹_mix((0, 1)^d)`.
* `Papers.arxiv_2204_04436.h2Mix_hyperbolicCross_truncation_bound`,
  `Papers.arxiv_2204_04436.h2Mix_hyperbolicCross_bestApprox_bound`: repaired `L₂` truncation and
  best-approximation bounds for `H²_mix((0, 1)^d)`.
* `Papers.arxiv_2204_04436.hyperbolicCrossH1_three_card`,
  `Papers.arxiv_2204_04436.hyperbolicCrossH2_three_card`: Figure `fig:hc` exact 3-dimensional
  cardinalities `254` at `R = 5.3e-5` (`H¹_mix`) and `R = 8.3e-8` (`H²_mix`).

## Source correspondence

* `paper_expand.tex`: Subsection 4.4 (lines 980–1014) and Figure
  `\ref{fig:hc}`.

## Formalization Notes

* Line 987 (`arXiv:2204.04436v1`): the hyperbolic cross truncation bound is written as
  `e(f, V_m, L₂) ≤ R ‖f‖_{H^s_mix}²`, omitting the square on `e(f, V_m, L₂)`. Here we formalize the
  sharp repaired quadratic bound `e(f, V_m, L₂)² ≤ R ‖f‖_{H^s_mix}²`.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Section 1: Hyperbolic Cross Index Sets -/

section HyperbolicCrossDefs

/-- The hyperbolic cross index set `I_R(H¹_mix) = {k : Fin d → ℕ | R ≤ σ_{H¹_mix}(k)²}` as a
`Finset` for any threshold `0 < R`. -/
noncomputable def hyperbolicCrossH1 (d : ℕ) {R : ℝ} (hR : 0 < R) : Finset (Fin d → ℕ) :=
  (finite_setOf_le_σH1MixSq d hR).toFinset

theorem hyperbolicCrossH1_def (d : ℕ) {R : ℝ} (hR : 0 < R) :
    hyperbolicCrossH1 d hR = (finite_setOf_le_σH1MixSq d hR).toFinset := by rfl

@[simp]
theorem mem_hyperbolicCrossH1_iff (d : ℕ) {R : ℝ} (hR : 0 < R) (k : Fin d → ℕ) :
    k ∈ hyperbolicCrossH1 d hR ↔ R ≤ σH1MixSq d k :=
  (finite_setOf_le_σH1MixSq d hR).mem_toFinset

/-- The hyperbolic cross index set `I_R(H²_mix) = {k : Fin d → ℕ | R ≤ σ_{H²_mix}(k)²}` as a
`Finset` for any threshold `0 < R`. -/
noncomputable def hyperbolicCrossH2 (d : ℕ) {R : ℝ} (hR : 0 < R) : Finset (Fin d → ℕ) :=
  (finite_setOf_le_σH2MixSq d hR).toFinset

theorem hyperbolicCrossH2_def (d : ℕ) {R : ℝ} (hR : 0 < R) :
    hyperbolicCrossH2 d hR = (finite_setOf_le_σH2MixSq d hR).toFinset := by rfl

@[simp]
theorem mem_hyperbolicCrossH2_iff (d : ℕ) {R : ℝ} (hR : 0 < R) (k : Fin d → ℕ) :
    k ∈ hyperbolicCrossH2 d hR ↔ R ≤ σH2MixSq d k :=
  (finite_setOf_le_σH2MixSq d hR).mem_toFinset

end HyperbolicCrossDefs

/-! ### Section 2: Repaired `L₂` Hyperbolic Cross Approximation Bounds (`\eqref{eq:R}`) -/

section TruncationBounds

private lemma mix_spectral_finset_truncation_bound {ι H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] (ιL : H →L[ℝ] L) (W : H →L[ℝ] H)
    (hW_inner : ∀ u v, ⟪W u, v⟫_ℝ = ⟪ιL u, ιL v⟫_ℝ) (σSq : ι → ℝ)
    (hσ_pos : ∀ k, 0 < σSq k) (eS : ι → H) (hL2 : HilbertBasis ι ℝ L)
    (hι_eS : ∀ k, ιL (eS k) = hL2 k) (hW_eS : ∀ k, W (eS k) = σSq k • eS k)
    (b : HilbertBasis ι ℝ H) (hb : ∀ k, b k = Real.sqrt (σSq k) • eS k)
    (I : Finset ι) {R : ℝ} (hR_nonneg : 0 ≤ R) (hR_tail : ∀ k ∉ I, σSq k ≤ R) (f : H) :
    ‖ιL f - ∑ k ∈ I, ⟪hL2 k, ιL f⟫_ℝ • hL2 k‖ ^ 2 ≤ R * ‖f‖ ^ 2 := by
  classical
  have hinner_L2 (u : H) (k : ι) : ⟪hL2 k, ιL u⟫_ℝ = Real.sqrt (σSq k) * ⟪b k, u⟫_ℝ := by
    rw [← hι_eS k, ← hW_inner, hW_eS k, real_inner_smul_left, hb k, real_inner_smul_left,
      ← mul_assoc, Real.mul_self_sqrt (hσ_pos k).le]
  have himage (k : ι) : ⟪hL2 k, ιL f⟫_ℝ • hL2 k = ιL (⟪b k, f⟫_ℝ • b k) := by
    simp only [hinner_L2 f k, hb k, map_smul, hι_eS k, smul_smul]; congr 1; ring
  let f_proj : H := ∑ k ∈ I, ⟪b k, f⟫_ℝ • b k
  let f_tail : H := f - f_proj
  have hL2_tail : ιL f - ∑ k ∈ I, ⟪hL2 k, ιL f⟫_ℝ • hL2 k = ιL f_tail := by
    simp only [f_tail, f_proj, map_sub, map_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ himage k
  have horth_mem (k : ι) (hk : k ∈ I) : ⟪b k, f_tail⟫_ℝ = 0 := by
    dsimp only [f_tail, f_proj]
    rw [inner_sub_right, inner_sum]
    simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k]
    simp [hk]
  have hparseval_L2 : HasSum (fun k : ι ↦ ‖⟪hL2 k, ιL f_tail⟫_ℝ‖ ^ 2) (‖ιL f_tail‖ ^ 2) := by
    have h := hL2.hasSum_inner_mul_inner (ιL f_tail) (ιL f_tail)
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun k ↦ ?_
    rw [real_inner_comm (ιL f_tail) (hL2 k), ← sq, Real.norm_eq_abs, sq_abs]
  have hparseval_H : HasSum (fun k : ι ↦ ⟪b k, f_tail⟫_ℝ ^ 2) (‖f_tail‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner f_tail f_tail
    rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_fun fun k ↦ by rw [real_inner_comm f_tail (b k), ← sq]
  have hterm_le (k : ι) : ‖⟪hL2 k, ιL f_tail⟫_ℝ‖ ^ 2 ≤ R * ⟪b k, f_tail⟫_ℝ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, hinner_L2 f_tail k, mul_pow,
      Real.sq_sqrt (hσ_pos k).le]
    by_cases hk : k ∈ I
    · simp [horth_mem k hk]
    · exact mul_le_mul_of_nonneg_right (hR_tail k hk) (sq_nonneg _)
  have hsum_tail : ‖ιL f_tail‖ ^ 2 ≤ R * ‖f_tail‖ ^ 2 := by
    rw [← hparseval_L2.tsum_eq, ← hparseval_H.tsum_eq, ← tsum_mul_left]
    exact hparseval_L2.summable.tsum_le_tsum hterm_le (hparseval_H.summable.mul_left R)
  have horth_proj : ⟪f_tail, f_proj⟫_ℝ = 0 := by
    dsimp only [f_proj]; rw [inner_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [real_inner_smul_right, real_inner_comm (b k) f_tail, horth_mem k hk, mul_zero]
  have hpyth : ‖f‖ ^ 2 = ‖f_tail‖ ^ 2 + ‖f_proj‖ ^ 2 := by
    rw [show f = f_tail + f_proj by dsimp only [f_tail]; abel, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero f_tail f_proj horth_proj
  have hnorm_le : ‖f_tail‖ ^ 2 ≤ ‖f‖ ^ 2 := by linarith [sq_nonneg ‖f_proj‖]
  rw [hL2_tail]
  exact hsum_tail.trans (mul_le_mul_of_nonneg_left hnorm_le hR_nonneg)

/-- **Repaired hyperbolic cross truncation bound for `H¹_mix((0, 1)^d)`** (`paper_expand.tex`, line
987): for `I_R = hyperbolicCrossH1 d hR`,
`‖Id f - ∑ k ∈ I_R, ⟪η_k, Id f⟫_{L₂} • η_k‖_{L₂}² ≤ R * ‖f‖_{H¹_mix}²`. -/
theorem h1Mix_hyperbolicCross_truncation_bound (d : ℕ) {R : ℝ} (hR : 0 < R)
    (f : SobolevH1MixUnit d) :
    ‖sobolevH1MixToL2 d f -
        ∑ k ∈ hyperbolicCrossH1 d hR,
          ⟪etaH1MixLp d k, sobolevH1MixToL2 d f⟫_ℝ • etaH1MixLp d k‖ ^ 2 ≤
      R * ‖f‖ ^ 2 := by
  have h := mix_spectral_finset_truncation_bound (sobolevH1MixToL2 d) (sobolevH1MixGramOp d)
    (sobolevH1MixGramOp_inner d) (σH1MixSq d) (σH1MixSq_pos d) (etaH1MixSobolev d)
    (etaH1MixHilbertBasisL2 d)
    (fun k ↦ by rw [etaH1MixHilbertBasisL2_apply, sobolevH1MixToL2_etaH1MixSobolev])
    (sobolevH1MixGramOp_etaH1MixSobolev d) (etaH1MixHilbertBasisSobolev d)
    (etaH1MixHilbertBasisSobolev_apply d) (hyperbolicCrossH1 d hR) hR.le
    (fun k hk ↦ le_of_not_ge fun hle ↦ hk ((mem_hyperbolicCrossH1_iff d hR k).mpr hle)) f
  simpa only [etaH1MixHilbertBasisL2_apply] using h

/-- Best-approximation form of the `H¹_mix((0, 1)^d)` hyperbolic cross truncation bound:
`e(f, V_{I_R}, L₂)² ≤ R * ‖f‖_{H¹_mix}²`. -/
theorem h1Mix_hyperbolicCross_bestApprox_bound (d : ℕ) {R : ℝ} (hR : 0 < R)
    (f : SobolevH1MixUnit d) :
    let Vm : Submodule ℝ (Lp ℝ 2 (unitCubeMeasure d)) :=
      Submodule.span ℝ (etaH1MixLp d '' (hyperbolicCrossH1 d hR : Set (Fin d → ℕ)))
    (⨅ v : Vm, ‖sobolevH1MixToL2 d f - (v : Lp ℝ 2 (unitCubeMeasure d))‖ ^ 2) ≤
      R * ‖f‖ ^ 2 := by
  intro Vm
  have hmem : (∑ k ∈ hyperbolicCrossH1 d hR,
      ⟪etaH1MixLp d k, sobolevH1MixToL2 d f⟫_ℝ • etaH1MixLp d k) ∈ Vm :=
    Submodule.sum_mem Vm fun k hk ↦
      Submodule.smul_mem Vm _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hbdd : BddBelow (Set.range fun v : Vm ↦ ‖sobolevH1MixToL2 d f - (v : _)‖ ^ 2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩
  exact (ciInf_le hbdd ⟨_, hmem⟩).trans (h1Mix_hyperbolicCross_truncation_bound d hR f)

/-- **Repaired hyperbolic cross truncation bound for `H²_mix((0, 1)^d)`** (`paper_expand.tex`, line
987): for `I_R = hyperbolicCrossH2 d hR`,
`‖Id f - ∑ k ∈ I_R, ⟪η_k, Id f⟫_{L₂} • η_k‖_{L₂}² ≤ R * ‖f‖_{H²_mix}²`. -/
theorem h2Mix_hyperbolicCross_truncation_bound (d : ℕ) {R : ℝ} (hR : 0 < R)
    (f : SobolevH2MixUnit d) :
    ‖sobolevH2MixToL2 d f -
        ∑ k ∈ hyperbolicCrossH2 d hR,
          ⟪etaH2MixLp d k, sobolevH2MixToL2 d f⟫_ℝ • etaH2MixLp d k‖ ^ 2 ≤
      R * ‖f‖ ^ 2 := by
  have h := mix_spectral_finset_truncation_bound (sobolevH2MixToL2 d) (sobolevH2MixGramOp d)
    (sobolevH2MixGramOp_inner d) (σH2MixSq d) (σH2MixSq_pos d) (etaH2MixSobolev d)
    (etaH2MixHilbertBasisL2 d)
    (fun k ↦ by rw [etaH2MixHilbertBasisL2_apply, sobolevH2MixToL2_etaH2MixSobolev])
    (sobolevH2MixGramOp_etaH2MixSobolev d) (etaH2MixHilbertBasisSobolev d)
    (etaH2MixHilbertBasisSobolev_apply d) (hyperbolicCrossH2 d hR) hR.le
    (fun k hk ↦ le_of_not_ge fun hle ↦ hk ((mem_hyperbolicCrossH2_iff d hR k).mpr hle)) f
  simpa only [etaH2MixHilbertBasisL2_apply] using h

/-- Best-approximation form of the `H²_mix((0, 1)^d)` hyperbolic cross truncation bound:
`e(f, V_{I_R}, L₂)² ≤ R * ‖f‖_{H²_mix}²`. -/
theorem h2Mix_hyperbolicCross_bestApprox_bound (d : ℕ) {R : ℝ} (hR : 0 < R)
    (f : SobolevH2MixUnit d) :
    let Vm : Submodule ℝ (Lp ℝ 2 (unitCubeMeasure d)) :=
      Submodule.span ℝ (etaH2MixLp d '' (hyperbolicCrossH2 d hR : Set (Fin d → ℕ)))
    (⨅ v : Vm, ‖sobolevH2MixToL2 d f - (v : Lp ℝ 2 (unitCubeMeasure d))‖ ^ 2) ≤
      R * ‖f‖ ^ 2 := by
  intro Vm
  have hmem : (∑ k ∈ hyperbolicCrossH2 d hR,
      ⟪etaH2MixLp d k, sobolevH2MixToL2 d f⟫_ℝ • etaH2MixLp d k) ∈ Vm :=
    Submodule.sum_mem Vm fun k hk ↦
      Submodule.smul_mem Vm _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hbdd : BddBelow (Set.range fun v : Vm ↦ ‖sobolevH2MixToL2 d f - (v : _)‖ ^ 2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩
  exact (ciInf_le hbdd ⟨_, hmem⟩).trans (h2Mix_hyperbolicCross_truncation_bound d hR f)

end TruncationBounds

/-! ### Section 3: Figure `\ref{fig:hc}` Three-Dimensional Cardinalities (`254`) -/

section FigHC3D

private def permSet3 (a b c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}

private lemma mem_permSet3_iff (a b c x y z : ℕ) :
    (x, y, z) ∈ permSet3 a b c ↔
      ((x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨ (x = b ∧ y = a ∧ z = c) ∨
       (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)) := by
  simp [permSet3, Prod.ext_iff]

private def tripleCard (a b c : ℕ) : ℕ :=
  if a = b ∧ b = c then 1 else if a = b ∨ b = c then 3 else 6

private lemma card_permSet3 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (permSet3 a b c).card = tripleCard a b c := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · rcases eq_or_lt_of_le hbc with rfl | hbc
    · have heq : permSet3 a a a = {(a, a, a)} := by ext ⟨x, y, z⟩; simp [permSet3]
      simp [heq, tripleCard]
    · have heq : permSet3 a a c = {(a, a, c), (a, c, a), (c, a, a)} := by
        ext ⟨x, y, z⟩; simp only [permSet3, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        tauto
      have htc : tripleCard a a c = 3 := by simp [tripleCard, hbc.ne]
      rw [heq, htc, Finset.card_insert_of_notMem (by simp [Prod.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [Prod.ext_iff]; omega), Finset.card_singleton]
  · rcases eq_or_lt_of_le hbc with rfl | hbc
    · have heq : permSet3 a b b = {(a, b, b), (b, a, b), (b, b, a)} := by
        ext ⟨x, y, z⟩; simp only [permSet3, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        tauto
      have htc : tripleCard a b b = 3 := by simp [tripleCard, hab.ne]
      rw [heq, htc, Finset.card_insert_of_notMem (by simp [Prod.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [Prod.ext_iff]; omega), Finset.card_singleton]
    · have htc : tripleCard a b c = 6 := by simp [tripleCard, hab.ne, hbc.ne]
      rw [htc, permSet3]
      repeat rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff]; omega)]
      rw [Finset.card_singleton]

private lemma min_max_sum_of_mem_permSet3 {a b c x y z : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : (x, y, z) ∈ permSet3 a b c) :
    min x (min y z) = a ∧ max x (max y z) = c ∧ x + y + z = a + b + c := by
  rw [mem_permSet3_iff] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

private lemma permSet3_sorted_eq_of_mem {a₁ b₁ c₁ a₂ b₂ c₂ x y z : ℕ}
    (ha₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ c₁) (ha₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ c₂)
    (h1 : (x, y, z) ∈ permSet3 a₁ b₁ c₁) (h2 : (x, y, z) ∈ permSet3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have p1 := min_max_sum_of_mem_permSet3 ha₁ hb₁ h1
  have p2 := min_max_sum_of_mem_permSet3 ha₂ hb₂ h2
  omega

private def expandSortedRows (rows : List (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  rows.toFinset.biUnion fun r ↦ (Finset.Icc r.2.1 r.2.2).biUnion fun c ↦ permSet3 r.1 r.2.1 c

private def rowPairCount (r : ℕ × ℕ × ℕ) : ℕ :=
  ∑ c ∈ Finset.Icc r.2.1 r.2.2, tripleCard r.1 r.2.1 c

private lemma card_expandSortedRows (rows : List (ℕ × ℕ × ℕ))
    (hrows_le : ∀ r ∈ rows, r.1 ≤ r.2.1) (hnodup : rows.Nodup)
    (hkey : ∀ r₁ ∈ rows, ∀ r₂ ∈ rows, r₁ ≠ r₂ → (r₁.1, r₁.2.1) ≠ (r₂.1, r₂.2.1)) :
    (expandSortedRows rows).card = (rows.map rowPairCount).sum := by
  have hinner : ∀ r ∈ rows, ((Finset.Icc r.2.1 r.2.2).biUnion fun c ↦
      permSet3 r.1 r.2.1 c).card = rowPairCount r := fun r hr ↦ by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun c hc ↦
        card_permSet3 (hrows_le r hr) (Finset.mem_Icc.mp hc).1
    · intro c₁ hc₁ c₂ hc₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; rintro ⟨x, y, z⟩ h1 h2
      have h_eq := permSet3_sorted_eq_of_mem (hrows_le r hr) (Finset.mem_Icc.mp hc₁).1
        (hrows_le r hr) (Finset.mem_Icc.mp hc₂).1 h1 h2
      exact hne h_eq.2.2
  rw [expandSortedRows, Finset.card_biUnion]
  · calc (∑ r ∈ rows.toFinset, ((Finset.Icc r.2.1 r.2.2).biUnion fun c ↦
          permSet3 r.1 r.2.1 c).card)
        = ∑ r ∈ rows.toFinset, rowPairCount r :=
          Finset.sum_congr rfl fun r hr ↦ hinner r (List.mem_toFinset.mp hr)
      _ = (rows.map rowPairCount).sum := List.sum_toFinset _ hnodup
  · intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; rintro ⟨x, y, z⟩ h1 h2
    rw [Finset.mem_biUnion] at h1 h2
    obtain ⟨c₁, hc₁, hm₁⟩ := h1; obtain ⟨c₂, hc₂, hm₂⟩ := h2
    have h1' := List.mem_toFinset.mp hr₁; have h2' := List.mem_toFinset.mp hr₂
    have heq := permSet3_sorted_eq_of_mem (hrows_le r₁ h1') (Finset.mem_Icc.mp hc₁).1
      (hrows_le r₂ h2') (Finset.mem_Icc.mp hc₂).1 hm₁ hm₂
    exact hkey r₁ h1' r₂ h2' hne (Prod.ext heq.1 heq.2.1)

private def vecOfTriple (p : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]

private lemma vecOfTriple_injective : Function.Injective vecOfTriple := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [vecOfTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  ext <;> simp [h0, h1, h2]

private lemma card_hyperbolicCross_of_sorted_equiv (σ1D : ℕ → ℝ) (R : ℝ)
    (h_prod3 : ∀ k : Fin 3 → ℕ, (∏ j : Fin 3, σ1D (k j)) = σ1D (k 0) * σ1D (k 1) * σ1D (k 2))
    (rows : List (ℕ × ℕ × ℕ))
    (h_sorted : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      (R ≤ σ1D a * σ1D b * σ1D c ↔
        ∃ r ∈ rows, a = r.1 ∧ b = r.2.1 ∧ b ≤ c ∧ c ≤ r.2.2))
    (S : Finset (Fin 3 → ℕ))
    (hS : ∀ k : Fin 3 → ℕ, k ∈ S ↔ R ≤ ∏ j : Fin 3, σ1D (k j))
    (hrows_le : ∀ r ∈ rows, r.1 ≤ r.2.1) {N : ℕ} (hcard : (expandSortedRows rows).card = N) :
    S.card = N := by
  have h_eq : S = (expandSortedRows rows).image vecOfTriple := by
    ext k; rw [hS, h_prod3, Finset.mem_image]; constructor
    · intro hk
      let x := k 0; let y := k 1; let z := k 2
      have h_exists_sorted : ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧
          (x, y, z) ∈ permSet3 a b c ∧ σ1D a * σ1D b * σ1D c = σ1D x * σ1D y * σ1D z := by
        rcases le_total x y with hxy | hyx
        · rcases le_total y z with hyz | hzy
          · exact ⟨x, y, z, hxy, hyz, (mem_permSet3_iff x y z x y z).mpr (Or.inl ⟨rfl, rfl, rfl⟩),
              rfl⟩
          · rcases le_total x z with hxz | hzx
            · exact ⟨x, z, y, hxz, hzy, (mem_permSet3_iff x z y x y z).mpr
                (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), by ring⟩
            · exact ⟨z, x, y, hzx, hxy, (mem_permSet3_iff z x y x y z).mpr
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))), by ring⟩
        · rcases le_total x z with hxz | hzx
          · exact ⟨y, x, z, hyx, hxz, (mem_permSet3_iff y x z x y z).mpr
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), by ring⟩
          · rcases le_total y z with hyz | hzy
            · exact ⟨y, z, x, hyz, hzx, (mem_permSet3_iff y z x x y z).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))), by ring⟩
            · exact ⟨z, y, x, hzy, hyx, (mem_permSet3_iff z y x x y z).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))), by ring⟩
      obtain ⟨a, b, c, hab, hbc, hperm, heq_prod⟩ := h_exists_sorted
      obtain ⟨r, hr_mem, ha, hb, hbc', hchi⟩ := (h_sorted a b c hab hbc).mp (heq_prod ▸ hk)
      refine ⟨(x, y, z), ?_, ?_⟩
      · rw [expandSortedRows, Finset.mem_biUnion]
        exact ⟨r, List.mem_toFinset.mpr hr_mem, Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_Icc.mpr ⟨hb ▸ hbc', hchi⟩, ha ▸ hb ▸ hperm⟩⟩
      · ext i; fin_cases i <;> rfl
    · rintro ⟨⟨x, y, z⟩, hmem, rfl⟩
      rw [expandSortedRows, Finset.mem_biUnion] at hmem
      obtain ⟨⟨a, b, cHi⟩, hr_mem, hmem2⟩ := hmem
      rw [Finset.mem_biUnion] at hmem2
      obtain ⟨c, hc_mem, hperm⟩ := hmem2
      obtain ⟨hbc, hchi⟩ := Finset.mem_Icc.mp hc_mem
      have hab := hrows_le (a, b, cHi) (List.mem_toFinset.mp hr_mem)
      have hR := (h_sorted a b c hab hbc).mpr
        ⟨(a, b, cHi), List.mem_toFinset.mp hr_mem, rfl, rfl, hbc, hchi⟩
      have hprod_perm :
          σ1D (vecOfTriple (x, y, z) 0) * σ1D (vecOfTriple (x, y, z) 1) *
            σ1D (vecOfTriple (x, y, z) 2) = σ1D a * σ1D b * σ1D c := by
        rw [mem_permSet3_iff] at hperm
        simp only [vecOfTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring
      rwa [hprod_perm]
  rw [h_eq, Finset.card_image_of_injective _ vecOfTriple_injective, hcard]

private def rowsH1 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 43), (0, 1, 13), (0, 2, 6), (0, 3, 4), (1, 1, 4), (1, 2, 2)]

private def h1Num (p a b c : ℕ) : ℕ :=
  (10000 ^ 2 + (p * a) ^ 2) * (10000 ^ 2 + (p * b) ^ 2) * (10000 ^ 2 + (p * c) ^ 2)

private lemma h1Poly_mono_left {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (a b c : ℕ) :
    (1 + (p * a) ^ 2) * (1 + (p * b) ^ 2) * (1 + (p * c) ^ 2) ≤
      (1 + (q * a) ^ 2) * (1 + (q * b) ^ 2) * (1 + (q * c) ^ 2) := by
  have h1 : ∀ k : ℕ, 1 + (p * k) ^ 2 ≤ 1 + (q * k) ^ 2 := fun k ↦ by gcongr
  have hpos : ∀ k : ℕ, 0 ≤ 1 + (p * k) ^ 2 := fun _ ↦ by positivity
  exact mul_le_mul (mul_le_mul (h1 a) (h1 b) (hpos b) (by positivity)) (h1 c) (hpos c)
    (by positivity)

private lemma inv_σH1Sq_three_bounds (a b c : ℕ) :
    ((h1Num 31415 a b c : ℝ) / (10000 ^ 6 : ℝ)) ≤
        (1 + (Real.pi * a) ^ 2) * (1 + (Real.pi * b) ^ 2) * (1 + (Real.pi * c) ^ 2) ∧
      (1 + (Real.pi * a) ^ 2) * (1 + (Real.pi * b) ^ 2) * (1 + (Real.pi * c) ^ 2) ≤
        ((h1Num 31416 a b c : ℝ) / (10000 ^ 6 : ℝ)) := by
  have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have heq (p : ℕ) :
      ((1 + (((p : ℝ) / 10000) * a) ^ 2) * (1 + (((p : ℝ) / 10000) * b) ^ 2) *
        (1 + (((p : ℝ) / 10000) * c) ^ 2)) = (h1Num p a b c : ℝ) / (10000 ^ 6 : ℝ) := by
    simp only [h1Num, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
  exact ⟨(heq 31415).symm.trans_le (h1Poly_mono_left (by norm_num) hpi_lo a b c),
    (h1Poly_mono_left Real.pi_pos.le hpi_hi a b c).trans_eq (heq 31416)⟩

private lemma σH1_three_le_inv_iff (a b c : ℕ) :
    (5.3e-5 : ℝ) ≤ σH1Sq a * σH1Sq b * σH1Sq c ↔
      (1 + (Real.pi * a) ^ 2) * (1 + (Real.pi * b) ^ 2) * (1 + (Real.pi * c) ^ 2) ≤
        (1000000 / 53 : ℝ) := by
  have hpos : 0 < (1 + (Real.pi * a) ^ 2) * (1 + (Real.pi * b) ^ 2) * (1 + (Real.pi * c) ^ 2) :=
    by positivity
  rw [σH1Sq_apply, σH1Sq_apply, σH1Sq_apply, one_div, one_div, one_div, ← mul_inv, ← mul_inv,
    show (5.3e-5 : ℝ) = (1000000 / 53 : ℝ)⁻¹ by norm_num]
  exact inv_le_inv₀ (by norm_num) hpos

private lemma σH1_three_in_of_n {a b c : ℕ}
    (hn : 53 * h1Num 31416 a b c ≤ 1000000 * 10000 ^ 6) :
    (5.3e-5 : ℝ) ≤ σH1Sq a * σH1Sq b * σH1Sq c := by
  have hr : (h1Num 31416 a b c : ℝ) / (10000 ^ 6 : ℝ) ≤ 1000000 / 53 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnr : (53 : ℝ) * (h1Num 31416 a b c : ℝ) ≤ 1000000 * 10000 ^ 6 := by exact_mod_cast hn
    linarith
  exact (σH1_three_le_inv_iff a b c).mpr ((inv_σH1Sq_three_bounds a b c).2.trans hr)

private lemma σH1_three_out_of_n {a b c : ℕ}
    (hn : 1000000 * 10000 ^ 6 < 53 * h1Num 31415 a b c) :
    ¬ ((5.3e-5 : ℝ) ≤ σH1Sq a * σH1Sq b * σH1Sq c) := fun h ↦ by
  have h1 := (σH1_three_le_inv_iff a b c).mp h
  have hnr : (1000000 : ℝ) * 10000 ^ 6 < 53 * (h1Num 31415 a b c : ℝ) := by exact_mod_cast hn
  have hr : (1000000 / 53 : ℝ) < (h1Num 31415 a b c : ℝ) / (10000 ^ 6 : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith [(inv_σH1Sq_three_bounds a b c).1]

private lemma σH1_three_anti {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    σH1Sq a₂ * σH1Sq b₂ * σH1Sq c₂ ≤ σH1Sq a₁ * σH1Sq b₁ * σH1Sq c₁ :=
  mul_le_mul (mul_le_mul (σH1Sq_antitone ha) (σH1Sq_antitone hb) (σH1Sq_pos _).le
    (σH1Sq_pos _).le) (σH1Sq_antitone hc) (σH1Sq_pos _).le
    (mul_nonneg (σH1Sq_pos _).le (σH1Sq_pos _).le)

private lemma rowsH1_card_254 : (expandSortedRows rowsH1).card = 254 := by
  rw [card_expandSortedRows rowsH1 (by decide) (by decide) (by decide)]; decide

private lemma rowsH1_in_check :
    rowsH1.all (fun p ↦ decide (53 * h1Num 31416 p.1 p.2.1 p.2.2 ≤ 1000000 * 10000 ^ 6)) =
      true := by decide

private lemma rowsH1_out_check :
    rowsH1.all (fun p ↦ decide (1000000 * 10000 ^ 6 < 53 * h1Num 31415 p.1 p.2.1 (p.2.2 + 1))) =
      true := by decide

private lemma rowsH1_blockers_check :
    ([(0, 4, 4), (1, 3, 3), (2, 2, 2)] : List (ℕ × ℕ × ℕ)).all
      (fun p ↦ decide (1000000 * 10000 ^ 6 < 53 * h1Num 31415 p.1 p.2.1 p.2.2)) =
      true := by decide

/-- Figure `\ref{fig:hc}` left panel (`paper_expand.tex`, lines 1010–1014): in `d = 3`,
`|I_{5.3 × 10⁻⁵}(H¹_mix)| = 254`. -/
theorem hyperbolicCrossH1_three_card :
    (hyperbolicCrossH1 3 (by norm_num : (0 : ℝ) < 5.3e-5)).card = 254 := by
  refine card_hyperbolicCross_of_sorted_equiv σH1Sq (5.3e-5 : ℝ)
    (fun k ↦ by rw [Fin.prod_univ_three]) rowsH1
    (fun a b c hab hbc ↦ ?_) (hyperbolicCrossH1 3 (by norm_num : (0 : ℝ) < 5.3e-5))
    (fun k ↦ by rw [mem_hyperbolicCrossH1_iff, σH1MixSq_apply])
    (fun r hr ↦ by
      simp only [rowsH1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    rowsH1_card_254
  have hin_of_row : ∀ r ∈ rowsH1, a = r.1 → b = r.2.1 → b ≤ c → c ≤ r.2.2 →
      (5.3e-5 : ℝ) ≤ σH1Sq a * σH1Sq b * σH1Sq c := fun r hr ha hb hbc' hchi ↦ by
    have hq := of_decide_eq_true (List.all_eq_true.mp rowsH1_in_check r hr)
    exact (σH1_three_in_of_n hq).trans (ha ▸ hb ▸ σH1_three_anti le_rfl le_rfl hchi)
  have hout_of_row : ∀ r ∈ rowsH1, a = r.1 → b = r.2.1 → r.2.2 + 1 ≤ c →
      ¬ ((5.3e-5 : ℝ) ≤ σH1Sq a * σH1Sq b * σH1Sq c) := fun r hr ha hb hc1 hle ↦ by
    have hq := of_decide_eq_true (List.all_eq_true.mp rowsH1_out_check r hr)
    exact σH1_three_out_of_n hq (hle.trans (ha ▸ hb ▸ σH1_three_anti le_rfl le_rfl hc1))
  have hout_blk : ∀ p ∈ ([(0, 4, 4), (1, 3, 3), (2, 2, 2)] : List (ℕ × ℕ × ℕ)),
      p.1 ≤ a → p.2.1 ≤ b → p.2.2 ≤ c →
      ¬ ((5.3e-5 : ℝ) ≤ σH1Sq a * σH1Sq b * σH1Sq c) := fun p hp ha' hb' hc' hle ↦ by
    have hq := of_decide_eq_true (List.all_eq_true.mp rowsH1_blockers_check p hp)
    exact σH1_three_out_of_n hq (hle.trans (σH1_three_anti ha' hb' hc'))
  refine ⟨fun hle ↦ ?_, fun ⟨r, hr, ha, hb, hbc', hchi⟩ ↦ hin_of_row r hr ha hb hbc' hchi⟩
  rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha2
  · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | rfl | rfl | hb4
    · by_cases hc : c ≤ 43
      · exact ⟨(0, 0, 43), by simp [rowsH1], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (0, 0, 43) (by simp [rowsH1]) rfl rfl (by dsimp; omega))
    · by_cases hc : c ≤ 13
      · exact ⟨(0, 1, 13), by simp [rowsH1], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (0, 1, 13) (by simp [rowsH1]) rfl rfl (by dsimp; omega))
    · by_cases hc : c ≤ 6
      · exact ⟨(0, 2, 6), by simp [rowsH1], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (0, 2, 6) (by simp [rowsH1]) rfl rfl (by dsimp; omega))
    · by_cases hc : c ≤ 4
      · exact ⟨(0, 3, 4), by simp [rowsH1], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (0, 3, 4) (by simp [rowsH1]) rfl rfl (by dsimp; omega))
    · exact absurd hle (hout_blk (0, 4, 4) (by simp) le_rfl hb4 (hb4.trans hbc))
  · rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
    · by_cases hc : c ≤ 4
      · exact ⟨(1, 1, 4), by simp [rowsH1], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (1, 1, 4) (by simp [rowsH1]) rfl rfl (by dsimp; omega))
    · by_cases hc : c ≤ 2
      · exact ⟨(1, 2, 2), by simp [rowsH1], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (1, 2, 2) (by simp [rowsH1]) rfl rfl (by dsimp; omega))
    · exact absurd hle (hout_blk (1, 3, 3) (by simp) le_rfl hb3 (hb3.trans hbc))
  · exact absurd hle (hout_blk (2, 2, 2) (by simp) ha2 (ha2.trans hab) (ha2.trans (hab.trans hbc)))

private def rowsH2 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 19), (0, 1, 19), (0, 2, 4), (1, 1, 19), (1, 2, 4)]

private def tH2LoN (k : ℕ) : ℕ :=
  if k < 2 then 0 else (2 * k - 1) * 31415 - (if k = 2 then 3200 else 200)

private def tH2HiN (k : ℕ) : ℕ :=
  if k < 2 then 0 else (2 * k - 1) * 31416 + (if k = 2 then 3200 else 200)

private def h2LoN (k : ℕ) : ℕ := if k < 2 then 20000 ^ 4 else 20000 ^ 4 + tH2LoN k ^ 4
private def h2HiN (k : ℕ) : ℕ := if k < 2 then 20000 ^ 4 else 20000 ^ 4 + tH2HiN k ^ 4

private lemma pi_mul_exp_neg_pi_lt : Real.pi * Real.exp (-Real.pi) < 4 / 25 := by
  have hexp3 : (20 : ℝ) < Real.exp 3 := by
    have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
  have hexp_neg_pi : Real.exp (-Real.pi) < 1 / 20 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num)
      (hexp3.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three])))
  nlinarith [Real.pi_lt_d4, Real.pi_pos, Real.exp_pos (-Real.pi)]

private lemma pi_mul_exp_neg_two_pi_lt : Real.pi * Real.exp (-2 * Real.pi) < 1 / 100 := by
  have hexp6 : (380 : ℝ) < Real.exp 6 := by
    have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
  have hexp_neg : Real.exp (-2 * Real.pi) < 1 / 380 := by
    rw [show (-2 * Real.pi) = -(2 * Real.pi) by ring, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num)
      (hexp6.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three])))
  nlinarith [Real.pi_lt_d4, Real.pi_pos, Real.exp_pos (-2 * Real.pi)]

private lemma inv_σH2Sq_bounds (k : ℕ) :
    (h2LoN k : ℝ) / (20000 ^ 4 : ℝ) ≤ (σH2Sq k)⁻¹ ∧
      (σH2Sq k)⁻¹ ≤ (h2HiN k : ℝ) / (20000 ^ 4 : ℝ) := by
  by_cases hk : k < 2
  · simp [h2LoN, h2HiN, hk, σH2Sq_apply]; norm_num
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt hk
    rw [σH2Sq_of_two_le hk2, one_div, inv_inv]
    have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
    have hpi_hi : Real.pi ≤ (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have h2k_nn : (0 : ℝ) ≤ (2 * (k : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk2; linarith
    have herr : |tH2Approx k - tH2 k| ≤ if k = 2 then (4 / 25 : ℝ) else 1 / 100 := by
      split_ifs with h2
      · subst h2; exact (abs_tH2Approx_sub_tH2_le_two le_rfl).trans pi_mul_exp_neg_pi_lt.le
      · exact (abs_tH2Approx_sub_tH2_le_three (by omega)).trans pi_mul_exp_neg_two_pi_lt.le
    obtain ⟨habs1, habs2⟩ := abs_le.mp herr
    have hk_sub : 1 ≤ 2 * k := by omega
    have h_diff_ge : (if k = 2 then 3200 else 200) ≤ (2 * k - 1) * 31415 := by
      split_ifs <;> omega
    have ht_lo_eq : (tH2LoN k : ℝ) / 20000 =
        ((2 * (k : ℝ) - 1) / 2) * (31415 / 10000) - (if k = 2 then (4 / 25 : ℝ) else 1 / 100) := by
      simp only [tH2LoN, hk, ↓reduceIte]
      rw [Nat.cast_sub h_diff_ge, Nat.cast_mul, Nat.cast_sub hk_sub]
      split_ifs <;> push_cast <;> ring
    have ht_hi_eq : (tH2HiN k : ℝ) / 20000 =
        ((2 * (k : ℝ) - 1) / 2) * (31416 / 10000) + (if k = 2 then (4 / 25 : ℝ) else 1 / 100) := by
      simp only [tH2HiN, hk, ↓reduceIte]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk_sub]
      split_ifs <;> push_cast <;> ring
    have ht_lo : (tH2LoN k : ℝ) / 20000 ≤ tH2 k := by
      rw [ht_lo_eq]
      have ha : ((2 * (k : ℝ) - 1) / 2) * (31415 / 10000) ≤ tH2Approx k := by
        rw [tH2Approx_apply]; exact mul_le_mul_of_nonneg_left hpi_lo h2k_nn
      split_ifs at habs2 ⊢ <;> linarith
    have ht_hi : tH2 k ≤ (tH2HiN k : ℝ) / 20000 := by
      rw [ht_hi_eq]
      have ha : tH2Approx k ≤ ((2 * (k : ℝ) - 1) / 2) * (31416 / 10000) := by
        rw [tH2Approx_apply]; exact mul_le_mul_of_nonneg_left hpi_hi h2k_nn
      split_ifs at habs1 ⊢ <;> linarith
    have hlo_eq : (h2LoN k : ℝ) / (20000 ^ 4 : ℝ) = 1 + ((tH2LoN k : ℝ) / 20000) ^ 4 := by
      simp only [h2LoN, hk, ↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
    have hhi_eq : (h2HiN k : ℝ) / (20000 ^ 4 : ℝ) = 1 + ((tH2HiN k : ℝ) / 20000) ^ 4 := by
      simp only [h2HiN, hk, ↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
    have hlo_nn : 0 ≤ (tH2LoN k : ℝ) / 20000 := by positivity
    have ht_nn : 0 ≤ tH2 k := hlo_nn.trans ht_lo
    exact ⟨hlo_eq ▸ by gcongr, hhi_eq ▸ by gcongr⟩

private lemma σH2_three_in_of_n {a b c : ℕ}
    (hn : 83 * (h2HiN a * h2HiN b * h2HiN c) ≤ 1000000000 * 20000 ^ 12) :
    (8.3e-8 : ℝ) ≤ σH2Sq a * σH2Sq b * σH2Sq c := by
  have hpos : ∀ k : ℕ, 0 < (σH2Sq k)⁻¹ := fun k ↦ inv_pos.mpr (σH2Sq_pos k)
  have hnr : (h2HiN a : ℝ) / (20000 ^ 4 : ℝ) * ((h2HiN b : ℝ) / (20000 ^ 4 : ℝ)) *
      ((h2HiN c : ℝ) / (20000 ^ 4 : ℝ)) ≤ (1000000000 / 83 : ℝ) := by
    have h1 : (83 : ℝ) * ((h2HiN a : ℝ) * (h2HiN b : ℝ) * (h2HiN c : ℝ)) ≤
        1000000000 * 20000 ^ 12 := by exact_mod_cast hn
    rw [show (h2HiN a : ℝ) / 20000 ^ 4 * ((h2HiN b : ℝ) / 20000 ^ 4) *
        ((h2HiN c : ℝ) / 20000 ^ 4) =
        ((h2HiN a : ℝ) * (h2HiN b : ℝ) * (h2HiN c : ℝ)) / 20000 ^ 12 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hle_prod : (σH2Sq a)⁻¹ * (σH2Sq b)⁻¹ * (σH2Sq c)⁻¹ ≤ (1000000000 / 83 : ℝ) := by
    have h1 := (inv_σH2Sq_bounds a).2
    have h2 := (inv_σH2Sq_bounds b).2
    have h3 := (inv_σH2Sq_bounds c).2
    exact (mul_le_mul (mul_le_mul h1 h2 (hpos b).le ((hpos a).le.trans h1)) h3 (hpos c).le
      (mul_nonneg ((hpos a).le.trans h1) ((hpos b).le.trans h2))).trans hnr
  have hinv := inv_anti₀ (mul_pos (mul_pos (hpos a) (hpos b)) (hpos c)) hle_prod
  rwa [mul_inv, mul_inv, inv_inv, inv_inv, inv_inv,
    show (1000000000 / 83 : ℝ)⁻¹ = (8.3e-8 : ℝ) by norm_num] at hinv

private lemma σH2_three_out_of_n {a b c : ℕ}
    (hn : 1000000000 * 20000 ^ 12 < 83 * (h2LoN a * h2LoN b * h2LoN c)) :
    ¬ ((8.3e-8 : ℝ) ≤ σH2Sq a * σH2Sq b * σH2Sq c) := fun h ↦ by
  have hlo_nn : ∀ k : ℕ, 0 ≤ (h2LoN k : ℝ) / (20000 ^ 4 : ℝ) := fun k ↦ by positivity
  have hnr : (1000000000 / 83 : ℝ) < (h2LoN a : ℝ) / (20000 ^ 4 : ℝ) *
      ((h2LoN b : ℝ) / (20000 ^ 4 : ℝ)) * ((h2LoN c : ℝ) / (20000 ^ 4 : ℝ)) := by
    have h1 : (1000000000 : ℝ) * 20000 ^ 12 <
        83 * ((h2LoN a : ℝ) * (h2LoN b : ℝ) * (h2LoN c : ℝ)) := by exact_mod_cast hn
    rw [show (h2LoN a : ℝ) / 20000 ^ 4 * ((h2LoN b : ℝ) / 20000 ^ 4) *
        ((h2LoN c : ℝ) / 20000 ^ 4) =
        ((h2LoN a : ℝ) * (h2LoN b : ℝ) * (h2LoN c : ℝ)) / 20000 ^ 12 by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h1 := (inv_σH2Sq_bounds a).1
  have h2 := (inv_σH2Sq_bounds b).1
  have h3 := (inv_σH2Sq_bounds c).1
  have hle_prod : (1000000000 / 83 : ℝ) < (σH2Sq a)⁻¹ * (σH2Sq b)⁻¹ * (σH2Sq c)⁻¹ :=
    lt_of_lt_of_le hnr (mul_le_mul (mul_le_mul h1 h2 (hlo_nn b) (inv_nonneg.mpr (σH2Sq_pos a).le))
      h3 (hlo_nn c)
      (mul_nonneg (inv_nonneg.mpr (σH2Sq_pos a).le) (inv_nonneg.mpr (σH2Sq_pos b).le)))
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8.3e-8) h
  rw [mul_inv, mul_inv, show (8.3e-8 : ℝ)⁻¹ = (1000000000 / 83 : ℝ) by norm_num] at hinv
  linarith

private lemma σH2_three_anti {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    σH2Sq a₂ * σH2Sq b₂ * σH2Sq c₂ ≤ σH2Sq a₁ * σH2Sq b₁ * σH2Sq c₁ :=
  mul_le_mul (mul_le_mul (σH2Sq_antitone ha) (σH2Sq_antitone hb) (σH2Sq_pos _).le
    (σH2Sq_pos _).le) (σH2Sq_antitone hc) (σH2Sq_pos _).le
    (mul_nonneg (σH2Sq_pos _).le (σH2Sq_pos _).le)

private lemma rowsH2_card_254 : (expandSortedRows rowsH2).card = 254 := by
  rw [card_expandSortedRows rowsH2 (by decide) (by decide) (by decide)]; decide

private lemma rowsH2_in_check :
    rowsH2.all (fun p ↦
      decide (83 * (h2HiN p.1 * h2HiN p.2.1 * h2HiN p.2.2) ≤ 1000000000 * 20000 ^ 12)) =
      true := by decide

private lemma rowsH2_out_check :
    rowsH2.all (fun p ↦
      decide (1000000000 * 20000 ^ 12 < 83 * (h2LoN p.1 * h2LoN p.2.1 * h2LoN (p.2.2 + 1)))) =
      true := by decide

private lemma rowsH2_blockers_check :
    ([(0, 3, 3), (1, 3, 3), (2, 2, 2)] : List (ℕ × ℕ × ℕ)).all
      (fun p ↦ decide (1000000000 * 20000 ^ 12 < 83 * (h2LoN p.1 * h2LoN p.2.1 * h2LoN p.2.2))) =
      true := by decide

/-- Figure `\ref{fig:hc}` right panel (`paper_expand.tex`, lines 1010–1014): in `d = 3`,
`|I_{8.3 × 10⁻⁸}(H²_mix)| = 254`. -/
theorem hyperbolicCrossH2_three_card :
    (hyperbolicCrossH2 3 (by norm_num : (0 : ℝ) < 8.3e-8)).card = 254 := by
  refine card_hyperbolicCross_of_sorted_equiv σH2Sq (8.3e-8 : ℝ)
    (fun k ↦ by rw [Fin.prod_univ_three]) rowsH2
    (fun a b c hab hbc ↦ ?_) (hyperbolicCrossH2 3 (by norm_num : (0 : ℝ) < 8.3e-8))
    (fun k ↦ by rw [mem_hyperbolicCrossH2_iff, σH2MixSq_apply])
    (fun r hr ↦ by
      simp only [rowsH2, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    rowsH2_card_254
  have hin_of_row : ∀ r ∈ rowsH2, a = r.1 → b = r.2.1 → b ≤ c → c ≤ r.2.2 →
      (8.3e-8 : ℝ) ≤ σH2Sq a * σH2Sq b * σH2Sq c := fun r hr ha hb hbc' hchi ↦ by
    have hq := of_decide_eq_true (List.all_eq_true.mp rowsH2_in_check r hr)
    exact (σH2_three_in_of_n hq).trans (ha ▸ hb ▸ σH2_three_anti le_rfl le_rfl hchi)
  have hout_of_row : ∀ r ∈ rowsH2, a = r.1 → b = r.2.1 → r.2.2 + 1 ≤ c →
      ¬ ((8.3e-8 : ℝ) ≤ σH2Sq a * σH2Sq b * σH2Sq c) := fun r hr ha hb hc1 hle ↦ by
    have hq := of_decide_eq_true (List.all_eq_true.mp rowsH2_out_check r hr)
    exact σH2_three_out_of_n hq (hle.trans (ha ▸ hb ▸ σH2_three_anti le_rfl le_rfl hc1))
  have hout_blk : ∀ p ∈ ([(0, 3, 3), (1, 3, 3), (2, 2, 2)] : List (ℕ × ℕ × ℕ)),
      p.1 ≤ a → p.2.1 ≤ b → p.2.2 ≤ c →
      ¬ ((8.3e-8 : ℝ) ≤ σH2Sq a * σH2Sq b * σH2Sq c) := fun p hp ha' hb' hc' hle ↦ by
    have hq := of_decide_eq_true (List.all_eq_true.mp rowsH2_blockers_check p hp)
    exact σH2_three_out_of_n hq (hle.trans (σH2_three_anti ha' hb' hc'))
  refine ⟨fun hle ↦ ?_, fun ⟨r, hr, ha, hb, hbc', hchi⟩ ↦ hin_of_row r hr ha hb hbc' hchi⟩
  rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha2
  · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | rfl | hb3
    · by_cases hc : c ≤ 19
      · exact ⟨(0, 0, 19), by simp [rowsH2], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (0, 0, 19) (by simp [rowsH2]) rfl rfl (by dsimp; omega))
    · by_cases hc : c ≤ 19
      · exact ⟨(0, 1, 19), by simp [rowsH2], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (0, 1, 19) (by simp [rowsH2]) rfl rfl (by dsimp; omega))
    · by_cases hc : c ≤ 4
      · exact ⟨(0, 2, 4), by simp [rowsH2], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (0, 2, 4) (by simp [rowsH2]) rfl rfl (by dsimp; omega))
    · exact absurd hle (hout_blk (0, 3, 3) (by simp) le_rfl hb3 (hb3.trans hbc))
  · rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
    · by_cases hc : c ≤ 19
      · exact ⟨(1, 1, 19), by simp [rowsH2], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (1, 1, 19) (by simp [rowsH2]) rfl rfl (by dsimp; omega))
    · by_cases hc : c ≤ 4
      · exact ⟨(1, 2, 4), by simp [rowsH2], rfl, rfl, hbc, hc⟩
      · exact absurd hle (hout_of_row (1, 2, 4) (by simp [rowsH2]) rfl rfl (by dsimp; omega))
    · exact absurd hle (hout_blk (1, 3, 3) (by simp) le_rfl hb3 (hb3.trans hbc))
  · exact absurd hle (hout_blk (2, 2, 2) (by simp) ha2 (ha2.trans hab) (ha2.trans (hab.trans hbc)))

end FigHC3D

end Papers.arxiv_2204_04436
