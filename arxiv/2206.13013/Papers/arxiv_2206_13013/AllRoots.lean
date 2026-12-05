/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross,
   "Continuity of the roots of a polynomial", arXiv:2206.13013 (v3),
   https://arxiv.org/abs/2206.13013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2206_13013.Defs

/-!
# Proximity of All Roots and Linear-Factor Deflation

This module proves the quantitative root-proximity theorem and preservation of simple roots for
fixed-degree polynomial $\delta$-deformations over an algebraically closed normed field, together
with the degree, explicit coefficient formula, and $\delta$-deformation continuity for dividing
out a linear factor $X - C\,\zeta$.

## Main declarations

* `Papers.arxiv_2206_13013.exists_delta_forall_isRoot_exists_isRoot_norm_lt`: every root of a
  degree-$n$ polynomial $f$ over an algebraically closed normed field has a root of any
  $\delta$-deformation $g$ within distance $\varepsilon$.
* `Papers.arxiv_2206_13013.exists_delta_separable_forall_isRoot_exists_isRoot_norm_lt`:
  for a separable degree-$n$ polynomial $f$, sufficiently small $\delta$-deformations $g$ are also
  separable and have a root within distance $\varepsilon$ of each root of $f$.
* `Papers.arxiv_2206_13013.divByMonic_X_sub_C_degree`: dividing a degree-$n$ polynomial $f$ by
  $X - C\,\zeta$ at a root $\zeta$ implies $1 \le n$, $(X - C\,\zeta) * (f /ₘ (X - C\,\zeta)) = f$,
  and quotient degree $n - 1$.
* `Papers.arxiv_2206_13013.divByMonic_X_sub_C_coeff_eq`: explicit formula for the coefficients of
  $f /ₘ (X - C\,\zeta)$ at a nonzero root $\zeta$.
* `Papers.arxiv_2206_13013.exists_kappa_divByMonic_isPolyDeltaDeformation`: continuity of
  coefficient $\delta$-deformations under dividing out a nonzero root factor.

## Source correspondence

* `main.tex` (`arXiv:2206.13013v3`, Section 4, lines 512–743):
  *  and `\eqref{ContRoot:AllRoots-delta-0}` (lines 518–579):
    `Papers.arxiv_2206_13013.exists_delta_forall_isRoot_exists_isRoot_norm_lt`.
  *  (lines 583–594):
    `Papers.arxiv_2206_13013.exists_delta_separable_forall_isRoot_exists_isRoot_norm_lt`.
  *  (lines 597–653):
    `Papers.arxiv_2206_13013.divByMonic_X_sub_C_degree` and
    `Papers.arxiv_2206_13013.divByMonic_X_sub_C_coeff_eq`
    (degree and factorization hold for any root `ζ`, while the coefficient formula assumes
    `ζ ≠ 0`).
  *  (lines 657–743):
    `Papers.arxiv_2206_13013.exists_kappa_divByMonic_isPolyDeltaDeformation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_13013

open Polynomial
open scoped Topology

section AllRoots

private theorem exists_delta_forall_isRoot_exists_isRoot_norm_lt_pos
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ} (hn : 1 ≤ n)
    {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ f g →
      ∀ ζ : K, f.IsRoot ζ → ∃ ω : K, g.IsRoot ω ∧ ‖ω - ζ‖ < ε := by
  classical
  let M : ℝ := 1 + ∑ ζ ∈ f.roots.toFinset, ‖ζ‖
  have hsum_nonneg : 0 ≤ ∑ ζ ∈ f.roots.toFinset, ‖ζ‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_one : 1 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hf_ne : f ≠ 0 := ne_zero_of_coe_le_degree hf.ge
  have hf_nat : f.natDegree = n := natDegree_eq_of_degree_eq_some hf
  have ha_ne : f.coeff n ≠ 0 := by
    rw [← hf_nat]
    exact leadingCoeff_ne_zero.mpr hf_ne
  have ha_pos : 0 < ‖f.coeff n‖ := norm_pos_iff.mpr ha_ne
  let ε' : ℝ := min ε (M / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hM_pos)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_M : ε' ≤ M := (min_le_right _ _).trans (half_le_self hM_pos.le)
  let δ : ℝ := (‖f.coeff n‖ / (4 * ((n : ℝ) + 1))) * (ε' / M) ^ n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε'M_pos : 0 < ε' / M := div_pos hε'_pos hM_pos
  have hδ_pos : 0 < δ := by positivity
  have hε'M_le_one : ε' / M ≤ 1 := (div_le_one hM_pos).mpr hε'_le_M
  have hpow_le_one : (ε' / M) ^ n ≤ 1 := pow_le_one₀ hε'M_pos.le hε'M_le_one
  have h4n : (2 : ℝ) < 4 * ((n : ℝ) + 1) := by
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hδ_le : δ ≤ ‖f.coeff n‖ / (4 * ((n : ℝ) + 1)) :=
    calc
      δ = (‖f.coeff n‖ / (4 * ((n : ℝ) + 1))) * (ε' / M) ^ n := rfl
      _ ≤ (‖f.coeff n‖ / (4 * ((n : ℝ) + 1))) * 1 := by gcongr
      _ = ‖f.coeff n‖ / (4 * ((n : ℝ) + 1)) := mul_one _
  have hδ_lt_half : δ < ‖f.coeff n‖ / 2 :=
    hδ_le.trans_lt (div_lt_div_of_pos_left ha_pos zero_lt_two h4n)
  refine ⟨δ, hδ_pos, fun g hg ζ hζ ↦ ?_⟩
  have hg_ne : g ≠ 0 := hg.ne_zero_right
  have hg_nat : g.natDegree = n := hg.natDegree_right
  have hbn_sub : ‖g.coeff n - f.coeff n‖ < δ := hg.coeff_sub_norm_lt le_rfl
  have hbn_gt : ‖f.coeff n‖ / 2 < ‖g.coeff n‖ := by
    have htri : ‖f.coeff n‖ ≤ ‖g.coeff n - f.coeff n‖ + ‖g.coeff n‖ := by
      calc
        ‖f.coeff n‖ = ‖(f.coeff n - g.coeff n) + g.coeff n‖ := by ring_nf
        _ ≤ ‖f.coeff n - g.coeff n‖ + ‖g.coeff n‖ := norm_add_le _ _
        _ = ‖g.coeff n - f.coeff n‖ + ‖g.coeff n‖ := by rw [norm_sub_rev]
    linarith
  have hζ_mem : ζ ∈ f.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hf_ne).mpr hζ)
  have hζ_le_M : ‖ζ‖ ≤ M := by
    have hsingle : ‖ζ‖ ≤ ∑ z ∈ f.roots.toFinset, ‖z‖ :=
      Finset.single_le_sum (f := fun z ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) hζ_mem
    linarith
  have hgf_eval : g.eval ζ = ∑ i ∈ Finset.range (n + 1), (g.coeff i - f.coeff i) * ζ ^ i := by
    have hf0 : f.eval ζ = 0 := hζ
    calc
      g.eval ζ = g.eval ζ - f.eval ζ := by rw [hf0, sub_zero]
      _ = ∑ i ∈ Finset.range (n + 1), g.coeff i * ζ ^ i -
            ∑ i ∈ Finset.range (n + 1), f.coeff i * ζ ^ i := by
        rw [eval_eq_sum_range' (n := n + 1) (by omega),
          eval_eq_sum_range' (n := n + 1) (by omega)]
      _ = ∑ i ∈ Finset.range (n + 1), (g.coeff i - f.coeff i) * ζ ^ i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
  have hg_eval_lt : ‖g.eval ζ‖ < ((n : ℝ) + 1) * δ * M ^ n := by
    calc
      ‖g.eval ζ‖ = ‖∑ i ∈ Finset.range (n + 1), (g.coeff i - f.coeff i) * ζ ^ i‖ := by
        rw [hgf_eval]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ‖(g.coeff i - f.coeff i) * ζ ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (n + 1), ‖g.coeff i - f.coeff i‖ * ‖ζ‖ ^ i := by
        simp only [norm_mul, norm_pow]
      _ < ∑ _i ∈ Finset.range (n + 1), δ * M ^ n := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
          fun i hi ↦ ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hcoeff_lt : ‖g.coeff i - f.coeff i‖ < δ := hg.coeff_sub_norm_lt hi_le
        have hpow_le : ‖ζ‖ ^ i ≤ M ^ n :=
          (pow_le_pow_left₀ (norm_nonneg _) hζ_le_M i).trans (pow_le_pow_right₀ hM_one hi_le)
        calc
          ‖g.coeff i - f.coeff i‖ * ‖ζ‖ ^ i ≤ ‖g.coeff i - f.coeff i‖ * M ^ n := by gcongr
          _ < δ * M ^ n := mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hM_pos n)
      _ = ((n : ℝ) + 1) * δ * M ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
  have h_rhs_eq : ((n : ℝ) + 1) * δ * M ^ n = (‖f.coeff n‖ / 4) * ε' ^ n := by
    rw [show δ = (‖f.coeff n‖ / (4 * ((n : ℝ) + 1))) * (ε' / M) ^ n from rfl, div_pow]
    field_simp
  have hg_splits : g.Splits := IsAlgClosed.splits g
  have hcard : g.roots.card = n := by rw [← hg_splits.natDegree_eq_card_roots, hg_nat]
  have h_eval_prod : ‖g.eval ζ‖ = ‖g.coeff n‖ * ‖(g.roots.map (ζ - ·)).prod‖ := by
    rw [hg_splits.eval_eq_prod_roots ζ, norm_mul, leadingCoeff, hg_nat]
  have hex : ∃ ω ∈ g.roots, ‖ω - ζ‖ < ε' := by
    by_contra hno
    push Not at hno
    let ε'nn : NNReal := ⟨ε', hε'_pos.le⟩
    have hle_nn : ∀ x ∈ g.roots.map fun ω ↦ ‖ζ - ω‖₊, ε'nn ≤ x := by
      intro x hx
      obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hx
      have hle_r : ε' ≤ ‖ζ - ω‖ := by
        rw [norm_sub_rev]
        exact hno ω hω
      exact NNReal.coe_le_coe.mp hle_r
    have hprod_nn : ε'nn ^ g.roots.card ≤ ‖(g.roots.map (ζ - ·)).prod‖₊ := by
      rw [Multiset.nnNorm_prod_map]
      simpa using Multiset.pow_card_le_prod hle_nn
    have hprod_le : ε' ^ n ≤ ‖(g.roots.map (ζ - ·)).prod‖ := by
      rw [← hcard]
      exact_mod_cast hprod_nn
    have hpow_pos : 0 < ε' ^ n := pow_pos hε'_pos n
    have hlt_left : (‖f.coeff n‖ / 4) * ε' ^ n < (‖f.coeff n‖ / 2) * ε' ^ n :=
      mul_lt_mul_of_pos_right (by linarith) hpow_pos
    have hlt_mid : (‖f.coeff n‖ / 2) * ε' ^ n < ‖g.coeff n‖ * ε' ^ n :=
      mul_lt_mul_of_pos_right hbn_gt hpow_pos
    have hle_right : ‖g.coeff n‖ * ε' ^ n ≤ ‖g.eval ζ‖ := by
      rw [h_eval_prod]
      exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    linarith [hg_eval_lt, h_rhs_eq]
  obtain ⟨ω, hω_mem, hω_lt⟩ := hex
  exact ⟨ω, isRoot_of_mem_roots hω_mem, hω_lt.trans_le hε'_le_ε⟩

/-- For any degree-`n` polynomial `f` over an algebraically closed normed field and any `ε > 0`,
there exists `δ > 0` such that every degree-`n` `δ`-deformation `g` of `f` has a root within
distance `ε` of each root of `f`. -/
theorem exists_delta_forall_isRoot_exists_isRoot_norm_lt
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}
    {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ f g →
      ∀ ζ : K, f.IsRoot ζ → ∃ ω : K, g.IsRoot ω ∧ ‖ω - ζ‖ < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun _ _ ζ hζ ↦ ?_⟩
    have hf_nat : f.natDegree = 0 := natDegree_eq_of_degree_eq_some hf
    have hmem : ζ ∈ f.roots := (mem_roots (ne_zero_of_coe_le_degree hf.ge)).mpr hζ
    rw [IsAlgClosed.roots_eq_zero_iff_natDegree_eq_zero.mpr hf_nat] at hmem
    simp at hmem
  · exact exists_delta_forall_isRoot_exists_isRoot_norm_lt_pos hn hf hε

/-- If `f` is a separable degree-`n` polynomial over an algebraically closed normed field, then
for every `ε > 0` there exists `δ > 0` such that every degree-`n` `δ`-deformation `g` of `f` is
also separable and has a root within distance `ε` of each root of `f`. -/
theorem exists_delta_separable_forall_isRoot_exists_isRoot_norm_lt
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}
    {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) (hf_sep : f.Separable)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ f g →
      g.Separable ∧ ∀ ζ : K, f.IsRoot ζ → ∃ ω : K, g.IsRoot ω ∧ ‖ω - ζ‖ < ε := by
  classical
  obtain ⟨εsep, hεsep_pos, hsep⟩ := exists_eps_ball_separated f
  let ε' : ℝ := min ε εsep
  have hε'_pos : 0 < ε' := lt_min hε hεsep_pos
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_sep : ε' ≤ εsep := min_le_right _ _
  obtain ⟨δ, hδ_pos, hroot⟩ := exists_delta_forall_isRoot_exists_isRoot_norm_lt hf hε'_pos
  refine ⟨δ, hδ_pos, fun g hdef ↦ ⟨?_, fun ζ hζ ↦ ?_⟩⟩
  · have hg_ne : g ≠ 0 := hdef.ne_zero_right
    have hf_nat : f.natDegree = n := hdef.natDegree_left
    have hg_nat : g.natDegree = n := hdef.natDegree_right
    have hf_splits : f.Splits := IsAlgClosed.splits f
    have hg_splits : g.Splits := IsAlgClosed.splits g
    have hf_card : f.roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf_sep),
        ← hf_splits.natDegree_eq_card_roots, hf_nat]
    have hg_card : g.roots.card = n := by
      rw [← hg_splits.natDegree_eq_card_roots, hg_nat]
    have hnear : ∀ ζ ∈ f.roots.toFinset, ∃ ω ∈ g.roots.toFinset, ‖ω - ζ‖ < ε' := by
      intro ζ hζ
      have hζ_root : f.IsRoot ζ := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hζ)
      obtain ⟨ω, hω, hω_lt⟩ := hroot g hdef ζ hζ_root
      exact ⟨ω, Multiset.mem_toFinset.mpr ((mem_roots hg_ne).mpr hω), hω_lt⟩
    let φ : f.roots.toFinset → g.roots.toFinset := fun ζ ↦
      ⟨(hnear ζ.1 ζ.2).choose, (hnear ζ.1 ζ.2).choose_spec.1⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨ζ₁, hζ₁⟩ ⟨ζ₂, hζ₂⟩ heq
      have hval : (φ ⟨ζ₁, hζ₁⟩).1 = (φ ⟨ζ₂, hζ₂⟩).1 := congrArg Subtype.val heq
      by_contra hne
      have hne' : ζ₁ ≠ ζ₂ := fun h ↦ hne (Subtype.ext h)
      have hlt₁ : ‖(φ ⟨ζ₁, hζ₁⟩).1 - ζ₁‖ < ε' := (hnear ζ₁ hζ₁).choose_spec.2
      have hlt₂ : ‖(φ ⟨ζ₂, hζ₂⟩).1 - ζ₂‖ < ε' := (hnear ζ₂ hζ₂).choose_spec.2
      have hsep_dist : 2 * εsep ≤ ‖ζ₁ - ζ₂‖ :=
        hsep ζ₁ (Multiset.mem_toFinset.mp hζ₁) ζ₂ (Multiset.mem_toFinset.mp hζ₂) hne'
      have htri : ‖ζ₁ - ζ₂‖ ≤ ‖(φ ⟨ζ₁, hζ₁⟩).1 - ζ₁‖ + ‖(φ ⟨ζ₂, hζ₂⟩).1 - ζ₂‖ := by
        calc
          ‖ζ₁ - ζ₂‖ = ‖(ζ₁ - (φ ⟨ζ₁, hζ₁⟩).1) + ((φ ⟨ζ₂, hζ₂⟩).1 - ζ₂)‖ := by
            rw [hval, sub_add_sub_cancel]
          _ ≤ ‖ζ₁ - (φ ⟨ζ₁, hζ₁⟩).1‖ + ‖(φ ⟨ζ₂, hζ₂⟩).1 - ζ₂‖ := norm_add_le _ _
          _ = ‖(φ ⟨ζ₁, hζ₁⟩).1 - ζ₁‖ + ‖(φ ⟨ζ₂, hζ₂⟩).1 - ζ₂‖ := by rw [norm_sub_rev]
      linarith
    have hcard_le : n ≤ g.roots.toFinset.card := by
      rw [← hf_card]
      exact Finset.card_le_card_of_injective hφ_inj
    have hcard_eq : g.roots.toFinset.card = g.roots.card := by
      have hle : g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le g.roots
      omega
    have hg_nodup : g.roots.Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup.mp hcard_eq
    exact (Polynomial.nodup_roots_iff_of_splits hg_ne hg_splits).mp hg_nodup
  · obtain ⟨ω, hω, hω_lt⟩ := hroot g hdef ζ hζ
    exact ⟨ω, hω, hω_lt.trans_le hε'_le_ε⟩

end AllRoots

section LinearFactorDeflation

/-- Dividing a polynomial `f` of degree `(n : WithBot ℕ)` by `X - C ζ` at a root `ζ` forces
`1 ≤ n`, `(X - C ζ) * (f /ₘ (X - C ζ)) = f`, and
`(f /ₘ (X - C ζ)).degree = ((n - 1 : ℕ) : WithBot ℕ)`. -/
theorem divByMonic_X_sub_C_degree {K : Type*} [Field K] {n : ℕ} {f : K[X]}
    (hf : f.degree = (n : WithBot ℕ)) {ζ : K} (hζ : f.IsRoot ζ) :
    1 ≤ n ∧ (X - C ζ) * (f /ₘ (X - C ζ)) = f ∧
      (f /ₘ (X - C ζ)).degree = ((n - 1 : ℕ) : WithBot ℕ) := by
  have hf_ne : f ≠ 0 := ne_zero_of_coe_le_degree hf.ge
  have hmul : (X - C ζ) * (f /ₘ (X - C ζ)) = f := mul_divByMonic_eq_iff_isRoot.mpr hζ
  have hq_ne : f /ₘ (X - C ζ) ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hf_ne)
  have hnat_mul : f.natDegree = (X - C ζ).natDegree + (f /ₘ (X - C ζ)).natDegree := by
    conv_lhs => rw [← hmul]
    rw [natDegree_mul (X_sub_C_ne_zero ζ) hq_ne]
  rw [natDegree_X_sub_C, natDegree_eq_of_degree_eq_some hf] at hnat_mul
  refine ⟨by omega, hmul, ?_⟩
  rw [degree_eq_natDegree hq_ne]
  congr 1
  omega

/-- Explicit formula for the `i`-th coefficient (`i < n`) of `f /ₘ (X - C ζ)` when `f` has degree
`(n : WithBot ℕ)` and `ζ` is a nonzero root of `f`. -/
theorem divByMonic_X_sub_C_coeff_eq {K : Type*} [Field K] {n : ℕ} {f : K[X]}
    (hf : f.degree = (n : WithBot ℕ)) {ζ : K} (hζ_ne : ζ ≠ 0) (hζ : f.IsRoot ζ)
    {i : ℕ} (hi : i < n) :
    (f /ₘ (X - C ζ)).coeff i =
      -(ζ ^ (i + 1))⁻¹ * ∑ k ∈ Finset.range (i + 1), f.coeff k * ζ ^ k := by
  have hn_deg : f.natDegree = n := natDegree_eq_of_degree_eq_some hf
  have heval : ∑ k ∈ Finset.range (n + 1), f.coeff k * ζ ^ k = 0 := by
    rw [← hn_deg, ← eval_eq_sum_range]
    exact hζ
  have hsplit : (∑ k ∈ Finset.range (i + 1), f.coeff k * ζ ^ k) +
      ∑ k ∈ Finset.Icc (i + 1) n, f.coeff k * ζ ^ k = 0 := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_range_add_sum_Ico (fun k ↦ f.coeff k * ζ ^ k) (by omega : i + 1 ≤ n + 1)]
    exact heval
  have htail : ∑ k ∈ Finset.Icc (i + 1) n, f.coeff k * ζ ^ k =
      -∑ k ∈ Finset.range (i + 1), f.coeff k * ζ ^ k :=
    eq_neg_of_add_eq_zero_right hsplit
  calc
    (f /ₘ (X - C ζ)).coeff i = ∑ k ∈ Finset.Icc (i + 1) n, ζ ^ (k - (i + 1)) * f.coeff k := by
      rw [coeff_divByMonic_X_sub_C, hn_deg]
    _ = ∑ k ∈ Finset.Icc (i + 1) n, (ζ ^ (i + 1))⁻¹ * (f.coeff k * ζ ^ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : i + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← mul_left_comm, mul_comm (ζ ^ (i + 1))⁻¹, ← pow_sub₀ _ hζ_ne hle, mul_comm]
    _ = (ζ ^ (i + 1))⁻¹ * ∑ k ∈ Finset.Icc (i + 1) n, f.coeff k * ζ ^ k :=
      (Finset.mul_sum _ _ _).symm
    _ = -(ζ ^ (i + 1))⁻¹ * ∑ k ∈ Finset.range (i + 1), f.coeff k * ζ ^ k := by
      rw [htail, mul_neg, neg_mul]

/-- Dividing a degree-`n` polynomial `f` by a nonzero root factor `X - C ζ₁` and a nearby
degree-`n` `κ`-deformation `g` by a nearby nonzero root factor `X - C ω₁` yields a
`lam`-deformation of degree `n - 1` whenever `κ > 0` is sufficiently small. -/
theorem exists_kappa_divByMonic_isPolyDeltaDeformation {K : Type*} [NormedField K]
    {n : ℕ} {f : K[X]} (hf : f.degree = (n : WithBot ℕ))
    {ζ₁ : K} (hζ₁_ne : ζ₁ ≠ 0) (hζ₁ : f.IsRoot ζ₁) {lam : ℝ} (hlam : 0 < lam) :
    ∃ κ > 0, ∀ g : K[X], g.degree = (n : WithBot ℕ) → ∀ ω₁ : K, ω₁ ≠ 0 → g.IsRoot ω₁ →
      IsPolyDeltaDeformation n κ f g → ‖ω₁ - ζ₁‖ < κ →
        IsPolyDeltaDeformation (n - 1) lam (f /ₘ (X - C ζ₁)) (g /ₘ (X - C ω₁)) := by
  obtain ⟨hn, -, hf_hat_deg⟩ := divByMonic_X_sub_C_degree hf hζ₁
  let φ : Fin n → ((Fin (n + 1) → K) × K) → K := fun i p ↦
    -(p.2 ^ (i.1 + 1))⁻¹ * ∑ k : Fin (i.1 + 1), p.1 ⟨k.1, by omega⟩ * p.2 ^ k.1
  let a : Fin (n + 1) → K := fun j ↦ f.coeff j
  have hcont : ∀ i : Fin n, ContinuousAt (φ i) (a, ζ₁) := by
    intro i
    have hinv : ContinuousAt (fun p : (Fin (n + 1) → K) × K ↦ -(p.2 ^ (i.1 + 1))⁻¹) (a, ζ₁) :=
      ((continuousAt_snd.pow (i.1 + 1)).inv₀ (pow_ne_zero _ hζ₁_ne)).neg
    have hsum : ContinuousAt
        (fun p : (Fin (n + 1) → K) × K ↦ ∑ k : Fin (i.1 + 1), p.1 ⟨k.1, by omega⟩ * p.2 ^ k.1)
        (a, ζ₁) := by
      refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
      exact ((continuous_apply (⟨k.1, by omega⟩ : Fin (n + 1))).continuousAt.comp
        continuousAt_fst).mul (continuousAt_snd.pow k.1)
    exact hinv.mul hsum
  have hev_i : ∀ i : Fin n, ∀ᶠ p in 𝓝 (a, ζ₁), ‖φ i p - φ i (a, ζ₁)‖ < lam := by
    intro i
    have hball : Metric.ball (φ i (a, ζ₁)) lam ∈ 𝓝 (φ i (a, ζ₁)) :=
      Metric.ball_mem_nhds _ hlam
    filter_upwards [(hcont i).preimage_mem_nhds hball] with p hp
    simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hev : ∀ᶠ p in 𝓝 (a, ζ₁), ∀ i : Fin n, ‖φ i p - φ i (a, ζ₁)‖ < lam :=
    Filter.eventually_all.mpr hev_i
  obtain ⟨κ, hκ, hκ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨κ, hκ, fun g hg_deg ω₁ hω₁_ne hω₁ hfg hωζ ↦ ?_⟩
  obtain ⟨-, -, hg_hat_deg⟩ := divByMonic_X_sub_C_degree hg_deg hω₁
  rw [isPolyDeltaDeformation_iff]
  refine ⟨hf_hat_deg, hg_hat_deg, hlam, fun j ↦ ?_⟩
  let b : Fin (n + 1) → K := fun k ↦ g.coeff k
  have hdist_ba : dist b a < κ := by
    refine (dist_pi_lt_iff hκ).mpr fun k ↦ ?_
    simpa [dist_eq_norm, b, a] using hfg.coeff_sub_norm_lt (Nat.le_of_lt_succ k.isLt)
  have hdist_ωζ : dist ω₁ ζ₁ < κ := by
    simpa [dist_eq_norm] using hωζ
  have hdist_prod : dist (b, ω₁) (a, ζ₁) < κ := by
    rw [Prod.dist_eq]
    exact max_lt hdist_ba hdist_ωζ
  have hi_lt : (j : ℕ) < n := by omega
  let i : Fin n := ⟨j.1, hi_lt⟩
  have hφ_lt : ‖φ i (b, ω₁) - φ i (a, ζ₁)‖ < lam := hκ_ball hdist_prod i
  have hφ_a : φ i (a, ζ₁) = (f /ₘ (X - C ζ₁)).coeff j.1 := by
    dsimp only [φ, i, a]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f.coeff k * ζ₁ ^ k) (j.1 + 1)]
    exact (divByMonic_X_sub_C_coeff_eq hf hζ₁_ne hζ₁ hi_lt).symm
  have hφ_b : φ i (b, ω₁) = (g /ₘ (X - C ω₁)).coeff j.1 := by
    dsimp only [φ, i, b]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g.coeff k * ω₁ ^ k) (j.1 + 1)]
    exact (divByMonic_X_sub_C_coeff_eq hg_deg hω₁_ne hω₁ hi_lt).symm
  rwa [hφ_a, hφ_b] at hφ_lt

end LinearFactorDeflation

end Papers.arxiv_2206_13013
