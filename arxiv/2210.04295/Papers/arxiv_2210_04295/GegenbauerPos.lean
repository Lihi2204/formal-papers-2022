module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04295.Defs
public import Papers.arxiv_2210_04295.HermiteInterp

/-!
# Gegenbauer Inner Products, Coefficient Ratios, and Positivity (Lemmas 4.1–4.2)

Develops linearity, orthogonality, positivity, parity, and polynomial basis expansion for
`gegenbauerInner d`, followed by Borodachov Lemma 4.1 (`n(n-1)`, `gegenbauer_coeff_pos_and_ratio`)
and Lemma 4.2 (`Q`, `gegenbauerInner_Q_pos`).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set

namespace Papers.arxiv_2210_04295

/-! ### 1. Gegenbauer Inner Product, Parity, and Expansion -/

private lemma integrable_poly_mul_weight {d : ℕ} (hd : 1 ≤ d) (p : ℝ[X]) :
    IntervalIntegrable (fun t : ℝ ↦ p.eval t * gegenbauerWeight d t) volume (-1) 1 := by
  have hfn : (fun t : ℝ ↦ p.eval t * gegenbauerWeight d t) =
      fun r : ℝ ↦ gegenbauerNormConst d *
        ((1 - r ^ 2) ^ ((((d + 1 : ℕ) : ℝ) - 3) / 2) * p.eval r) := by
    funext r
    simp only [gegenbauerWeight_def, gegenbauerWeightRaw_def]
    have hexp : (((d : ℝ) - 2) / 2) = ((((d + 1 : ℕ) : ℝ) - 3) / 2) := by push_cast; ring
    rw [hexp]
    ring
  rw [hfn]
  exact (Polynomial.intervalIntegrable_sphericalGegenbauerWeight_mul
    (D := d + 1) (by omega) p).const_mul (gegenbauerNormConst d)

theorem gegenbauerInner_symm (d : ℕ) (P Q : ℝ[X]) :
    gegenbauerInner d P Q = gegenbauerInner d Q P := by
  rw [gegenbauerInner_def, gegenbauerInner_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

theorem gegenbauerInner_add_left {d : ℕ} (hd : 1 ≤ d) (P₁ P₂ Q : ℝ[X]) :
    gegenbauerInner d (P₁ + P₂) Q = gegenbauerInner d P₁ Q + gegenbauerInner d P₂ Q := by
  rw [gegenbauerInner_def, gegenbauerInner_def, gegenbauerInner_def]
  have h1 := integrable_poly_mul_weight hd (P₁ * Q)
  have h2 := integrable_poly_mul_weight hd (P₂ * Q)
  have hadd : (fun t ↦ (P₁ + P₂).eval t * Q.eval t * gegenbauerWeight d t) =
      fun t ↦ (P₁ * Q).eval t * gegenbauerWeight d t +
        (P₂ * Q).eval t * gegenbauerWeight d t := by
    funext t; simp [add_mul]
  rw [hadd, intervalIntegral.integral_add h1 h2]
  simp_rw [eval_mul]

theorem gegenbauerInner_add_right {d : ℕ} (hd : 1 ≤ d) (P Q₁ Q₂ : ℝ[X]) :
    gegenbauerInner d P (Q₁ + Q₂) = gegenbauerInner d P Q₁ + gegenbauerInner d P Q₂ := by
  rw [gegenbauerInner_symm, gegenbauerInner_add_left hd,
    gegenbauerInner_symm d Q₁ P, gegenbauerInner_symm d Q₂ P]

theorem gegenbauerInner_smul_left (d : ℕ) (c : ℝ) (P Q : ℝ[X]) :
    gegenbauerInner d (C c * P) Q = c * gegenbauerInner d P Q := by
  rw [gegenbauerInner_def, gegenbauerInner_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [eval_mul, eval_C]
  ring

theorem gegenbauerInner_smul_right (d : ℕ) (c : ℝ) (P Q : ℝ[X]) :
    gegenbauerInner d P (C c * Q) = c * gegenbauerInner d P Q := by
  rw [gegenbauerInner_symm, gegenbauerInner_smul_left, gegenbauerInner_symm]

theorem gegenbauerInner_sub_left {d : ℕ} (hd : 1 ≤ d) (P₁ P₂ Q : ℝ[X]) :
    gegenbauerInner d (P₁ - P₂) Q = gegenbauerInner d P₁ Q - gegenbauerInner d P₂ Q := by
  rw [sub_eq_add_neg, gegenbauerInner_add_left hd,
    show -P₂ = C (-1 : ℝ) * P₂ by simp, gegenbauerInner_smul_left]
  ring

theorem gegenbauerInner_sub_right {d : ℕ} (hd : 1 ≤ d) (P Q₁ Q₂ : ℝ[X]) :
    gegenbauerInner d P (Q₁ - Q₂) = gegenbauerInner d P Q₁ - gegenbauerInner d P Q₂ := by
  rw [gegenbauerInner_symm, gegenbauerInner_sub_left hd,
    gegenbauerInner_symm d Q₁ P, gegenbauerInner_symm d Q₂ P]

theorem gegenbauerInner_sum_left {d : ℕ} (hd : 1 ≤ d) {ι : Type*} (s : Finset ι)
    (P : ι → ℝ[X]) (Q : ℝ[X]) :
    gegenbauerInner d (∑ i ∈ s, P i) Q = ∑ i ∈ s, gegenbauerInner d (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gegenbauerInner_def]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, gegenbauerInner_add_left hd, ih, Finset.sum_insert ha]

theorem gegenbauerInner_eq_zero_of_ne {d : ℕ} (hd : 1 ≤ d) {k l : ℕ} (hkl : k ≠ l) :
    gegenbauerInner d (gegenbauerPoly d k) (gegenbauerPoly d l) = 0 := by
  rw [gegenbauerInner_def, gegenbauerPoly_def, gegenbauerPoly_def]
  have hfn : (fun t : ℝ ↦ (sphericalGegenbauerPoly ℝ (d + 1) k).eval t *
        (sphericalGegenbauerPoly ℝ (d + 1) l).eval t * gegenbauerWeight d t) =
      fun r : ℝ ↦ gegenbauerNormConst d *
        ((1 - r ^ 2) ^ ((((d + 1 : ℕ) : ℝ) - 3) / 2) *
          (sphericalGegenbauerPoly ℝ (d + 1) k).eval r *
          (sphericalGegenbauerPoly ℝ (d + 1) l).eval r) := by
    funext r
    simp only [gegenbauerWeight_def, gegenbauerWeightRaw_def]
    have hexp : (((d : ℝ) - 2) / 2) = ((((d + 1 : ℕ) : ℝ) - 3) / 2) := by push_cast; ring
    rw [hexp]
    ring
  rw [hfn, intervalIntegral.integral_const_mul,
    Polynomial.integral_sphericalGegenbauerPoly_mul_eq_zero (D := d + 1) (by omega) hkl, mul_zero]

theorem gegenbauerInner_self_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    0 < gegenbauerInner d (gegenbauerPoly d n) (gegenbauerPoly d n) := by
  set P := gegenbauerPoly d n
  have hP1 : P.eval 1 = 1 := gegenbauerPoly_eval_one hd n
  have hPne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP1
  have hc_pos : 0 < gegenbauerNormConst d := gegenbauerNormConst_pos hd
  have hint : IntervalIntegrable (fun t ↦ P.eval t * P.eval t * gegenbauerWeight d t)
      volume (-1) 1 := by
    simpa [eval_mul] using integrable_poly_mul_weight hd (P * P)
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ : ∃ t₀ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), P.eval t₀ ≠ 0 := by
    by_contra! hall
    have hinf : Set.Infinite (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := Set.Ioo_infinite (by norm_num)
    have hsub : Set.Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ (P.roots.toFinset : Set ℝ) := fun x hx ↦
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hPne).mpr (hall x hx)))
    exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
  have hsub : IntervalIntegrable (fun t ↦ P.eval t * P.eval t * gegenbauerWeight d t)
      volume (-1 / 2) (1 / 2) :=
    hint.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num) (by constructor <;> norm_num))
  have hpos_mid :
      0 < ∫ t in (-1 / 2 : ℝ)..(1 / 2), P.eval t * P.eval t * gegenbauerWeight d t := by
    have hw : ContinuousOn (gegenbauerWeight d) (Set.Icc (-1 / 2) (1 / 2)) := by
      have hfn : gegenbauerWeight d = fun t : ℝ ↦
          gegenbauerNormConst d * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) := by
        funext t; rw [gegenbauerWeight_def, gegenbauerWeightRaw_def]
      rw [hfn]
      refine continuousOn_const.mul
        (ContinuousOn.rpow (continuousOn_const.sub (continuousOn_id.pow 2)) continuousOn_const
          fun t ht ↦ Or.inl ?_)
      have h1 : -1 / 2 ≤ t := ht.1
      have h2 : t ≤ 1 / 2 := ht.2
      nlinarith
    refine intervalIntegral.integral_pos (by norm_num)
      ((P.continuous.continuousOn.mul P.continuous.continuousOn).mul hw)
      (fun t ht ↦ ?_) ⟨t₀, Set.Ioo_subset_Icc_self ht₀_mem, ?_⟩
    · rw [gegenbauerWeight_def, gegenbauerWeightRaw_def]
      refine mul_nonneg (mul_self_nonneg _) (mul_nonneg hc_pos.le (Real.rpow_nonneg ?_ _))
      nlinarith [ht.1.le, ht.2]
    · rw [gegenbauerWeight_def, gegenbauerWeightRaw_def]
      refine mul_pos (mul_self_pos.mpr ht₀_ne) (mul_pos hc_pos (Real.rpow_pos_of_pos ?_ _))
      nlinarith [ht₀_mem.1, ht₀_mem.2]
  have hnonneg (a b : ℝ) (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1) :
      0 ≤ ∫ t in a..b, P.eval t * P.eval t * gegenbauerWeight d t := by
    refine intervalIntegral.integral_nonneg hab fun t ht ↦ ?_
    rw [gegenbauerWeight_def, gegenbauerWeightRaw_def]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg hc_pos.le
      (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, ha, hb]) _))
  have hle1 := hnonneg (-1) (-1 / 2) (by norm_num) le_rfl (by norm_num)
  have hle2 := hnonneg (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  have hs1 : (∫ t in (-1 : ℝ)..1, P.eval t * P.eval t * gegenbauerWeight d t) =
      (∫ t in (-1 : ℝ)..(-1 / 2), P.eval t * P.eval t * gegenbauerWeight d t) +
      ∫ t in (-1 / 2 : ℝ)..1, P.eval t * P.eval t * gegenbauerWeight d t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))
      (hint.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))).symm
  have hs2 : (∫ t in (-1 / 2 : ℝ)..1, P.eval t * P.eval t * gegenbauerWeight d t) =
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), P.eval t * P.eval t * gegenbauerWeight d t) +
      ∫ t in (1 / 2 : ℝ)..1, P.eval t * P.eval t * gegenbauerWeight d t :=
    (intervalIntegral.integral_add_adjacent_intervals hsub
      (hint.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))).symm
  rw [gegenbauerInner_def]
  linarith

/-- Polynomial expansion in the normalized Gegenbauer basis. -/
theorem poly_eq_sum_gegenbauerPoly {d : ℕ} (hd : 1 ≤ d) : ∀ (l : ℕ) (Q : ℝ[X]),
    Q.natDegree ≤ l → ∃ c : ℕ → ℝ, Q = ∑ k ∈ range (l + 1), C (c k) * gegenbauerPoly d k
  | 0, Q, hQ => ⟨fun _ ↦ Q.coeff 0, by
      simpa using Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | m + 1, Q, hQ => by
      have hdeg : (gegenbauerPoly d (m + 1)).natDegree = m + 1 := by
        rw [gegenbauerPoly_def]
        exact Polynomial.natDegree_sphericalGegenbauerPoly ℝ (D := d + 1) (by omega) (m + 1)
      have hne : gegenbauerPoly d (m + 1) ≠ 0 := fun h0 ↦ by
        have h1 := gegenbauerPoly_eval_one hd (m + 1)
        simp [h0] at h1
      have hlead : (gegenbauerPoly d (m + 1)).coeff (m + 1) ≠ 0 := by
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
        rwa [Polynomial.leadingCoeff, hdeg] at hlc
      let α : ℝ := Q.coeff (m + 1) / (gegenbauerPoly d (m + 1)).coeff (m + 1)
      let R : ℝ[X] := Q - C α * gegenbauerPoly d (m + 1)
      have hRdeg : R.natDegree ≤ m := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rw [coeff_sub, coeff_C_mul]
        by_cases hkm : k = m + 1
        · subst hkm; simp only [α, div_mul_cancel₀ _ hlead, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)),
            coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg.le (by omega)), mul_zero, sub_zero]
      obtain ⟨c, hc⟩ := poly_eq_sum_gegenbauerPoly hd m R hRdeg
      refine ⟨fun k ↦ if k = m + 1 then α else c k, ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      simp only [↓reduceIte]
      have hsum : ∑ k ∈ range (m + 1), C (if k = m + 1 then α else c k) * gegenbauerPoly d k =
          R := by
        rw [hc]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ by have := Finset.mem_range.mp hk; omega)]
      rw [hsum]
      dsimp only [R]
      ring

theorem gegenbauerInner_eq_zero_of_natDegree_lt {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {Q : ℝ[X]}
    (hQ : Q.natDegree < n) : gegenbauerInner d (gegenbauerPoly d n) Q = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨c, hc⟩ := poly_eq_sum_gegenbauerPoly hd m Q (by omega)
  rw [hc, gegenbauerInner_symm, gegenbauerInner_sum_left hd]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [gegenbauerInner_smul_left,
    gegenbauerInner_eq_zero_of_ne hd (by have := Finset.mem_range.mp hk; omega), mul_zero]

theorem gegenbauerPoly_coeff_eq_zero_of_mod_ne (d l m : ℕ) (hm : m % 2 ≠ l % 2) :
    (gegenbauerPoly d l).coeff m = 0 := by
  rw [gegenbauerPoly_def, Polynomial.sphericalGegenbauerPoly_eq_sum ℝ (d + 1) l,
    ← lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [lcoeff_apply, coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ by
    have := Finset.mem_range.mp hj; omega]

theorem gegenbauerInner_even_pow_odd_eq_zero (d : ℕ) {n k : ℕ} (hn : Even n) (hk : Odd k) :
    gegenbauerInner d (gegenbauerPoly d n) (X ^ k) = 0 := by
  rw [gegenbauerInner_def]
  set g : ℝ → ℝ := fun t ↦ (gegenbauerPoly d n).eval t * t ^ k * gegenbauerWeight d t
  have hneg : ∀ t : ℝ, g (-t) = -g t := fun t ↦ by
    dsimp only [g]
    rw [gegenbauerPoly_eval_neg, hn.neg_one_pow, one_mul, hk.neg_pow]
    simp only [gegenbauerWeight_def, gegenbauerWeightRaw_def, neg_sq]
    ring
  have heq : (∫ t in (-1 : ℝ)..1, g t) = -(∫ t in (-1 : ℝ)..1, g t) := by
    conv_lhs =>
      rw [show g = fun t : ℝ ↦ -g (-t) by funext t; rw [hneg t, neg_neg],
        intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]
    norm_num
  have hval : (∫ t in (-1 : ℝ)..1, g t) = 0 := by linarith
  simpa only [g, eval_pow, eval_X] using hval

/-! ### 2. Coefficient Ratio (Lemma 4.1) and Polynomial Positivity (Lemma 4.2) -/

/-- Leading coefficient $\alpha_n$ of $P_n^{(d)}$. -/
def gegenbauerAlpha (d n : ℕ) : ℝ :=
  (gegenbauerPoly d n).coeff n

theorem gegenbauerAlpha_def (d n : ℕ) :
    gegenbauerAlpha d n = (gegenbauerPoly d n).coeff n := by
  rfl

/-- Negated subleading coefficient $\gamma_n = -\mathrm{coeff}_{n-2}(P_n^{(d)})$ of $P_n^{(d)}$
for $n \ge 2$ (so $P_n^{(d)}(t) = \alpha_n t^n - \gamma_n t^{n-2} + \dots$). -/
def gegenbauerGamma (d n : ℕ) : ℝ :=
  -(gegenbauerPoly d n).coeff (n - 2)

theorem gegenbauerGamma_def (d n : ℕ) :
    gegenbauerGamma d n = -(gegenbauerPoly d n).coeff (n - 2) := by
  rfl

private lemma gegenbauerAlpha_succ_of_pos (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    gegenbauerAlpha d (n + 1) =
      ((2 * (n : ℝ) + (d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) * gegenbauerAlpha d n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [gegenbauerAlpha_def, gegenbauerAlpha_def, gegenbauerPoly_def, gegenbauerPoly_def,
    Polynomial.sphericalGegenbauerPoly_add_two ℝ (d + 1) k]
  have hdeg : (sphericalGegenbauerPoly ℝ (d + 1) k).natDegree ≤ k :=
    Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) k
  have hc2 : (C (((k : ℝ) + 1) / ((k : ℝ) + ((d + 1 : ℕ) : ℝ) - 1)) *
      sphericalGegenbauerPoly ℝ (d + 1) k).coeff (k + 2) = 0 := by
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [coeff_sub, hc2, sub_zero, mul_assoc, coeff_C_mul, coeff_X_mul]
  congr 2 <;> [push_cast; push_cast] <;> ring

private lemma gegenbauerAlpha_pos {d : ℕ} (hd : 1 ≤ d) : ∀ n : ℕ, 0 < gegenbauerAlpha d n
  | 0 => by simp [gegenbauerAlpha_def]
  | 1 => by simp [gegenbauerAlpha_def]
  | n + 2 => by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [gegenbauerAlpha_succ_of_pos d (by omega : 1 ≤ n + 1)]
      refine mul_pos (div_pos (by push_cast; linarith) (by push_cast; linarith))
        (gegenbauerAlpha_pos hd (n + 1))

private lemma gegenbauerGamma_two (d : ℕ) : gegenbauerGamma d 2 = 1 / (d : ℝ) := by
  rw [gegenbauerGamma_def, gegenbauerPoly_def, Polynomial.sphericalGegenbauerPoly_two ℝ (d + 1)]
  simp only [Nat.sub_self, coeff_mul_C, coeff_sub, coeff_C_mul, coeff_X_pow,
    show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, coeff_one, zero_sub, neg_mul, one_mul,
    neg_neg, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, one_div]

private lemma gegenbauerGamma_succ {d : ℕ} {n : ℕ} (hn : 2 ≤ n) :
    gegenbauerGamma d (n + 1) =
      ((2 * (n : ℝ) + (d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) * gegenbauerGamma d n +
        ((n : ℝ) / ((n : ℝ) + (d : ℝ) - 1)) * gegenbauerAlpha d (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [gegenbauerGamma_def, gegenbauerGamma_def, gegenbauerAlpha_def, gegenbauerPoly_def,
    gegenbauerPoly_def, gegenbauerPoly_def,
    Polynomial.sphericalGegenbauerPoly_add_two ℝ (d + 1) (k + 1)]
  simp only [show k + 2 + 1 - 2 = k + 1 by omega, show k + 2 - 2 = k by omega,
    show k + 2 - 1 = k + 1 by omega]
  rw [coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
  have h1 : (((2 * ((k + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ)) /
      (((k + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) - 1))) =
      (2 * ((k + 2 : ℕ) : ℝ) + (d : ℝ) - 1) / (((k + 2 : ℕ) : ℝ) + (d : ℝ) - 1) := by
    push_cast; ring
  have h2 : ((((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) - 1)) =
      ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) + (d : ℝ) - 1) := by
    push_cast; ring
  rw [h1, h2]
  ring

/-- **Lemma 4.1 (`n(n-1)`)**: for $d \ge 1$ and $n \ge 2$, $\alpha_n > 0$, $\gamma_n > 0$, and
$\gamma_n / \alpha_n = \frac{n(n - 1)}{2(2n + d - 3)}$. -/
theorem gegenbauer_coeff_pos_and_ratio {d : ℕ} (hd : 1 ≤ d) :
    ∀ {n : ℕ}, 2 ≤ n →
      0 < gegenbauerAlpha d n ∧ 0 < gegenbauerGamma d n ∧
        gegenbauerGamma d n / gegenbauerAlpha d n =
          ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (2 * (n : ℝ) + (d : ℝ) - 3))
  | 2, _ => by
      have ha2 : 0 < gegenbauerAlpha d 2 := gegenbauerAlpha_pos hd 2
      have ha_eq : gegenbauerAlpha d 2 = ((d : ℝ) + 1) / (d : ℝ) := by
        rw [gegenbauerAlpha_succ_of_pos d le_rfl]
        simp only [Nat.cast_one, gegenbauerAlpha_def, gegenbauerPoly_one, coeff_X_one, mul_one]
        ring
      have hg_eq : gegenbauerGamma d 2 = 1 / (d : ℝ) := gegenbauerGamma_two d
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
      refine ⟨ha2, by rw [hg_eq]; positivity, ?_⟩
      rw [hg_eq, ha_eq, div_div_div_cancel_right₀ hd_pos.ne',
        div_eq_div_iff hd1 (by push_cast; linarith)]
      push_cast
      ring
  | n + 3, _ => by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have ihn := gegenbauer_coeff_pos_and_ratio hd (n := n + 2) (by omega)
      have ha_pos := gegenbauerAlpha_pos hd (n + 3)
      have ha_prev := gegenbauerAlpha_pos hd (n + 1)
      have hden_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) + (d : ℝ) - 1 := by push_cast; linarith
      have hnum1_pos : (0 : ℝ) < 2 * ((n + 2 : ℕ) : ℝ) + (d : ℝ) - 1 := by push_cast; linarith
      have hnum0_pos : (0 : ℝ) < 2 * ((n + 2 : ℕ) : ℝ) + (d : ℝ) - 3 := by push_cast; linarith
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hg_eq := gegenbauerGamma_succ (d := d) (n := n + 2) (by omega)
      have hg_pos : 0 < gegenbauerGamma d (n + 3) := by
        rw [hg_eq]
        exact add_pos (mul_pos (div_pos hnum1_pos hden_pos) ihn.2.1)
          (mul_pos (div_pos hn2_pos hden_pos) ha_prev)
      have ha_s2 : gegenbauerAlpha d (n + 3) =
          ((2 * ((n + 2 : ℕ) : ℝ) + (d : ℝ) - 1) / (((n + 2 : ℕ) : ℝ) + (d : ℝ) - 1)) *
            gegenbauerAlpha d (n + 2) :=
        gegenbauerAlpha_succ_of_pos d (by omega)
      have ha_s1 : gegenbauerAlpha d (n + 2) =
          ((2 * ((n + 2 : ℕ) : ℝ) + (d : ℝ) - 3) / (((n + 2 : ℕ) : ℝ) + (d : ℝ) - 2)) *
            gegenbauerAlpha d (n + 1) := by
        rw [gegenbauerAlpha_succ_of_pos d (by omega)]
        congr 1; push_cast; ring
      have hden0_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) + (d : ℝ) - 2 := by push_cast; linarith
      refine ⟨ha_pos, hg_pos, ?_⟩
      rw [hg_eq]
      have hratio : gegenbauerGamma d (n + 2) =
          (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) /
            (2 * (2 * ((n + 2 : ℕ) : ℝ) + (d : ℝ) - 3)) * gegenbauerAlpha d (n + 2) := by
        rw [← ihn.2.2, div_mul_cancel₀ _ ihn.1.ne']
      rw [hratio, ha_s2, ha_s1]
      push_cast
      rw [show 2 * ((n : ℝ) + 3) + (d : ℝ) - 3 = 2 * ((n : ℝ) + 2) + (d : ℝ) - 1 by ring]
      have h1 : (n : ℝ) + 2 + d - 1 ≠ 0 := by push_cast at hden_pos; exact hden_pos.ne'
      have h2 : 2 * ((n : ℝ) + 2) + d - 1 ≠ 0 := by push_cast at hnum1_pos; exact hnum1_pos.ne'
      have h3 : 2 * ((n : ℝ) + 2) + d - 3 ≠ 0 := by push_cast at hnum0_pos; exact hnum0_pos.ne'
      have h4 : (n : ℝ) + 2 + d - 2 ≠ 0 := by push_cast at hden0_pos; exact hden0_pos.ne'
      have ha1_ne : gegenbauerAlpha d (n + 1) ≠ 0 := ha_prev.ne'
      field_simp [h1, h2, h3, h4, ha1_ne]
      ring

private lemma coeff_mul_X_sub_C_sq (p : ℝ[X]) (r : ℝ) (n : ℕ) :
    (p * (X - C r) ^ 2).coeff n =
      (if 2 ≤ n then p.coeff (n - 2) else 0) -
        2 * r * (if 1 ≤ n then p.coeff (n - 1) else 0) +
        r ^ 2 * p.coeff n := by
  have hsq : (X - C r) ^ 2 = X ^ 2 - C (2 * r) * X + C (r ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hsq, mul_add, mul_sub, coeff_add, coeff_sub, mul_comm p (X ^ 2), coeff_X_pow_mul',
    show p * (C (2 * r) * X) = C (2 * r) * (X * p) by ring, coeff_C_mul,
    show p * C (r ^ 2) = C (r ^ 2) * p by ring, coeff_C_mul]
  rcases n with _ | _ | k <;> simp [coeff_X_mul]

private lemma newtonProd_top_coeffs {m : ℕ} (t : Fin m → ℝ) :
    ∀ k ≤ m,
      (newtonProd t k).coeff (2 * k) = 1 ∧
      (1 ≤ k → (newtonProd t k).coeff (2 * k - 1) =
        -2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k), t j) ∧
      (1 ≤ k → (newtonProd t k).coeff (2 * k - 2) =
        2 * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k), t j) ^ 2 -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k), t j ^ 2)
  | 0, _ => ⟨by simp, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  | k + 1, hk => by
      classical
      have ih := newtonProd_top_coeffs t k (by omega)
      have hsucc := newtonProd_succ t (by omega : k < m)
      have hdeg := newtonProd_natDegree t (by omega : k ≤ m)
      have hc_gt1 : (newtonProd t k).coeff (2 * k + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have hc_gt2 : (newtonProd t k).coeff (2 * k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have hfilter : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k)) := by
        ext j; simp [Fin.ext_iff]; omega
      have hnot : (⟨k, by omega⟩ : Fin m) ∉
          Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k) := by simp
      set S₁ := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k), t j
      set S₂ := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k), t j ^ 2
      have hS₁ : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k + 1), t j =
          t ⟨k, by omega⟩ + S₁ := by
        rw [hfilter, Finset.sum_insert hnot]
      have hS₂ : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k + 1), t j ^ 2 =
          t ⟨k, by omega⟩ ^ 2 + S₂ := by
        rw [hfilter, Finset.sum_insert hnot]
      refine ⟨?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [hsucc, coeff_mul_X_sub_C_sq, show 2 * (k + 1) = 2 * k + 2 by omega]
        simp [hc_gt1, hc_gt2, ih.1]
      · rw [hsucc, coeff_mul_X_sub_C_sq, hS₁]
        rcases k with _ | k'
        · have hS0 : S₁ = 0 := by simp [S₁]
          simp [newtonProd_zero, hS0, coeff_one]
        · have h1 := ih.2.1 (by omega)
          rw [show 2 * (k' + 1 + 1) - 1 = 2 * (k' + 1) + 1 by omega]
          simp only [show 2 ≤ 2 * (k' + 1) + 1 by omega, show 1 ≤ 2 * (k' + 1) + 1 by omega,
            ↓reduceIte, show 2 * (k' + 1) + 1 - 2 = 2 * (k' + 1) - 1 by omega,
            show 2 * (k' + 1) + 1 - 1 = 2 * (k' + 1) by omega, h1, ih.1, hc_gt1]
          ring
      · rw [hsucc, coeff_mul_X_sub_C_sq, hS₁, hS₂]
        rcases k with _ | k'
        · have hS01 : S₁ = 0 := by simp [S₁]
          have hS02 : S₂ = 0 := by simp [S₂]
          simp [newtonProd_zero, hS01, hS02]
          ring
        · have h1 := ih.2.1 (by omega)
          have h2 := ih.2.2 (by omega)
          rw [show 2 * (k' + 1 + 1) - 2 = 2 * (k' + 1) by omega]
          simp only [show 2 ≤ 2 * (k' + 1) by omega, show 1 ≤ 2 * (k' + 1) by omega, ↓reduceIte,
            h2, h1, ih.1]
          ring

/-- **Lemma 4.2 (`Q`, generalized without unused node ordering or `[-1, 1]` bounds)**:
for $d \ge 1$, $m \ge 2$, and $t : \mathrm{Fin}\,m \to \mathbb{R}$ satisfying condition
`\eqref{sumsq}`, $\langle P_{2m-2}^{(d)}, Q_i \rangle_d > 0$ for $i = 0, 1, 2$, where
$Q_i(t) = (t - t_m)^i \prod_{j=1}^{m-1} (t - t_j)^2$. -/
theorem gegenbauerInner_Q_pos {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {t : Fin m → ℝ}
    (hsum1 : (∑ i : Fin m, t i) < t ⟨m - 1, by omega⟩ / 2)
    (hsum2 : (∑ i : Fin m, t i ^ 2) - 2 * (∑ i : Fin m, t i) ^ 2 <
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3)) :
    let Q₀ := newtonProd t (m - 1)
    let Q₁ := (X - C (t ⟨m - 1, by omega⟩)) * newtonProd t (m - 1)
    let Q₂ := newtonProd t m
    0 < gegenbauerInner d (gegenbauerPoly d (2 * m - 2)) Q₀ ∧
    0 < gegenbauerInner d (gegenbauerPoly d (2 * m - 2)) Q₁ ∧
    0 < gegenbauerInner d (gegenbauerPoly d (2 * m - 2)) Q₂ := by
  dsimp only
  set P := gegenbauerPoly d (2 * m - 2)
  have hP_pos : 0 < gegenbauerInner d P P := gegenbauerInner_self_pos hd (2 * m - 2)
  have hα_pos := (gegenbauer_coeff_pos_and_ratio hd (n := 2 * m - 2) (by omega)).1
  have hu_pos : 0 < gegenbauerInner d P (X ^ (2 * m - 2)) := by
    let α := gegenbauerAlpha d (2 * m - 2)
    let R : ℝ[X] := X ^ (2 * m - 2) - C α⁻¹ * P
    have hRdeg : R.natDegree < 2 * m - 2 := by
      have hPdeg : P.natDegree ≤ 2 * m - 2 := by
        dsimp only [P]
        rw [gegenbauerPoly_def]
        exact Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) (2 * m - 2)
      have hle : R.natDegree ≤ 2 * m - 2 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans hPdeg))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hc0 : R.coeff (2 * m - 2) = 0 := by
        simp only [R, coeff_sub, coeff_X_pow, ↓reduceIte, coeff_C_mul]
        have hPa : P.coeff (2 * m - 2) = α := rfl
        rw [hPa, inv_mul_cancel₀ hα_pos.ne', sub_self]
      have hne : R ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at heq; omega
      exact leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff, heq, hc0])
    have hu_eq : X ^ (2 * m - 2) = C α⁻¹ * P + R := by dsimp only [R]; ring
    rw [hu_eq, gegenbauerInner_add_right hd, gegenbauerInner_smul_right,
      gegenbauerInner_eq_zero_of_natDegree_lt hd hRdeg, add_zero]
    exact mul_pos (inv_pos.mpr hα_pos) hP_pos
  have ht0 := newtonProd_top_coeffs t (m - 1) (by omega)
  have ht1 := newtonProd_top_coeffs t m le_rfl
  have hQ0_pos : 0 < gegenbauerInner d P (newtonProd t (m - 1)) := by
    let R₀ : ℝ[X] := newtonProd t (m - 1) - X ^ (2 * m - 2)
    have hR₀deg : R₀.natDegree < 2 * m - 2 := by
      have hle : R₀.natDegree ≤ 2 * m - 2 :=
        (natDegree_sub_le _ _).trans (max_le
          ((newtonProd_natDegree t (by omega)).le.trans (by omega)) (by simp))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hc0 : R₀.coeff (2 * m - 2) = 0 := by
        rw [coeff_sub, show 2 * m - 2 = 2 * (m - 1) by omega, ht0.1, coeff_X_pow,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self]
      have hne : R₀ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at heq; omega
      exact leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff, heq, hc0])
    rw [show newtonProd t (m - 1) = X ^ (2 * m - 2) + R₀ by dsimp only [R₀]; ring,
      gegenbauerInner_add_right hd, gegenbauerInner_eq_zero_of_natDegree_lt hd hR₀deg, add_zero]
    exact hu_pos
  have hc_lt : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < m - 1) =
      Finset.univ.erase ⟨m - 1, by omega⟩ := by
    ext j; simp [Fin.ext_iff]; omega
  have hS1_split : ∑ j : Fin m, t j =
      t ⟨m - 1, by omega⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < m - 1), t j := by
    rw [hc_lt, Finset.add_sum_erase Finset.univ t (Finset.mem_univ _)]
  have hQ1_pos :
      0 < gegenbauerInner d P ((X - C (t ⟨m - 1, by omega⟩)) * newtonProd t (m - 1)) := by
    let Q₁ := (X - C (t ⟨m - 1, by omega⟩)) * newtonProd t (m - 1)
    let c : ℝ := -(t ⟨m - 1, by omega⟩ +
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < m - 1), t j)
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    let R₁ : ℝ[X] := Q₁ - X ^ (2 * m - 1) - C c * X ^ (2 * m - 2)
    have hQ₁_deg : Q₁.natDegree ≤ 2 * m - 1 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C, newtonProd_natDegree t (by omega)]
      omega
    have hR₁_deg : R₁.natDegree < 2 * m - 2 := by
      have hle : R₁.natDegree ≤ 2 * m - 1 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le hQ₁_deg
          (by simp))) ((natDegree_C_mul_le _ _).trans (by simp; omega)))
      refine (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_).trans_lt
        (by omega : 2 * m - 3 < 2 * m - 2)
      by_cases hgt : 2 * m - 1 < k
      · exact coeff_eq_zero_of_natDegree_lt (hle.trans_lt hgt)
      · have hcases : k = 2 * m - 1 ∨ k = 2 * m - 2 := by omega
        rcases hcases with rfl | rfl
        · simp only [R₁, coeff_sub, coeff_C_mul, coeff_X_pow, ↓reduceIte]
          split_ifs <;> try omega
          dsimp only [Q₁]
          rw [sub_mul, coeff_sub, show 2 * m - 1 = (2 * m - 2) + 1 by omega, coeff_X_mul,
            coeff_C_mul, show 2 * m - 2 = 2 * (m - 1) by omega, ht0.1,
            coeff_eq_zero_of_natDegree_lt
              ((newtonProd_natDegree t (by omega)).trans_lt (by omega))]
          ring
        · simp only [R₁, coeff_sub, coeff_C_mul, coeff_X_pow, ↓reduceIte]
          split_ifs <;> try omega
          dsimp only [Q₁]
          rw [sub_mul, coeff_sub, show 2 * m - 2 = (2 * (m - 1) - 1) + 1 by omega, coeff_X_mul,
            ht0.2.1 (by omega), coeff_C_mul, show 2 * (m - 1) - 1 + 1 = 2 * (m - 1) by omega, ht0.1]
          dsimp only [c]
          ring
    change 0 < gegenbauerInner d P Q₁
    rw [show Q₁ = X ^ (2 * m - 1) + C c * X ^ (2 * m - 2) + R₁ by dsimp only [R₁]; ring,
      gegenbauerInner_add_right hd, gegenbauerInner_add_right hd,
      gegenbauerInner_even_pow_odd_eq_zero d (by exact ⟨m - 1, by omega⟩)
        (by exact ⟨m - 1, by omega⟩), zero_add,
      gegenbauerInner_smul_right, gegenbauerInner_eq_zero_of_natDegree_lt hd hR₁_deg, add_zero]
    exact mul_pos hc_pos hu_pos
  have hQ2_pos : 0 < gegenbauerInner d P (newtonProd t m) := by
    have hm2 := gegenbauer_coeff_pos_and_ratio hd (n := 2 * m) (by omega)
    let α₂ := gegenbauerAlpha d (2 * m)
    let γ₂ := gegenbauerGamma d (2 * m)
    let Pm : ℝ[X] := C α₂⁻¹ * gegenbauerPoly d (2 * m)
    let a₂ : ℝ := -2 * ∑ j : Fin m, t j
    let b₂ : ℝ := 2 * (∑ j : Fin m, t j) ^ 2 - ∑ j : Fin m, t j ^ 2
    let eps : ℝ := γ₂ / α₂ + b₂
    have heps_pos : 0 < eps := by
      dsimp only [eps, b₂, γ₂, α₂]
      rw [hm2.2.2]
      push_cast
      have hrat : (((2 * (m : ℝ)) * (2 * (m : ℝ) - 1)) /
          (2 * (2 * (2 * (m : ℝ)) + (d : ℝ) - 3))) =
          ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3) := by
        have hden : 4 * (m : ℝ) + (d : ℝ) - 3 ≠ 0 := by
          linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm,
            show (1 : ℝ) ≤ d from by exact_mod_cast hd]
        field_simp [hden]
        ring
      rw [hrat]
      linarith
    let R₂ : ℝ[X] := newtonProd t m - Pm - C a₂ * X ^ (2 * m - 1) - C eps * X ^ (2 * m - 2)
    have hPm_deg : Pm.natDegree ≤ 2 * m := by
      dsimp only [Pm]
      rw [gegenbauerPoly_def]
      exact (natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) (2 * m))
    have hR₂_deg : R₂.natDegree < 2 * m - 2 := by
      refine (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_).trans_lt
        (by omega : 2 * m - 3 < 2 * m - 2)
      by_cases hk2m : 2 * m < k
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le _ _).trans_lt (max_lt
          ((natDegree_sub_le _ _).trans_lt (max_lt
            ((natDegree_sub_le _ _).trans_lt (max_lt
              ((newtonProd_natDegree t le_rfl).trans_lt hk2m) (hPm_deg.trans_lt hk2m)))
            ((natDegree_C_mul_le _ _).trans_lt (by simp; omega))))
          ((natDegree_C_mul_le _ _).trans_lt (by simp; omega))))
      · have hcases : k = 2 * m ∨ k = 2 * m - 1 ∨ k = 2 * m - 2 := by omega
        have hfilt_univ : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < m) = Finset.univ := by
          ext j; simp
        rcases hcases with rfl | rfl | rfl
        · simp only [R₂, Pm, coeff_sub, coeff_C_mul, coeff_X_pow]
          split_ifs <;> try omega
          rw [ht1.1]
          have hα₂ : (gegenbauerPoly d (2 * m)).coeff (2 * m) = α₂ := rfl
          rw [hα₂, inv_mul_cancel₀ hm2.1.ne']
          ring
        · simp only [R₂, Pm, coeff_sub, coeff_C_mul, coeff_X_pow, ↓reduceIte]
          split_ifs <;> try omega
          rw [ht1.2.1 (by omega), hfilt_univ,
            gegenbauerPoly_coeff_eq_zero_of_mod_ne d (2 * m) (2 * m - 1) (by omega)]
          dsimp only [a₂]
          ring
        · have hg_coeff : (gegenbauerPoly d (2 * m)).coeff (2 * m - 2) = -γ₂ := by
            dsimp only [γ₂]; rw [gegenbauerGamma_def]; ring
          simp only [R₂, Pm, coeff_sub, coeff_C_mul, coeff_X_pow, ↓reduceIte]
          split_ifs <;> try omega
          rw [ht1.2.2 (by omega), hfilt_univ, hg_coeff]
          dsimp only [eps, b₂]
          ring
    rw [show newtonProd t m = Pm + C a₂ * X ^ (2 * m - 1) + C eps * X ^ (2 * m - 2) + R₂ by
        dsimp only [R₂]; ring,
      gegenbauerInner_add_right hd, gegenbauerInner_add_right hd, gegenbauerInner_add_right hd,
      gegenbauerInner_smul_right, gegenbauerInner_eq_zero_of_ne hd (by omega), mul_zero,
      gegenbauerInner_smul_right,
      gegenbauerInner_even_pow_odd_eq_zero d (by exact ⟨m - 1, by omega⟩)
        (by exact ⟨m - 1, by omega⟩),
      mul_zero, add_zero, zero_add, gegenbauerInner_smul_right,
      gegenbauerInner_eq_zero_of_natDegree_lt hd hR₂_deg, add_zero]
    exact mul_pos heps_pos hu_pos
  exact ⟨hQ0_pos, hQ1_pos, hQ2_pos⟩

end Papers.arxiv_2210_04295
