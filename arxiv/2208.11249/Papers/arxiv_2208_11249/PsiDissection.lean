module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robson da Silva, James A. Sellers,
   "Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions",
   arXiv:2208.11249, https://arxiv.org/abs/2208.11249, DOI:
   https://doi.org/10.1007/s11139-022-00660-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11249.ThetaQuotients

/-!
# Three-Dissection of Ramanujan's $\psi(q)$

Formal power series proof of the $3$-dissection of Ramanujan's theta series $\psi(q)$ over an
arbitrary commutative ring `R`,
$$\psi(q) = \frac{f_6 f_9^2}{f_3 f_{18}} + q \frac{f_{18}^2}{f_9},$$
used to derive the reciprocal $3$-dissections of $\psi(q)$ (Lemma 4) and $\psi(-q)$ (Lemma 2) in
da Silva and Sellers (`arXiv:2208.11249`).

## Main declarations

* `ramanujanPsi_mul_three_dissect`: denominator-free $3$-dissection of $\psi(q)$.
* `ramanujanPsi_eq_three_dissect`: quotient $3$-dissection of $\psi(q)$.
* `dissect_three_zero_ramanujanPsi`, `dissect_three_one_ramanujanPsi`,
  `dissect_three_two_ramanujanPsi`: individual $3$-dissection components of $\psi(q)$.

## Source correspondence

Supporting $3$-dissection of $\psi(q)$ used to prove Lemmas 2 and 4 in `main.tex`
(`arXiv:2208.11249`, lines
164--201).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

section PsiThreeDissection

private lemma expand_mul_eq {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst h; exact (expand_mul a ha b hb f).symm

private lemma isUnit_prod_expand_pentagonal {R : Type*} [CommRing R] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (expand a ha (pentagonalSeries R) * expand b hb (pentagonalSeries R)) :=
  (isUnit_expand_pentagonalSeries R ha).mul (isUnit_expand_pentagonalSeries R hb)

private lemma two_mul_tri_aux (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma two_mul_tri_pred_aux (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  rcases m with _ | r
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (r + 1) r]; exact two_mul_tri_aux r

private lemma jacobiTerm_X_sq_X {R : Type*} [CommRing R] (k : ℤ) :
    jacobiTerm ((X : R⟦X⟧) ^ 2) X k = (X : R⟦X⟧) ^ pentagonal (-k) := by
  have hp := two_mul_natCast_pentagonal_neg k
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hp ⊢
    rw [jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    rcases n with _ | r
    · simp [pentagonal_def]
    · have h1 := two_mul_tri_aux (r + 1); have h2 := two_mul_tri_pred_aux (r + 1)
      simp only [Nat.add_sub_cancel] at h2 ⊢
      push_cast at hp
      zify at h1 h2 ⊢; ring_nf at h1 h2 hp ⊢; linarith
  | negSucc n =>
    rw [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    have h1 := two_mul_tri_aux n; have h2 := two_mul_tri_aux (n + 1)
    have hp' : 2 * (pentagonal (-Int.negSucc n) : ℤ) = (n + 1) * (3 * n + 2) := by
      rw [hp, Int.negSucc_eq]; ring
    zify at h1 h2 ⊢; ring_nf at h1 h2 hp' ⊢; linarith

private lemma tprod_one_add_three_mul_expand_one_six (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        pentagonalSeries R *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := by
  have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3) hdvd
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have h0 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 0 + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1)) := by
    congr 1
  have h1 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1 + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2)) := by
    congr 1
  have hm : Multipliable fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [add_sub_cancel_left]
      exact pow_dvd_pow (X : R⟦X⟧)
        (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega)).multipliable
  have h2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2 + 1))) =
      expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) := by
    rw [expand_tprod hm]; congr 1; funext n
    rw [map_add, map_one, map_pow, expand_X, ← pow_mul]; congr 2
  rw [h0, h1, h2] at hsplit
  have hex3 : expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_add_succ_mul_pentagonalSeries (R := R))
    rwa [map_mul, expand_mul_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl] at h
  calc (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        pentagonalSeries R *
        expand 6 (NeZero.ne 6) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) *
          (expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R))) *
          pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
        rw [hex3]; ring
    _ = (((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) *
          expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1)))) *
          pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := by ring
    _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := by rw [← hsplit]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := by
        rw [tprod_one_add_succ_mul_pentagonalSeries]

private lemma ramanujanPsi_three_dissect_aux (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    ramanujanPsi R =
      expand 3 (NeZero.ne 3) (∑' k : ℤ, jacobiTerm ((X : R⟦X⟧) ^ 2) X k) +
        X * expand 9 (NeZero.ne 9) (ramanujanPsi R) := by
  classical
  set H : R⟦X⟧ := ∑' k : ℤ, jacobiTerm ((X : R⟦X⟧) ^ 2) X k
  have hH : ∀ m : ℕ, coeff m H = if m ∈ Set.range pentagonal then 1 else 0 := by
    intro m
    rw [coeff_tsum_jacobiTerm (by rw [map_pow, constantCoeff_X]; simp) (by simp), map_sum]
    split_ifs with hm
    · obtain ⟨k₀, hk₀⟩ := hm
      have hmem : -k₀ ∈ Finset.Icc (-(m : ℤ)) m := by
        have hp := two_mul_natCast_pentagonal k₀
        rw [hk₀] at hp
        have habs : k₀.natAbs ≤ m := by
          rcases eq_or_ne k₀ 0 with rfl | hk0
          · simp
          · have hk0' : (1 : ℤ) ≤ (k₀.natAbs : ℤ) := by
              exact_mod_cast Int.natAbs_pos.mpr hk0
            suffices (k₀.natAbs : ℤ) ≤ (m : ℤ) by exact_mod_cast this
            rcases Int.natAbs_eq k₀ with h | h <;> nlinarith
        rw [Finset.mem_Icc]
        rcases Int.natAbs_eq k₀ with h | h <;> constructor <;> omega
      rw [Finset.sum_eq_single_of_mem (-k₀) hmem]
      · rw [jacobiTerm_X_sq_X, neg_neg, hk₀, coeff_X_pow_self]
      · intro k _ hne
        rw [jacobiTerm_X_sq_X, coeff_X_pow, ite_eq_right]
        intro heq
        exact hne (neg_eq_iff_eq_neg.mp (pentagonal_injective (heq.symm.trans hk₀.symm)))
    · rw [Finset.sum_eq_zero]
      intro k _; rw [jacobiTerm_X_sq_X, coeff_X_pow, ite_eq_right (fun heq ↦ hm ⟨-k, heq.symm⟩)]
  ext n
  rw [map_add, coeff_ramanujanPsi]
  dsimp only
  have hx : coeff n (X * expand 9 (NeZero.ne 9) (ramanujanPsi R)) =
      if 1 ≤ n ∧ 9 ∣ n - 1 then coeff ((n - 1) / 9) (ramanujanPsi R) else 0 := by
    rw [← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
    by_cases h1 : 1 ≤ n
    · rw [ite_eq_left h1]
      by_cases h9 : 9 ∣ n - 1
      · rw [ite_eq_left ⟨h1, h9⟩]
        obtain ⟨q, hq⟩ := h9
        rw [hq, coeff_expand_mul, Nat.mul_div_cancel_left _ (by decide)]
      · rw [ite_eq_right (fun h ↦ h9 h.2), coeff_expand_of_not_dvd _ _ _ h9]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1)]
  rw [hx]
  by_cases htr : ((Nat.sqrt (8 * n + 1) - 1) / 2) *
      (((Nat.sqrt (8 * n + 1) - 1) / 2) + 1) / 2 = n
  · rw [ite_eq_left htr]
    set k := (Nat.sqrt (8 * n + 1) - 1) / 2
    have hkn : k * (k + 1) / 2 = n := htr
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hk3 | hk3 | hk3
    · obtain ⟨t, hkt⟩ := Nat.dvd_of_mod_eq_zero hk3
      have hk3t : n = 3 * pentagonal (-(t : ℤ)) := by
        have h1 := two_mul_tri_aux k
        have hp := two_mul_natCast_pentagonal_neg (t : ℤ)
        rw [hkn, hkt] at h1; zify at h1 ⊢; linarith
      have hnd : ¬ (1 ≤ n ∧ 9 ∣ n - 1) := by rintro ⟨_, ⟨q, hq⟩⟩; rw [hk3t] at hq; omega
      rw [ite_eq_right hnd, add_zero, hk3t, coeff_expand_mul, hH, ite_eq_left ⟨-(t : ℤ), rfl⟩]
    · have h2n : 2 * n = 2 * (9 * ((k / 3) * ((k / 3) + 1) / 2) + 1) := by
        have hk' : k = 3 * (k / 3) + 1 := by omega
        have h1 := two_mul_tri_aux k; have h2 := two_mul_tri_aux (k / 3)
        rw [hkn, hk'] at h1; linarith
      have hk3t : n = 9 * ((k / 3) * ((k / 3) + 1) / 2) + 1 := by omega
      have hnd3 : ¬ 3 ∣ n := by rw [hk3t]; omega
      have h19 : 1 ≤ n ∧ 9 ∣ n - 1 := ⟨by omega, ⟨(k / 3) * ((k / 3) + 1) / 2, by omega⟩⟩
      rw [coeff_expand_of_not_dvd _ _ _ hnd3, zero_add, ite_eq_left h19,
        show (n - 1) / 9 = (k / 3) * ((k / 3) + 1) / 2 by omega, coeff_ramanujanPsi_tri]
    · set q := k / 3
      have hk3t : n = 3 * pentagonal ((q : ℤ) + 1) := by
        have hk' : k = 3 * q + 2 := by omega
        have h1 := two_mul_tri_aux k; have hp := two_mul_natCast_pentagonal ((q : ℤ) + 1)
        rw [hkn, hk'] at h1; zify at h1 ⊢; ring_nf at h1 hp ⊢; linarith
      have hnd : ¬ (1 ≤ n ∧ 9 ∣ n - 1) := by rintro ⟨_, ⟨r, hq⟩⟩; rw [hk3t] at hq; omega
      rw [ite_eq_right hnd, add_zero, hk3t, coeff_expand_mul, hH,
        ite_eq_left ⟨(q : ℤ) + 1, rfl⟩]
  · rw [ite_eq_right htr]
    have hnot_tri : ∀ m : ℕ, m * (m + 1) / 2 ≠ n := fun m hm ↦ htr <| by
      have he : 8 * n + 1 = (2 * m + 1) * (2 * m + 1) := by
        have := two_mul_tri_aux m; linarith
      have hm_eq : (Nat.sqrt (8 * n + 1) - 1) / 2 = m := by rw [he, Nat.sqrt_eq]; omega
      rwa [hm_eq]
    have h1 : coeff n (expand 3 (NeZero.ne 3) H) = 0 := by
      by_cases h3 : 3 ∣ n
      · obtain ⟨m, rfl⟩ := h3
        rw [coeff_expand_mul, hH, ite_eq_right]
        rintro ⟨r, hr⟩
        rcases le_or_gt r 0 with hr0 | hr0
        · obtain ⟨t, ht⟩ : ∃ t : ℕ, r = -(t : ℤ) := ⟨(-r).toNat, by omega⟩
          subst ht; apply hnot_tri (3 * t)
          have h1 := two_mul_tri_aux (3 * t); have hp := two_mul_natCast_pentagonal_neg (t : ℤ)
          zify at h1 hr ⊢; ring_nf at h1 hp hr ⊢; linarith
        · obtain ⟨t, ht⟩ : ∃ t : ℕ, r = (t : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
          subst ht; apply hnot_tri (3 * t + 2)
          have h1 := two_mul_tri_aux (3 * t + 2)
          have hp := two_mul_natCast_pentagonal ((t : ℤ) + 1)
          zify at h1 hr ⊢; ring_nf at h1 hp hr ⊢; linarith
      · exact coeff_expand_of_not_dvd _ _ _ h3
    have h2 : (if 1 ≤ n ∧ 9 ∣ n - 1 then coeff ((n - 1) / 9) (ramanujanPsi R) else 0) = 0 := by
      split_ifs with h19
      · refine coeff_ramanujanPsi_eq_zero R fun t ht ↦ hnot_tri (3 * t + 1) ?_
        have h1 := two_mul_tri_aux (3 * t + 1); have h2 := two_mul_tri_aux t
        have hn9 : 9 * ((n - 1) / 9) = n - 1 := Nat.mul_div_cancel' h19.2
        have h2eq : 2 * ((3 * t + 1) * (3 * t + 1 + 1) / 2) = 2 * n := by
          calc 2 * ((3 * t + 1) * (3 * t + 1 + 1) / 2)
              = (3 * t + 1) * (3 * t + 1 + 1) := h1
            _ = 9 * (t * (t + 1)) + 2 := by ring
            _ = 9 * (2 * ((n - 1) / 9)) + 2 := by rw [← h2, ht]
            _ = 2 * n := by omega
        omega
      · rfl
    rw [h1, h2, add_zero]

/-- Denominator-free $3$-dissection of $\psi(q)$:
$\psi(q) f_3 f_9 f_{18} = f_6 f_9^3 + q f_3 f_{18}^3$. -/
theorem ramanujanPsi_mul_three_dissect (R : Type*) [CommRing R] :
    ramanujanPsi R *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 +
        X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h1 := ramanujanPsi_three_dissect_aux R
  have hjtp : (∑' k : ℤ, jacobiTerm ((X : R⟦X⟧) ^ 2) X k) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
    have h := jacobi_triple_product (a := (X : R⟦X⟧) ^ 2) (b := X)
      (by rw [map_pow, constantCoeff_X]; simp) (constantCoeff_X (R := R))
    rw [show (X : R⟦X⟧) ^ 2 * X = X ^ 3 by ring] at h
    have heq2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 3) ^ n)) =
        ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2)) := by
      congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 2]
    have heq1 : (∏' n : ℕ, (1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ n)) =
        ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1)) := by
      congr 1; funext n; rw [← pow_mul, ← pow_succ']
    have heq3 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 3) ^ (n + 1))) =
        expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
      rw [expand_pentagonalSeries_eq_tprod]; congr 1; funext n; rw [← pow_mul]
    rw [heq2, heq1, heq3] at h
    rw [← h]; ring
  have hHmul : (∑' k : ℤ, jacobiTerm ((X : R⟦X⟧) ^ 2) X k) *
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := by
    rw [hjtp]; exact tprod_one_add_three_mul_expand_one_six R
  have hHmul3 : expand 3 (NeZero.ne 3) (∑' k : ℤ, jacobiTerm ((X : R⟦X⟧) ^ 2) X k) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hHmul
    rwa [map_mul, map_mul, map_mul, map_pow,
      expand_mul_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
      expand_mul_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl,
      expand_mul_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl] at h
  have hpsi9 : expand 9 (NeZero.ne 9) (ramanujanPsi R) *
      expand 9 (NeZero.ne 9) (pentagonalSeries R) =
      expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand 9 (NeZero.ne 9)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rwa [map_mul, map_pow, expand_mul_eq (NeZero.ne 9) (NeZero.ne 2) (NeZero.ne 18) rfl,
      mul_comm (expand 9 _ (pentagonalSeries R))] at h
  calc ramanujanPsi R *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R))
      = (expand 3 (NeZero.ne 3) (∑' k : ℤ, jacobiTerm ((X : R⟦X⟧) ^ 2) X k) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) +
          (expand 9 (NeZero.ne 9) (ramanujanPsi R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R)) *
            X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) := by
          nth_rw 1 [h1]; ring
    _ = expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 +
          X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
          rw [hHmul3, hpsi9]; ring

/-- Quotient $3$-dissection of $\psi(q)$:
$\psi(q) = \frac{f_6 f_9^2}{f_3 f_{18}} + q \frac{f_{18}^2}{f_9}$. -/
theorem ramanujanPsi_eq_three_dissect (R : Type*) [CommRing R] :
    ramanujanPsi R =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R)) +
        X * (expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R))) := by
  have hu : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 9 (NeZero.ne 9) (pentagonalSeries R) *
      expand 18 (NeZero.ne 18) (pentagonalSeries R)) :=
    (isUnit_prod_expand_pentagonal (R := R) (NeZero.ne 3) (NeZero.ne 9)).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 18))
  refine hu.mul_right_cancel ?_
  rw [ramanujanPsi_mul_three_dissect, add_mul]
  have h318 := isUnit_prod_expand_pentagonal (R := R) (NeZero.ne 3) (NeZero.ne 18)
  have h9 := isUnit_expand_pentagonalSeries R (NeZero.ne 9)
  have hterm0 : expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
    calc expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3
        = expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            (Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
              expand 18 (NeZero.ne 18) (pentagonalSeries R)) *
              (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
                expand 18 (NeZero.ne 18) (pentagonalSeries R))) := by
          rw [Ring.inverse_mul_cancel _ h318, mul_one]
      _ = _ := by ring
  have hterm1 : X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 =
      X * (expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R))) *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
    calc X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3
        = X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
            (Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R)) *
              expand 9 (NeZero.ne 9) (pentagonalSeries R)) := by
          rw [Ring.inverse_mul_cancel _ h9, mul_one]
      _ = _ := by ring
  rw [hterm0, hterm1]

private lemma ramanujanPsi_eq_expand_three (R : Type*) [CommRing R] :
    ramanujanPsi R =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          Ring.inverse (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R))) +
        X * expand 3 (NeZero.ne 3) (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R))) +
        X ^ 2 * expand 3 (NeZero.ne 3) 0 := by
  rw [map_zero, mul_zero, add_zero, map_mul, map_mul, map_pow, map_mul, map_pow,
    expand_ringInverse_of_isUnit (NeZero.ne 3)
      ((isUnit_pentagonalSeries R).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 6))),
    expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_expand_pentagonalSeries R (NeZero.ne 3)),
    map_mul, expand_mul_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_mul_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_mul_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl,
    ramanujanPsi_eq_three_dissect]

/-- The $0 \bmod 3$ dissection component of $\psi(q)$. -/
theorem dissect_three_zero_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 0 (ramanujanPsi R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
  dissect_three_zero_of_eq (ramanujanPsi_eq_expand_three R)

/-- The $1 \bmod 3$ dissection component of $\psi(q)$. -/
theorem dissect_three_one_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 1 (ramanujanPsi R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
  dissect_three_one_of_eq (ramanujanPsi_eq_expand_three R)

/-- The $2 \bmod 3$ dissection component of $\psi(q)$. -/
theorem dissect_three_two_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 2 (ramanujanPsi R) = 0 :=
  dissect_three_two_of_eq (ramanujanPsi_eq_expand_three R)

end PsiThreeDissection

end Papers.arxiv_2208_11249
