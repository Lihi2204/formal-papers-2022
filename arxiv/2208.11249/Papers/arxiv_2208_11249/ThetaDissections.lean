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
# Three-Dissection of Ramanujan's $\varphi(-q)$ (Lemma 1)

Formal power series proof of Lemma 1 of da Silva and Sellers
(`arXiv:2208.11249`, Section 1, lines 152--162) over an arbitrary commutative ring `R`:
$$\varphi(-q) = \frac{f_9^2}{f_{18}} - 2q \frac{f_3 f_{18}^2}{f_6 f_9}.$$

## Main declarations

* `rescale_neg_one_ramanujanPhi_mul_dissect_three`: denominator-free $3$-dissection of
  $\varphi(-q)$.
* `rescale_neg_one_ramanujanPhi_eq_three_dissect`: Lemma 1.
* `dissect_three_zero_rescale_neg_one_ramanujanPhi`,
  `dissect_three_one_rescale_neg_one_ramanujanPhi`,
  `dissect_three_two_rescale_neg_one_ramanujanPhi`: individual $3$-dissection components of
  $\varphi(-q)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.11249`), lines 152--162
(Lemma 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

section LemmaOne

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

private lemma neg_one_pow_sq {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ (n ^ 2) = (-1 : R) ^ n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, (show Even ((m + m) ^ 2) from ⟨2 * m ^ 2, by ring⟩).neg_one_pow,
      (show Even (m + m) from ⟨m, rfl⟩).neg_one_pow]
  · rw [hm, (show Odd ((2 * m + 1) ^ 2) from ⟨2 * m ^ 2 + 2 * m, by ring⟩).neg_one_pow,
      (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow]

private lemma three_sq_sub_two_mul_nonneg (k : ℤ) : 0 ≤ 3 * k ^ 2 - 2 * k := by
  rcases le_or_gt k 0 with hk | hk
  · nlinarith
  · have : 1 ≤ k := hk; nlinarith

private lemma three_sq_sub_two_mul_injective :
    Function.Injective fun k : ℤ ↦ (3 * k ^ 2 - 2 * k).toNat := by
  intro a b hab
  dsimp only at hab
  have ha := three_sq_sub_two_mul_nonneg a
  have hb := three_sq_sub_two_mul_nonneg b
  have heq : 3 * a ^ 2 - 2 * a = 3 * b ^ 2 - 2 * b := by omega
  by_contra hne
  have h1 : (a - b) * (3 * (a + b) - 2) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h0 | h2
  · exact hne (sub_eq_zero.mp h0)
  · omega

private lemma natAbs_le_three_sq_sub_two_mul (k : ℤ) :
    (k.natAbs : ℤ) ≤ 3 * k ^ 2 - 2 * k := by
  rcases le_or_gt k 0 with hk | hk <;> rcases Int.natAbs_eq k with h | h <;> nlinarith

private lemma jacobiTerm_neg_X_neg_X_pow_five {R : Type*} [CommRing R] (k : ℤ) :
    jacobiTerm (-X : R⟦X⟧) (-X ^ 5) k =
      ((-1 : R) ^ k.natAbs) • (X : R⟦X⟧) ^ (3 * k ^ 2 - 2 * k).toNat := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, Int.natAbs_natCast]
    have hexp : n * (n + 1) / 2 + 5 * (n * (n - 1) / 2) = (3 * (n : ℤ) ^ 2 - 2 * n).toNat := by
      rcases n with _ | r
      · rfl
      · have h1 := two_mul_tri_aux (r + 1)
        have h2 := two_mul_tri_pred_aux (r + 1)
        have hk : 0 ≤ 3 * ((r : ℤ) + 1) ^ 2 - 2 * ((r : ℤ) + 1) := by
          exact_mod_cast three_sq_sub_two_mul_nonneg ((r + 1 : ℕ) : ℤ)
        simp only [Nat.add_sub_cancel] at h2 ⊢
        zify at h1 h2 ⊢; rw [Int.toNat_of_nonneg hk]; linarith
    have hsgn : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
      have h1 := two_mul_tri_aux n; have h2 := two_mul_tri_pred_aux n
      rcases n with _ | r
      · rfl
      · simp only [Nat.add_sub_cancel] at h2 ⊢; linarith
    rw [smul_eq_C_mul, map_pow, map_neg, map_one, ← neg_one_pow_sq, ← hsgn, ← hexp,
      neg_eq_neg_one_mul (X : R⟦X⟧), mul_pow, neg_eq_neg_one_mul (X ^ 5), mul_pow, ← pow_mul]
    ring
  | negSucc n =>
    simp only [jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one]
    have hexp : n * (n + 1) / 2 + 5 * ((n + 1) * (n + 2) / 2) =
        (3 * (Int.negSucc n) ^ 2 - 2 * Int.negSucc n).toNat := by
      have h1 := two_mul_tri_aux n; have h2 := two_mul_tri_aux (n + 1)
      have hk := three_sq_sub_two_mul_nonneg (Int.negSucc n)
      zify at h1 h2 ⊢
      rw [Int.toNat_of_nonneg hk, Int.negSucc_eq] at *
      ring_nf at h1 h2 ⊢; linarith
    have hsgn : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) ^ 2 := by
      have h1 := two_mul_tri_aux n; have h2 := two_mul_tri_aux (n + 1)
      ring_nf at h1 h2 ⊢; linarith
    rw [smul_eq_C_mul, map_pow, map_neg, map_one, ← neg_one_pow_sq, ← hsgn, ← hexp,
      neg_eq_neg_one_mul (X : R⟦X⟧), mul_pow, neg_eq_neg_one_mul (X ^ 5), mul_pow, ← pow_mul]
    ring

private lemma tprod_one_sub_six_mul_expand_one_two_three (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
  have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (2 * i + 1)) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3) hdvd
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have h0 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (3 * n + 0) + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1)) := by
    congr 1; funext n; congr 2; omega
  have h2 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (3 * n + 2) + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5)) := by
    congr 1; funext n; congr 2; omega
  have hm : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧)
        (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))).multipliable
  have h1 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (3 * n + 1) + 1))) =
      expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) := by
    rw [expand_tprod hm]; congr 1; funext n
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
  rw [h0, h1, h2] at hsplit
  have hex3 : expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_odd_mul_expand_two (R := R))
    rwa [map_mul, expand_mul_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl] at h
  calc (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5))) *
          (expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
        rw [hex3]; ring
    _ = (((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) *
          expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5)))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by ring
    _ = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by rw [← hsplit]
    _ = pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
        rw [tprod_one_sub_odd_mul_expand_two]

private lemma rescale_neg_one_ramanujanPhi_three_dissect_aux (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    rescale (-1) (ramanujanPhi R) =
      expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) -
        2 * X * expand 3 (NeZero.ne 3) (∑' k : ℤ, jacobiTerm (-X : R⟦X⟧) (-X ^ 5) k) := by
  classical
  set G : R⟦X⟧ := ∑' k : ℤ, jacobiTerm (-X : R⟦X⟧) (-X ^ 5) k
  have hG : ∀ m : ℕ, coeff m G =
      if h : ∃ k : ℤ, (3 * k ^ 2 - 2 * k).toNat = m then (-1 : R) ^ h.choose.natAbs else 0 := by
    intro m
    rw [coeff_tsum_jacobiTerm (by simp) (by rw [map_neg, map_pow, constantCoeff_X]; simp),
      map_sum]
    split_ifs with h
    · have hmem : h.choose ∈ Finset.Icc (-(m : ℤ)) m := by
        have hle := natAbs_le_three_sq_sub_two_mul h.choose
        have hnn := three_sq_sub_two_mul_nonneg h.choose
        have heq : 3 * h.choose ^ 2 - 2 * h.choose = m := by
          have := h.choose_spec; omega
        rw [Finset.mem_Icc]
        rcases Int.natAbs_eq h.choose with h1 | h1 <;> constructor <;> omega
      rw [Finset.sum_eq_single_of_mem h.choose hmem]
      · rw [jacobiTerm_neg_X_neg_X_pow_five, coeff_smul, coeff_X_pow,
          ite_eq_left h.choose_spec.symm, smul_eq_mul, mul_one]
      · intro k _ hne
        rw [jacobiTerm_neg_X_neg_X_pow_five, coeff_smul, coeff_X_pow,
          ite_eq_right (fun hm ↦ hne (three_sq_sub_two_mul_injective
            (by dsimp only; exact hm.symm.trans h.choose_spec.symm))),
          smul_zero]
    · rw [Finset.sum_eq_zero]
      intro k _
      rw [jacobiTerm_neg_X_neg_X_pow_five, coeff_smul, coeff_X_pow,
        ite_eq_right (fun hm ↦ h ⟨k, hm.symm⟩), smul_zero]
  ext n
  rw [map_sub, coeff_rescale, coeff_ramanujanPhi]
  by_cases hn0 : n = 0
  · subst hn0
    have h00 : coeff 0 (expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R))) = 1 := by
      nth_rw 1 [← mul_zero 9]
      rw [coeff_expand_mul, coeff_rescale, pow_zero, one_mul, coeff_ramanujanPhi_zero]
    rw [h00, mul_assoc, show (2 : R⟦X⟧) = C 2 from rfl, coeff_C_mul, ← pow_one (X : R⟦X⟧),
      coeff_X_pow_mul']
    simp
  · simp only [hn0, ↓reduceIte]
    have hx : coeff n (2 * X * expand 3 (NeZero.ne 3) G) =
        if 1 ≤ n ∧ 3 ∣ n - 1 then 2 * coeff ((n - 1) / 3) G else 0 := by
      rw [mul_assoc, show (2 : R⟦X⟧) = C 2 from rfl, coeff_C_mul, ← pow_one (X : R⟦X⟧),
        coeff_X_pow_mul']
      by_cases h1 : 1 ≤ n
      · rw [ite_eq_left h1]
        by_cases h2 : 3 ∣ n - 1
        · rw [ite_eq_left ⟨h1, h2⟩]
          obtain ⟨q, hq⟩ := h2
          rw [hq, coeff_expand_mul, Nat.mul_div_cancel_left _ (by decide)]
        · rw [ite_eq_right (fun h ↦ h2 h.2), coeff_expand_of_not_dvd _ _ _ h2, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1), mul_zero]
    rw [hx]
    by_cases hsq : Nat.sqrt n ^ 2 = n
    · simp only [hsq, ↓reduceIte]
      set s := Nat.sqrt n
      have hs0 : s ≠ 0 := fun h ↦ hn0 (by rw [← hsq, h]; norm_num)
      rw [← hsq]
      have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases hmod with hs3 | hs3 | hs3
      · obtain ⟨t, hst⟩ := Nat.dvd_of_mod_eq_zero hs3
        rw [hst]
        have ht0 : t ≠ 0 := fun h ↦ hs0 (by simp [hst, h])
        have h9 : 9 ∣ (3 * t) ^ 2 := ⟨t ^ 2, by ring⟩
        have hnd3 : ¬ (1 ≤ (3 * t) ^ 2 ∧ 3 ∣ (3 * t) ^ 2 - 1) := by
          rintro ⟨h1, ⟨q, hq⟩⟩; omega
        rw [coeff_expand, ite_eq_left h9, show (3 * t) ^ 2 / 9 = t ^ 2 by
          rw [show (3 * t) ^ 2 = 9 * t ^ 2 by ring, Nat.mul_div_cancel_left _ (by decide)],
          coeff_rescale, coeff_ramanujanPhi, ite_eq_right (pow_ne_zero 2 ht0),
          ite_eq_left (by rw [show t ^ 2 = t * t from sq t, Nat.sqrt_eq, sq]),
          ite_eq_right hnd3, sub_zero,
          show (-1 : R) ^ (3 * t) ^ 2 = (-1 : R) ^ t ^ 2 by
            rw [show (3 * t) ^ 2 = 9 * t ^ 2 by ring, pow_mul, show (-1 : R) ^ 9 = -1 by ring]]
      · have hnd9 : ¬ 9 ∣ s ^ 2 := by
          intro ⟨q, hq⟩
          have : s ^ 2 % 9 = 0 := by omega
          have hmod9 : s % 9 = 1 ∨ s % 9 = 4 ∨ s % 9 = 7 := by omega
          rcases hmod9 with h | h | h <;>
          · have h2 : (s % 9) ^ 2 % 9 = s ^ 2 % 9 := by simp [Nat.pow_mod]
            rw [h, this] at h2; revert h2; decide
        set t := (s / 3 : ℕ)
        have hst : s = 3 * t + 1 := by omega
        have hs2 : s ^ 2 - 1 = 3 * (3 * t ^ 2 + 2 * t) := by
          have : s ^ 2 = 3 * (3 * t ^ 2 + 2 * t) + 1 := by rw [hst]; ring
          rw [this, Nat.add_sub_cancel]
        have hd3 : 3 ∣ s ^ 2 - 1 := ⟨_, hs2⟩
        have h1n : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s (Nat.pos_of_ne_zero hs0)
        rw [coeff_expand, ite_eq_right hnd9, zero_sub, ite_eq_left ⟨h1n, hd3⟩, hG]
        have he : (s ^ 2 - 1) / 3 = 3 * t ^ 2 + 2 * t := by
          rw [hs2, Nat.mul_div_cancel_left _ (by decide)]
        have hk : ∃ k : ℤ, (3 * k ^ 2 - 2 * k).toNat = (s ^ 2 - 1) / 3 :=
          ⟨-(t : ℤ), by
            rw [he, show 3 * (-(t : ℤ)) ^ 2 - 2 * (-(t : ℤ)) = ((3 * t ^ 2 + 2 * t : ℕ) : ℤ) by
              push_cast; ring, Int.toNat_natCast]⟩
        rw [dite_eq_left hk]
        have hch : hk.choose = -(t : ℤ) := three_sq_sub_two_mul_injective <| by
          dsimp only
          rw [hk.choose_spec, he,
            show 3 * (-(t : ℤ)) ^ 2 - 2 * (-(t : ℤ)) = ((3 * t ^ 2 + 2 * t : ℕ) : ℤ) by
              push_cast; ring, Int.toNat_natCast]
        rw [hch, Int.natAbs_neg, Int.natAbs_natCast, neg_one_pow_sq, hst,
          show (-1 : R) ^ (3 * t + 1) = -(-1 : R) ^ t by
            rw [show 3 * t + 1 = 2 * t + t + 1 by omega, pow_succ, pow_add, pow_mul]
            ring]
        ring
      · have hnd9 : ¬ 9 ∣ s ^ 2 := by
          intro ⟨q, hq⟩
          have : s ^ 2 % 9 = 0 := by omega
          have hmod9 : s % 9 = 2 ∨ s % 9 = 5 ∨ s % 9 = 8 := by omega
          rcases hmod9 with h | h | h <;>
          · have h2 : (s % 9) ^ 2 % 9 = s ^ 2 % 9 := by simp [Nat.pow_mod]
            rw [h, this] at h2; revert h2; decide
        set u := (s / 3 : ℕ)
        set t := u + 1
        have hsu : s = 3 * u + 2 := by omega
        have hs2 : s ^ 2 - 1 = 3 * (3 * u ^ 2 + 4 * u + 1) := by
          have : s ^ 2 = 3 * (3 * u ^ 2 + 4 * u + 1) + 1 := by rw [hsu]; ring
          rw [this, Nat.add_sub_cancel]
        have hd3 : 3 ∣ s ^ 2 - 1 := ⟨_, hs2⟩
        have h1n : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s (Nat.pos_of_ne_zero hs0)
        rw [coeff_expand, ite_eq_right hnd9, zero_sub, ite_eq_left ⟨h1n, hd3⟩, hG]
        have he : (s ^ 2 - 1) / 3 = 3 * u ^ 2 + 4 * u + 1 := by
          rw [hs2, Nat.mul_div_cancel_left _ (by decide)]
        have hk : ∃ k : ℤ, (3 * k ^ 2 - 2 * k).toNat = (s ^ 2 - 1) / 3 :=
          ⟨(t : ℤ), by
            rw [he, show 3 * (t : ℤ) ^ 2 - 2 * (t : ℤ) = ((3 * u ^ 2 + 4 * u + 1 : ℕ) : ℤ) by
              push_cast [t]; ring, Int.toNat_natCast]⟩
        rw [dite_eq_left hk]
        have hch : hk.choose = (t : ℤ) := three_sq_sub_two_mul_injective <| by
          dsimp only
          rw [hk.choose_spec, he,
            show 3 * (t : ℤ) ^ 2 - 2 * (t : ℤ) = ((3 * u ^ 2 + 4 * u + 1 : ℕ) : ℤ) by
              push_cast [t]; ring, Int.toNat_natCast]
        rw [hch, Int.natAbs_natCast, neg_one_pow_sq]
        have hsgn : (-1 : R) ^ s = -(-1 : R) ^ t := by
          have h1 : (-1 : R) ^ (s + 1) = (-1 : R) ^ t := by
            rw [show s + 1 = 3 * t by omega, pow_mul, show (-1 : R) ^ 3 = -1 by ring]
          rw [pow_succ] at h1
          calc (-1 : R) ^ s = -((-1 : R) ^ s * -1) := by ring
            _ = -(-1 : R) ^ t := by rw [h1]
        rw [hsgn]; ring
    · simp only [hsq, ↓reduceIte]
      have h1 : coeff n (expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R))) = 0 := by
        rw [coeff_expand]; split_ifs with h9
        · obtain ⟨q, rfl⟩ := h9
          rw [coeff_rescale, coeff_ramanujanPhi]
          have hq0 : q ≠ 0 := fun h ↦ hn0 (by simp [h])
          have hqnsq : Nat.sqrt q ^ 2 ≠ q := fun h ↦ hsq <| by
            have h3q : (3 * Nat.sqrt q) ^ 2 = 9 * q := by rw [mul_pow, h]; ring
            have hsq3 : Nat.sqrt (9 * q) = 3 * Nat.sqrt q := by
              rw [← h3q, show (3 * Nat.sqrt q) ^ 2 = (3 * Nat.sqrt q) * (3 * Nat.sqrt q) from sq _,
                Nat.sqrt_eq]
            rw [hsq3, h3q]
          simp [hq0, hqnsq]
        · rfl
      have h2 : (if 1 ≤ n ∧ 3 ∣ n - 1 then 2 * coeff ((n - 1) / 3) G else 0) = 0 := by
        split_ifs with h13
        · rw [hG, dite_eq_right]
          · ring
          · rintro ⟨k, hk⟩
            have hne : n = (3 * k - 1).natAbs ^ 2 := by
              have hnn := three_sq_sub_two_mul_nonneg k
              have hn3 : 3 * ((n - 1) / 3) = n - 1 := Nat.mul_div_cancel' h13.2
              zify [h13.1] at hk hn3 ⊢
              rw [Int.toNat_of_nonneg hnn] at hk
              rw [sq_abs]; nlinarith
            exact hsq <| by rw [hne, show (3 * k - 1).natAbs ^ 2 =
              (3 * k - 1).natAbs * (3 * k - 1).natAbs from sq _, Nat.sqrt_eq, sq]
        · rfl
      rw [h1, h2, sub_zero, mul_zero]

/-- Denominator-free $3$-dissection of $\varphi(-q)$ over any commutative ring `R`:
$\varphi(-q) f_6 f_9 f_{18} = f_9^3 f_6 - 2 q f_3 f_{18}^3$. -/
theorem rescale_neg_one_ramanujanPhi_mul_dissect_three (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) *
        (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) -
        2 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h1 := rescale_neg_one_ramanujanPhi_three_dissect_aux R
  have hjtp : (∑' k : ℤ, jacobiTerm (-X : R⟦X⟧) (-X ^ 5) k) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
    have h := jacobi_triple_product (a := (-X : R⟦X⟧)) (b := -X ^ 5)
      (by simp) (by rw [map_neg, map_pow, constantCoeff_X]; simp)
    rw [neg_mul_neg, show (X : R⟦X⟧) * X ^ 5 = X ^ 6 by ring] at h
    have heq1 : (∏' n : ℕ, (1 + (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ n)) =
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1)) := by
      congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
    have heq5 : (∏' n : ℕ, (1 + (-X ^ 5 : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ n)) =
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5)) := by
      congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_add, add_comm 5, ← sub_eq_add_neg]
    have heq6 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 6) ^ (n + 1))) =
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
      rw [expand_pentagonalSeries_eq_tprod]; congr 1; funext n; rw [← pow_mul]
    rw [heq1, heq5, heq6] at h
    rw [← h]; ring
  have hGmul : (∑' k : ℤ, jacobiTerm (-X : R⟦X⟧) (-X ^ 5) k) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
    rw [hjtp]; exact tprod_one_sub_six_mul_expand_one_two_three R
  have hGmul3 : expand 3 (NeZero.ne 3) (∑' k : ℤ, jacobiTerm (-X : R⟦X⟧) (-X ^ 5) k) *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
      expand 9 (NeZero.ne 9) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hGmul
    rwa [map_mul, map_mul, map_mul, map_pow,
      expand_mul_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
      expand_mul_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl,
      expand_mul_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl] at h
  have hphi9 : expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) *
      expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand 9 (NeZero.ne 9)) (rescale_neg_one_ramanujanPhi_mul_expand_two R)
    rwa [map_mul, map_pow, expand_mul_eq (NeZero.ne 9) (NeZero.ne 2) (NeZero.ne 18) rfl] at h
  calc rescale (-1) (ramanujanPhi R) *
        (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R))
      = (expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) *
          (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R)) -
          2 * X * (expand 3 (NeZero.ne 3) (∑' k : ℤ, jacobiTerm (-X : R⟦X⟧) (-X ^ 5) k) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R)) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) := by
          nth_rw 1 [h1]; ring
    _ = expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) -
          2 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
          rw [hphi9, hGmul3]; ring

/-- Quotient $3$-dissection of $\varphi(-q)$ over any commutative ring `R`:
$\varphi(-q) = \frac{f_9^2}{f_{18}} - 2q \frac{f_3 f_{18}^2}{f_6 f_9}$. -/
theorem rescale_neg_one_ramanujanPhi_eq_three_dissect (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) -
        2 * X * (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R))) := by
  have hu : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
      expand 9 (NeZero.ne 9) (pentagonalSeries R) *
      expand 18 (NeZero.ne 18) (pentagonalSeries R)) :=
    (isUnit_prod_expand_pentagonal (R := R) (NeZero.ne 6) (NeZero.ne 9)).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 18))
  refine hu.mul_right_cancel ?_
  rw [rescale_neg_one_ramanujanPhi_mul_dissect_three, sub_mul]
  have h18 := isUnit_expand_pentagonalSeries R (NeZero.ne 18)
  have h69 := isUnit_prod_expand_pentagonal (R := R) (NeZero.ne 6) (NeZero.ne 9)
  have hterm0 : expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) *
        (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
    calc expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R)
        = expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            (Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) *
              expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
          rw [Ring.inverse_mul_cancel _ h18, mul_one]
      _ = _ := by ring
  have hterm1 : 2 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 =
      2 * X * (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R))) *
        (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
    calc 2 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3
        = 2 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
            (Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
              expand 9 (NeZero.ne 9) (pentagonalSeries R)) *
              (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
                expand 9 (NeZero.ne 9) (pentagonalSeries R))) := by
          rw [Ring.inverse_mul_cancel _ h69, mul_one]
      _ = _ := by ring
  rw [hterm0, hterm1]

private lemma rescale_neg_one_ramanujanPhi_eq_expand_three (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) =
      expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R))) +
        X * expand 3 (NeZero.ne 3) (-(2 * (pentagonalSeries R *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R))))) +
        X ^ 2 * expand 3 (NeZero.ne 3) 0 := by
  simp only [map_zero, mul_zero, add_zero, map_neg, map_mul, map_ofNat, map_pow]
  rw [expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_expand_pentagonalSeries R (NeZero.ne 6)),
    expand_ringInverse_of_isUnit (NeZero.ne 3)
      (isUnit_prod_expand_pentagonal (R := R) (NeZero.ne 2) (NeZero.ne 3)),
    map_mul, expand_mul_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_mul_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_mul_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl,
    rescale_neg_one_ramanujanPhi_eq_three_dissect, sub_eq_add_neg]
  ring

/-- The $0 \bmod 3$ dissection component of $\varphi(-q)$. -/
theorem dissect_three_zero_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 0 (rescale (-1) (ramanujanPhi R)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
  dissect_three_zero_of_eq (rescale_neg_one_ramanujanPhi_eq_expand_three R)

/-- The $1 \bmod 3$ dissection component of $\varphi(-q)$. -/
theorem dissect_three_one_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 1 (rescale (-1) (ramanujanPhi R)) =
      -(2 * (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R)))) :=
  dissect_three_one_of_eq (rescale_neg_one_ramanujanPhi_eq_expand_three R)

/-- The $2 \bmod 3$ dissection component of $\varphi(-q)$. -/
theorem dissect_three_two_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 2 (rescale (-1) (ramanujanPhi R)) = 0 :=
  dissect_three_two_of_eq (rescale_neg_one_ramanujanPhi_eq_expand_three R)

end LemmaOne

end Papers.arxiv_2208_11249
