module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01642.ModularEquations

/-!
# Berndt's Second Level-$5$ Theta Identity and Algebraic Relations for $1 + 4\xi$, $1 + 5\xi$

This module completes the level-$5$ theta-function identities used to derive the Chern–Hirschhorn
modular equation `\eqref{Mod-eq-CH}`: Berndt's identity for $\varphi(-X)^2 - \varphi(-X^5)^2$ and
the $\eta$-quotient representations of $1 + 4\xi(X)$ and $1 + 5\xi(X)$.

## Main declarations

* `rescale_neg_one_ramanujanPhi_sq_sub_expand_five`:
  $\varphi(-X)^2 - \varphi(-X^5)^2 = -4 X \frac{E(X) E(X^{10})^3}{E(X^2) E(X^5)}$.
* `one_add_four_mul_tangXi`: $1 + 4\xi(X) = \frac{E(X^2)^2 E(X^5)^4}{E(X)^4 E(X^{10})^2}$.
* `one_add_five_mul_tangXi`: $1 + 5\xi(X) = \frac{E(X^2)^5 E(X^5)}{E(X)^5 E(X^{10})}$.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries
open scoped PowerSeries.WithPiTopology

section BerndtThetaIdentitiesTwo

private lemma expand_five_expand_two_eq_expand_ten {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 5 (NeZero.ne 5) (expand 2 (NeZero.ne 2) f) = expand 10 (NeZero.ne 10) f := by
  ext d; by_cases h5d : 5 ∣ d
  · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
    by_cases h2q : 2 ∣ q
    · obtain ⟨r, rfl⟩ := h2q
      rw [show 5 * (2 * r) = 10 * r by ring, coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2q,
        coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h2q ⟨r, by omega⟩]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
      coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h5d ⟨2 * r, by omega⟩]

private lemma rescale_neg_one_ramanujanPhi_sq_sub_expand_five_int :
    rescale (-1) (ramanujanPhi ℤ) ^ 2 -
      expand 5 (NeZero.ne 5) (rescale (-1) (ramanujanPhi ℤ) ^ 2) =
      -4 * X * pentagonalSeries ℤ * expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
          expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  set E1 := pentagonalSeries ℤ
  set E2 := expand 2 (NeZero.ne 2) E1
  set E5 := expand 5 (NeZero.ne 5) E1
  set E10 := expand 10 (NeZero.ne 10) E1
  set G19 := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9)))
  set G37 := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7)))
  have hj1 := jacobi_triple_product (a := -(X : ℤ⟦X⟧) ^ 9) (b := -X)
    (by rw [map_neg, map_pow, constantCoeff_X]; simp) (by simp)
  have hj2 := jacobi_triple_product (a := -(X : ℤ⟦X⟧) ^ 7) (b := -(X : ℤ⟦X⟧) ^ 3)
    (by rw [map_neg, map_pow, constantCoeff_X]; simp)
    (by rw [map_neg, map_pow, constantCoeff_X]; simp)
  have hp0 : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 10) ^ (n + 1))) = E10 := by
    dsimp only [E10, E1]
    rw [expand_pentagonalSeries_eq_tprod (NeZero.ne 10)]; congr 1; funext n; rw [← pow_mul]
  have h19_eq : G19 * E10 =
      ∑' v : ℤ, (v.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ (5 * v ^ 2 + 4 * v).toNat := by
    have hring : (-(X : ℤ⟦X⟧) ^ 9) * (-X) = X ^ 10 := by ring
    rw [hring, hp0,
      show (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 9) * ((X : ℤ⟦X⟧) ^ 10) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9)) by
          congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm 9],
      show (∏' n : ℕ, (1 + (-X : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ 10) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1)) by
          congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_succ']] at hj1
    rw [show G19 * E10 = E10 * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1))) by dsimp [G19]; ring, hj1]
    congr 1; funext v; rw [QAnalogue.jacobiTerm_neg_neg, zsmul_eq_mul, Int.coe_negOnePow]
    congr 1; cases v with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
      congr 1
      have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2' : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hdiff : n * (n + 1) = n * (n - 1) + 2 * n := by cases n <;> simp; ring
      have he_nat : 9 * (n * (n + 1) / 2) + n * (n - 1) / 2 = 5 * n ^ 2 + 4 * n := by
        nlinarith only [h2, h2', hdiff]
      have htoNat : (5 * ((n : ℤ)) ^ 2 + 4 * (n : ℤ)).toNat = 5 * n ^ 2 + 4 * n := by
        exact_mod_cast Int.toNat_natCast (5 * n ^ 2 + 4 * n)
      omega
    | negSucc n =>
      simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
      congr 1
      have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2' : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
      have he_nat : 9 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2 + 4 * (n + 1) =
          5 * (n + 1) ^ 2 := by nlinarith only [h2, h2']
      rw [Int.negSucc_eq]
      have hcast : 5 * (-(n + 1 : ℤ)) ^ 2 + 4 * (-(n + 1 : ℤ)) =
          ((9 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2 : ℕ) : ℤ) := by
        have h1 : ((9 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2 + 4 * (n + 1) : ℕ) : ℤ) =
            ((5 * (n + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast he_nat
        push_cast at h1 ⊢; linear_combination -h1
      rw [hcast, Int.toNat_natCast]
  have h37_eq : G37 * E10 =
      ∑' u : ℤ, (u.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ (5 * u ^ 2 + 2 * u).toNat := by
    have hring : (-(X : ℤ⟦X⟧) ^ 7) * (-(X : ℤ⟦X⟧) ^ 3) = X ^ 10 := by ring
    rw [hring, hp0,
      show (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 7) * ((X : ℤ⟦X⟧) ^ 10) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7)) by
          congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm 7],
      show (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 3) * ((X : ℤ⟦X⟧) ^ 10) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3)) by
          congr 1; funext n
          rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm 3]] at hj2
    rw [show G37 * E10 = E10 * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3))) by dsimp [G37]; ring, hj2]
    congr 1; funext u; rw [QAnalogue.jacobiTerm_neg_neg, zsmul_eq_mul, Int.coe_negOnePow]
    congr 1; cases u with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
      congr 1
      have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2' : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hdiff : n * (n + 1) = n * (n - 1) + 2 * n := by cases n <;> simp; ring
      have he_nat : 7 * (n * (n + 1) / 2) + 3 * (n * (n - 1) / 2) = 5 * n ^ 2 + 2 * n := by
        nlinarith only [h2, h2', hdiff]
      have htoNat : (5 * ((n : ℤ)) ^ 2 + 2 * (n : ℤ)).toNat = 5 * n ^ 2 + 2 * n := by
        exact_mod_cast Int.toNat_natCast (5 * n ^ 2 + 2 * n)
      omega
    | negSucc n =>
      simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
      congr 1
      have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2' : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
      have he_nat : 7 * (n * (n + 1) / 2) + 3 * ((n + 1) * (n + 2) / 2) + 2 * (n + 1) =
          5 * (n + 1) ^ 2 := by nlinarith only [h2, h2']
      rw [Int.negSucc_eq]
      have hcast : 5 * (-(n + 1 : ℤ)) ^ 2 + 2 * (-(n + 1 : ℤ)) =
          ((7 * (n * (n + 1) / 2) + 3 * ((n + 1) * (n + 2) / 2) : ℕ) : ℤ) := by
        have h1 : ((7 * (n * (n + 1) / 2) + 3 * ((n + 1) * (n + 2) / 2) + 2 * (n + 1) : ℕ) : ℤ) =
            ((5 * (n + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast he_nat
        push_cast at h1 ⊢; linear_combination -h1
      rw [hcast, Int.toNat_natCast]
  have hodd_conv : ∀ d i : ℕ, d + 1 ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1)) - 1 := fun d i hi ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
  have hmult_odd : Multipliable (fun k : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * k + 1)) :=
    (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun d i hi ↦ hodd_conv d i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))).multipliable
  have hG_eta : G19 * G37 * E10 ^ 2 = E1 * E10 ^ 3 * Ring.inverse (E2 * E5) := by
    have h1 := tprod_eq_prod_range_tprod_mul_add (m := 5) (by decide)
      (g := fun k : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * k + 1)) fun d ↦ ⟨d + 1, hodd_conv d⟩
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h1
    have ha : ∀ j : ℕ, (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (5 * n + j) + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + (2 * j + 1))) := fun j ↦ by
      congr 1; funext n; ring
    rw [ha 0, ha 1, ha 2, ha 3, ha 4] at h1
    have hexp10 : expand 5 (NeZero.ne 5) E2 = E10 :=
      expand_five_expand_two_eq_expand_ten E1
    have h5_odd : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 5))) * E10 = E5 := by
      have h := congrArg (expand 5 (NeZero.ne 5)) (tprod_one_sub_odd_mul_expand_two (R := ℤ))
      rw [map_mul, hexp10, expand_tprod hmult_odd] at h
      have h5 : (∏' n : ℕ, expand 5 (NeZero.ne 5) (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
          ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 5)) := by
        congr 1; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
      rw [h5] at h; exact h
    have hu2 : IsUnit (E2 * E5) := (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5))
    refine hu2.mul_right_cancel ?_
    calc (G19 * G37 * E10 ^ 2) * (E2 * E5)
        = (G19 * G37 * ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 5))) * E10)) * E2 * E10 ^ 2 := by
          rw [h5_odd]; dsimp [G19, G37]; ring
      _ = ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) * E2) * E10 ^ 3 := by
          rw [h1]; ring
      _ = E1 * E10 ^ 3 := by rw [tprod_one_sub_odd_mul_expand_two]
      _ = E1 * E10 ^ 3 * (Ring.inverse (E2 * E5) * (E2 * E5)) := by
          rw [Ring.inverse_mul_cancel _ hu2, mul_one]
      _ = (E1 * E10 ^ 3 * Ring.inverse (E2 * E5)) * (E2 * E5) := by ring
  have hphi_tsum : rescale (-1) (ramanujanPhi ℤ) =
      ∑' k : ℤ, (k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ (k ^ 2).toNat := by
    rw [(hasSum_rescale_neg_one_ramanujanPhi (R := ℤ)).tsum_eq.symm]
    congr 1; funext k; simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [show k ^ 2 = ((k.natAbs ^ 2 : ℕ) : ℤ) by simp [sq], Int.toNat_natCast]
  have hQ_sq : ∀ d : ℕ, ∀ k : ℤ, (d : ℤ) + 1 < |k| → (d : ℤ) < k ^ 2 := by
    intro d k hk; rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · rw [abs_of_neg hk0] at hk; nlinarith
    · simp at hk; omega
    · rw [abs_of_pos hk0] at hk; nlinarith
  have hQ_sq0 : ∀ k : ℤ, 0 ≤ k ^ 2 := fun k ↦ sq_nonneg k
  have hQ_u : ∀ d : ℕ, ∀ u : ℤ, (d : ℤ) + 1 < |u| → (d : ℤ) < 5 * u ^ 2 + 2 * u := by
    intro d u hu; rcases lt_trichotomy u 0 with hu0 | rfl | hu0
    · rw [abs_of_neg hu0] at hu; nlinarith
    · simp at hu; omega
    · rw [abs_of_pos hu0] at hu; nlinarith
  have hQ_u0 : ∀ u : ℤ, 0 ≤ 5 * u ^ 2 + 2 * u := fun u ↦ by
    rcases le_or_gt 0 u with hu | hu <;> nlinarith
  have hQ_v : ∀ d : ℕ, ∀ v : ℤ, (d : ℤ) + 1 < |v| → (d : ℤ) < 5 * v ^ 2 + 4 * v := by
    intro d v hv; rcases lt_trichotomy v 0 with hv0 | rfl | hv0
    · rw [abs_of_neg hv0] at hv; nlinarith
    · simp at hv; omega
    · rw [abs_of_pos hv0] at hv; nlinarith
  have hQ_v0 : ∀ v : ℤ, 0 ≤ 5 * v ^ 2 + 4 * v := fun v ↦ by
    rcases le_or_gt 0 v with hv | hv <;> nlinarith
  rw [show -4 * X * E1 * E10 ^ 3 * Ring.inverse (E2 * E5) =
      (-4 : ℤ) • (X * (G19 * G37 * E10 ^ 2)) by rw [hG_eta, zsmul_eq_mul]; push_cast; ring]
  ext d
  rw [map_sub, map_smul, smul_eq_mul, sq, hphi_tsum,
    coeff_tsum_int_mul_tsum_int hQ_sq hQ_sq hQ_sq0 hQ_sq0 d]
  set B := Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d
  set S := B.filter (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (d : ℤ))
  set Sr : ℤ → Finset (ℤ × ℤ) := fun r ↦ S.filter (fun p : ℤ × ℤ ↦ (p.1 + 2 * p.2) % 5 = r)
  have hpart : ∑ p ∈ S, (p.1.negOnePow : ℤ) * (p.2.negOnePow : ℤ) =
      ∑ p ∈ Sr 0, (p.1.negOnePow : ℤ) * p.2.negOnePow +
      ∑ p ∈ Sr 1, (p.1.negOnePow : ℤ) * p.2.negOnePow +
      ∑ p ∈ Sr 2, (p.1.negOnePow : ℤ) * p.2.negOnePow +
      ∑ p ∈ Sr 3, (p.1.negOnePow : ℤ) * p.2.negOnePow +
      ∑ p ∈ Sr 4, (p.1.negOnePow : ℤ) * p.2.negOnePow := by
    have hunion : S = Sr 0 ∪ (Sr 1 ∪ (Sr 2 ∪ (Sr 3 ∪ Sr 4))) := by
      ext p; simp only [Sr, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have h5 : 0 ≤ (p.1 + 2 * p.2) % 5 ∧ (p.1 + 2 * p.2) % 5 < 5 :=
          ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
        rcases (by omega : (p.1 + 2 * p.2) % 5 = 0 ∨ (p.1 + 2 * p.2) % 5 = 1 ∨
            (p.1 + 2 * p.2) % 5 = 2 ∨ (p.1 + 2 * p.2) % 5 = 3 ∨ (p.1 + 2 * p.2) % 5 = 4) with
          h0 | h1 | h2 | h3 | h4
        · exact Or.inl ⟨hp, h0⟩
        · exact Or.inr (Or.inl ⟨hp, h1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hp, h2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, h3⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, h4⟩)))
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · simp [add_assoc]
    all_goals
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Sr, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      omega
  have hrot : ∀ r : ℤ, 0 ≤ r → r < 5 →
      ∑ p ∈ Sr r, (p.1.negOnePow : ℤ) * p.2.negOnePow =
      ∑ p ∈ Sr ((3 * r) % 5), (p.1.negOnePow : ℤ) * p.2.negOnePow := by
    intro r hr0 hr5
    refine Finset.sum_nbij' (fun p : ℤ × ℤ ↦ (p.2, -p.1)) (fun p : ℤ × ℤ ↦ (-p.2, p.1))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
      (fun p _ ↦ by simp [mul_comm])
    · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linear_combination hp.1.2⟩, ?_⟩
      omega
    · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linear_combination hp.1.2⟩, ?_⟩
      omega
  have h13 : ∑ p ∈ Sr 1, (p.1.negOnePow : ℤ) * p.2.negOnePow =
      ∑ p ∈ Sr 3, (p.1.negOnePow : ℤ) * p.2.negOnePow := by
    simpa using hrot 1 (by decide) (by decide)
  have h34 : ∑ p ∈ Sr 3, (p.1.negOnePow : ℤ) * p.2.negOnePow =
      ∑ p ∈ Sr 4, (p.1.negOnePow : ℤ) * p.2.negOnePow := by
    simpa using hrot 3 (by decide) (by decide)
  have h42 : ∑ p ∈ Sr 4, (p.1.negOnePow : ℤ) * p.2.negOnePow =
      ∑ p ∈ Sr 2, (p.1.negOnePow : ℤ) * p.2.negOnePow := by
    simpa using hrot 4 (by decide) (by decide)
  have hSr0 : ∑ p ∈ Sr 0, (p.1.negOnePow : ℤ) * p.2.negOnePow =
      coeff d (expand 5 (NeZero.ne 5)
        ((∑' k : ℤ, (k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ (k ^ 2).toNat) ^ 2)) := by
    by_cases h5 : 5 ∣ d
    · obtain ⟨m, hm⟩ := h5
      rw [hm, coeff_expand_mul, sq, coeff_tsum_int_mul_tsum_int hQ_sq hQ_sq hQ_sq0 hQ_sq0 m]
      refine Finset.sum_nbij' (fun p : ℤ × ℤ ↦ ((p.1 + 2 * p.2) / 5, (2 * p.1 - p.2) / 5))
        (fun q : ℤ × ℤ ↦ (q.1 + 2 * q.2, 2 * q.1 - q.2))
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hp.2
        have hmod2 : 5 ∣ 2 * p.1 - p.2 := by omega
        obtain ⟨v, hv⟩ := hmod2
        have hp1 : p.1 = u + 2 * v := by omega
        have hp2 : p.2 = 2 * u - v := by omega
        rw [show (p.1 + 2 * p.2) / 5 = u by omega, show (2 * p.1 - p.2) / 5 = v by omega]
        have hquad : p.1 ^ 2 + p.2 ^ 2 = 5 * (u ^ 2 + v ^ 2) := by rw [hp1, hp2]; ring
        have hsum : u ^ 2 + v ^ 2 = (m : ℤ) := by omega
        have hu_sq : u ^ 2 ≤ (m : ℤ) := by have := hQ_sq0 v; linarith
        have hv_sq : v ^ 2 ≤ (m : ℤ) := by have := hQ_sq0 u; linarith
        refine ⟨⟨⟨by nlinarith only [hu_sq], by nlinarith only [hu_sq]⟩,
          ⟨by nlinarith only [hv_sq], by nlinarith only [hv_sq]⟩⟩, hsum⟩
      · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
        have hquad : (q.1 + 2 * q.2) ^ 2 + (2 * q.1 - q.2) ^ 2 = 5 * (q.1 ^ 2 + q.2 ^ 2) := by ring
        have hsum : (q.1 + 2 * q.2) ^ 2 + (2 * q.1 - q.2) ^ 2 = (d : ℤ) := by omega
        have h1_sq : (q.1 + 2 * q.2) ^ 2 ≤ (d : ℤ) := by
          have := hQ_sq0 (2 * q.1 - q.2); linarith
        have h2_sq : (2 * q.1 - q.2) ^ 2 ≤ (d : ℤ) := by
          have := hQ_sq0 (q.1 + 2 * q.2); linarith
        refine ⟨⟨⟨⟨by nlinarith only [h1_sq], by nlinarith only [h1_sq]⟩,
          ⟨by nlinarith only [h2_sq], by nlinarith only [h2_sq]⟩⟩, hsum⟩, ?_⟩
        rw [show (q.1 + 2 * q.2) + 2 * (2 * q.1 - q.2) = 5 * q.1 by ring]
        exact Int.mul_emod_right 5 q.1
      · simp only [Sr, Finset.mem_filter] at hp
        dsimp; ext <;> dsimp <;> omega
      · dsimp; ext <;> dsimp <;> omega
      · simp only [Sr, Finset.mem_filter] at hp
        obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hp.2
        have hmod2 : 5 ∣ 2 * p.1 - p.2 := by omega
        obtain ⟨v, hv⟩ := hmod2
        have hp1 : p.1 = u + 2 * v := by omega
        have hp2 : p.2 = 2 * u - v := by omega
        rw [show (p.1 + 2 * p.2) / 5 = u by omega, show (2 * p.1 - p.2) / 5 = v by omega]
        dsimp only
        rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
          ← Units.ext_iff, Int.negOnePow_eq_iff, hp1, hp2]
        exact ⟨u, by ring⟩
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5]
      suffices h_empty : Sr 0 = ∅ by simp [h_empty]
      ext p; simp only [Sr, S, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, heq⟩, hmod⟩
      obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hmod
      have hmod2 : 5 ∣ 2 * p.1 - p.2 := by omega
      obtain ⟨v, hv⟩ := hmod2
      apply h5; refine ⟨(u ^ 2 + v ^ 2).toNat, ?_⟩
      have hquad : p.1 ^ 2 + p.2 ^ 2 = 5 * (u ^ 2 + v ^ 2) := by
        have hp1 : p.1 = u + 2 * v := by omega
        have hp2 : p.2 = 2 * u - v := by omega
        rw [hp1, hp2]; ring
      have hpos : 0 ≤ u ^ 2 + v ^ 2 := by nlinarith only [hQ_sq0 u, hQ_sq0 v]
      have hcast : (((u ^ 2 + v ^ 2).toNat : ℕ) : ℤ) = u ^ 2 + v ^ 2 := Int.toNat_of_nonneg hpos
      have h5eq : (d : ℤ) = ((5 * (u ^ 2 + v ^ 2).toNat : ℕ) : ℤ) := by push_cast; linarith
      exact Int.ofNat.inj h5eq
  have hSr1 : ∑ p ∈ Sr 1, (p.1.negOnePow : ℤ) * p.2.negOnePow =
      -coeff d (X * (G19 * G37 * E10 ^ 2)) := by
    rw [show X * (G19 * G37 * E10 ^ 2) = (X : ℤ⟦X⟧) ^ 1 * ((G37 * E10) * (G19 * E10)) by ring,
      coeff_X_pow_mul']
    split_ifs with hd1
    · rw [h37_eq, h19_eq, coeff_tsum_int_mul_tsum_int hQ_u hQ_v hQ_u0 hQ_v0 (d - 1)]
      symm; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun q : ℤ × ℤ ↦ (q.1 + 2 * q.2 + 1, 2 * q.1 - q.2))
        (fun p : ℤ × ℤ ↦ ((p.1 + 2 * p.2 - 1) / 5, (2 * p.1 - p.2 - 2) / 5))
        (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_)
      · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
        have hquad : (q.1 + 2 * q.2 + 1) ^ 2 + (2 * q.1 - q.2) ^ 2 =
            (5 * q.1 ^ 2 + 2 * q.1) + (5 * q.2 ^ 2 + 4 * q.2) + 1 := by ring
        have hsum : (q.1 + 2 * q.2 + 1) ^ 2 + (2 * q.1 - q.2) ^ 2 = (d : ℤ) := by omega
        have h1_sq : (q.1 + 2 * q.2 + 1) ^ 2 ≤ (d : ℤ) := by
          have := hQ_sq0 (2 * q.1 - q.2); linarith
        have h2_sq : (2 * q.1 - q.2) ^ 2 ≤ (d : ℤ) := by
          have := hQ_sq0 (q.1 + 2 * q.2 + 1); linarith
        refine ⟨⟨⟨⟨by nlinarith only [h1_sq], by nlinarith only [h1_sq]⟩,
          ⟨by nlinarith only [h2_sq], by nlinarith only [h2_sq]⟩⟩, hsum⟩, ?_⟩
        rw [show (q.1 + 2 * q.2 + 1) + 2 * (2 * q.1 - q.2) = 5 * q.1 + 1 by ring]
        omega
      · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hmod1 : 5 ∣ p.1 + 2 * p.2 - 1 := by omega
        have hmod2 : 5 ∣ 2 * p.1 - p.2 - 2 := by omega
        obtain ⟨u, hu⟩ := hmod1; obtain ⟨v, hv⟩ := hmod2
        have hp1 : p.1 = u + 2 * v + 1 := by omega
        have hp2 : p.2 = 2 * u - v := by omega
        rw [show (p.1 + 2 * p.2 - 1) / 5 = u by omega,
          show (2 * p.1 - p.2 - 2) / 5 = v by omega]
        have hquad : p.1 ^ 2 + p.2 ^ 2 =
            (5 * u ^ 2 + 2 * u) + (5 * v ^ 2 + 4 * v) + 1 := by rw [hp1, hp2]; ring
        have hsum : (5 * u ^ 2 + 2 * u) + (5 * v ^ 2 + 4 * v) = ((d - 1 : ℕ) : ℤ) := by omega
        have hu_abs : -(5 * u ^ 2 + 2 * u) ≤ u ∧ u ≤ 5 * u ^ 2 + 2 * u := by
          rcases le_or_gt 0 u with hu | hu <;> constructor <;> nlinarith only [hu]
        have hv_abs : -(5 * v ^ 2 + 4 * v) ≤ v ∧ v ≤ 5 * v ^ 2 + 4 * v := by
          rcases le_or_gt 0 v with hv | hv <;> constructor <;> nlinarith only [hv]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hsum⟩
      · dsimp; ext <;> dsimp <;> omega
      · simp only [Sr, Finset.mem_filter] at hp
        dsimp; ext <;> dsimp <;> omega
      · dsimp only
        rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
          show q.1 + 2 * q.2 + 1 + (2 * q.1 - q.2) = (q.1 + q.2 + 2 * q.1) + 1 by ring,
          Int.negOnePow_add (q.1 + q.2 + 2 * q.1) 1,
          Units.val_mul, show ((1 : ℤ).negOnePow : ℤ) = -1 by decide,
          mul_neg_one, neg_inj, ← Units.ext_iff, Int.negOnePow_eq_iff]
        exact ⟨-q.1, by ring⟩
    · suffices h_empty : Sr 1 = ∅ by simp [h_empty]
      ext p; simp only [Sr, S, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, heq⟩, _⟩
      have hd0 : (d : ℤ) = 0 := by omega
      have h1 := sq_nonneg p.1
      have h2 := sq_nonneg p.2
      have hp1 : p.1 = 0 := by nlinarith only [heq, h1, h2, hd0]
      have hp2 : p.2 = 0 := by nlinarith only [heq, h1, h2, hd0]
      omega
  have hS_eq :
      (Finset.Icc (-((d : ℤ) + 1)) (d + 1) ×ˢ Finset.Icc (-((d : ℤ) + 1)) (d + 1)).filter
        (fun q : ℤ × ℤ ↦ q.1 ^ 2 + q.2 ^ 2 = (d : ℤ)) = S := by
    ext q
    simp only [S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun ⟨_, hq⟩ ↦ ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hq⟩, fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hq⟩ ↦
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hq⟩⟩
    all_goals nlinarith only [hq, sq_nonneg q.1, sq_nonneg q.2]
  rw [hS_eq, ← sq]
  linarith only [hpart, h13, h34, h42, hSr0, hSr1]

/-- **Berndt's second quadratic theta identity of level $5$**: over any commutative ring `R`,
$$\varphi(-X)^2 - \varphi(-X^5)^2 = -4 X \frac{E(X) E(X^{10})^3}{E(X^2) E(X^5)}.$$ -/
theorem rescale_neg_one_ramanujanPhi_sq_sub_expand_five (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) ^ 2 -
      expand 5 (NeZero.ne 5) (rescale (-1) (ramanujanPhi R) ^ 2) =
      -4 * X * pentagonalSeries R * expand 10 (NeZero.ne 10) (pentagonalSeries R) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 5 (NeZero.ne 5) (pentagonalSeries R)) := by
  have h := congrArg (map (Int.castRingHom R)) rescale_neg_one_ramanujanPhi_sq_sub_expand_five_int
  have hmap_phi : map (Int.castRingHom R) (rescale (-1) (ramanujanPhi ℤ)) =
      rescale (-1) (ramanujanPhi R) := by
    ext n; rw [coeff_map, coeff_rescale, coeff_rescale, coeff_ramanujanPhi, coeff_ramanujanPhi]
    split_ifs <;> simp
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) :=
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5))
  simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, map_expand,
    map_ringInverse_gen (Int.castRingHom R) hu] at h
  rw [map_pentagonalSeries_gen (Int.castRingHom R),
    ← map_pow (expand 5 (NeZero.ne 5)), hmap_phi] at h
  exact h

/-- **Eta-quotient formula for $1 + 4\xi(X)$**:
$$1 + 4\xi(X) = \frac{E(X^2)^2 E(X^5)^4}{E(X)^4 E(X^{10})^2}.$$ -/
theorem one_add_four_mul_tangXi (R : Type*) [CommRing R] :
    1 + 4 * tangXi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 4 *
          expand 10 (NeZero.ne 10) (pentagonalSeries R) ^ 2) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hphi1 : rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
    calc rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R)
        = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by
          rw [rescale_neg_one_ramanujanPhi_eq_tprod]; ring
      _ = pentagonalSeries R ^ 2 := by rw [tprod_one_sub_odd_mul_expand_two]
  have hphi5 : expand 5 (NeZero.ne 5) (rescale (-1) (ramanujanPhi R)) *
      expand 10 (NeZero.ne 10) (pentagonalSeries R) =
      expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand 5 (NeZero.ne 5)) hphi1
    have hexp10 : expand 5 (NeZero.ne 5) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
        expand 10 (NeZero.ne 10) (pentagonalSeries R) :=
      expand_five_expand_two_eq_expand_ten (pentagonalSeries R)
    rw [map_mul, map_pow, hexp10] at h; exact h
  have hberndt := rescale_neg_one_ramanujanPhi_sq_sub_expand_five R
  rw [map_pow] at hberndt
  have huE1 : IsUnit (pentagonalSeries R) := isUnit_pentagonalSeries R
  have huE2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  have huE5 : IsUnit (expand 5 (NeZero.ne 5) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 5)
  have huE10 : IsUnit (expand 10 (NeZero.ne 10) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 10)
  have huE2E5 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 5 (NeZero.ne 5) (pentagonalSeries R)) := huE2.mul huE5
  have huDen : IsUnit (pentagonalSeries R ^ 4 *
      expand 10 (NeZero.ne 10) (pentagonalSeries R) ^ 2) :=
    (huE1.pow 4).mul (huE10.pow 2)
  rw [tangXi_def]
  generalize hE1 : pentagonalSeries R = E1 at *
  generalize hE2 : expand 2 (NeZero.ne 2) E1 = E2 at *
  generalize hE5 : expand 5 (NeZero.ne 5) E1 = E5 at *
  generalize hE10 : expand 10 (NeZero.ne 10) E1 = E10 at *
  generalize hP1 : rescale (-1) (ramanujanPhi R) = P1 at *
  generalize hP5 : expand 5 (NeZero.ne 5) P1 = P5 at *
  have hmul := congrArg (· * (E2 ^ 2 * E5 * E10 ^ 2)) hberndt
  have h_lhs_simp : (P1 ^ 2 - P5 ^ 2) * (E2 ^ 2 * E5 * E10 ^ 2) =
      (E1 ^ 4 * E10 ^ 2 - E2 ^ 2 * E5 ^ 4) * E5 := by
    calc _ = ((P1 * E2) ^ 2 * E10 ^ 2 - (P5 * E10) ^ 2 * E2 ^ 2) * E5 := by ring
      _ = (E1 ^ 4 * E10 ^ 2 - E2 ^ 2 * E5 ^ 4) * E5 := by rw [hphi1, hphi5]; ring
  have h_rhs_simp : (-4 * X * E1 * E10 ^ 3 * Ring.inverse (E2 * E5)) *
      (E2 ^ 2 * E5 * E10 ^ 2) = -4 * X * E1 * E2 * E10 ^ 5 := by
    calc _ = (-4 * X * E1 * E2 * E10 ^ 5) * (Ring.inverse (E2 * E5) * (E2 * E5)) := by ring
      _ = -4 * X * E1 * E2 * E10 ^ 5 := by rw [Ring.inverse_mul_cancel _ huE2E5, mul_one]
  rw [h_lhs_simp, h_rhs_simp] at hmul
  refine (huDen.mul huE5).mul_right_cancel ?_
  calc (1 + 4 * (X * E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5)) *
        (E1 ^ 4 * E10 ^ 2 * E5)
      = E1 ^ 4 * E10 ^ 2 * E5 +
          4 * X * E1 * E2 * E10 ^ 5 * (Ring.inverse E1 * E1) ^ 3 * (Ring.inverse E5 * E5) := by
          ring
    _ = E1 ^ 4 * E10 ^ 2 * E5 + 4 * X * E1 * E2 * E10 ^ 5 := by
        rw [Ring.inverse_mul_cancel _ huE1, Ring.inverse_mul_cancel _ huE5,
          one_pow, mul_one, mul_one]
    _ = (E2 ^ 2 * E5 ^ 4) * E5 := by
        have hstep : E1 ^ 4 * E10 ^ 2 * E5 - E2 ^ 2 * E5 ^ 4 * E5 =
            -4 * X * E1 * E2 * E10 ^ 5 := by
          linear_combination hmul
        linear_combination hstep
    _ = (E2 ^ 2 * E5 ^ 4 * Ring.inverse (E1 ^ 4 * E10 ^ 2)) * (E1 ^ 4 * E10 ^ 2 * E5) := by
        rw [← mul_assoc, mul_assoc (E2 ^ 2 * E5 ^ 4), Ring.inverse_mul_cancel _ huDen, mul_one]

/-- **Eta-quotient formula for $1 + 5\xi(X)$**:
$$1 + 5\xi(X) = \frac{E(X^2)^5 E(X^5)}{E(X)^5 E(X^{10})}.$$ -/
theorem one_add_five_mul_tangXi (R : Type*) [CommRing R] :
    1 + 5 * tangXi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        expand 5 (NeZero.ne 5) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 5 *
          expand 10 (NeZero.ne 10) (pentagonalSeries R)) := by
  have hpsi1 : pentagonalSeries R * ramanujanPsi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := pentagonalSeries_mul_ramanujanPsi
  have hpsi5 : expand 5 (NeZero.ne 5) (pentagonalSeries R) *
      expand 5 (NeZero.ne 5) (ramanujanPsi R) =
      expand 10 (NeZero.ne 10) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand 5 (NeZero.ne 5)) hpsi1
    have hexp10 : expand 5 (NeZero.ne 5) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
        expand 10 (NeZero.ne 10) (pentagonalSeries R) :=
      expand_five_expand_two_eq_expand_ten (pentagonalSeries R)
    rw [map_mul, map_pow, hexp10] at h; exact h
  have hberndt := ramanujanPsi_sq_sub_X_mul_expand_five R
  rw [map_pow] at hberndt
  have h14 := one_add_four_mul_tangXi R
  have huE1 : IsUnit (pentagonalSeries R) := isUnit_pentagonalSeries R
  have huE2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  have huE5 : IsUnit (expand 5 (NeZero.ne 5) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 5)
  have huE10 : IsUnit (expand 10 (NeZero.ne 10) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 10)
  have huE1E10 : IsUnit (pentagonalSeries R *
      expand 10 (NeZero.ne 10) (pentagonalSeries R)) := huE1.mul huE10
  have hu4 : IsUnit (pentagonalSeries R ^ 4 *
      expand 10 (NeZero.ne 10) (pentagonalSeries R) ^ 2) := (huE1.pow 4).mul (huE10.pow 2)
  have huDen : IsUnit (pentagonalSeries R ^ 5 *
      expand 10 (NeZero.ne 10) (pentagonalSeries R)) := (huE1.pow 5).mul huE10
  rw [tangXi_def] at h14 ⊢
  generalize hE1 : pentagonalSeries R = E1 at *
  generalize hE2 : expand 2 (NeZero.ne 2) E1 = E2 at *
  generalize hE5 : expand 5 (NeZero.ne 5) E1 = E5 at *
  generalize hE10 : expand 10 (NeZero.ne 10) E1 = E10 at *
  generalize hS1 : ramanujanPsi R = S1 at *
  generalize hS5 : expand 5 (NeZero.ne 5) S1 = S5 at *
  have hmul := congrArg (· * (E1 ^ 2 * E5 ^ 2 * (E1 * E10))) hberndt
  have h_lhs_simp : (S1 ^ 2 - X * S5 ^ 2) * (E1 ^ 2 * E5 ^ 2 * (E1 * E10)) =
      (E2 ^ 4 * E5 ^ 2 - X * E1 ^ 2 * E10 ^ 4) * (E1 * E10) := by
    calc _ = ((E1 * S1) ^ 2 * E5 ^ 2 - X * (E5 * S5) ^ 2 * E1 ^ 2) * (E1 * E10) := by ring
      _ = (E2 ^ 4 * E5 ^ 2 - X * E1 ^ 2 * E10 ^ 4) * (E1 * E10) := by rw [hpsi1, hpsi5]; ring
  have h_rhs_simp : (E2 * E5 ^ 3 * Ring.inverse (E1 * E10)) *
      (E1 ^ 2 * E5 ^ 2 * (E1 * E10)) = E1 ^ 2 * E2 * E5 ^ 5 := by
    calc _ = (E1 ^ 2 * E2 * E5 ^ 5) * (Ring.inverse (E1 * E10) * (E1 * E10)) := by ring
      _ = E1 ^ 2 * E2 * E5 ^ 5 := by rw [Ring.inverse_mul_cancel _ huE1E10, mul_one]
  rw [h_lhs_simp, h_rhs_simp] at hmul
  have h14_clear : (1 + 4 * (X * E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5)) *
      (E1 ^ 4 * E10 ^ 2) = E2 ^ 2 * E5 ^ 4 := by
    rw [h14, mul_assoc, Ring.inverse_mul_cancel _ hu4, mul_one]
  have hxi_clear : (X * E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5) * (E1 ^ 3 * E5) =
      X * E2 * E10 ^ 3 := by
    calc _ = X * E2 * E10 ^ 3 * (Ring.inverse E1 * E1) ^ 3 * (Ring.inverse E5 * E5) := by ring
      _ = X * E2 * E10 ^ 3 := by
          rw [Ring.inverse_mul_cancel _ huE1, Ring.inverse_mul_cancel _ huE5,
            one_pow, mul_one, mul_one]
  refine (huDen.mul (huE1.mul (huE5.mul huE10))).mul_right_cancel ?_
  calc (1 + 5 * (X * E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5)) *
        (E1 ^ 5 * E10 * (E1 * (E5 * E10)))
      = ((1 + 4 * (X * E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5)) *
          (E1 ^ 4 * E10 ^ 2)) * (E1 ^ 2 * E5) +
          ((X * E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5) * (E1 ^ 3 * E5)) *
            (E1 ^ 3 * E10 ^ 2) := by ring
    _ = E2 * (E1 ^ 2 * E2 * E5 ^ 5 + X * E1 ^ 2 * E10 ^ 4 * (E1 * E10)) := by
        rw [h14_clear, hxi_clear]; ring
    _ = E2 * ((E2 ^ 4 * E5 ^ 2 - X * E1 ^ 2 * E10 ^ 4) * (E1 * E10) +
          X * E1 ^ 2 * E10 ^ 4 * (E1 * E10)) := by
        rw [← hmul]
    _ = (E2 ^ 5 * E5) * (E1 * (E5 * E10)) := by ring
    _ = (E2 ^ 5 * E5 * Ring.inverse (E1 ^ 5 * E10)) *
          (E1 ^ 5 * E10 * (E1 * (E5 * E10))) := by
        rw [mul_assoc (E2 ^ 5 * E5), ← mul_assoc (Ring.inverse (E1 ^ 5 * E10)),
          Ring.inverse_mul_cancel _ huDen, one_mul]

end BerndtThetaIdentitiesTwo

end Papers.arxiv_2201_01642
