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

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Rogers–Ramanujan Continued Fraction and Pentagonal Five-Dissection

This module defines the Rogers–Ramanujan continued fraction $R(X)$ and its $5$-expansion
$R(X^5)$ over any commutative ring `R`, establishes their unit and ring-homomorphism APIs, and
proves Ramanujan's $5$-dissection of Euler's pentagonal product
$$E(X) = E(X^{25}) \left(R(X^5)^{-1} - X - X^2 R(X^5)\right)$$
via Jacobi's triple product identity and quadratic bijections.

## Main declarations

* `rogersRamanujan`, `rogersRamanujan_def`, `rogersRamanujanFive`, `rogersRamanujanFive_def`,
  `isUnit_rogersRamanujan`, `isUnit_rogersRamanujanFive`, `constantCoeff_rogersRamanujan`,
  `constantCoeff_rogersRamanujanFive`, `map_rogersRamanujan`, `map_rogersRamanujanFive`,
  `expand_five_rogersRamanujan`, `expand_ringInverse_rogersRamanujan`.
* `pentagonalSeries_eq_expand_twentyFive_mul`,
  `pentagonalSeries_mul_ringInverse_expand_twentyFive`: Ramanujan's $5$-dissection
  $E(X) = E(X^{25}) (R(X^5)^{-1} - X - X^2 R(X^5))$ over any commutative ring `R`.

## Source correspondence

Supports Section 2 (`\eqref{Mod-eq-CH}`, `\eqref{ini-val-alpha-1}`–`\eqref{ini-val-beta-5}`,
lines 243–320) and Section 5 (`\eqref{mod-simp}`, `\eqref{mod-simp-2}`, lines 608–638) of
Dazhao Tang, *A conjecture of Baruah and Begum on the smallest parts function of restricted
overpartitions*, `arXiv:2201.01642v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Rogers–Ramanujan Continued Fraction and Jacobi Triple Product Factors -/

section RogersRamanujan

variable (R : Type*) [CommRing R]

/-- The Rogers–Ramanujan continued fraction
$R(X) = (X; X^5)_\infty (X^4; X^5)_\infty ((X^2; X^5)_\infty (X^3; X^5)_\infty)^{-1}$
in `R⟦X⟧`. -/
noncomputable def rogersRamanujan : R⟦X⟧ :=
  let : TopologicalSpace R := ⊥
  (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
    Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))))

/-- Definitional unfolding of `rogersRamanujan`. -/
theorem rogersRamanujan_def :
    rogersRamanujan R =
      let : TopologicalSpace R := ⊥
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
        Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3)))) := rfl

/-- The $5$-expanded Rogers–Ramanujan continued fraction $R(X^5)$ in `R⟦X⟧`. -/
noncomputable def rogersRamanujanFive : R⟦X⟧ :=
  expand 5 (NeZero.ne 5) (rogersRamanujan R)

/-- Definitional unfolding of `rogersRamanujanFive`. -/
theorem rogersRamanujanFive_def :
    rogersRamanujanFive R = expand 5 (NeZero.ne 5) (rogersRamanujan R) := rfl

private lemma dvd_one_sub_X_pow_five_add {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (5 * n + r)) - 1 :=
  ⟨d + 1, fun n hn ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩

private lemma isUnit_tprod_five_add {r : ℕ} (hr : 1 ≤ r) :
    let : TopologicalSpace R := ⊥
    IsUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + r))) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h1 : ∀ n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + r)) = 1 - X ^ r * (X ^ 5) ^ n := fun n ↦ by
    rw [← pow_mul, ← pow_add, add_comm r (5 * n)]
  simp_rw [h1]
  exact isUnit_tprod_one_sub_mul_pow (by simp [show r ≠ 0 by omega]) (by simp)

/-- `rogersRamanujan R` is a unit in `R⟦X⟧`. -/
theorem isUnit_rogersRamanujan : IsUnit (rogersRamanujan R) := by
  let : TopologicalSpace R := ⊥
  rw [rogersRamanujan_def]
  exact ((isUnit_tprod_five_add R (by decide)).mul (isUnit_tprod_five_add R (by decide))).mul
    (isUnit_ringInverse.mpr
      ((isUnit_tprod_five_add R (by decide)).mul (isUnit_tprod_five_add R (by decide))))

/-- `rogersRamanujanFive R` is a unit in `R⟦X⟧`. -/
theorem isUnit_rogersRamanujanFive : IsUnit (rogersRamanujanFive R) :=
  (expand 5 (NeZero.ne 5)).isUnit_map (isUnit_rogersRamanujan R)

/-- Constant coefficient of `rogersRamanujan R` is `1`. -/
@[simp] theorem constantCoeff_rogersRamanujan : constantCoeff (rogersRamanujan R) = 1 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hcc : ∀ r : ℕ, 1 ≤ r →
      constantCoeff (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + r))) = 1 := fun r hr ↦ by
    have h1 : ∀ n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + r)) = 1 - X ^ r * (X ^ 5) ^ n := fun n ↦ by
      rw [← pow_mul, ← pow_add, add_comm r (5 * n)]
    have hcc5 : constantCoeff ((X : R⟦X⟧) ^ 5) = 0 := by simp
    simp_rw [h1, constantCoeff_tprod_one_sub_mul_pow _ hcc5]
    simp [show r ≠ 0 by omega]
  have hden : IsUnit ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) :=
    (isUnit_tprod_five_add R (by decide)).mul (isUnit_tprod_five_add R (by decide))
  have hinv : constantCoeff (Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3)))) = 1 := by
    have h1 := congrArg constantCoeff (Ring.mul_inverse_cancel _ hden)
    rw [map_mul, map_mul, hcc 2 (by decide), hcc 3 (by decide), one_mul, one_mul, map_one] at h1
    exact h1
  rw [rogersRamanujan_def, map_mul, map_mul, hcc 1 (by decide), hcc 4 (by decide), hinv,
    one_mul, one_mul]

/-- Constant coefficient of `rogersRamanujanFive R` is `1`. -/
@[simp] theorem constantCoeff_rogersRamanujanFive : constantCoeff (rogersRamanujanFive R) = 1 := by
  rw [rogersRamanujanFive_def, constantCoeff_expand, constantCoeff_rogersRamanujan]

/-- Ring-homomorphism compatibility of `rogersRamanujan`. -/
theorem map_rogersRamanujan {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (rogersRamanujan R) = rogersRamanujan S := by
  let : TopologicalSpace R := ⊥; let : TopologicalSpace S := ⊥
  have : DiscreteTopology R := ⟨rfl⟩; have : DiscreteTopology S := ⟨rfl⟩
  have hcont : Continuous (map φ : R⟦X⟧ → S⟦X⟧) := by
    refine continuous_iff_continuousAt.mpr fun f ↦
      (WithPiTopology.tendsto_iff_coeff_tendsto S (fun y : R⟦X⟧ ↦ map φ y) (nhds f)
        (map φ f)).mpr fun d ↦ ?_
    have hfun : (fun y : R⟦X⟧ ↦ coeff d (map φ y)) = φ ∘ coeff d := by ext y; simp
    rw [hfun]
    exact continuous_of_discreteTopology.continuousAt.comp
      (WithPiTopology.continuous_coeff R d).continuousAt
  have hprod : ∀ r : ℕ, 1 ≤ r →
      map φ (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + r))) =
        ∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (5 * n + r)) := fun r hr ↦ by
    have hp0 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      (g := fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (5 * n + r)) (fun d ↦ Finset.range (d + 1))
      fun d n hn ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hn); omega))
    rw [hp0.tprod_eq, ← (hp0.map (map φ) hcont).tprod_eq]; congr 1; funext n; simp
  have hdenR : IsUnit ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) :=
    (isUnit_tprod_five_add R (by decide)).mul (isUnit_tprod_five_add R (by decide))
  have hdenS : IsUnit ((∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (5 * n + 2))) *
      ∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (5 * n + 3))) :=
    (isUnit_tprod_five_add S (by decide)).mul (isUnit_tprod_five_add S (by decide))
  have hinv : map φ (Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3)))) =
      Ring.inverse ((∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (5 * n + 2))) *
        ∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (5 * n + 3))) := by
    refine hdenS.mul_left_cancel ?_
    have h1 := congrArg (map φ) (Ring.mul_inverse_cancel _ hdenR)
    rw [map_mul, map_mul, hprod 2 (by decide), hprod 3 (by decide), map_one] at h1
    rwa [Ring.mul_inverse_cancel _ hdenS]
  rw [rogersRamanujan_def, rogersRamanujan_def, map_mul, map_mul, hinv,
    hprod 1 (by decide), hprod 4 (by decide)]

/-- Ring-homomorphism compatibility of `rogersRamanujanFive`. -/
theorem map_rogersRamanujanFive {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (rogersRamanujanFive R) = rogersRamanujanFive S := by
  ext n; rw [coeff_map, rogersRamanujanFive_def, rogersRamanujanFive_def]
  by_cases h5 : 5 ∣ n
  · obtain ⟨k, rfl⟩ := h5; rw [coeff_expand_mul, coeff_expand_mul, ← coeff_map, map_rogersRamanujan]
  · rw [coeff_expand_of_not_dvd _ _ _ h5, coeff_expand_of_not_dvd _ _ _ h5, map_zero]

/-- `expand 5` of `rogersRamanujan R` is `rogersRamanujanFive R`. -/
@[simp] theorem expand_five_rogersRamanujan :
    expand 5 (NeZero.ne 5) (rogersRamanujan R) = rogersRamanujanFive R := rfl

/-- `expand 5` commutes with `Ring.inverse` on `rogersRamanujan R`. -/
@[simp] theorem expand_ringInverse_rogersRamanujan :
    expand 5 (NeZero.ne 5) (Ring.inverse (rogersRamanujan R)) =
      Ring.inverse (rogersRamanujanFive R) := by
  refine (isUnit_rogersRamanujanFive R).mul_left_cancel ?_
  have h := congrArg (expand 5 (NeZero.ne 5))
    (Ring.mul_inverse_cancel (rogersRamanujan R) (isUnit_rogersRamanujan R))
  rw [map_mul, map_one, expand_five_rogersRamanujan] at h
  rwa [Ring.mul_inverse_cancel _ (isUnit_rogersRamanujanFive R)]

end RogersRamanujan

/-! ### Part 2: Jacobi Triple Product and Ramanujan's Five-Dissection of $E(X)$ -/

section PentagonalFiveDissection

private noncomputable def jacobiProd1 : ℤ⟦X⟧ :=
  let : TopologicalSpace ℤ := ⊥
  (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))) * expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)

private noncomputable def jacobiProd2 : ℤ⟦X⟧ :=
  let : TopologicalSpace ℤ := ⊥
  (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))) * expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)

private lemma rogersRamanujan_mul_jacobiProd2 :
    rogersRamanujan ℤ * jacobiProd2 = jacobiProd1 := by
  let : TopologicalSpace ℤ := ⊥
  have hunit : IsUnit ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3)))) :=
    (isUnit_tprod_five_add ℤ (by decide)).mul (isUnit_tprod_five_add ℤ (by decide))
  rw [rogersRamanujan_def, jacobiProd2, jacobiProd1, mul_assoc _ (Ring.inverse _),
    ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hunit, one_mul]

private def jacobiExp (c : ℕ) (k : ℤ) : ℕ :=
  ((5 * k ^ 2 - (5 - 2 * (c : ℤ)) * k) / 2).toNat

private lemma two_mul_natCast_jacobiExp {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (k : ℤ) :
    2 * (jacobiExp c k : ℤ) = 5 * k ^ 2 - (5 - 2 * (c : ℤ)) * k := by
  unfold jacobiExp
  have hc1' : (1 : ℤ) ≤ c := by exact_mod_cast hc1
  have hc4' : (c : ℤ) ≤ 4 := by exact_mod_cast hc4
  have heven : 2 ∣ 5 * k ^ 2 - (5 - 2 * (c : ℤ)) * k := by
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · refine ⟨10 * m ^ 2 - (5 - 2 * (c : ℤ)) * m, ?_⟩; ring
    · refine ⟨10 * m ^ 2 + 10 * m + 2 - (5 - 2 * (c : ℤ)) * m + (c : ℤ) - 2, ?_⟩; ring
  have hnonneg : 0 ≤ (5 * k ^ 2 - (5 - 2 * (c : ℤ)) * k) / 2 := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have : 0 ≤ k * (5 * k - (5 - 2 * (c : ℤ))) :=
        mul_nonneg_of_nonpos_of_nonpos hk.le (by omega)
      have : 5 * k ^ 2 - (5 - 2 * (c : ℤ)) * k = k * (5 * k - (5 - 2 * (c : ℤ))) := by ring
      omega
    · simp
    · have : 0 ≤ k * (5 * k - (5 - 2 * (c : ℤ))) :=
        mul_nonneg (by omega) (by omega)
      have : 5 * k ^ 2 - (5 - 2 * (c : ℤ)) * k = k * (5 * k - (5 - 2 * (c : ℤ))) := by ring
      omega
  have htoNat : ((5 * k ^ 2 - (5 - 2 * (c : ℤ)) * k) / 2).toNat =
      (5 * k ^ 2 - (5 - 2 * (c : ℤ)) * k) / 2 := Int.toNat_of_nonneg hnonneg
  omega

private lemma abs_le_jacobiExp_add_one {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (k : ℤ) :
    |k| ≤ (jacobiExp c k : ℤ) + 1 := by
  have h2 := two_mul_natCast_jacobiExp hc1 hc4 k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [abs_of_neg hk]; nlinarith
  · rw [abs_zero]; omega
  · rw [abs_of_pos hk]; nlinarith

private lemma jacobiExp_injective {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    Function.Injective (jacobiExp c) := fun k₁ k₂ h ↦ by
  have h1 := two_mul_natCast_jacobiExp hc1 hc4 k₁
  have h2 := two_mul_natCast_jacobiExp hc1 hc4 k₂
  have heq : (5 * k₁ ^ 2 - (5 - 2 * (c : ℤ)) * k₁) = (5 * k₂ ^ 2 - (5 - 2 * (c : ℤ)) * k₂) := by
    omega
  have hfac : (k₁ - k₂) * (5 * (k₁ + k₂) - (5 - 2 * (c : ℤ))) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hfac with hd | hs
  · omega
  · exfalso; omega

private lemma jacobiTerm_neg_X_pow {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (k : ℤ) :
    QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ c) (-(X : ℤ⟦X⟧) ^ (5 - c)) k =
      (k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ jacobiExp c k := by
  have hexp : ∀ n : ℕ, c * (n * (n + 1) / 2) + (5 - c) * (n * (n - 1) / 2) =
      jacobiExp c (n : ℤ) := fun n ↦ by
    have h2 : 2 * ((c * (n * (n + 1) / 2) + (5 - c) * (n * (n - 1) / 2) : ℕ) : ℤ) =
        2 * (jacobiExp c (n : ℤ) : ℤ) := by
      rw [two_mul_natCast_jacobiExp hc1 hc4]
      have ha : 2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have hb : 2 * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        cases n with | zero => rfl | succ m =>
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          have hdiv : 2 * ((m + 1) * (m + 1 - 1) / 2) = (m + 1) * m := by
            rw [hsub, Nat.mul_comm (m + 1) m]
            exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
          have hdiv' : 2 * (((m + 1) * (m + 1 - 1) / 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
            exact_mod_cast hdiv
          push_cast at hdiv' ⊢; linarith
      have hc' : ((5 - c : ℕ) : ℤ) = 5 - (c : ℤ) := Nat.cast_sub (by omega)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hc']
      linear_combination (c : ℤ) * ha + (5 - (c : ℤ)) * hb
    omega
  have hparity : ∀ n : ℕ, (-1 : ℤ⟦X⟧) ^ (n * (n + 1) / 2 + n * (n - 1) / 2) =
      ((n : ℤ).negOnePow : ℤ) • (1 : ℤ⟦X⟧) := fun n ↦ by
    have hsum : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
      have ha : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have hb : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        cases n with | zero => rfl | succ m =>
          rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
          exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      cases n with | zero => simp | succ m => simp at ha hb ⊢; nlinarith
    rw [hsum, Int.negOnePow_def, zsmul_eq_mul, mul_one]
    simp only [zpow_natCast]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : Even ((m + m) * (m + m)) := ⟨2 * m * m, by ring⟩
      have h2 : Even (m + m) := ⟨m, rfl⟩
      rw [h1.neg_one_pow, h2.neg_one_pow]; simp
    · have h1 : Odd ((2 * m + 1) * (2 * m + 1)) := ⟨2 * m * m + 2 * m, by ring⟩
      have h2 : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [h1.neg_one_pow, h2.neg_one_pow]; simp
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast]
    rw [neg_eq_neg_one_mul ((X : ℤ⟦X⟧) ^ c), neg_eq_neg_one_mul ((X : ℤ⟦X⟧) ^ (5 - c)),
      mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc (-1 : ℤ⟦X⟧) ^ (n * (n + 1) / 2) * X ^ (c * (n * (n + 1) / 2)) *
          ((-1 : ℤ⟦X⟧) ^ (n * (n - 1) / 2) * X ^ ((5 - c) * (n * (n - 1) / 2)))
        = ((-1 : ℤ⟦X⟧) ^ (n * (n + 1) / 2 + n * (n - 1) / 2)) *
            X ^ (c * (n * (n + 1) / 2) + (5 - c) * (n * (n - 1) / 2)) := by
          rw [pow_add, pow_add]; ring
      _ = _ := by rw [hparity n, hexp n, zsmul_eq_mul, zsmul_eq_mul]; ring
  | negSucc n =>
    have hexp_neg : c * (n * (n + 1) / 2) + (5 - c) * ((n + 1) * (n + 2) / 2) =
        jacobiExp c (Int.negSucc n) := by
      have h2 : 2 * ((c * (n * (n + 1) / 2) + (5 - c) * ((n + 1) * (n + 2) / 2) : ℕ) : ℤ) =
          2 * (jacobiExp c (Int.negSucc n) : ℤ) := by
        rw [two_mul_natCast_jacobiExp hc1 hc4]
        have ha : 2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
          exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
        have hb : 2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
          exact_mod_cast
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
        have hc' : ((5 - c : ℕ) : ℤ) = 5 - (c : ℤ) := Nat.cast_sub (by omega)
        have hns : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := rfl
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hc', hns]
        linear_combination (c : ℤ) * ha + (5 - (c : ℤ)) * hb
      omega
    have hpar_neg : (-1 : ℤ⟦X⟧) ^ (n * (n + 1) / 2 + (n + 1) * (n + 2) / 2) =
        ((Int.negSucc n).negOnePow : ℤ) • (1 : ℤ⟦X⟧) := by
      have hsum : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) * (n + 1) := by
        have ha : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
        have hb : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
        nlinarith
      rw [hsum, Int.negOnePow_def, zsmul_eq_mul, mul_one]
      simp only [zpow_negSucc]
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h1 : Even ((n + 1) * (n + 1)) := ⟨2 * m * m, by nlinarith⟩
        have h2 : Even (n + 1) := ⟨m, hm⟩
        rw [h1.neg_one_pow, h2.neg_one_pow]; simp
      · have h1 : Odd ((n + 1) * (n + 1)) := ⟨2 * m * m + 2 * m, by nlinarith⟩
        have h2 : Odd (n + 1) := ⟨m, hm⟩
        rw [h1.neg_one_pow, h2.neg_one_pow]; simp
    rw [QAnalogue.jacobiTerm_negSucc, neg_eq_neg_one_mul ((X : ℤ⟦X⟧) ^ c),
      neg_eq_neg_one_mul ((X : ℤ⟦X⟧) ^ (5 - c)), mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc (-1 : ℤ⟦X⟧) ^ (n * (n + 1) / 2) * X ^ (c * (n * (n + 1) / 2)) *
          ((-1 : ℤ⟦X⟧) ^ ((n + 1) * (n + 2) / 2) * X ^ ((5 - c) * ((n + 1) * (n + 2) / 2)))
        = ((-1 : ℤ⟦X⟧) ^ (n * (n + 1) / 2 + (n + 1) * (n + 2) / 2)) *
            X ^ (c * (n * (n + 1) / 2) + (5 - c) * ((n + 1) * (n + 2) / 2)) := by
          rw [pow_add, pow_add]; ring
      _ = _ := by rw [hpar_neg, hexp_neg, zsmul_eq_mul, zsmul_eq_mul]; ring

private def sparseSum (f : ℤ → ℕ) (B d : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) ((B + 1 : ℕ) : ℤ),
    if f k = d then (k.negOnePow : ℤ) else 0

private lemma sparseSum_apply_of_le {f : ℤ → ℕ} (hf_inj : Function.Injective f)
    (hf_bound : ∀ m, |m| ≤ (f m : ℤ) + 1) {B : ℕ} (k : ℤ) (hk : f k ≤ B) :
    sparseSum f B (f k) = (k.negOnePow : ℤ) := by
  unfold sparseSum; rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hmk; simp [mt (fun h ↦ hf_inj h) hmk]
  · intro hk_mem; have hb := abs_le.mp (hf_bound k)
    exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hk_mem

private lemma sparseSum_eq_zero {f : ℤ → ℕ} {B d : ℕ} (h : ∀ k, f k ≠ d) :
    sparseSum f B d = 0 := by
  unfold sparseSum; exact Finset.sum_eq_zero fun k _ ↦ by simp [h k]

private lemma coeff_jacobiProd_eq_sparseSum {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (B d : ℕ)
    (hd : d ≤ B) :
    let : TopologicalSpace ℤ := ⊥
    coeff d ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + c))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + (5 - c)))) *
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) = sparseSum (jacobiExp c) B d := by
  let : TopologicalSpace ℤ := ⊥
  have ha : constantCoeff (-(X : ℤ⟦X⟧) ^ c) = 0 := by simp [show c ≠ 0 by omega]
  have hb : constantCoeff (-(X : ℤ⟦X⟧) ^ (5 - c)) = 0 := by simp [show 5 - c ≠ 0 by omega]
  have hab : (-(X : ℤ⟦X⟧) ^ c) * (-(X : ℤ⟦X⟧) ^ (5 - c)) = X ^ 5 := by
    rw [neg_mul_neg, ← pow_add]; congr 1; omega
  have hjtp := jacobi_triple_product ha hb
  rw [hab] at hjtp
  have hp0 : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 5) ^ (n + 1))) =
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) := by
    rw [expand_pentagonalSeries_eq_tprod (NeZero.ne 5)]; congr 1; funext n; rw [← pow_mul]
  have hp1 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ c) * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + c)) := by
    congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm c]
  have hp2 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ (5 - c)) * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + (5 - c))) := by
    congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm (5 - c)]
  rw [hp0, hp1, hp2] at hjtp
  have hreord : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + c))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + (5 - c)))) *
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) =
      ∑' k : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ c) (-(X : ℤ⟦X⟧) ^ (5 - c)) k := by
    rw [← hjtp]; ring
  dsimp only; rw [hreord, coeff_tsum_jacobiTerm ha hb, map_sum]
  trans ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      if jacobiExp c k = d then (k.negOnePow : ℤ) else 0
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jacobiTerm_neg_X_pow hc1 hc4, map_smul, coeff_X_pow, smul_eq_mul, mul_boole]
    congr 1; exact propext eq_comm
  · unfold sparseSum
    have hle : (d : ℤ) ≤ ((B + 1 : ℕ) : ℤ) := Nat.cast_le.mpr (Nat.le_succ_of_le hd)
    refine Finset.sum_subset (f := fun k : ℤ ↦ if jacobiExp c k = d then (k.negOnePow : ℤ) else 0)
      (Finset.Icc_subset_Icc (Int.neg_le_neg hle) hle) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot
    have hgt : d < jacobiExp c k := by
      have h2 := two_mul_natCast_jacobiExp hc1 hc4 k
      rcases lt_or_ge k (-(d : ℤ)) with hklt | hkge
      · nlinarith
      · have hkgt : (d : ℤ) < k := by omega
        nlinarith
    simp [Nat.ne_of_gt hgt]

private lemma coeff_jacobiProd1_eq_sparseSum (B d : ℕ) (hd : d ≤ B) :
    coeff d jacobiProd1 = sparseSum (jacobiExp 1) B d :=
  coeff_jacobiProd_eq_sparseSum (by decide) (by decide) B d hd

private lemma coeff_jacobiProd2_eq_sparseSum (B d : ℕ) (hd : d ≤ B) :
    coeff d jacobiProd2 = sparseSum (jacobiExp 2) B d :=
  coeff_jacobiProd_eq_sparseSum (by decide) (by decide) B d hd

private lemma abs_le_pentagonal (k : ℤ) : |k| ≤ (pentagonal k : ℤ) := by
  have h2 := two_mul_natCast_pentagonal k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [abs_of_neg hk]; nlinarith
  · rw [abs_zero]; omega
  · rw [abs_of_pos hk]; nlinarith

private lemma pentagonal_mod_five_eq (n : ℤ) :
    (pentagonal n : ℤ) % 5 =
      if n % 5 = 0 ∨ n % 5 = 2 then 0 else if n % 5 = 1 then 1 else 2 := by
  set P : ℤ := (pentagonal n : ℤ)
  have h2 : 2 * P = n * (3 * n - 1) := two_mul_natCast_pentagonal n
  obtain ⟨q, r, hdiv, hr0, hr5⟩ : ∃ q r : ℤ, n = 5 * q + r ∧ 0 ≤ r ∧ r < 5 :=
    ⟨n / 5, n % 5, by omega, by omega, by omega⟩
  have hring : (5 * q + r) * (3 * (5 * q + r) - 1) =
      5 * (15 * q ^ 2 + 6 * q * r - q) + r * (3 * r - 1) := by ring
  rw [hdiv, hring] at h2
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega

private lemma pentagonal_one_sub_five_mul (k : ℤ) :
    pentagonal (1 - 5 * k) = 25 * pentagonal k + 1 := by
  suffices h : 2 * (pentagonal (1 - 5 * k) : ℤ) = 2 * ((25 * pentagonal k + 1 : ℕ) : ℤ) by omega
  push_cast
  linear_combination two_mul_natCast_pentagonal (1 - 5 * k) - 25 * two_mul_natCast_pentagonal k

private lemma negOnePow_five_mul_add (k r : ℤ) :
    ((5 * k + r).negOnePow : ℤ) = (k.negOnePow : ℤ) * (r.negOnePow : ℤ) := by
  have hsplit : 5 * k + r = 4 * k + (k + r) := by ring
  rw [hsplit, Int.negOnePow_add, Units.val_mul, Int.negOnePow_even _ ⟨2 * k, by ring⟩,
    Units.val_one, one_mul, Int.negOnePow_add, Units.val_mul]

private lemma dissect_five_one_pentagonalSeries :
    dissect 5 1 (pentagonalSeries ℤ) = -expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) := by
  ext d; rw [coeff_dissect, map_neg]
  have hfrom : ∀ n : ℤ, pentagonal n = 5 * d + 1 → ∃ k : ℤ, 5 * pentagonal k = d := fun n hn ↦ by
    have := pentagonal_mod_five_eq n; have hn1 : n % 5 = 1 := by omega
    refine ⟨-(n / 5), ?_⟩
    have hnk : n = 1 - 5 * -(n / 5) := by omega
    rw [hnk, pentagonal_one_sub_five_mul] at hn; omega
  by_cases h5 : 5 ∣ d
  · rcases h5 with ⟨j, rfl⟩
    rw [coeff_expand_mul]
    by_cases hj : j ∈ Set.range pentagonal
    · rcases hj with ⟨k, rfl⟩
      rw [show 5 * (5 * pentagonal k) + 1 = pentagonal (1 - 5 * k) by
        rw [pentagonal_one_sub_five_mul]; ring,
        coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]
      have hsign := negOnePow_five_mul_add (-k) 1
      rwa [show 5 * (-k) + 1 = 1 - 5 * k by ring, Int.negOnePow_neg, Int.negOnePow_one,
        Units.val_neg, Units.val_one, mul_neg, mul_one] at hsign
    · rw [coeff_pentagonalSeries_eq_zero ℤ hj, neg_zero, coeff_pentagonalSeries_eq_zero ℤ]
      rintro ⟨n, hn⟩; rcases hfrom n hn with ⟨k, hk⟩; exact hj ⟨k, by omega⟩
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5, neg_zero, coeff_pentagonalSeries_eq_zero ℤ]
    rintro ⟨n, hn⟩; rcases hfrom n hn with ⟨k, hk⟩; exact h5 ⟨pentagonal k, hk.symm⟩

private lemma dissect_five_three_pentagonalSeries : dissect 5 3 (pentagonalSeries ℤ) = 0 := by
  ext d; rw [coeff_dissect, map_zero, coeff_pentagonalSeries_eq_zero ℤ]
  rintro ⟨n, hn⟩; have := pentagonal_mod_five_eq n; omega

private lemma dissect_five_four_pentagonalSeries : dissect 5 4 (pentagonalSeries ℤ) = 0 := by
  ext d; rw [coeff_dissect, map_zero, coeff_pentagonalSeries_eq_zero ℤ]
  rintro ⟨n, hn⟩; have := pentagonal_mod_five_eq n; omega

private def pentDiv5 (r k : ℤ) : ℕ := pentagonal (5 * k + r) / 5
private def pentExpFive (u : ℤ) : ℕ := 5 * pentagonal u

private lemma five_mul_pentDiv5_zero {r : ℤ} (hr : r = 0 ∨ r = 2) (k : ℤ) :
    5 * pentDiv5 r k = pentagonal (5 * k + r) := by
  have h := pentagonal_mod_five_eq (5 * k + r); unfold pentDiv5; rcases hr with rfl | rfl <;> omega

private lemma five_mul_pentDiv5_two {r : ℤ} (hr : r = 3 ∨ r = 4) (k : ℤ) :
    5 * pentDiv5 r k + 2 = pentagonal (5 * k + r) := by
  have h := pentagonal_mod_five_eq (5 * k + r); unfold pentDiv5; rcases hr with rfl | rfl <;> omega

private lemma ten_mul_natCast_pentDiv5_zero {r : ℤ} (hr : r = 0 ∨ r = 2) (k : ℤ) :
    10 * (pentDiv5 r k : ℤ) = (5 * k + r) * (3 * (5 * k + r) - 1) := by
  have h5 : 5 * (pentDiv5 r k : ℤ) = (pentagonal (5 * k + r) : ℤ) := by
    exact_mod_cast five_mul_pentDiv5_zero hr k
  linear_combination 2 * h5 + two_mul_natCast_pentagonal (5 * k + r)

private lemma ten_mul_natCast_pentDiv5_two {r : ℤ} (hr : r = 3 ∨ r = 4) (k : ℤ) :
    10 * (pentDiv5 r k : ℤ) = (5 * k + r) * (3 * (5 * k + r) - 1) - 4 := by
  have h5 : 5 * (pentDiv5 r k : ℤ) + 2 = (pentagonal (5 * k + r) : ℤ) := by
    exact_mod_cast five_mul_pentDiv5_two hr k
  linear_combination 2 * h5 + two_mul_natCast_pentagonal (5 * k + r)

private lemma ten_mul_natCast_pentExpFive (u : ℤ) :
    10 * (pentExpFive u : ℤ) = 25 * u * (3 * u - 1) := by
  unfold pentExpFive; push_cast; linear_combination 25 * two_mul_natCast_pentagonal u

private lemma ten_mul_natCast_jacobiExp {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (m : ℤ) :
    10 * (jacobiExp c m : ℤ) = 5 * (5 * m ^ 2 - (5 - 2 * (c : ℤ)) * m) := by
  linear_combination 5 * two_mul_natCast_jacobiExp hc1 hc4 m

private lemma abs_le_pentDiv5_add_one {r : ℤ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4) (k : ℤ) :
    |k| ≤ (pentDiv5 r k : ℤ) + 1 := by
  have h := abs_le.mp (abs_le_pentagonal (5 * k + r)); unfold pentDiv5; rw [abs_le]; omega

private lemma abs_le_pentExpFive_add_one (u : ℤ) : |u| ≤ (pentExpFive u : ℤ) + 1 := by
  have h := abs_le.mp (abs_le_pentagonal u); unfold pentExpFive; rw [abs_le]; omega

private lemma pentDiv5_injective_zero {r : ℤ} (hr : r = 0 ∨ r = 2) :
    Function.Injective (pentDiv5 r) := fun k₁ k₂ h ↦ by
  have h1 := five_mul_pentDiv5_zero hr k₁; have h2 := five_mul_pentDiv5_zero hr k₂
  have := pentagonal_injective (by omega : pentagonal (5 * k₁ + r) = pentagonal (5 * k₂ + r)); omega

private lemma pentDiv5_injective_two {r : ℤ} (hr : r = 3 ∨ r = 4) :
    Function.Injective (pentDiv5 r) := fun k₁ k₂ h ↦ by
  have h1 := five_mul_pentDiv5_two hr k₁; have h2 := five_mul_pentDiv5_two hr k₂
  have := pentagonal_injective (by omega : pentagonal (5 * k₁ + r) = pentagonal (5 * k₂ + r)); omega

private lemma pentExpFive_injective : Function.Injective pentExpFive := fun u₁ u₂ h ↦ by
  unfold pentExpFive at h; exact pentagonal_injective (by omega)

private lemma coeff_expand_five_pentagonalSeries_eq_sparseSum (B d : ℕ) (hd : d ≤ B) :
    coeff d (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) = sparseSum pentExpFive B d := by
  by_cases hrange : ∃ u, pentExpFive u = d
  · rcases hrange with ⟨u, rfl⟩
    rw [sparseSum_apply_of_le pentExpFive_injective abs_le_pentExpFive_add_one u hd]
    unfold pentExpFive; rw [coeff_expand_mul, coeff_pentagonalSeries_pentagonal, Int.cast_id]
  · rw [sparseSum_eq_zero fun u hu ↦ hrange ⟨u, hu⟩]
    by_cases h5 : 5 ∣ d
    · rcases h5 with ⟨j, rfl⟩
      rw [coeff_expand_mul, coeff_pentagonalSeries_eq_zero ℤ]
      rintro ⟨u, rfl⟩; exact hrange ⟨u, rfl⟩
    · exact coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5

private lemma coeff_dissect_five_zero_pentagonalSeries_eq_sparseSum (B d : ℕ) (hd : d ≤ B) :
    coeff d (dissect 5 0 (pentagonalSeries ℤ)) =
      sparseSum (pentDiv5 0) B d + sparseSum (pentDiv5 2) B d := by
  rw [coeff_dissect, add_zero]
  by_cases hrange : 5 * d ∈ Set.range pentagonal
  · rcases hrange with ⟨n, hn⟩
    have hmod := pentagonal_mod_five_eq n; have hr : n % 5 = 0 ∨ n % 5 = 2 := by omega
    obtain ⟨k, hk⟩ : ∃ k, n = 5 * k + n % 5 := ⟨n / 5, by omega⟩
    rw [← hn, coeff_pentagonalSeries_pentagonal, Int.cast_id]
    rcases hr with hr0 | hr2
    · rw [hr0] at hk; subst hk
      have h5 := five_mul_pentDiv5_zero (r := 0) (by decide) k
      have hd_eq : pentDiv5 0 k = d := by omega
      subst hd_eq
      rw [sparseSum_apply_of_le (pentDiv5_injective_zero (by decide))
          (abs_le_pentDiv5_add_one (by decide) (by decide)) k hd,
        sparseSum_eq_zero fun m h ↦ by
          have := five_mul_pentDiv5_zero (r := 2) (by decide) m
          have := pentagonal_injective
            (by omega : pentagonal (5 * m + 2) = pentagonal (5 * k + 0))
          omega,
        add_zero, show (5 * k : ℤ) = 5 * k + 0 by ring, negOnePow_five_mul_add]; simp
    · rw [hr2] at hk; subst hk
      have h5 := five_mul_pentDiv5_zero (r := 2) (by decide) k
      have hd_eq : pentDiv5 2 k = d := by omega
      subst hd_eq
      rw [add_comm, sparseSum_apply_of_le (pentDiv5_injective_zero (by decide))
          (abs_le_pentDiv5_add_one (by decide) (by decide)) k hd,
        sparseSum_eq_zero fun m h ↦ by
          have := five_mul_pentDiv5_zero (r := 0) (by decide) m
          have := pentagonal_injective
            (by omega : pentagonal (5 * m + 0) = pentagonal (5 * k + 2))
          omega,
        zero_add, show (2 + 5 * k : ℤ) = 5 * k + 2 by ring, negOnePow_five_mul_add]
      have h2 : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
      simp [h2]
  · rw [coeff_pentagonalSeries_eq_zero ℤ hrange, sparseSum_eq_zero, sparseSum_eq_zero, add_zero]
    · intro k _; have := five_mul_pentDiv5_zero (r := 2) (by decide) k
      exact hrange ⟨5 * k + 2, by omega⟩
    · intro k _; have := five_mul_pentDiv5_zero (r := 0) (by decide) k
      exact hrange ⟨5 * k + 0, by omega⟩

private lemma coeff_neg_dissect_five_two_pentagonalSeries_eq_sparseSum (B d : ℕ) (hd : d ≤ B) :
    coeff d (-dissect 5 2 (pentagonalSeries ℤ)) =
      sparseSum (pentDiv5 3) B d - sparseSum (pentDiv5 4) B d := by
  rw [map_neg, coeff_dissect]
  by_cases hrange : 5 * d + 2 ∈ Set.range pentagonal
  · rcases hrange with ⟨n, hn⟩
    have hmod := pentagonal_mod_five_eq n; have hr : n % 5 = 3 ∨ n % 5 = 4 := by omega
    obtain ⟨k, hk⟩ : ∃ k, n = 5 * k + n % 5 := ⟨n / 5, by omega⟩
    rw [← hn, coeff_pentagonalSeries_pentagonal, Int.cast_id]
    rcases hr with hr3 | hr4
    · rw [hr3] at hk; subst hk
      have h5 := five_mul_pentDiv5_two (r := 3) (by decide) k
      have hd_eq : pentDiv5 3 k = d := by omega
      subst hd_eq
      rw [sparseSum_apply_of_le (pentDiv5_injective_two (by decide))
          (abs_le_pentDiv5_add_one (by decide) (by decide)) k hd,
        sparseSum_eq_zero fun m h ↦ by
          have := five_mul_pentDiv5_two (r := 4) (by decide) m
          have := pentagonal_injective
            (by omega : pentagonal (5 * m + 4) = pentagonal (5 * k + 3))
          omega,
        sub_zero, negOnePow_five_mul_add]
      have h3 : ((3 : ℤ).negOnePow : ℤ) = -1 := by decide
      simp [h3]
    · rw [hr4] at hk; subst hk
      have h5 := five_mul_pentDiv5_two (r := 4) (by decide) k
      have hd_eq : pentDiv5 4 k = d := by omega
      subst hd_eq
      rw [sparseSum_apply_of_le (pentDiv5_injective_two (by decide))
          (abs_le_pentDiv5_add_one (by decide) (by decide)) k hd,
        sparseSum_eq_zero fun m h ↦ by
          have := five_mul_pentDiv5_two (r := 3) (by decide) m
          have := pentagonal_injective
            (by omega : pentagonal (5 * m + 3) = pentagonal (5 * k + 4))
          omega,
        zero_sub, negOnePow_five_mul_add]
      have h4 : ((4 : ℤ).negOnePow : ℤ) = 1 := by decide
      simp [h4]
  · rw [coeff_pentagonalSeries_eq_zero ℤ hrange, neg_zero, sparseSum_eq_zero, sparseSum_eq_zero,
      sub_zero]
    · intro k _; have := five_mul_pentDiv5_two (r := 4) (by decide) k
      exact hrange ⟨5 * k + 4, by omega⟩
    · intro k _; have := five_mul_pentDiv5_two (r := 3) (by decide) k
      exact hrange ⟨5 * k + 3, by omega⟩

private def quadCount (f g : ℤ → ℕ) (n : ℕ) (r : ℤ) : ℕ :=
  ((Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)).filter
    fun x ↦ f x.1 + g x.2 = n ∧ (x.1 + x.2) % 2 = r).card

private lemma sum_antidiagonal_sparseSum_mul_sparseSum (f g : ℤ → ℕ) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, sparseSum f n p.1 * sparseSum g n p.2) =
      (quadCount f g n 0 : ℤ) - (quadCount f g n 1 : ℤ) := by
  set I := Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
  have hprod : (∑ p ∈ Finset.antidiagonal n, sparseSum f n p.1 * sparseSum g n p.2) =
      ∑ x ∈ I ×ˢ I,
        if f x.1 + g x.2 = n then (x.1.negOnePow : ℤ) * (x.2.negOnePow : ℤ) else 0 := by
    have hexp : (∑ p ∈ Finset.antidiagonal n, sparseSum f n p.1 * sparseSum g n p.2) =
        ∑ p ∈ Finset.antidiagonal n, ∑ x ∈ I ×ˢ I,
          (if f x.1 = p.1 then (x.1.negOnePow : ℤ) else 0) *
            if g x.2 = p.2 then (x.2.negOnePow : ℤ) else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by
        unfold sparseSum; rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : f x.1 + g x.2 = n
    · simp only [h, ↓reduceIte]; rw [Finset.sum_eq_single (f x.1, g x.2)]
      · simp
      · intro p _ hp; by_cases h1 : f x.1 = p.1
        · simp [h1, show g x.2 ≠ p.2 from fun h2 ↦ hp (Prod.ext h1.symm h2.symm)]
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_antidiagonal.mpr h) hm
    · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rcases (show f x.1 ≠ p.1 ∨ g x.2 ≠ p.2 by omega) with hne | hne <;> simp [hne]
  rw [hprod]; unfold quadCount
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsign : (x.1.negOnePow : ℤ) * (x.2.negOnePow : ℤ) =
      if (x.1 + x.2) % 2 = 0 then 1 else -1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add]; split_ifs with h
    · rw [Int.negOnePow_even _ ⟨(x.1 + x.2) / 2, by omega⟩, Units.val_one]
    · rw [Int.negOnePow_odd _ ⟨(x.1 + x.2) / 2, by omega⟩, Units.val_neg, Units.val_one]
  rw [hsign]; by_cases h1 : f x.1 + g x.2 = n
  · by_cases h2 : (x.1 + x.2) % 2 = 0
    · simp [h1, h2]
    · have h3 : (x.1 + x.2) % 2 = 1 := by omega
      simp [h1, h3]
  · simp [h1]

private lemma quadCount_eq_of_bij {f₁ g₁ f₂ g₂ : ℤ → ℕ} (n : ℕ) (r₁ r₂ : ℤ)
    (hf₁ : ∀ k, |k| ≤ (f₁ k : ℤ) + 1) (hg₁ : ∀ m, |m| ≤ (g₁ m : ℤ) + 1)
    (hf₂ : ∀ u, |u| ≤ (f₂ u : ℤ) + 1) (hg₂ : ∀ v, |v| ≤ (g₂ v : ℤ) + 1)
    (φ₁ φ₂ ψ₁ ψ₂ : ℤ → ℤ → ℤ)
    (hφ : ∀ k m, (k + m) % 2 = r₁ →
      (φ₁ k m + φ₂ k m) % 2 = r₂ ∧ ψ₁ (φ₁ k m) (φ₂ k m) = k ∧ ψ₂ (φ₁ k m) (φ₂ k m) = m)
    (hψ : ∀ u v, (u + v) % 2 = r₂ →
      (ψ₁ u v + ψ₂ u v) % 2 = r₁ ∧ φ₁ (ψ₁ u v) (ψ₂ u v) = u ∧ φ₂ (ψ₁ u v) (ψ₂ u v) = v)
    (hq : ∀ k m, (k + m) % 2 = r₁ →
      10 * (f₂ (φ₁ k m) : ℤ) + 10 * (g₂ (φ₂ k m) : ℤ) = 10 * (f₁ k : ℤ) + 10 * (g₁ m : ℤ)) :
    quadCount f₁ g₁ n r₁ = quadCount f₂ g₂ n r₂ := by
  have hmem : ∀ {f g : ℤ → ℕ} (_ : ∀ k, |k| ≤ (f k : ℤ) + 1) (_ : ∀ m, |m| ≤ (g m : ℤ) + 1)
      {x : ℤ × ℤ}, f x.1 + g x.2 = n →
      x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := fun {f g} hf hg x h ↦ by
    have h1 := abs_le.mp (hf x.1); have h2 := abs_le.mp (hg x.2)
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  unfold quadCount
  refine Finset.card_nbij' (fun x ↦ (φ₁ x.1 x.2, φ₂ x.1 x.2))
    (fun y ↦ (ψ₁ y.1 y.2, ψ₂ y.1 y.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, m⟩ hx; rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    have hkm : f₁ k + g₁ m = n := hx.2.1
    have h1 := hq k m hx.2.2; have hadd : f₂ (φ₁ k m) + g₂ (φ₂ k m) = n := by omega
    exact ⟨hmem hf₂ hg₂ hadd, hadd, (hφ k m hx.2.2).1⟩
  · rintro ⟨u, v⟩ hy; rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
    have huv : f₂ u + g₂ v = n := hy.2.1
    rcases hψ u v hy.2.2 with ⟨hpar, hu, hv⟩
    have h1 := hq (ψ₁ u v) (ψ₂ u v) hpar; rw [hu, hv] at h1
    have hadd : f₁ (ψ₁ u v) + g₁ (ψ₂ u v) = n := by omega
    exact ⟨hmem hf₁ hg₁ hadd, hadd, hpar⟩
  · rintro ⟨k, m⟩ hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
    rcases (hφ k m hx.2.2).2 with ⟨h1, h2⟩; exact Prod.ext h1 h2
  · rintro ⟨u, v⟩ hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
    rcases (hψ u v hy.2.2).2 with ⟨h1, h2⟩; exact Prod.ext h1 h2

private lemma decimate_five_zero_pentagonalSeries_mul_jacobiProd1 :
    dissect 5 0 (pentagonalSeries ℤ) * jacobiProd1 =
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * jacobiProd2 := by
  ext n
  have hL : coeff n (dissect 5 0 (pentagonalSeries ℤ) * jacobiProd1) =
      (∑ p ∈ Finset.antidiagonal n,
        sparseSum (pentDiv5 0) n p.1 * sparseSum (jacobiExp 1) n p.2) +
        ∑ p ∈ Finset.antidiagonal n,
          sparseSum (pentDiv5 2) n p.1 * sparseSum (jacobiExp 1) n p.2 := by
    rw [coeff_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_dissect_five_zero_pentagonalSeries_eq_sparseSum n p.1 (by omega),
      coeff_jacobiProd1_eq_sparseSum n p.2 (by omega), add_mul]
  have hR : coeff n (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * jacobiProd2) =
      ∑ p ∈ Finset.antidiagonal n, sparseSum pentExpFive n p.1 * sparseSum (jacobiExp 2) n p.2 := by
    rw [coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_expand_five_pentagonalSeries_eq_sparseSum n p.1 (by omega),
      coeff_jacobiProd2_eq_sparseSum n p.2 (by omega)]
  have hq1 : quadCount (pentDiv5 0) (jacobiExp 1) n 0 =
      quadCount pentExpFive (jacobiExp 2) n 0 :=
    quadCount_eq_of_bij n 0 0 (abs_le_pentDiv5_add_one (by decide) (by decide))
      (abs_le_jacobiExp_add_one (by decide) (by decide)) abs_le_pentExpFive_add_one
      (abs_le_jacobiExp_add_one (by decide) (by decide))
      (fun k m ↦ (k + m) / 2) (fun k m ↦ (m - 3 * k) / 2)
      (fun u v ↦ (u - v) / 2) (fun u v ↦ (3 * u + v) / 2)
      (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
      fun k m h ↦ by
        set t := (k + m) / 2
        rw [ten_mul_natCast_pentExpFive, ten_mul_natCast_jacobiExp (by decide) (by decide),
          ten_mul_natCast_pentDiv5_zero (by decide),
          ten_mul_natCast_jacobiExp (by decide) (by decide),
          show (m - 3 * k) / 2 = t - 2 * k by omega, show m = 2 * t - k by omega]
        norm_num; ring
  have hq2 : quadCount (pentDiv5 2) (jacobiExp 1) n 1 =
      quadCount pentExpFive (jacobiExp 2) n 1 :=
    quadCount_eq_of_bij n 1 1 (abs_le_pentDiv5_add_one (by decide) (by decide))
      (abs_le_jacobiExp_add_one (by decide) (by decide)) abs_le_pentExpFive_add_one
      (abs_le_jacobiExp_add_one (by decide) (by decide))
      (fun k m ↦ (k - m + 1) / 2) (fun k m ↦ (3 * k + m + 1) / 2)
      (fun u v ↦ (u + v - 1) / 2) (fun u v ↦ (v - 3 * u + 1) / 2)
      (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
      fun k m h ↦ by
        set t := (k + m) / 2
        rw [ten_mul_natCast_pentExpFive, ten_mul_natCast_jacobiExp (by decide) (by decide),
          ten_mul_natCast_pentDiv5_zero (by decide),
          ten_mul_natCast_jacobiExp (by decide) (by decide),
          show (k - m + 1) / 2 = k - t by omega, show (3 * k + m + 1) / 2 = k + t + 1 by omega,
          show m = 2 * t + 1 - k by omega]
        norm_num; ring
  have hq3 : quadCount (pentDiv5 0) (jacobiExp 1) n 1 =
      quadCount (pentDiv5 2) (jacobiExp 1) n 0 :=
    quadCount_eq_of_bij n 1 0 (abs_le_pentDiv5_add_one (by decide) (by decide))
      (abs_le_jacobiExp_add_one (by decide) (by decide))
      (abs_le_pentDiv5_add_one (by decide) (by decide))
      (abs_le_jacobiExp_add_one (by decide) (by decide))
      (fun k m ↦ (m - k - 1) / 2) (fun k m ↦ (-3 * k - m + 1) / 2)
      (fun u v ↦ (-u - v) / 2) (fun u v ↦ (3 * u - v + 2) / 2)
      (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
      fun k m h ↦ by
        set t := (k + m) / 2
        rw [ten_mul_natCast_pentDiv5_zero (by decide),
          ten_mul_natCast_jacobiExp (by decide) (by decide),
          ten_mul_natCast_pentDiv5_zero (by decide),
          ten_mul_natCast_jacobiExp (by decide) (by decide),
          show (m - k - 1) / 2 = t - k by omega, show (-3 * k - m + 1) / 2 = -k - t by omega,
          show m = 2 * t + 1 - k by omega]
        norm_num; ring
  rw [hL, hR, sum_antidiagonal_sparseSum_mul_sparseSum, sum_antidiagonal_sparseSum_mul_sparseSum,
    sum_antidiagonal_sparseSum_mul_sparseSum, hq1, hq2, hq3]; ring

private lemma neg_dissect_five_two_pentagonalSeries_mul_jacobiProd2 :
    (-dissect 5 2 (pentagonalSeries ℤ)) * jacobiProd2 =
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * jacobiProd1 := by
  ext n
  have hL : coeff n ((-dissect 5 2 (pentagonalSeries ℤ)) * jacobiProd2) =
      (∑ p ∈ Finset.antidiagonal n,
        sparseSum (pentDiv5 3) n p.1 * sparseSum (jacobiExp 2) n p.2) -
        ∑ p ∈ Finset.antidiagonal n,
          sparseSum (pentDiv5 4) n p.1 * sparseSum (jacobiExp 2) n p.2 := by
    rw [coeff_mul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_neg_dissect_five_two_pentagonalSeries_eq_sparseSum n p.1 (by omega),
      coeff_jacobiProd2_eq_sparseSum n p.2 (by omega), sub_mul]
  have hR : coeff n (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * jacobiProd1) =
      ∑ p ∈ Finset.antidiagonal n, sparseSum pentExpFive n p.1 * sparseSum (jacobiExp 1) n p.2 := by
    rw [coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_expand_five_pentagonalSeries_eq_sparseSum n p.1 (by omega),
      coeff_jacobiProd1_eq_sparseSum n p.2 (by omega)]
  have hq1 : quadCount (pentDiv5 3) (jacobiExp 2) n 1 =
      quadCount pentExpFive (jacobiExp 1) n 1 :=
    quadCount_eq_of_bij n 1 1 (abs_le_pentDiv5_add_one (by decide) (by decide))
      (abs_le_jacobiExp_add_one (by decide) (by decide)) abs_le_pentExpFive_add_one
      (abs_le_jacobiExp_add_one (by decide) (by decide))
      (fun k m ↦ (k - m + 1) / 2) (fun k m ↦ (-3 * k - m - 1) / 2)
      (fun u v ↦ (u - v - 1) / 2) (fun u v ↦ (-3 * u - v + 1) / 2)
      (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
      fun k m h ↦ by
        set t := (k + m) / 2
        rw [ten_mul_natCast_pentExpFive, ten_mul_natCast_jacobiExp (by decide) (by decide),
          ten_mul_natCast_pentDiv5_two (by decide),
          ten_mul_natCast_jacobiExp (by decide) (by decide),
          show (k - m + 1) / 2 = k - t by omega, show (-3 * k - m - 1) / 2 = -k - t - 1 by omega,
          show m = 2 * t + 1 - k by omega]
        norm_num; ring
  have hq2 : quadCount (pentDiv5 4) (jacobiExp 2) n 1 =
      quadCount pentExpFive (jacobiExp 1) n 0 :=
    quadCount_eq_of_bij n 1 0 (abs_le_pentDiv5_add_one (by decide) (by decide))
      (abs_le_jacobiExp_add_one (by decide) (by decide)) abs_le_pentExpFive_add_one
      (abs_le_jacobiExp_add_one (by decide) (by decide))
      (fun k m ↦ (k + m + 1) / 2) (fun k m ↦ (3 * k - m + 3) / 2)
      (fun u v ↦ (u + v - 2) / 2) (fun u v ↦ (3 * u - v) / 2)
      (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
      fun k m h ↦ by
        set t := (k + m) / 2
        rw [ten_mul_natCast_pentExpFive, ten_mul_natCast_jacobiExp (by decide) (by decide),
          ten_mul_natCast_pentDiv5_two (by decide),
          ten_mul_natCast_jacobiExp (by decide) (by decide),
          show (k + m + 1) / 2 = t + 1 by omega, show (3 * k - m + 3) / 2 = 2 * k - t + 1 by omega,
          show m = 2 * t + 1 - k by omega]
        norm_num; ring
  have hq3 : quadCount (pentDiv5 3) (jacobiExp 2) n 0 =
      quadCount (pentDiv5 4) (jacobiExp 2) n 0 :=
    quadCount_eq_of_bij n 0 0 (abs_le_pentDiv5_add_one (by decide) (by decide))
      (abs_le_jacobiExp_add_one (by decide) (by decide))
      (abs_le_pentDiv5_add_one (by decide) (by decide))
      (abs_le_jacobiExp_add_one (by decide) (by decide))
      (fun k m ↦ (-k - m - 2) / 2) (fun k m ↦ (3 * k - m + 2) / 2)
      (fun u v ↦ (v - u - 2) / 2) (fun u v ↦ (-3 * u - v - 2) / 2)
      (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
      fun k m h ↦ by
        set t := (k + m) / 2
        rw [ten_mul_natCast_pentDiv5_two (by decide),
          ten_mul_natCast_jacobiExp (by decide) (by decide),
          ten_mul_natCast_pentDiv5_two (by decide),
          ten_mul_natCast_jacobiExp (by decide) (by decide),
          show (-k - m - 2) / 2 = -t - 1 by omega,
          show (3 * k - m + 2) / 2 = 2 * k - t + 1 by omega,
          show m = 2 * t - k by omega]
        norm_num; ring
  rw [hL, hR, sum_antidiagonal_sparseSum_mul_sparseSum, sum_antidiagonal_sparseSum_mul_sparseSum,
    sum_antidiagonal_sparseSum_mul_sparseSum, hq1, hq2, hq3]; ring

private lemma pentagonalSeries_eq_expand_twentyFive_mul_int :
    pentagonalSeries ℤ =
      expand 25 (NeZero.ne 25) (pentagonalSeries ℤ) *
        (Ring.inverse (rogersRamanujanFive ℤ) - X - X ^ 2 * rogersRamanujanFive ℤ) := by
  let : TopologicalSpace ℤ := ⊥
  have hj1 : IsUnit jacobiProd1 :=
    ((isUnit_tprod_five_add ℤ (by decide)).mul (isUnit_tprod_five_add ℤ (by decide))).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5))
  have hj2 : IsUnit jacobiProd2 :=
    ((isUnit_tprod_five_add ℤ (by decide)).mul (isUnit_tprod_five_add ℤ (by decide))).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5))
  have hd0 : dissect 5 0 (pentagonalSeries ℤ) =
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * Ring.inverse (rogersRamanujan ℤ) := by
    refine (hj1.mul (isUnit_rogersRamanujan ℤ)).mul_right_cancel ?_
    calc dissect 5 0 (pentagonalSeries ℤ) * (jacobiProd1 * rogersRamanujan ℤ)
        = (dissect 5 0 (pentagonalSeries ℤ) * jacobiProd1) * rogersRamanujan ℤ := by ring
      _ = expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * (rogersRamanujan ℤ * jacobiProd2) := by
          rw [decimate_five_zero_pentagonalSeries_mul_jacobiProd1]; ring
      _ = expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * jacobiProd1 := by
          rw [rogersRamanujan_mul_jacobiProd2]
      _ = expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * Ring.inverse (rogersRamanujan ℤ) *
            (jacobiProd1 * rogersRamanujan ℤ) := by
          rw [mul_assoc (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)),
            mul_left_comm (Ring.inverse _), Ring.inverse_mul_cancel _ (isUnit_rogersRamanujan ℤ),
            mul_one]
  have hd2 : dissect 5 2 (pentagonalSeries ℤ) =
      -expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * rogersRamanujan ℤ := by
    refine hj2.mul_right_cancel ?_
    have h := neg_dissect_five_two_pentagonalSeries_mul_jacobiProd2
    exact neg_injective (by
      calc -(dissect 5 2 (pentagonalSeries ℤ) * jacobiProd2)
          = (-dissect 5 2 (pentagonalSeries ℤ)) * jacobiProd2 := by ring
        _ = expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * (rogersRamanujan ℤ * jacobiProd2) := by
            rw [h, rogersRamanujan_mul_jacobiProd2]
        _ = -(-expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * rogersRamanujan ℤ * jacobiProd2) := by
            ring)
  have hdecomp := eq_sum_expand_dissect (NeZero.ne 5) (pentagonalSeries ℤ)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hdecomp
  rw [hd0, dissect_five_one_pentagonalSeries, hd2, dissect_five_three_pentagonalSeries,
    dissect_five_four_pentagonalSeries] at hdecomp
  have hexp25 : expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) =
      expand 25 (NeZero.ne 25) (pentagonalSeries ℤ) := by
    ext n; by_cases h25 : 25 ∣ n
    · obtain ⟨k, rfl⟩ := h25
      rw [coeff_expand_mul, show 25 * k = 5 * (5 * k) by ring, coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ h25]; by_cases h5 : 5 ∣ n
      · obtain ⟨r, rfl⟩ := h5; rw [coeff_expand_mul]
        exact coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ fun ⟨k, hk⟩ ↦ h25 ⟨k, by rw [hk]; ring⟩
      · exact coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5
  conv_lhs =>
    rw [hdecomp]
    simp only [pow_zero, one_mul, pow_one, map_mul, map_neg, expand_ringInverse_rogersRamanujan,
      expand_five_rogersRamanujan, hexp25, map_zero, mul_zero, add_zero]
  ring

/-- **Ramanujan's $5$-dissection of Euler's pentagonal product**: over any commutative ring `R`,
$$E(X) = E(X^{25}) \left(R(X^5)^{-1} - X - X^2 R(X^5)\right).$$ -/
theorem pentagonalSeries_eq_expand_twentyFive_mul (R : Type*) [CommRing R] :
    pentagonalSeries R =
      expand 25 (NeZero.ne 25) (pentagonalSeries R) *
        (Ring.inverse (rogersRamanujanFive R) - X - X ^ 2 * rogersRamanujanFive R) := by
  have h := congrArg (map (Int.castRingHom R)) pentagonalSeries_eq_expand_twentyFive_mul_int
  have hmap_pent : map (Int.castRingHom R) (pentagonalSeries ℤ) = pentagonalSeries R := by
    ext n; rw [coeff_map]
    by_cases hn : n ∈ Set.range pentagonal
    · rcases hn with ⟨k, rfl⟩
      rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]; simp
    · rw [coeff_pentagonalSeries_eq_zero ℤ hn, coeff_pentagonalSeries_eq_zero R hn, map_zero]
  have hmap_exp25 : map (Int.castRingHom R) (expand 25 (NeZero.ne 25) (pentagonalSeries ℤ)) =
      expand 25 (NeZero.ne 25) (pentagonalSeries R) := by
    ext n; rw [coeff_map]; by_cases h25 : 25 ∣ n
    · obtain ⟨k, rfl⟩ := h25; rw [coeff_expand_mul, coeff_expand_mul, ← coeff_map, hmap_pent]
    · rw [coeff_expand_of_not_dvd _ _ _ h25, coeff_expand_of_not_dvd _ _ _ h25, map_zero]
  have hmap_inv : map (Int.castRingHom R) (Ring.inverse (rogersRamanujanFive ℤ)) =
      Ring.inverse (rogersRamanujanFive R) := by
    refine (isUnit_rogersRamanujanFive R).mul_left_cancel ?_
    have h1 := congrArg (map (Int.castRingHom R))
      (Ring.mul_inverse_cancel _ (isUnit_rogersRamanujanFive ℤ))
    rw [map_mul, map_rogersRamanujanFive, map_one] at h1
    rwa [Ring.mul_inverse_cancel _ (isUnit_rogersRamanujanFive R)]
  rw [hmap_pent, map_mul, hmap_exp25, map_sub, map_sub, map_mul, map_pow, map_X,
    hmap_inv, map_rogersRamanujanFive] at h
  exact h

/-- Quotient form $E(X) E(X^{25})^{-1} = R(X^5)^{-1} - X - X^2 R(X^5)$ in `R⟦X⟧`. -/
theorem pentagonalSeries_mul_ringInverse_expand_twentyFive (R : Type*) [CommRing R] :
    pentagonalSeries R * Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) =
      Ring.inverse (rogersRamanujanFive R) - X - X ^ 2 * rogersRamanujanFive R := by
  nth_rw 1 [pentagonalSeries_eq_expand_twentyFive_mul R]
  rw [mul_comm (expand 25 _ _), mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)), mul_one]

end PentagonalFiveDissection

end Papers.arxiv_2201_01642
