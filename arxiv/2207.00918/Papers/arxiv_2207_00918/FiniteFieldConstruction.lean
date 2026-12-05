module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear families of smooth hypersurfaces over finitely generated fields",
   arXiv:2207.00918, https://arxiv.org/abs/2207.00918. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.RingTheory.Invariant.MooreDeterminant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2207_00918.SmoothLinearSystem

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Finite-Field Construction of Smooth Linear Systems

This module formalizes Section 3 of Asgarli, Ghioca, and Reichstein, *Linear families of smooth
hypersurfaces over finitely generated fields* (`arXiv:2207.00918`), establishing the existence of
`K`-smooth linear systems of projective dimension `r ≤ n` and degree `d ≥ 1` in `ℙ^n` over any
finite field `K` whenever `ringChar K ∤ Nat.gcd d (n + 1)`:

1. **Fermat hypersurfaces (`isKSmoothHypersurface_fermat`)**: when `¬ ringChar K ∣ d` and every
   coefficient `c i` is nonzero, `∑ i, C (c i) * X i ^ d` defines a `K`-smooth hypersurface.
2. **Klein-type hypersurfaces (`isKSmoothHypersurface_klein`)**: when `1 ≤ d`, `ringChar K ∣ d`,
   and `¬ ringChar K ∣ (n + 1)` with all `c i ≠ 0`, the cyclic form
   `∑ i, C (c i) * X i ^ (d - 1) * X (succMod n i)` defines a `K`-smooth hypersurface.
3. **Moore matrix nonsingularity and Frobenius descent (`det_frobeniusMooreMatrix_ne_zero`,
   `exists_algebraMap_eq_of_pow_card`)**: for a degree-`(n + 1)` extension `E / K` of finite fields
   and a normal element `α ∈ E`, the `(n + 1) × (n + 1)` Frobenius Moore matrix
   `Matrix.frobeniusMooreMatrix (Fintype.card K) (FiniteField.frobeniusOrbitTuple K E (n + 1) α)`
   has nonzero determinant, and Frobenius-fixed polynomials over `E` descend to `K`.
4. **Finite-field smooth linear systems (`exists_isKSmoothLinearSystem_of_finite`)**: transforming
   the Fermat family (when `¬ ringChar K ∣ d`) or the Klein-type family (when `ringChar K ∣ d`) by
   the Moore matrix of a normal basis yields a Frobenius-invariant family descending to a
   `K`-smooth linear system of dimension `n`, hence of any dimension `r ≤ n`.

## Source correspondence

- `main.tex`, Section 3 (`sect:finite`), lines 161–265.

## Formalization Notes

- In Case 2 of Section 3 (`main.tex`, line 256), the paper writes
  `F_i = y_i ^ q * y_{i+1}` (with exponent `q = |K|`) instead of `F_i = y_i ^ (d - 1) * y_{i+1}`.
  For `q ≠ d - 1` (for instance `K = ZMod 2`, `q = 2`, `d = 2`, `n = 2`), `y_i ^ q * y_{i+1}` has
  total degree `q + 1 = 3 ≠ 2 = d` (`case2_literal_exponent_q_not_homogeneous`). Using exponent
  `d - 1` makes the forms homogeneous of degree `d` and preserves Frobenius equivariance and
  smoothness for all `d` and `q`.
-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_2207_00918

section FermatHypersurface

/-- The Fermat-type form `∑ i : Fin (n + 1), C (c i) * X i ^ d` is homogeneous of degree `d`. -/
theorem isHomogeneous_fermat {K : Type*} [CommSemiring K] (n d : ℕ) (c : Fin (n + 1) → K) :
    (∑ i : Fin (n + 1), C (c i) * X i ^ d).IsHomogeneous d :=
  IsHomogeneous.sum Finset.univ _ d fun i _ ↦ isHomogeneous_C_mul_X_pow (c i) i d

/-- Over any field `K` whose characteristic does not divide `d`, a diagonal (Fermat-type)
homogeneous polynomial `∑ i, C (c i) * X i ^ d` with all `c i ≠ 0` is `K`-smooth. -/
theorem isKSmoothHypersurface_fermat
    {K : Type*} [Field K] {n d : ℕ} (hd : ¬ ringChar K ∣ d)
    {c : Fin (n + 1) → K} (hc : ∀ i, c i ≠ 0) :
    IsKSmoothHypersurface d (∑ i : Fin (n + 1), C (c i) * X i ^ d) := by
  rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
  let Kbar := AlgebraicClosure K
  let φ : K →+* Kbar := algebraMap K Kbar
  have hhom : ((∑ i : Fin (n + 1), C (c i) * X i ^ d).map φ).IsHomogeneous d :=
    (isHomogeneous_fermat n d c).map φ
  refine ⟨hhom, fun v hv _ ↦ ?_⟩
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
  refine ⟨i, ?_⟩
  have hpderiv : pderiv i ((∑ j : Fin (n + 1), C (c j) * X j ^ d).map φ) =
      C (φ (c i) * (d : Kbar)) * X i ^ (d - 1) := by
    simp only [map_sum, map_mul, map_C, map_pow, map_X]
    rw [Finset.sum_eq_single i]
    · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, ← map_natCast C d]
      ring
    · intro j _ hji
      rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hji, mul_zero, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hdK : (d : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K (ringChar K) d]
    exact hd
  have hdKbar : (d : Kbar) ≠ 0 := by
    rw [← map_natCast φ d]
    exact (map_ne_zero φ).mpr hdK
  rw [hpderiv, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero φ).mpr (hc i)) hdKbar) (pow_ne_zero (d - 1) hvi)

end FermatHypersurface

section KleinHypersurface

/-- Cyclic successor modulo `n + 1` on `Fin (n + 1)`. -/
def succMod (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Definitional unfolding of `succMod`. -/
theorem succMod_def (n : ℕ) (i : Fin (n + 1)) :
    succMod n i = ⟨(i + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :=
  rfl

/-- Underlying natural number value of `succMod n i`. -/
@[simp, grind =]
theorem val_succMod (n : ℕ) (i : Fin (n + 1)) :
    (succMod n i : ℕ) = (i + 1) % (n + 1) :=
  rfl

/-- Cyclic predecessor modulo `n + 1` on `Fin (n + 1)`. -/
def predMod (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Definitional unfolding of `predMod`. -/
theorem predMod_def (n : ℕ) (i : Fin (n + 1)) :
    predMod n i = ⟨(i + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :=
  rfl

/-- Underlying natural number value of `predMod n i`. -/
@[simp, grind =]
theorem val_predMod (n : ℕ) (i : Fin (n + 1)) :
    (predMod n i : ℕ) = (i + n) % (n + 1) :=
  rfl

/-- `succMod n` is left inverse to `predMod n`. -/
@[simp, grind =]
theorem succMod_predMod (n : ℕ) (i : Fin (n + 1)) :
    succMod n (predMod n i) = i := by
  ext
  simp only [val_succMod, val_predMod, Nat.mod_add_mod]
  rw [show (i : ℕ) + n + 1 = i + 1 * (n + 1) by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt i.2]

/-- `predMod n` is left inverse to `succMod n`. -/
@[simp, grind =]
theorem predMod_succMod (n : ℕ) (i : Fin (n + 1)) :
    predMod n (succMod n i) = i := by
  ext
  simp only [val_predMod, val_succMod, Nat.mod_add_mod]
  rw [show (i : ℕ) + 1 + n = i + 1 * (n + 1) by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt i.2]

/-- `succMod n i = j` if and only if `i = predMod n j`. -/
theorem succMod_eq_iff (n : ℕ) (i j : Fin (n + 1)) :
    succMod n i = j ↔ i = predMod n j :=
  ⟨fun h ↦ by rw [← h, predMod_succMod], fun h ↦ by rw [h, succMod_predMod]⟩

/-- `predMod n i = j` if and only if `i = succMod n j`. -/
theorem predMod_eq_iff (n : ℕ) (i j : Fin (n + 1)) :
    predMod n i = j ↔ i = succMod n j :=
  ⟨fun h ↦ by rw [← h, succMod_predMod], fun h ↦ by rw [h, predMod_succMod]⟩

/-- `succMod n` is bijective on `Fin (n + 1)`. -/
theorem succMod_bijective (n : ℕ) : Function.Bijective (succMod n) :=
  Function.bijective_iff_has_inverse.mpr ⟨predMod n, predMod_succMod n, succMod_predMod n⟩

/-- `predMod n` is bijective on `Fin (n + 1)`. -/
theorem predMod_bijective (n : ℕ) : Function.Bijective (predMod n) :=
  Function.bijective_iff_has_inverse.mpr ⟨succMod n, succMod_predMod n, predMod_succMod n⟩

/-- `succMod n` is injective on `Fin (n + 1)`. -/
theorem succMod_injective (n : ℕ) : Function.Injective (succMod n) :=
  (succMod_bijective n).injective

/-- For `1 ≤ n`, `succMod n` has no fixed points. -/
theorem succMod_ne_self {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    succMod n i ≠ i := by
  intro h
  have hv : ((i : ℕ) + 1) % (n + 1) = i := congrArg Fin.val h
  by_cases hi : (i : ℕ) + 1 < n + 1
  · rw [Nat.mod_eq_of_lt hi] at hv
    omega
  · have hin : (i : ℕ) = n := by omega
    rw [hin, Nat.mod_self] at hv
    omega

/-- Underlying value of the `m`-th iterate `(succMod n)^[m] i`. -/
theorem val_iterate_succMod (n : ℕ) (i : Fin (n + 1)) (m : ℕ) :
    ((succMod n)^[m] i : ℕ) = (i + m) % (n + 1) := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ m ih =>
    rw [Function.iterate_succ_apply', val_succMod, ih, Nat.mod_add_mod, add_assoc]

/-- Underlying value of the `m`-th iterate `(predMod n)^[m] i`. -/
theorem val_iterate_predMod (n : ℕ) (i : Fin (n + 1)) (m : ℕ) :
    ((predMod n)^[m] i : ℕ) = (i + m * n) % (n + 1) := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ m ih =>
    rw [Function.iterate_succ_apply', val_predMod, ih, Nat.mod_add_mod, add_mul, one_mul,
      add_assoc]

/-- Every element of `Fin (n + 1)` lies in the forward `succMod n`-orbit of `i`. -/
theorem exists_iterate_succMod_eq (n : ℕ) (i j : Fin (n + 1)) :
    ∃ m : ℕ, (succMod n)^[m] i = j := by
  refine ⟨(n + 1 - i.1) + j.1, Fin.ext ?_⟩
  rw [val_iterate_succMod, show (i : ℕ) + ((n + 1 - i.1) + j.1) = j.1 + 1 * (n + 1) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Every element of `Fin (n + 1)` lies in the forward `predMod n`-orbit of `i`. -/
theorem exists_iterate_predMod_eq (n : ℕ) (i j : Fin (n + 1)) :
    ∃ m : ℕ, (predMod n)^[m] i = j := by
  refine ⟨i.1 + (n + 1 - j.1), Fin.ext ?_⟩
  rw [val_iterate_predMod]
  have hle1 : (j : ℕ) ≤ n + 1 := Nat.le_of_lt j.2
  have hle2 : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
  have hnat : (i : ℕ) + (i.1 + (n + 1 - j.1)) * n = j.1 + (i.1 + (n - j.1)) * (n + 1) := by
    zify [hle1, hle2]
    ring
  rw [hnat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- When `n + 1` is odd (`¬ 2 ∣ n + 1`), iterating `(succMod n)^[2]` `n / 2 + 1` times from `i`
lands on `succMod n i`. -/
theorem iterate_two_succMod_of_not_two_dvd {n : ℕ} (hn : ¬ 2 ∣ (n + 1)) (i : Fin (n + 1)) :
    ((succMod n)^[2])^[n / 2 + 1] i = succMod n i := by
  ext
  rw [← Function.iterate_mul, mul_comm 2 (n / 2 + 1), val_iterate_succMod, val_succMod]
  have heven : (n / 2 + 1) * 2 = n + 2 := by omega
  rw [heven, show (i : ℕ) + (n + 2) = (i + 1) + 1 * (n + 1) by omega,
    Nat.add_mul_mod_self_right]

/-- For `1 ≤ d`, the Klein-type form `∑ i, C (c i) * X i ^ (d - 1) * X (succMod n i)` is
homogeneous of degree `d`. -/
theorem isHomogeneous_klein {K : Type*} [CommSemiring K] (n : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin (n + 1) → K) :
    (∑ i : Fin (n + 1), C (c i) * X i ^ (d - 1) * X (succMod n i)).IsHomogeneous d := by
  refine IsHomogeneous.sum Finset.univ _ d fun i _ ↦ ?_
  have h1 : (C (c i) * (X i : MvPolynomial (Fin (n + 1)) K) ^ (d - 1)).IsHomogeneous (d - 1) :=
    isHomogeneous_C_mul_X_pow (c i) i (d - 1)
  have h2 : (X (succMod n i) : MvPolynomial (Fin (n + 1)) K).IsHomogeneous 1 :=
    isHomogeneous_X K (succMod n i)
  convert h1.mul h2
  omega

/-- Over a field `K` whose characteristic divides `d` (`1 ≤ d`) but does not divide `n + 1`,
the Klein-type form `∑ i, C (c i) * X i ^ (d - 1) * X (succMod n i)` with all `c i ≠ 0` is
`K`-smooth. -/
theorem isKSmoothHypersurface_klein
    {K : Type*} [Field K] {n d : ℕ} (hd : 1 ≤ d)
    (hpd : ringChar K ∣ d) (hpn : ¬ ringChar K ∣ (n + 1))
    {c : Fin (n + 1) → K} (hc : ∀ i, c i ≠ 0) :
    IsKSmoothHypersurface d
      (∑ i : Fin (n + 1), C (c i) * X i ^ (d - 1) * X (succMod n i)) := by
  rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
  let Kbar := AlgebraicClosure K
  let φ : K →+* Kbar := algebraMap K Kbar
  let F : MvPolynomial (Fin (n + 1)) K :=
    ∑ i : Fin (n + 1), C (c i) * X i ^ (d - 1) * X (succMod n i)
  refine ⟨(isHomogeneous_klein n hd c).map φ, fun v hv hvF ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exfalso
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    have hsub0 : succMod 0 0 = 0 := Fin.ext (by simp)
    have heval : eval v (F.map φ) = φ (c 0) * v 0 ^ (d - 1) * v 0 := by
      simp [F, hsub0]
    rw [heval] at hvF
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero φ).mpr (hc 0)) (pow_ne_zero _ hv0)) hv0 hvF
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hp_prime : (ringChar K).Prime := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp0
      · exact hp
      · rw [hp0, zero_dvd_iff] at hpd
        omega
    have hd2 : 2 ≤ d := le_trans hp_prime.two_le (Nat.le_of_dvd hd hpd)
    have hdKbar : (d : Kbar) = 0 := by
      rw [← map_natCast φ d, (CharP.cast_eq_zero_iff K (ringChar K) d).mpr hpd, map_zero]
    have hd1Kbar : ((d - 1 : ℕ) : Kbar) = -1 := by
      rw [Nat.cast_sub hd, hdKbar, Nat.cast_one, zero_sub]
    have hnKbar : ((n + 1 : ℕ) : Kbar) ≠ 0 := by
      rw [← map_natCast φ (n + 1)]
      exact (map_ne_zero φ).mpr ((CharP.cast_eq_zero_iff K (ringChar K) (n + 1)).not.mpr hpn)
    by_contra! hgrad
    have hgrad_eq : ∀ j : Fin (n + 1),
        φ (c (predMod n j)) * v (predMod n j) ^ (d - 1) =
          φ (c j) * v j ^ (d - 2) * v (succMod n j) := by
      intro j
      have hpj : pderiv j (F.map φ) =
          -(C (φ (c j)) * X j ^ (d - 2) * X (succMod n j)) +
            C (φ (c (predMod n j))) * X (predMod n j) ^ (d - 1) := by
        have hmapF : F.map φ =
            ∑ k : Fin (n + 1), C (φ (c k)) * (X k ^ (d - 1) * X (succMod n k)) := by
          simp only [F, map_sum, map_mul, map_C, map_pow, map_X, mul_assoc]
        rw [hmapF, map_sum]
        have hterm : ∀ k : Fin (n + 1),
            pderiv j (C (φ (c k)) * (X k ^ (d - 1) * X (succMod n k))) =
              (-(C (φ (c k)) * X k ^ (d - 2) * X (succMod n k)) * pderiv j (X k)) +
                (C (φ (c k)) * X k ^ (d - 1)) * pderiv j (X (succMod n k)) := by
          intro k
          rw [pderiv_C_mul, pderiv_mul, pderiv_pow, ← map_natCast C (d - 1), hd1Kbar, map_neg,
            map_one, show (d - 1) - 1 = d - 2 from rfl]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            simp [pderiv_X_of_ne hkj]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
        · rw [Finset.sum_eq_single (predMod n j)]
          · simp
          · intro k _ hkj
            have hne : succMod n k ≠ j := fun heq ↦ hkj ((succMod_eq_iff n k j).mp heq)
            simp [pderiv_X_of_ne hne]
          · intro hj
            exact False.elim (hj (Finset.mem_univ (predMod n j)))
      have hevj := hgrad j
      rw [hpj, eval_add, eval_neg, eval_mul, eval_mul, eval_C, eval_pow, eval_X, eval_X,
        eval_mul, eval_C, eval_pow, eval_X, neg_add_eq_zero] at hevj
      exact hevj.symm
    let T : Fin (n + 1) → Kbar := fun k ↦ φ (c k) * v k ^ (d - 1) * v (succMod n k)
    have hT_succ : ∀ k : Fin (n + 1), T k = T (succMod n k) := by
      intro k
      have hjk := congrArg (· * v (succMod n k)) (hgrad_eq (succMod n k))
      rw [predMod_succMod] at hjk
      dsimp only [T]
      rw [hjk]
      have hpow : v (succMod n k) ^ (d - 2) * v (succMod n k) = v (succMod n k) ^ (d - 1) := by
        rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
      calc
        φ (c (succMod n k)) * v (succMod n k) ^ (d - 2) *
            v (succMod n (succMod n k)) * v (succMod n k)
          = φ (c (succMod n k)) * (v (succMod n k) ^ (d - 2) * v (succMod n k)) *
              v (succMod n (succMod n k)) := by ring
        _ = φ (c (succMod n k)) * v (succMod n k) ^ (d - 1) *
              v (succMod n (succMod n k)) := by rw [hpow]
    have hT_iter : ∀ m : ℕ, T ((succMod n)^[m] 0) = T 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ← hT_succ, ih]
    have hT_all : ∀ k : Fin (n + 1), T k = T 0 := by
      intro k
      obtain ⟨m, rfl⟩ := exists_iterate_succMod_eq n 0 k
      exact hT_iter m
    have hsumT : ∑ k : Fin (n + 1), T k = 0 := by
      simpa [F, T] using hvF
    have hT0 : T 0 = 0 := by
      have hconst : ∑ k : Fin (n + 1), T k = ((n + 1 : ℕ) : Kbar) * T 0 := by
        simp_rw [hT_all]
        simp
      rw [hconst] at hsumT
      exact (mul_eq_zero.mp hsumT).resolve_left hnKbar
    have hv01 : v 0 = 0 ∨ v (succMod n 0) = 0 := by
      have hprod : φ (c 0) * v 0 ^ (d - 1) * v (succMod n 0) = 0 := hT0
      rcases mul_eq_zero.mp hprod with h1 | h2
      · rcases mul_eq_zero.mp h1 with hc0 | hpow0
        · exact False.elim ((map_ne_zero φ).mpr (hc 0) hc0)
        · exact Or.inl (eq_zero_of_pow_eq_zero hpow0)
      · exact Or.inr h2
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (n + 1), v i0 = 0 := by
      rcases hv01 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨succMod n 0, h1⟩
    have hv_zero : ∀ j : Fin (n + 1), v j = 0 := by
      rcases eq_or_ne d 2 with rfl | hd3
      · have hstep2 : ∀ x : Fin (n + 1), v x = 0 → v ((succMod n)^[2] x) = 0 := by
          intro x hx
          have hgx := hgrad_eq (succMod n x)
          rw [predMod_succMod, hx, pow_one, mul_zero, show 2 - 2 = 0 from rfl, pow_zero,
            mul_one] at hgx
          exact (mul_eq_zero.mp hgx.symm).resolve_left ((map_ne_zero φ).mpr (hc (succMod n x)))
        have hp2 : ringChar K = 2 :=
          le_antisymm (Nat.le_of_dvd (by omega) hpd) hp_prime.two_le
        have hpn2 : ¬ 2 ∣ (n + 1) := hp2 ▸ hpn
        have hstep1 : ∀ x : Fin (n + 1), v x = 0 → v (succMod n x) = 0 := by
          intro x hx
          have hiter : ∀ m : ℕ, v (((succMod n)^[2])^[m] x) = 0 := by
            intro m
            induction m with
            | zero => exact hx
            | succ m ih => rw [Function.iterate_succ_apply']; exact hstep2 _ ih
          have heq := hiter (n / 2 + 1)
          rwa [iterate_two_succMod_of_not_two_dvd hpn2 x] at heq
        intro j
        obtain ⟨m, rfl⟩ := exists_iterate_succMod_eq n i0 j
        induction m with
        | zero => exact hi0
        | succ m ih => rw [Function.iterate_succ_apply']; exact hstep1 _ ih
      · have hd3_ge : 3 ≤ d := by omega
        have hstep : ∀ x : Fin (n + 1), v x = 0 → v (predMod n x) = 0 := by
          intro x hx
          have hgx := hgrad_eq x
          have hpow0 : v x ^ (d - 2) = 0 := by
            rw [hx]
            exact zero_pow (by omega)
          rw [hpow0, mul_zero, zero_mul] at hgx
          have hpow1 : v (predMod n x) ^ (d - 1) = 0 :=
            (mul_eq_zero.mp hgx).resolve_left ((map_ne_zero φ).mpr (hc (predMod n x)))
          exact eq_zero_of_pow_eq_zero hpow1
        intro j
        obtain ⟨m, rfl⟩ := exists_iterate_predMod_eq n i0 j
        induction m with
        | zero => exact hi0
        | succ m ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    exact hv (funext hv_zero)

end KleinHypersurface

section MooreAndDescent

private lemma frobeniusMooreMatrix_orbit_apply
    {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    (n : ℕ) (α : E) (i j : Fin (n + 1)) :
    Matrix.frobeniusMooreMatrix (Fintype.card K)
        (FiniteField.frobeniusOrbitTuple K E (n + 1) α) i j =
      α ^ (Fintype.card K ^ ((i : ℕ) + (j : ℕ))) := by
  rw [Matrix.frobeniusMooreMatrix_apply, FiniteField.frobeniusOrbitTuple_apply,
    ← pow_mul, ← pow_add, add_comm]

/-- If `E / K` is a finite field extension of degree `n + 1` and `α ∈ E` is normal over `K`, then
the `(n + 1) × (n + 1)` Frobenius Moore matrix of the normal basis orbit
`FiniteField.frobeniusOrbitTuple K E (n + 1) α` is nonsingular. -/
theorem det_frobeniusMooreMatrix_ne_zero
    {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    {n : ℕ} (hfin : Module.finrank K E = n + 1)
    {α : E} (hα : FiniteField.IsNormalElement K α) :
    (Matrix.frobeniusMooreMatrix (Fintype.card K)
      (FiniteField.frobeniusOrbitTuple K E (n + 1) α)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis K E
  have : Finite E := Finite.of_equiv _ b.equivFun.symm.toEquiv
  let : Fintype E := Fintype.ofFinite E
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hcardE : Fintype.card E = q ^ (n + 1) := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, hfin]
  let P : Polynomial E :=
    ∑ j : Fin (n + 1), Polynomial.C (v j) * Polynomial.X ^ (q ^ (j : ℕ))
  have hP_ne : P ≠ 0 := by
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv
    intro hP0
    have hcoeff := congrArg (fun p : Polynomial E ↦ p.coeff (q ^ (j0 : ℕ))) hP0
    dsimp only [P] at hcoeff
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
    have hinj : ∀ j : Fin (n + 1), q ^ (j : ℕ) = q ^ (j0 : ℕ) ↔ j = j0 := fun j ↦
      (Nat.pow_right_injective hq).eq_iff.trans Fin.ext_iff.symm
    have hterm : ∀ j : Fin (n + 1),
        (Polynomial.C (v j) * Polynomial.X ^ (q ^ (j : ℕ))).coeff (q ^ (j0 : ℕ)) =
          if j = j0 then v j else 0 := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      exact if_congr (eq_comm.trans (hinj j)) rfl rfl
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_eq_single j0] at hcoeff
    · rw [ite_eq_left rfl] at hcoeff
      exact hj0 hcoeff
    · intro j _ hjj0
      exact ite_eq_right hjj0
    · intro hj0_mem
      exact False.elim (hj0_mem (Finset.mem_univ j0))
  have hP_deg : P.natDegree ≤ q ^ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ j.2)
  let f : E →ₗ[K] E :=
    { toFun := fun x ↦ P.eval x
      map_add' := fun x y ↦ by
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← FiniteField.frobeniusLinearMap_pow_apply K E j, map_add,
          FiniteField.frobeniusLinearMap_pow_apply, FiniteField.frobeniusLinearMap_pow_apply,
          mul_add]
      map_smul' := fun c x ↦ by
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← map_pow, FiniteField.pow_card_pow]
        ring }
  have hker : Set.range (FiniteField.frobeniusOrbitTuple K E (Module.finrank K E) α) ⊆
      LinearMap.ker f := by
    rintro _ ⟨i', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, FiniteField.frobeniusOrbitTuple_apply]
    have hev : f (α ^ q ^ (i' : ℕ)) =
        Matrix.mulVec
          (Matrix.frobeniusMooreMatrix (Fintype.card K)
            (FiniteField.frobeniusOrbitTuple K E (n + 1) α))
          v (Fin.cast hfin i') := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, P, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Matrix.mulVec, dotProduct, frobeniusMooreMatrix_orbit_apply, Fin.val_cast]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, ← pow_add, mul_comm]
    rw [hev, congrFun hMv (Fin.cast hfin i'), Pi.zero_apply]
  have hspan : Submodule.span K
      (Set.range (FiniteField.frobeniusOrbitTuple K E (Module.finrank K E) α)) = ⊤ :=
    (FiniteField.isNormalElement_iff_span_eq_top K).mp hα
  have hle_ker : (⊤ : Submodule K E) ≤ LinearMap.ker f := hspan ▸ Submodule.span_le.mpr hker
  have hroots : (Finset.univ : Finset E).val ⊆ P.roots := by
    intro x _
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    exact LinearMap.mem_ker.mp (hle_ker Submodule.mem_top)
  have hcard_le : Fintype.card E ≤ P.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots
  have hlt : q ^ n < q ^ (n + 1) := Nat.pow_lt_pow_right hq (Nat.lt_succ_self n)
  omega

/-- Any element `x` of a field extension `E` of a finite field `K` satisfying `x ^ |K| = x` lies in
the image of `algebraMap K E`. -/
theorem exists_algebraMap_eq_of_pow_card
    {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    {x : E} (hx : x ^ Fintype.card K = x) :
    x ∈ Set.range (algebraMap K E) := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let Q : Polynomial E := Polynomial.X ^ q - Polynomial.X
  have hQ_ne : Q ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq
  have hQ_deg : Q.natDegree = q := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow q
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hq
  let S : Finset E := Finset.univ.image (algebraMap K E)
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective Finset.univ (RingHom.injective (algebraMap K E)),
      Finset.card_univ]
  by_contra hx_mem
  have hxS : x ∉ S := by
    intro hmem
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hx_mem ⟨c, rfl⟩
  let S' : Finset E := insert x S
  have hS'_card : S'.card = q + 1 := by
    rw [Finset.card_insert_of_notMem hxS, hS_card]
  have hS'_roots : S'.val ⊆ Q.roots := by
    intro y hy
    rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp (Finset.mem_def.mpr hy) with rfl | hyS
    · exact hx
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hyS
      rw [← map_pow, FiniteField.pow_card]
  have hle : S'.card ≤ Q.natDegree := Polynomial.card_le_degree_of_subset_roots hS'_roots
  omega

private noncomputable def descendScalar (K E : Type*) [Field K] [Field E] [Algebra K E]
    (x : E) : K := by
  classical
  exact if h : x ∈ Set.range (algebraMap K E) then Classical.choose h else 0

private lemma algebraMap_descendScalar {K E : Type*} [Field K] [Field E] [Algebra K E]
    {x : E} (hx : x ∈ Set.range (algebraMap K E)) :
    algebraMap K E (descendScalar K E x) = x := by
  classical
  change algebraMap K E (if h : x ∈ Set.range (algebraMap K E) then Classical.choose h else 0) = x
  rw [dite_eq_left hx]
  exact Classical.choose_spec hx

private noncomputable def descendPoly (K E : Type*) {σ : Type*} [Field K] [Field E] [Algebra K E]
    (P : MvPolynomial σ E) : MvPolynomial σ K :=
  ∑ m ∈ P.support, monomial m (descendScalar K E (P.coeff m))

private lemma map_descendPoly {K E : Type*} {σ : Type*} [Field K] [Field E] [Algebra K E]
    {P : MvPolynomial σ E} (hP : ∀ m, P.coeff m ∈ Set.range (algebraMap K E)) :
    (descendPoly K E P).map (algebraMap K E) = P := by
  rw [descendPoly, map_sum]
  have hterm : ∀ m ∈ P.support,
      (monomial m (descendScalar K E (P.coeff m))).map (algebraMap K E) =
        monomial m (P.coeff m) := by
    intro m _
    rw [map_monomial, algebraMap_descendScalar (hP m)]
  rw [Finset.sum_congr rfl hterm]
  exact P.support_sum_monomial_coeff

private lemma linearSubst_injective_of_det_ne_zero
    {E : Type*} [Field E] {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (hM : M.det ≠ 0) :
    Function.Injective (MvPolynomial.linearSubst M) := by
  intro p1 p2 hp
  have h1 := congrArg (MvPolynomial.linearSubst M⁻¹) hp
  rwa [← MvPolynomial.linearSubst_mul_apply, ← MvPolynomial.linearSubst_mul_apply,
    Matrix.mul_nonsing_inv M hM.isUnit, MvPolynomial.linearSubst_one, AlgHom.id_apply,
    AlgHom.id_apply] at h1

private lemma frobenius_frobeniusMooreMatrix_row
    {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    {n : ℕ} (hfin : Module.finrank K E = n + 1) (α : E) (i j : Fin (n + 1)) :
    (Matrix.frobeniusMooreMatrix (Fintype.card K)
        (FiniteField.frobeniusOrbitTuple K E (n + 1) α) i j) ^ Fintype.card K =
      Matrix.frobeniusMooreMatrix (Fintype.card K)
        (FiniteField.frobeniusOrbitTuple K E (n + 1) α) (succMod n i) j := by
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  have : Finite E := Finite.of_equiv _ (Module.finBasis K E).equivFun.symm.toEquiv
  let : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = Fintype.card K ^ (n + 1) := by
    have b := Module.finBasis K E
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, hfin]
  have hα_pow : α ^ Fintype.card K ^ (n + 1) = α := by
    rw [← hcardE, FiniteField.pow_card]
  simp only [frobeniusMooreMatrix_orbit_apply, val_succMod]
  rw [← pow_mul, ← pow_succ]
  by_cases hi : (i : ℕ) + 1 < n + 1
  · rw [Nat.mod_eq_of_lt hi, add_right_comm]
  · have hin : (i : ℕ) = n := by omega
    rw [hin, Nat.mod_self, zero_add,
      show n + (j : ℕ) + 1 = (n + 1) + (j : ℕ) from by omega, pow_add, pow_mul, hα_pow]

private lemma frobenius_frobeniusMooreMatrix_col
    {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    {n : ℕ} (hfin : Module.finrank K E = n + 1) (α : E) (k i : Fin (n + 1)) :
    (Matrix.frobeniusMooreMatrix (Fintype.card K)
        (FiniteField.frobeniusOrbitTuple K E (n + 1) α) k i) ^ Fintype.card K =
      Matrix.frobeniusMooreMatrix (Fintype.card K)
        (FiniteField.frobeniusOrbitTuple K E (n + 1) α) k (succMod n i) := by
  have h1 :
      Matrix.frobeniusMooreMatrix (Fintype.card K)
          (FiniteField.frobeniusOrbitTuple K E (n + 1) α) k i =
        Matrix.frobeniusMooreMatrix (Fintype.card K)
          (FiniteField.frobeniusOrbitTuple K E (n + 1) α) i k := by
    rw [frobeniusMooreMatrix_orbit_apply, frobeniusMooreMatrix_orbit_apply, add_comm]
  have h2 :
      Matrix.frobeniusMooreMatrix (Fintype.card K)
          (FiniteField.frobeniusOrbitTuple K E (n + 1) α) (succMod n i) k =
        Matrix.frobeniusMooreMatrix (Fintype.card K)
          (FiniteField.frobeniusOrbitTuple K E (n + 1) α) k (succMod n i) := by
    rw [frobeniusMooreMatrix_orbit_apply, frobeniusMooreMatrix_orbit_apply, add_comm]
  rw [h1, frobenius_frobeniusMooreMatrix_row hfin α i k, h2]

private lemma frobenius_linearSubst_frobeniusMooreMatrix_X
    {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    {n : ℕ} (hfin : Module.finrank K E = n + 1) (α : E) (i : Fin (n + 1)) :
    MvPolynomial.map (FiniteField.frobeniusAlgHom K E).toRingHom
      (MvPolynomial.linearSubst
        (Matrix.frobeniusMooreMatrix (Fintype.card K)
          (FiniteField.frobeniusOrbitTuple K E (n + 1) α)) (X i)) =
    MvPolynomial.linearSubst
      (Matrix.frobeniusMooreMatrix (Fintype.card K)
        (FiniteField.frobeniusOrbitTuple K E (n + 1) α)) (X (succMod n i)) := by
  simp only [MvPolynomial.linearSubst_X, map_sum, map_mul, map_C, map_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change C ((Matrix.frobeniusMooreMatrix (Fintype.card K)
      (FiniteField.frobeniusOrbitTuple K E (n + 1) α) i j) ^ Fintype.card K) * X j =
    C (Matrix.frobeniusMooreMatrix (Fintype.card K)
      (FiniteField.frobeniusOrbitTuple K E (n + 1) α) (succMod n i) j) * X j
  rw [frobenius_frobeniusMooreMatrix_row hfin α i j]

end MooreAndDescent

section FiniteFieldSystem

private lemma linearIndependent_monomial_of_injective
    {E ι σ : Type*} [Field E] [Finite ι] {m : ι → (σ →₀ ℕ)} (hm : Function.Injective m) :
    LinearIndependent E (fun i : ι ↦ monomial (m i) (1 : E)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcoeff := congrArg (fun p : MvPolynomial σ E ↦ p.coeff (m i)) hc
  have hcmul : ∀ j : ι, c j • (monomial (m j) (1 : E)) = monomial (m j) (c j) := by
    intro j
    rw [smul_eq_C_mul, C_mul_monomial, mul_one]
  simp_rw [hcmul] at hcoeff
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Finset.sum_congr rfl fun j _ ↦ coeff_monomial (m i) (m j) (c j)] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · rw [ite_eq_left rfl] at hcoeff
    exact hcoeff
  · intro j _ hji
    exact ite_eq_right (fun h ↦ hji (hm h))
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Over any field `K`, the coordinate variables `(X 0, …, X n)` form a `K`-smooth linear system
of projective dimension `n` and degree `1`. -/
theorem isKSmoothLinearSystem_X {K : Type*} [Field K] (n : ℕ) :
    IsKSmoothLinearSystem 1 (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) := by
  refine ⟨fun i ↦ isHomogeneous_X K i, ?_, fun a ha ↦ ?_⟩
  · rw [show (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) =
        fun i ↦ monomial (Finsupp.single i 1) 1 from funext fun _ ↦ rfl]
    exact linearIndependent_monomial_of_injective (Finsupp.single_left_injective one_ne_zero)
  · rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
    let Kbar := AlgebraicClosure K
    let φ : K →+* Kbar := algebraMap K Kbar
    have hhom :
        ((∑ i : Fin (n + 1), a i • (X i : MvPolynomial (Fin (n + 1)) K)).map φ).IsHomogeneous
          1 :=
      (IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ by
        rw [smul_eq_C_mul]
        exact (isHomogeneous_X K i).C_mul (a i)).map φ
    refine ⟨hhom, fun _ _ _ ↦ ?_⟩
    obtain ⟨i, hai⟩ := Function.ne_iff.mp ha
    refine ⟨i, ?_⟩
    have hpderiv :
        pderiv i ((∑ j : Fin (n + 1), a j • (X j : MvPolynomial (Fin (n + 1)) K)).map φ) =
          C (φ (a i)) := by
      simp only [smul_eq_C_mul, map_sum, map_mul, map_C, map_X]
      rw [Finset.sum_eq_single i]
      · rw [pderiv_C_mul, pderiv_X_self, mul_one]
      · intro j _ hji
        rw [pderiv_C_mul, pderiv_X_of_ne hji, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hpderiv, eval_C]
    exact (map_ne_zero φ).mpr hai

private lemma linearIndependent_X_pow {E : Type*} [Field E] (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    LinearIndependent E (fun i : Fin (n + 1) ↦ (X i : MvPolynomial (Fin (n + 1)) E) ^ d) := by
  have hd0 : d ≠ 0 := by omega
  simpa [X_pow_eq_monomial] using
    linearIndependent_monomial_of_injective (E := E) (Finsupp.single_left_injective hd0)

private lemma linearIndependent_kleinMonomials {E : Type*} [Field E] (n : ℕ) {d : ℕ} (hd : 2 ≤ d)
    (hodd : d = 2 → ¬ 2 ∣ (n + 1)) :
    LinearIndependent E
      (fun i : Fin (n + 1) ↦ (X i : MvPolynomial (Fin (n + 1)) E) ^ (d - 1) * X (succMod n i)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h0 : (X (0 : Fin 1) : MvPolynomial (Fin 1) E) ^ (d - 1) * X (succMod 0 0) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (X_ne_zero 0)) (X_ne_zero (succMod 0 0))
    have hc0 :
        c 0 • ((X (0 : Fin 1) : MvPolynomial (Fin 1) E) ^ (d - 1) * X (succMod 0 0)) = 0 := by
      simpa using hc
    exact (smul_eq_zero.mp hc0).resolve_right h0
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let m : Fin (n + 1) → (Fin (n + 1) →₀ ℕ) :=
      fun i ↦ Finsupp.single i (d - 1) + Finsupp.single (succMod n i) 1
    have hmon : ∀ i : Fin (n + 1),
        (X i : MvPolynomial (Fin (n + 1)) E) ^ (d - 1) * X (succMod n i) = monomial (m i) 1 := by
      intro i
      rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
    have hm_inj : Function.Injective m := by
      intro i j hij
      have hsi : succMod n i ≠ i := succMod_ne_self hn1 i
      have hsj : succMod n j ≠ j := succMod_ne_self hn1 j
      have hmi_i : m i i = d - 1 := by
        rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hsi.symm, add_zero]
      have hmj_i : m j i = d - 1 := by rw [← hij, hmi_i]
      rcases eq_or_ne i j with rfl | hij_ne
      · rfl
      · have hmj_val : m j i = if succMod n j = i then 1 else 0 := by
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hij_ne, zero_add,
            Finsupp.single_apply]
        by_cases hsji : succMod n j = i
        · rw [ite_eq_left hsji] at hmj_val
          have hd2 : d = 2 := by omega
          have hn2 : ¬ 2 ∣ (n + 1) := hodd hd2
          have hn3 : 3 ≤ n + 1 := by omega
          have hmi_si : m i (succMod n i) = 1 := by
            rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hsi, zero_add,
              Finsupp.single_eq_same]
          have hmj_si : m j (succMod n i) = 1 := by rw [← hij, hmi_si]
          have hmj_si_val : m j (succMod n i) =
              (if j = succMod n i then d - 1 else 0) +
                (if succMod n j = succMod n i then 1 else 0) := by
            rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.single_apply]
          have hns : succMod n j ≠ succMod n i := fun h ↦ hij_ne (succMod_injective n h).symm
          rw [ite_eq_right hns, add_zero] at hmj_si_val
          by_cases hjsi : j = succMod n i
          · have h2 : succMod n (succMod n j) = j := by rw [hsji, ← hjsi]
            have h2v : ((j : ℕ) + 2) % (n + 1) = j := by
              simpa [val_succMod, Nat.mod_add_mod, add_assoc] using congrArg Fin.val h2
            by_cases hjlt : (j : ℕ) + 2 < n + 1
            · rw [Nat.mod_eq_of_lt hjlt] at h2v
              omega
            · have hjeq : (j : ℕ) + 2 = (j + 2 - (n + 1)) + 1 * (n + 1) := by omega
              have hjlt2 : (j : ℕ) + 2 - (n + 1) < n + 1 := by omega
              rw [hjeq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjlt2] at h2v
              omega
          · rw [ite_eq_right hjsi] at hmj_si_val
            omega
        · rw [ite_eq_right hsji] at hmj_val
          omega
    simpa [hmon] using linearIndependent_monomial_of_injective (E := E) hm_inj

private lemma exists_isKSmoothLinearSystem_of_frobenius_orbit
    {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    (n d : ℕ) (hfin : Module.finrank K E = n + 1)
    {α : E} (hα : FiniteField.IsNormalElement K α)
    (G : Fin (n + 1) → MvPolynomial (Fin (n + 1)) E)
    (hG_hom : ∀ i, (G i).IsHomogeneous d)
    (hG_li : LinearIndependent E G)
    (hG_frob : ∀ i,
      MvPolynomial.map (FiniteField.frobeniusAlgHom K E).toRingHom
        (MvPolynomial.linearSubst
          (Matrix.frobeniusMooreMatrix (Fintype.card K)
            (FiniteField.frobeniusOrbitTuple K E (n + 1) α)) (G i)) =
      MvPolynomial.linearSubst
        (Matrix.frobeniusMooreMatrix (Fintype.card K)
          (FiniteField.frobeniusOrbitTuple K E (n + 1) α)) (G (succMod n i)))
    (hG_smooth : ∀ b : Fin (n + 1) → E, (∀ i, b i ≠ 0) →
      IsKSmoothHypersurface d (∑ i, b i • G i)) :
    ∃ H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d H := by
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  have : Finite E := Finite.of_equiv _ (Module.finBasis K E).equivFun.symm.toEquiv
  let : Fintype E := Fintype.ofFinite E
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
    Matrix.frobeniusMooreMatrix (Fintype.card K) (FiniteField.frobeniusOrbitTuple K E (n + 1) α)
  have hM : M.det ≠ 0 := det_frobeniusMooreMatrix_ne_zero hfin hα
  let σ : E →+* E := (FiniteField.frobeniusAlgHom K E).toRingHom
  let Φ : MvPolynomial (Fin (n + 1)) E →+* MvPolynomial (Fin (n + 1)) E := MvPolynomial.map σ
  let F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) E :=
    fun i ↦ MvPolynomial.linearSubst M (G i)
  have hF_hom : ∀ i, (F i).IsHomogeneous d := fun i ↦ (hG_hom i).linearSubst M
  have hF_li : LinearIndependent E F :=
    hG_li.map' (MvPolynomial.linearSubst M).toLinearMap
      (LinearMap.ker_eq_bot.mpr (linearSubst_injective_of_det_ne_zero hM))
  let H_E : Fin (n + 1) → MvPolynomial (Fin (n + 1)) E :=
    fun k ↦ ∑ i : Fin (n + 1), M k i • F i
  have hHE_hom : ∀ k, (H_E k).IsHomogeneous d := fun k ↦
    IsHomogeneous.sum Finset.univ _ d fun i _ ↦ by
      rw [smul_eq_C_mul]
      exact (hF_hom i).C_mul (M k i)
  have hHE_frob : ∀ k : Fin (n + 1), Φ (H_E k) = H_E k := by
    intro k
    simp only [H_E, smul_eq_C_mul, map_sum, map_mul]
    have hterm : ∀ i : Fin (n + 1),
        Φ (C (M k i)) * Φ (F i) = C (M k (succMod n i)) * F (succMod n i) := by
      intro i
      rw [map_C]
      change C ((M k i) ^ Fintype.card K) * Φ (F i) = C (M k (succMod n i)) * F (succMod n i)
      rw [frobenius_frobeniusMooreMatrix_col hfin α k i]
      exact congrArg (C (M k (succMod n i)) * ·) (hG_frob i)
    simp_rw [hterm]
    exact Fintype.sum_bijective (succMod n) (succMod_bijective n) _ _ fun _ ↦ rfl
  have hHE_coeff : ∀ k : Fin (n + 1), ∀ m : Fin (n + 1) →₀ ℕ,
      (H_E k).coeff m ∈ Set.range (algebraMap K E) := by
    intro k m
    refine exists_algebraMap_eq_of_pow_card ?_
    have hcm := congrArg (fun p : MvPolynomial (Fin (n + 1)) E ↦ p.coeff m) (hHE_frob k)
    dsimp only [Φ] at hcm
    rw [coeff_map] at hcm
    exact hcm
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
    fun k ↦ descendPoly K E (H_E k)
  have hH_map : ∀ k, (H k).map (algebraMap K E) = H_E k :=
    fun k ↦ map_descendPoly (hHE_coeff k)
  have hH_hom : ∀ k, (H k).IsHomogeneous d := fun k ↦
    (hH_map k ▸ hHE_hom k).of_map (RingHom.injective (algebraMap K E))
  have hH_li : LinearIndependent K H := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have haE : ∑ k : Fin (n + 1), algebraMap K E (a k) • H_E k = 0 := by
      have h0 := congrArg (MvPolynomial.map (algebraMap K E)) ha
      simp only [map_sum, smul_eq_C_mul, map_mul, map_C, map_zero, hH_map] at h0
      simpa only [smul_eq_C_mul] using h0
    have haF : ∑ i : Fin (n + 1),
        (∑ k : Fin (n + 1), algebraMap K E (a k) * M k i) • F i = 0 := by
      rw [← haE]
      simp only [H_E, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_smul]
    have hvec : Matrix.vecMul (fun k ↦ algebraMap K E (a k)) M = 0 := by
      ext i
      exact (Fintype.linearIndependent_iff.mp hF_li) _ haF i
    have ha0 : (fun k ↦ algebraMap K E (a k)) = 0 :=
      Matrix.eq_zero_of_vecMul_eq_zero hM hvec
    intro k
    exact (RingHom.injective (algebraMap K E)) (by simpa using congrFun ha0 k)
  refine ⟨H, hH_hom, hH_li, fun a ha ↦ ?_⟩
  have hsum_hom : (∑ k : Fin (n + 1), a k • H k).IsHomogeneous d :=
    IsHomogeneous.sum Finset.univ _ d fun k _ ↦ by
      rw [smul_eq_C_mul]
      exact (hH_hom k).C_mul (a k)
  refine (isKSmoothHypersurface_map_iff (E := E) hsum_hom).mp ?_
  let orb : Fin (n + 1) → E :=
    fun k ↦ FiniteField.frobeniusOrbitTuple K E (Module.finrank K E) α (Fin.cast hfin.symm k)
  have horb_base :
      LinearIndependent K (FiniteField.frobeniusOrbitTuple K E (Module.finrank K E) α) :=
    (FiniteField.isNormalElement_def K α).mp hα
  have horb_li : LinearIndependent K orb :=
    horb_base.comp (Fin.cast hfin.symm) (Fin.cast_injective hfin.symm)
  let β : E := ∑ k : Fin (n + 1), a k • orb k
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    exact ha (funext ((Fintype.linearIndependent_iff.mp horb_li) a hβ0))
  let b : Fin (n + 1) → E := fun i ↦ β ^ (Fintype.card K ^ (i : ℕ))
  have hb_ne : ∀ i, b i ≠ 0 := fun i ↦ pow_ne_zero (Fintype.card K ^ (i : ℕ)) hβ_ne
  have hb_eq : ∀ i : Fin (n + 1),
      b i = ∑ k : Fin (n + 1), algebraMap K E (a k) * M k i := by
    intro i
    simp only [b, β, orb, Algebra.smul_def, FiniteField.frobeniusOrbitTuple_apply, Fin.val_cast]
    have hpow : (∑ k : Fin (n + 1), algebraMap K E (a k) * α ^ Fintype.card K ^ (k : ℕ)) ^
        Fintype.card K ^ (i : ℕ) =
        ∑ k : Fin (n + 1),
          (algebraMap K E (a k) * α ^ Fintype.card K ^ (k : ℕ)) ^ Fintype.card K ^ (i : ℕ) := by
      rw [← FiniteField.frobeniusLinearMap_pow_apply K E i, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [FiniteField.frobeniusLinearMap_pow_apply]
    rw [hpow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← map_pow, FiniteField.pow_card_pow, ← pow_mul, ← pow_add]
    dsimp only [M]
    rw [frobeniusMooreMatrix_orbit_apply]
  have hpoly_eq : (∑ k : Fin (n + 1), a k • H k).map (algebraMap K E) =
      MvPolynomial.linearSubst M (∑ i : Fin (n + 1), b i • G i) := by
    simp only [map_sum, smul_eq_C_mul, map_mul, map_C, hH_map, H_E, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← map_mul C]
    rw [← Finset.sum_mul, ← map_sum C _ Finset.univ, hb_eq i]
    dsimp only [F]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [hpoly_eq]
  have hbG_hom : (∑ i : Fin (n + 1), b i • G i).IsHomogeneous d :=
    IsHomogeneous.sum Finset.univ _ d fun i _ ↦ by
      rw [smul_eq_C_mul]
      exact (hG_hom i).C_mul (b i)
  exact (isKSmoothHypersurface_linearSubst_iff hbG_hom hM).mpr (hG_smooth b hb_ne)

private theorem exists_isKSmoothLinearSystem_of_finite_self
    {K : Type*} [Field K] [Finite K] (n d : ℕ)
    (hd : 1 ≤ d) (hp : ¬ ringChar K ∣ Nat.gcd d (n + 1)) :
    ∃ F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F := by
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨E, instFieldE, instFintypeE, instAlgE, hfin⟩ :=
    FiniteField.exists_finiteField_extension K (n := n + 1) (by omega)
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement K E
  have hcharE : ringChar E = ringChar K :=
    ringChar.eq_iff.mpr ((Algebra.charP_iff K E (ringChar K)).mp (ringChar.charP K))
  by_cases hpd : ringChar K ∣ d
  · have hpn : ¬ ringChar K ∣ (n + 1) := fun h ↦ hp (Nat.dvd_gcd hpd h)
    have hp_prime : (ringChar K).Prime := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hpr | hp0
      · exact hpr
      · rw [hp0, zero_dvd_iff] at hpd
        omega
    have hd2 : 2 ≤ d := le_trans hp_prime.two_le (Nat.le_of_dvd hd hpd)
    have hodd : d = 2 → ¬ 2 ∣ (n + 1) := by
      rintro rfl
      have hp2 : ringChar K = 2 :=
        le_antisymm (Nat.le_of_dvd (by omega) hpd) hp_prime.two_le
      exact hp2 ▸ hpn
    let G : Fin (n + 1) → MvPolynomial (Fin (n + 1)) E :=
      fun i ↦ (X i : MvPolynomial (Fin (n + 1)) E) ^ (d - 1) * X (succMod n i)
    refine exists_isKSmoothLinearSystem_of_frobenius_orbit n d hfin hα G ?_ ?_ ?_ ?_
    · intro i
      have h1 : ((X i : MvPolynomial (Fin (n + 1)) E) ^ (d - 1)).IsHomogeneous (d - 1) := by
        simpa using (isHomogeneous_X E i).pow (d - 1)
      have h2 : (X (succMod n i) : MvPolynomial (Fin (n + 1)) E).IsHomogeneous 1 :=
        isHomogeneous_X E (succMod n i)
      convert h1.mul h2
      omega
    · exact linearIndependent_kleinMonomials n hd2 hodd
    · intro i
      simp only [G, map_mul, map_pow, frobenius_linearSubst_frobeniusMooreMatrix_X hfin α]
    · intro b hb
      have hpdE : ringChar E ∣ d := hcharE ▸ hpd
      have hpnE : ¬ ringChar E ∣ (n + 1) := hcharE ▸ hpn
      have hsum : (∑ i : Fin (n + 1), b i • G i) =
          ∑ i : Fin (n + 1), C (b i) * X i ^ (d - 1) * X (succMod n i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [G, smul_eq_C_mul, mul_assoc]
      rw [hsum]
      exact isKSmoothHypersurface_klein hd hpdE hpnE hb
  · let G : Fin (n + 1) → MvPolynomial (Fin (n + 1)) E :=
      fun i ↦ (X i : MvPolynomial (Fin (n + 1)) E) ^ d
    refine exists_isKSmoothLinearSystem_of_frobenius_orbit n d hfin hα G ?_ ?_ ?_ ?_
    · intro i
      simpa using (isHomogeneous_X E i).pow d
    · exact linearIndependent_X_pow n hd
    · intro i
      simp only [G, map_pow, frobenius_linearSubst_frobeniusMooreMatrix_X hfin α]
    · intro b hb
      have hpdE : ¬ ringChar E ∣ d := hcharE ▸ hpd
      have hsum : (∑ i : Fin (n + 1), b i • G i) = ∑ i : Fin (n + 1), C (b i) * X i ^ d := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [G, smul_eq_C_mul]
      rw [hsum]
      exact isKSmoothHypersurface_fermat hpdE hb

/-- Over any finite field `K`, for any `r ≤ n` and `d ≥ 1` such that `ringChar K ∤ gcd d (n + 1)`,
there exists a `K`-smooth linear system of projective dimension `r` and degree `d` in `ℙ^n`. -/
theorem exists_isKSmoothLinearSystem_of_finite
    {K : Type*} [Field K] [Finite K] {n r d : ℕ}
    (hr : r ≤ n) (hd : 1 ≤ d) (hp : ¬ ringChar K ∣ Nat.gcd d (n + 1)) :
    ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F :=
  exists_isKSmoothLinearSystem_of_le hr (exists_isKSmoothLinearSystem_of_finite_self n d hd hp)

end FiniteFieldSystem

section Witnesses

/-- Non-vacuity witness over `ZMod 2`: there exist both a `ZMod 2`-smooth `2`-dimensional linear
system of quadrics in `ℙ^2` (`2 ∣ 2` and `2 ∤ 3`) and a `ZMod 2`-smooth pencil of cubics in `ℙ^2`
(`2 ∤ 3`). -/
theorem exists_isKSmoothLinearSystem_zmod_two_witnesses :
    (∃ F : Fin 3 → MvPolynomial (Fin 3) (ZMod 2), IsKSmoothLinearSystem 2 F) ∧
      (∃ G : Fin 2 → MvPolynomial (Fin 3) (ZMod 2), IsKSmoothLinearSystem 3 G) := by
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  refine ⟨?_, ?_⟩
  · exact exists_isKSmoothLinearSystem_of_finite (K := ZMod 2) (n := 2) (r := 2) (d := 2)
      le_rfl (by omega) (by rw [hchar]; decide)
  · exact exists_isKSmoothLinearSystem_of_finite (K := ZMod 2) (n := 2) (r := 1) (d := 3)
      (by omega) (by omega) (by rw [hchar]; decide)

/-- Witness for the Case 2 exponent typo in `main.tex` (line 256):
for `K = ZMod 2` (`q = 2`), `d = 2`, and `n = 2` (so `2 ∣ d` and `2 ∤ n + 1`), the literal
formula `y_i ^ q * y_{i+1}` has total degree `3 ≠ 2 = d` and is not homogeneous of degree `2`. -/
theorem case2_literal_exponent_q_not_homogeneous
    {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hfin : Module.finrank (ZMod 2) E = 3)
    {α : E} (hα : FiniteField.IsNormalElement (ZMod 2) α)
    (i : Fin 3) :
    let y : Fin 3 → MvPolynomial (Fin 3) E :=
      fun j ↦ MvPolynomial.linearSubst
        (Matrix.frobeniusMooreMatrix (Fintype.card (ZMod 2))
          (FiniteField.frobeniusOrbitTuple (ZMod 2) E 3 α))
        (X j)
    let F_lit := y i ^ Fintype.card (ZMod 2) * y (succMod 2 i)
    F_lit.totalDegree = 3 ∧ ¬ F_lit.IsHomogeneous 2 := by
  intro y F_lit
  let M :=
    Matrix.frobeniusMooreMatrix (Fintype.card (ZMod 2))
      (FiniteField.frobeniusOrbitTuple (ZMod 2) E 3 α)
  have hM : M.det ≠ 0 := det_frobeniusMooreMatrix_ne_zero hfin hα
  have hinj := linearSubst_injective_of_det_ne_zero hM
  have hy_ne : ∀ j : Fin 3, y j ≠ 0 := fun j hj ↦
    X_ne_zero j (hinj (by simpa [y, M] using hj))
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hF_ne : F_lit ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hy_ne i)) (hy_ne (succMod 2 i))
  have hy_hom : ∀ j : Fin 3, (y j).IsHomogeneous 1 :=
    fun j ↦ (isHomogeneous_X E j).linearSubst M
  have hF_hom3 : F_lit.IsHomogeneous 3 := by
    change (y i ^ Fintype.card (ZMod 2) * y (succMod 2 i)).IsHomogeneous 3
    rw [hq]
    convert ((hy_hom i).pow 2).mul (hy_hom (succMod 2 i))
  refine ⟨hF_hom3.totalDegree hF_ne, fun hF_hom2 ↦ ?_⟩
  have h32 : 3 = 2 := hF_hom3.inj_right hF_hom2 hF_ne
  omega

/-- Non-vacuity of `case2_literal_exponent_q_not_homogeneous`: there exist a cubic extension
`E / ZMod 2` and a normal element `α ∈ E` witnessing
`F_lit.totalDegree = 3 ∧ ¬ F_lit.IsHomogeneous 2`. -/
theorem exists_case2_literal_exponent_q_not_homogeneous :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E),
      Module.finrank (ZMod 2) E = 3 ∧
        ∃ α : E, FiniteField.IsNormalElement (ZMod 2) α ∧
          ∀ i : Fin 3,
            let y : Fin 3 → MvPolynomial (Fin 3) E :=
              fun j ↦ MvPolynomial.linearSubst
                (Matrix.frobeniusMooreMatrix (Fintype.card (ZMod 2))
                  (FiniteField.frobeniusOrbitTuple (ZMod 2) E 3 α))
                (X j)
            let F_lit := y i ^ Fintype.card (ZMod 2) * y (succMod 2 i)
            F_lit.totalDegree = 3 ∧ ¬ F_lit.IsHomogeneous 2 := by
  obtain ⟨E, instF, _, instA, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (n := 3) (by omega)
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement (ZMod 2) E
  exact ⟨E, instF, instA, hfin, α, hα, fun i ↦ case2_literal_exponent_q_not_homogeneous hfin hα i⟩

end Witnesses

end Papers.arxiv_2207_00918
