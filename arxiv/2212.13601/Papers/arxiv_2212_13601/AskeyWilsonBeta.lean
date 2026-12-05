module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.Basic
public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rogers--Szegő Linearization and the Symmetric Askey--Wilson $q$-Beta Integral

Foundational $q$-orthogonal polynomial and $q$-beta integral identities used in Section 3
(, Eqs. (263) and (295)--(306)) of El Moize, Mouayn, and Ahbli
(`arXiv:2212.13601v1`):

1. **Rogers--Szegő linearization (`rogersSzegoR`, `rogersSzegoR_mul_rogersSzegoR`)**:
   $h_p(z \mid q)\,h_r(z \mid q) = \sum_{k=0}^r \binom{p}{k}_q \binom{r}{k}_q (q; q)_k\,z^k\,
   h_{p + r - 2k}(z \mid q)$.
2. **Rogers--Szegő orthogonality against the Jacobi triple product
   (`integral_jtp_mul_rogersSzego_trig`)**:
   $\int_{-\pi}^\pi (q, e^{2i\theta}, e^{-2i\theta}; q)_\infty\,e^{-i(p+r)\theta}\,
   h_p(e^{2i\theta} \mid q)\,h_r(e^{2i\theta} \mid q)\,d\theta = \delta_{p,r}\,4\pi\,(q; q)_p$.

## Main declarations

* `Papers.arxiv_2212_13601.rogersSzegoR`, `Papers.arxiv_2212_13601.rogersSzegoR_def`,
  `Papers.arxiv_2212_13601.rogersSzegoR_mul_rogersSzegoR`.
* `Papers.arxiv_2212_13601.hasSum_inv_qPochhammer_pair_trig`,
  `Papers.arxiv_2212_13601.integral_jtp_mul_rogersSzego_trig`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

section RogersSzegoLinearization

/-- Rogers--Szegő polynomial $h_n(z \mid q) = \sum_{k=0}^n \binom{n}{k}_q z^k$ over an
arbitrary commutative ring `R`. -/
def rogersSzegoR {R : Type*} [CommRing R] (n : ℕ) (z q : R) : R :=
  ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * z ^ k

theorem rogersSzegoR_def {R : Type*} [CommRing R] (n : ℕ) (z q : R) :
    rogersSzegoR n z q = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * z ^ k := rfl

private lemma rogersSzegoR_zero {R : Type*} [CommRing R] (z q : R) :
    rogersSzegoR 0 z q = 1 := by
  simp [rogersSzegoR]

private lemma rogersSzegoR_one {R : Type*} [CommRing R] (z q : R) :
    rogersSzegoR 1 z q = 1 + z := by
  rw [rogersSzegoR, Finset.sum_range_succ, Finset.sum_range_one]
  simp

private lemma one_sub_pow_mul_qBinom_succ_R {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1) =
      (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k := by
  by_cases hkn : k ≤ n
  · have h1 := QAnalogue.qBinom_succ_succ q n k
    have h2 := QAnalogue.qBinom_succ_succ' q n k
    have hexp : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1)
        = QAnalogue.qBinom q (n + 1) (k + 1) -
            q ^ (k + 1) * QAnalogue.qBinom q (n + 1) (k + 1) := by ring
      _ = (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) + QAnalogue.qBinom q n k) -
            q ^ (k + 1) *
              (QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k) := by
          rw [← h1, ← h2]
      _ = (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k := by
          rw [mul_add, ← mul_assoc, hexp]; ring
  · push Not at hkn
    rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), QAnalogue.qBinom_eq_zero_of_lt q hkn,
      mul_zero, mul_zero]

private lemma rogersSzegoR_succ_succ {R : Type*} [CommRing R] (n : ℕ) (z q : R) :
    rogersSzegoR (n + 2) z q =
      (1 + z) * rogersSzegoR (n + 1) z q - (1 - q ^ (n + 1)) * z * rogersSzegoR n z q := by
  rw [rogersSzegoR, rogersSzegoR, rogersSzegoR,
    Finset.sum_range_succ' (fun k ↦ QAnalogue.qBinom q (n + 2) k * z ^ k) (n + 2),
    Finset.sum_range_succ' (fun k ↦ QAnalogue.qBinom q (n + 1) k * z ^ k) (n + 1)]
  simp only [QAnalogue.qBinom_zero_right, pow_zero, mul_one]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm]
  have hsplit : (∑ k ∈ Finset.range (n + 2), QAnalogue.qBinom q (n + 2) (k + 1) * z ^ (k + 1)) =
      (∑ k ∈ Finset.range (n + 1),
        (q ^ (k + 1) * QAnalogue.qBinom q (n + 1) (k + 1) + QAnalogue.qBinom q (n + 1) k) *
          z ^ (k + 1)) +
        QAnalogue.qBinom q (n + 1) (n + 1) * z ^ (n + 2) := by
    rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
    · rw [QAnalogue.qBinom_succ_succ]
    · rw [QAnalogue.qBinom_self, QAnalogue.qBinom_self]
  have hshift :
      (∑ k ∈ Finset.range (n + 1), (1 + z) * (QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 1))) =
        (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 1)) +
          (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ z (k + 1)]; ring
  have hshift2 :
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 2)) =
        (∑ k ∈ Finset.range n, QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 2)) +
          QAnalogue.qBinom q (n + 1) (n + 1) * z ^ (n + 2) :=
    Finset.sum_range_succ _ n
  have hshift3 :
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) k * z ^ (k + 1)) =
        z + ∑ k ∈ Finset.range n, QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 2) := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [QAnalogue.qBinom_zero_right, zero_add, pow_one, one_mul]
  have htail :
      (∑ k ∈ Finset.range (n + 1),
          (1 - q ^ (n + 1)) * z * (QAnalogue.qBinom q n k * z ^ k)) =
        ∑ k ∈ Finset.range (n + 1),
          ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1)) * z ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_sub_pow_mul_qBinom_succ_R, pow_succ z k]
    ring
  rw [hsplit, hshift, hshift2, htail]
  have hdiff :
      (∑ k ∈ Finset.range (n + 1),
          (q ^ (k + 1) * QAnalogue.qBinom q (n + 1) (k + 1) + QAnalogue.qBinom q (n + 1) k) *
            z ^ (k + 1)) =
        (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 1)) +
          (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) k * z ^ (k + 1)) -
          ∑ k ∈ Finset.range (n + 1),
            ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1)) * z ^ (k + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff, hshift3]
  ring

private lemma rogersSzegoR_mul_one_add {R : Type*} [CommRing R] (m : ℕ) (z q : R) :
    rogersSzegoR m z q * (1 + z) =
      rogersSzegoR (m + 1) z q + (1 - q ^ m) * z * rogersSzegoR (m - 1) z q := by
  cases m with
  | zero =>
    rw [rogersSzegoR_zero, rogersSzegoR_one, pow_zero, sub_self]
    ring
  | succ m =>
    have h := rogersSzegoR_succ_succ m z q
    simp only [Nat.add_sub_cancel]
    linear_combination -h

private lemma one_sub_pow_mul_qBinom_succ_right {R : Type*} [CommRing R] (q : R) (n k : ℕ)
    (hkn : k ≤ n) :
    (1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1) =
      (1 - q ^ (n + 1 - k)) * QAnalogue.qBinom q (n + 1) k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_one, QAnalogue.qBinom_one_right, Nat.sub_zero,
        QAnalogue.qBinom_zero_right, mul_one]
      rw [QAnalogue.one_sub_mul_qInt]
    | succ k =>
      have hk_le : k ≤ n := by omega
      have h2 := QAnalogue.qBinom_succ_succ' q (n + 1) k
      have h3 := one_sub_pow_mul_qBinom_succ_R q (n + 1) (k + 1)
      have hih := ih k hk_le
      have hexp : q ^ (n + 1 - k) * q ^ (k + 1) = q ^ (n + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [show n + 1 + 1 - (k + 1) = n + 1 - k by omega, h3, h2]
      calc (1 - q ^ (n + 1 + 1)) * QAnalogue.qBinom q (n + 1) (k + 1)
          = (1 - q ^ (n + 1 - k)) * QAnalogue.qBinom q (n + 1) (k + 1) +
              q ^ (n + 1 - k) * ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1)) := by
            rw [← mul_assoc (q ^ (n + 1 - k)), mul_sub (q ^ (n + 1 - k)) 1 (q ^ (k + 1)),
              mul_one, hexp]
            ring
        _ = (1 - q ^ (n + 1 - k)) * QAnalogue.qBinom q (n + 1) (k + 1) +
              q ^ (n + 1 - k) * ((1 - q ^ (n + 1 - k)) * QAnalogue.qBinom q (n + 1) k) := by
            rw [hih]
        _ = _ := by ring

private lemma rogersSzegoR_lin_coeff_step {R : Type*} [CommRing R] (q : R) (p r k : ℕ)
    (hkp : k + 1 ≤ p) (hkr : k + 1 ≤ r + 1) :
    QAnalogue.qBinom q p (k + 1) * QAnalogue.qBinom q (r + 1) (k + 1) *
        TauCeti.qPochhammer q q (k + 1) +
      (1 - q ^ (p + (r + 1) - 2 * k)) *
        (QAnalogue.qBinom q p k * QAnalogue.qBinom q (r + 1) k * TauCeti.qPochhammer q q k) -
      (1 - q ^ (r + 1)) *
        (QAnalogue.qBinom q p k * QAnalogue.qBinom q r k * TauCeti.qPochhammer q q k) =
    QAnalogue.qBinom q p (k + 1) * QAnalogue.qBinom q (r + 2) (k + 1) *
      TauCeti.qPochhammer q q (k + 1) := by
  have hp_sub : (p - 1) + 1 = p := by omega
  have hp_rel : (1 - q ^ (k + 1)) * QAnalogue.qBinom q p (k + 1) =
      (1 - q ^ (p - k)) * QAnalogue.qBinom q p k := by
    have h := one_sub_pow_mul_qBinom_succ_right q (p - 1) k (by omega)
    rwa [hp_sub] at h
  have hr_rel : (1 - q ^ (k + 1)) * QAnalogue.qBinom q (r + 1) (k + 1) =
      (1 - q ^ (r + 1 - k)) * QAnalogue.qBinom q (r + 1) k :=
    one_sub_pow_mul_qBinom_succ_right q r k (by omega)
  have hr_rec : QAnalogue.qBinom q (r + 2) (k + 1) =
      QAnalogue.qBinom q (r + 1) (k + 1) + q ^ (r + 1 - k) * QAnalogue.qBinom q (r + 1) k :=
    QAnalogue.qBinom_succ_succ' q (r + 1) k
  have hr_rel2 : (1 - q ^ (r + 1)) * QAnalogue.qBinom q r k =
      (1 - q ^ (k + 1)) * QAnalogue.qBinom q (r + 1) (k + 1) :=
    (one_sub_pow_mul_qBinom_succ_R q r k).symm
  have hexp : q ^ (r + 1 - k) * q ^ (p - k) = q ^ (p + (r + 1) - 2 * k) := by
    rw [← pow_add]; congr 1; omega
  rw [TauCeti.qPochhammer_succ q q k, ← pow_succ' q k, hr_rec]
  calc QAnalogue.qBinom q p (k + 1) * QAnalogue.qBinom q (r + 1) (k + 1) *
          (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1))) +
        (1 - q ^ (p + (r + 1) - 2 * k)) *
          (QAnalogue.qBinom q p k * QAnalogue.qBinom q (r + 1) k * TauCeti.qPochhammer q q k) -
        (1 - q ^ (r + 1)) *
          (QAnalogue.qBinom q p k * QAnalogue.qBinom q r k * TauCeti.qPochhammer q q k)
      = TauCeti.qPochhammer q q k * (QAnalogue.qBinom q p (k + 1) *
          ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (r + 1) (k + 1)) +
          (1 - q ^ (p + (r + 1) - 2 * k)) * QAnalogue.qBinom q p k * QAnalogue.qBinom q (r + 1) k -
          QAnalogue.qBinom q p k * ((1 - q ^ (r + 1)) * QAnalogue.qBinom q r k)) := by ring
    _ = TauCeti.qPochhammer q q k * (QAnalogue.qBinom q p (k + 1) *
          ((1 - q ^ (r + 1 - k)) * QAnalogue.qBinom q (r + 1) k) +
          (1 - q ^ (p + (r + 1) - 2 * k)) * QAnalogue.qBinom q p k * QAnalogue.qBinom q (r + 1) k -
          QAnalogue.qBinom q p k * ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (r + 1) (k + 1))) := by
        rw [hr_rel2]
        congr 2
        rw [hr_rel]
    _ = TauCeti.qPochhammer q q k * (QAnalogue.qBinom q p (k + 1) *
          ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (r + 1) (k + 1)) +
          ((1 - q ^ (p + (r + 1) - 2 * k)) - (1 - q ^ (r + 1 - k))) *
            QAnalogue.qBinom q p k * QAnalogue.qBinom q (r + 1) k) := by
        rw [hr_rel]; ring
    _ = TauCeti.qPochhammer q q k * (QAnalogue.qBinom q p (k + 1) *
          ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (r + 1) (k + 1)) +
          q ^ (r + 1 - k) * ((1 - q ^ (p - k)) * QAnalogue.qBinom q p k) *
            QAnalogue.qBinom q (r + 1) k) := by
        have hid : (1 - q ^ (p + (r + 1) - 2 * k)) - (1 - q ^ (r + 1 - k)) =
            q ^ (r + 1 - k) * (1 - q ^ (p - k)) := by
          rw [mul_sub, mul_one, hexp]; ring
        rw [hid]; ring
    _ = QAnalogue.qBinom q p (k + 1) *
          (QAnalogue.qBinom q (r + 1) (k + 1) + q ^ (r + 1 - k) * QAnalogue.qBinom q (r + 1) k) *
          (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1))) := by
        rw [← hp_rel]; ring

/-- Linearization identity for Rogers--Szegő polynomials in any commutative ring `R`:
$h_p(z \mid q)\,h_r(z \mid q) = \sum_{k=0}^r \binom{p}{k}_q \binom{r}{k}_q (q; q)_k\,z^k\,
h_{p + r - 2k}(z \mid q)$. -/
theorem rogersSzegoR_mul_rogersSzegoR {R : Type*} [CommRing R] (p r : ℕ) (z q : R) :
    rogersSzegoR p z q * rogersSzegoR r z q =
      ∑ k ∈ Finset.range (r + 1),
        QAnalogue.qBinom q p k * QAnalogue.qBinom q r k * TauCeti.qPochhammer q q k *
          z ^ k * rogersSzegoR (p + r - 2 * k) z q := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r
    · simp [rogersSzegoR_zero]
    · rw [rogersSzegoR_one, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, pow_zero, mul_one,
        pow_one, QAnalogue.qBinom_self, TauCeti.qPochhammer_one]
      have h1 : QAnalogue.qBinom q p 1 * (1 - q) = 1 - q ^ p := by
        cases p with
        | zero => simp
        | succ p =>
          rw [QAnalogue.qBinom_one_right, mul_comm (QAnalogue.qInt _ _),
            QAnalogue.one_sub_mul_qInt]
      rw [show p + (0 + 1) - 2 * 0 = p + 1 by omega,
        show p + (0 + 1) - 2 = p - 1 by omega]
      calc rogersSzegoR p z q * (1 + z)
          = rogersSzegoR (p + 1) z q + (1 - q ^ p) * z * rogersSzegoR (p - 1) z q :=
            rogersSzegoR_mul_one_add p z q
        _ = rogersSzegoR (p + 1) z q +
              QAnalogue.qBinom q p 1 * (1 - q) * z * rogersSzegoR (p - 1) z q := by
            rw [h1]
        _ = _ := by ring
    · have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      rw [rogersSzegoR_succ_succ r z q, mul_sub,
        mul_left_comm (rogersSzegoR p z q) (1 + z) (rogersSzegoR (r + 1) z q),
        mul_left_comm (rogersSzegoR p z q) ((1 - q ^ (r + 1)) * z) (rogersSzegoR r z q),
        ih1, ih0, mul_comm (1 + z), Finset.sum_mul, Finset.mul_sum]
      let c : ℕ → ℕ → R := fun m k ↦
        QAnalogue.qBinom q p k * QAnalogue.qBinom q m k * TauCeti.qPochhammer q q k
      have hterm1 :
          (∑ k ∈ Finset.range (r + 2),
              c (r + 1) k * z ^ k * rogersSzegoR (p + (r + 1) - 2 * k) z q * (1 + z)) =
            (∑ k ∈ Finset.range (r + 2),
              c (r + 1) k * z ^ k * rogersSzegoR (p + (r + 2) - 2 * k) z q) +
            ∑ k ∈ Finset.range (r + 2),
              (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k * z ^ (k + 1) *
                rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ r + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        by_cases hkp : k ≤ p
        · rw [mul_assoc (c (r + 1) k * z ^ k), rogersSzegoR_mul_one_add,
            show p + (r + 1) - 2 * k + 1 = p + (r + 2) - 2 * k by omega,
            show p + (r + 1) - 2 * k - 1 = p + (r + 2) - 2 * (k + 1) by omega,
            pow_succ z k]
          ring
        · push Not at hkp
          simp [c, QAnalogue.qBinom_eq_zero_of_lt q hkp]
      have hsplit1 :
          (∑ k ∈ Finset.range (r + 2),
              c (r + 1) k * z ^ k * rogersSzegoR (p + (r + 2) - 2 * k) z q) =
            rogersSzegoR (p + (r + 2)) z q +
              ∑ k ∈ Finset.range (r + 1),
                c (r + 1) (k + 1) * z ^ (k + 1) *
                  rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q := by
        rw [Finset.sum_range_succ' _ (r + 1), add_comm]
        simp [c]
      have hsplit2 :
          (∑ k ∈ Finset.range (r + 2),
              (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k * z ^ (k + 1) *
                rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) =
            (∑ k ∈ Finset.range (r + 1),
              (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k * z ^ (k + 1) *
                rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) +
            c (r + 2) (r + 2) * z ^ (r + 2) *
              rogersSzegoR (p + (r + 2) - 2 * (r + 2)) z q := by
        rw [Finset.sum_range_succ _ (r + 1)]
        congr 1
        by_cases hpr : r + 2 ≤ p
        · have heq : p + (r + 1) - 2 * (r + 1) = p - (r + 1) := by omega
          have hrel : (1 - q ^ (p - (r + 1))) * QAnalogue.qBinom q p (r + 1) =
              (1 - q ^ (r + 2)) * QAnalogue.qBinom q p (r + 2) := by
            have h := one_sub_pow_mul_qBinom_succ_right q (p - 1) (r + 1) (by omega)
            rw [show p - 1 + 1 = p by omega] at h
            exact h.symm
          simp only [c, QAnalogue.qBinom_self, mul_one, heq, TauCeti.qPochhammer_succ q q (r + 1),
            ← pow_succ' q (r + 1)]
          calc (1 - q ^ (p - (r + 1))) *
                (QAnalogue.qBinom q p (r + 1) * TauCeti.qPochhammer q q (r + 1)) *
                z ^ (r + 2) * rogersSzegoR (p + (r + 2) - 2 * (r + 2)) z q
              = ((1 - q ^ (p - (r + 1))) * QAnalogue.qBinom q p (r + 1)) *
                  TauCeti.qPochhammer q q (r + 1) * z ^ (r + 2) *
                  rogersSzegoR (p + (r + 2) - 2 * (r + 2)) z q := by ring
            _ = _ := by rw [hrel]; ring
        · push Not at hpr
          by_cases hpr1 : r + 1 ≤ p
          · have hp_eq : p = r + 1 := by omega
            subst hp_eq
            have heq0 : r + 1 + (r + 1) - 2 * (r + 1) = 0 := by omega
            simp [c, heq0]
          · push Not at hpr1
            simp [c, QAnalogue.qBinom_eq_zero_of_lt q hpr1, QAnalogue.qBinom_eq_zero_of_lt q hpr]
      have hterm2 :
          (∑ k ∈ Finset.range (r + 1),
              (1 - q ^ (r + 1)) * z * (c r k * z ^ k * rogersSzegoR (p + r - 2 * k) z q)) =
            ∑ k ∈ Finset.range (r + 1),
              (1 - q ^ (r + 1)) * c r k * z ^ (k + 1) *
                rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show p + r - 2 * k = p + (r + 2) - 2 * (k + 1) by omega, pow_succ z k]
        ring
      have hrhs :
          (∑ k ∈ Finset.range (r + 3),
              QAnalogue.qBinom q p k * QAnalogue.qBinom q (r + 2) k * TauCeti.qPochhammer q q k *
                z ^ k * rogersSzegoR (p + (r + 2) - 2 * k) z q) =
            rogersSzegoR (p + (r + 2)) z q +
              (∑ k ∈ Finset.range (r + 1),
                c (r + 2) (k + 1) * z ^ (k + 1) *
                  rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) +
              c (r + 2) (r + 2) * z ^ (r + 2) *
                rogersSzegoR (p + (r + 2) - 2 * (r + 2)) z q := by
        rw [Finset.sum_range_succ _ (r + 2), Finset.sum_range_succ' _ (r + 1)]
        simp only [c, QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, pow_zero, mul_one]
        rw [show p + (r + 2) - 2 * 0 = p + (r + 2) by omega]
        ring
      rw [hterm1, hsplit1, hsplit2, hterm2, hrhs]
      have hmid :
          (∑ k ∈ Finset.range (r + 1),
              c (r + 1) (k + 1) * z ^ (k + 1) *
                rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) +
            (∑ k ∈ Finset.range (r + 1),
              (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k * z ^ (k + 1) *
                rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) -
            (∑ k ∈ Finset.range (r + 1),
              (1 - q ^ (r + 1)) * c r k * z ^ (k + 1) *
                rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) =
          ∑ k ∈ Finset.range (r + 1),
            c (r + 2) (k + 1) * z ^ (k + 1) *
              rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k + 1 ≤ r + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        by_cases hkp : k + 1 ≤ p
        · have hstep := rogersSzegoR_lin_coeff_step q p r k hkp hk'
          change (c (r + 1) (k + 1) + (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k -
              (1 - q ^ (r + 1)) * c r k) = c (r + 2) (k + 1) at hstep
          calc c (r + 1) (k + 1) * z ^ (k + 1) * rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q +
                (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k * z ^ (k + 1) *
                  rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q -
                (1 - q ^ (r + 1)) * c r k * z ^ (k + 1) *
                  rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q
              = (c (r + 1) (k + 1) + (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k -
                  (1 - q ^ (r + 1)) * c r k) *
                  (z ^ (k + 1) * rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) := by ring
            _ = _ := by rw [hstep]; ring
        · push Not at hkp
          by_cases hkp0 : k ≤ p
          · have hpeq : k = p := by omega
            subst hpeq
            have hsub0 : k + (r + 1) - 2 * k = r + 1 - k := by omega
            have hr_rel : (1 - q ^ (r + 1 - k)) * QAnalogue.qBinom q (r + 1) k =
                (1 - q ^ (k + 1)) * QAnalogue.qBinom q (r + 1) (k + 1) :=
              (one_sub_pow_mul_qBinom_succ_right q r k (by omega)).symm
            have hr_rel2 : (1 - q ^ (r + 1)) * QAnalogue.qBinom q r k =
                (1 - q ^ (k + 1)) * QAnalogue.qBinom q (r + 1) (k + 1) :=
              (one_sub_pow_mul_qBinom_succ_R q r k).symm
            dsimp only [c]
            rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self k), hsub0]
            calc 0 * QAnalogue.qBinom q (r + 1) (k + 1) * TauCeti.qPochhammer q q (k + 1) *
                    z ^ (k + 1) * rogersSzegoR (k + (r + 2) - 2 * (k + 1)) z q +
                  (1 - q ^ (r + 1 - k)) *
                    (QAnalogue.qBinom q k k * QAnalogue.qBinom q (r + 1) k *
                      TauCeti.qPochhammer q q k) * z ^ (k + 1) *
                    rogersSzegoR (k + (r + 2) - 2 * (k + 1)) z q -
                  (1 - q ^ (r + 1)) *
                    (QAnalogue.qBinom q k k * QAnalogue.qBinom q r k *
                      TauCeti.qPochhammer q q k) * z ^ (k + 1) *
                    rogersSzegoR (k + (r + 2) - 2 * (k + 1)) z q
                = QAnalogue.qBinom q k k * TauCeti.qPochhammer q q k *
                    ((1 - q ^ (r + 1 - k)) * QAnalogue.qBinom q (r + 1) k -
                      (1 - q ^ (r + 1)) * QAnalogue.qBinom q r k) * z ^ (k + 1) *
                    rogersSzegoR (k + (r + 2) - 2 * (k + 1)) z q := by ring
              _ = _ := by rw [hr_rel, hr_rel2]; ring
          · push Not at hkp0
            simp [c, QAnalogue.qBinom_eq_zero_of_lt q hkp,
              QAnalogue.qBinom_eq_zero_of_lt q hkp0]
      calc rogersSzegoR (p + (r + 2)) z q +
              (∑ k ∈ Finset.range (r + 1),
                c (r + 1) (k + 1) * z ^ (k + 1) *
                  rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) +
            ((∑ k ∈ Finset.range (r + 1),
                (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k * z ^ (k + 1) *
                  rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) +
              c (r + 2) (r + 2) * z ^ (r + 2) *
                rogersSzegoR (p + (r + 2) - 2 * (r + 2)) z q) -
            (∑ k ∈ Finset.range (r + 1),
              (1 - q ^ (r + 1)) * c r k * z ^ (k + 1) *
                rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q)
          = rogersSzegoR (p + (r + 2)) z q +
              ((∑ k ∈ Finset.range (r + 1),
                  c (r + 1) (k + 1) * z ^ (k + 1) *
                    rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) +
                (∑ k ∈ Finset.range (r + 1),
                  (1 - q ^ (p + (r + 1) - 2 * k)) * c (r + 1) k * z ^ (k + 1) *
                    rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q) -
                (∑ k ∈ Finset.range (r + 1),
                  (1 - q ^ (r + 1)) * c r k * z ^ (k + 1) *
                    rogersSzegoR (p + (r + 2) - 2 * (k + 1)) z q)) +
              c (r + 2) (r + 2) * z ^ (r + 2) *
                rogersSzegoR (p + (r + 2) - 2 * (r + 2)) z q := by ring
        _ = _ := by rw [hmid]

end RogersSzegoLinearization

section RogersSzegoOrthogonality

private noncomputable def jtpWeight {K : Type*} [Field K] (q : K) (m : ℤ) : K :=
  (-1 : K) ^ m * q ^ (m * (m - 1) / 2) * (1 + q ^ m)

private lemma int_exp_sub_ident (M j : ℕ) :
    ((M : ℤ) - (j : ℤ)) * (((M : ℤ) - (j : ℤ)) - 1) / 2 + ((M : ℤ) - (j : ℤ)) =
      (((M + 1).choose 2 + j.choose 2 : ℕ) : ℤ) - ((M * j : ℕ) : ℤ) := by
  have h1 : 2 * (((M : ℤ) - (j : ℤ)) * (((M : ℤ) - (j : ℤ)) - 1) / 2) =
      ((M : ℤ) - (j : ℤ)) * (((M : ℤ) - (j : ℤ)) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have h2 : 2 * ((M + 1).choose 2 : ℤ) = (M : ℤ) * ((M : ℤ) + 1) := by
    have h : 2 * ((M + 1) * (M + 1 - 1) / 2) = (M + 1) * (M + 1 - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (M + 1)).two_dvd
    rw [← Nat.choose_two_right, Nat.add_sub_cancel] at h
    have h' : (2 * ((M + 1).choose 2 : ℤ)) = ((M + 1 : ℕ) : ℤ) * (M : ℤ) := by exact_mod_cast h
    linarith
  have h3 : 2 * (j.choose 2 : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
    cases j with
    | zero => simp
    | succ j =>
      have h : 2 * ((j + 1) * (j + 1 - 1) / 2) = (j + 1) * (j + 1 - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (j + 1)).two_dvd
      rw [← Nat.choose_two_right, Nat.add_sub_cancel] at h
      have h' : (2 * ((j + 1).choose 2 : ℤ)) = ((j + 1 : ℕ) : ℤ) * (j : ℤ) := by exact_mod_cast h
      have hjcast : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; rfl
      rw [hjcast] at h' ⊢
      linear_combination h'
  push_cast
  have h4 : 2 * (((M : ℤ) - (j : ℤ)) * (((M : ℤ) - (j : ℤ)) - 1) / 2 + ((M : ℤ) - (j : ℤ))) =
      2 * (((M + 1).choose 2 : ℤ) + (j.choose 2 : ℤ) - (M : ℤ) * (j : ℤ)) := by
    linear_combination h1 - h2 - h3
  omega

private lemma sum_jtpWeight_mul_qBinom_even {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (M : ℕ) :
    (∑ j ∈ Finset.range (2 * M + 1),
        jtpWeight q ((M : ℤ) - (j : ℤ)) * QAnalogue.qBinom q (2 * M) j) =
      if M = 0 then 2 else 0 := by
  cases M with
  | zero =>
    simp [jtpWeight]
    norm_num
  | succ M =>
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero M h))]
    have hsplit :
        (∑ j ∈ Finset.range (2 * (M + 1) + 1),
            jtpWeight q (((M + 1 : ℕ) : ℤ) - (j : ℤ)) * QAnalogue.qBinom q (2 * (M + 1)) j) =
          (∑ j ∈ Finset.range (2 * (M + 1) + 1),
            (-1 : K) ^ (((M + 1 : ℕ) : ℤ) - (j : ℤ)) *
              q ^ ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) * ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) - 1) / 2) *
              QAnalogue.qBinom q (2 * (M + 1)) j) +
          ∑ j ∈ Finset.range (2 * (M + 1) + 1),
            (-1 : K) ^ (((M + 1 : ℕ) : ℤ) - (j : ℤ)) *
              q ^ ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) * ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) - 1) / 2 +
                (((M + 1 : ℕ) : ℤ) - (j : ℤ))) *
              QAnalogue.qBinom q (2 * (M + 1)) j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      unfold jtpWeight
      rw [zpow_add₀ hq]
      ring
    have hsum1 :
        (∑ j ∈ Finset.range (2 * (M + 1) + 1),
            (-1 : K) ^ (((M + 1 : ℕ) : ℤ) - (j : ℤ)) *
              q ^ ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) * ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) - 1) / 2) *
              QAnalogue.qBinom q (2 * (M + 1)) j) =
          (-1 : K) ^ (M + 1) * q ^ ((M + 1).choose 2) *
            TauCeti.qPochhammer ((q ^ M)⁻¹) q (2 * (M + 1)) := by
      rw [QCalculus.qPochhammer_eq_sum_qBinom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : (((M + 1 : ℕ) : ℤ) - (j : ℤ)) * ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) - 1) / 2 =
          (((M + 1).choose 2 + j.choose 2 : ℕ) : ℤ) - ((M * j : ℕ) : ℤ) := by
        have h := int_exp_sub_ident (M + 1) j
        have hch : (M + 2).choose 2 = (M + 1).choose 2 + (M + 1) := by
          rw [Nat.choose_succ_succ' (M + 1) 1, Nat.choose_one_right, add_comm]
        rw [hch] at h
        push_cast at h ⊢
        linarith
      have hsign : (-1 : K) ^ (((M + 1 : ℕ) : ℤ) - (j : ℤ)) =
          (-1 : K) ^ (M + 1) * (-1 : K) ^ j := by
        rw [zpow_sub₀ (by norm_num : (-1 : K) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv]
        congr 1
        rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          simp [pow_add, pow_mul, ← mul_pow]
      rw [hexp, zpow_sub₀ hq, zpow_natCast, zpow_natCast, pow_add, inv_pow, ← pow_mul, hsign]
      ring
    have hsum2 :
        (∑ j ∈ Finset.range (2 * (M + 1) + 1),
            (-1 : K) ^ (((M + 1 : ℕ) : ℤ) - (j : ℤ)) *
              q ^ ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) * ((((M + 1 : ℕ) : ℤ) - (j : ℤ)) - 1) / 2 +
                (((M + 1 : ℕ) : ℤ) - (j : ℤ))) *
              QAnalogue.qBinom q (2 * (M + 1)) j) =
          (-1 : K) ^ (M + 1) * q ^ ((M + 2).choose 2) *
            TauCeti.qPochhammer ((q ^ (M + 1))⁻¹) q (2 * (M + 1)) := by
      rw [QCalculus.qPochhammer_eq_sum_qBinom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp := int_exp_sub_ident (M + 1) j
      have hsign : (-1 : K) ^ (((M + 1 : ℕ) : ℤ) - (j : ℤ)) =
          (-1 : K) ^ (M + 1) * (-1 : K) ^ j := by
        rw [zpow_sub₀ (by norm_num : (-1 : K) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv]
        congr 1
        rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          simp [pow_add, pow_mul, ← mul_pow]
      rw [hexp, zpow_sub₀ hq, zpow_natCast, zpow_natCast, pow_add, inv_pow, ← pow_mul, hsign]
      ring
    rw [hsplit, hsum1, hsum2,
      QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq (by omega : M < 2 * (M + 1)),
      QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq (by omega : M + 1 < 2 * (M + 1)),
      mul_zero, mul_zero, add_zero]

private lemma summable_norm_jtpWeight {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Summable fun m : ℤ ↦ ‖jtpWeight q m‖ := by
  have h1 := QCalculus.summable_norm_jacobi_triple_product hq1 (one_ne_zero : (1 : ℂ) ≠ 0)
  have h2 := QCalculus.summable_norm_jacobi_triple_product hq1 hq0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (h1.add h2)
  unfold jtpWeight
  rw [mul_add, mul_one]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp
  · simp

private lemma hasSum_jtp_trig {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (θ : ℝ) :
    HasSum (fun m : ℤ ↦ jtpWeight q m * Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I))
      (TauCeti.qPochhammerInf q q *
        TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) q *
        TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) q) := by
  set w : ℂ := Complex.exp (2 * (θ : ℂ) * Complex.I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hwinv : w⁻¹ = Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hs1 := QCalculus.hasSum_jacobi_triple_product hq1 hw_ne
  have hs2 : HasSum (fun m : ℤ ↦ (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * m / 2) * w ^ (m + 1) * w⁻¹)
      ((TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf w q *
        TauCeti.qPochhammerInf (q / w) q) * w⁻¹) := by
    have hshift := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hs1
    refine (hshift.mul_right w⁻¹).congr_fun fun m ↦ ?_
    simp [add_sub_cancel_right]
  have hsub := hs1.sub hs2
  have hrhs :
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (q / w) q -
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (q / w) q *
          w⁻¹ =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf w⁻¹ q := by
    have hq_div : q / w = w⁻¹ * q := by rw [div_eq_mul_inv, mul_comm]
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 w⁻¹, ← hq_div]
    ring
  rw [hrhs, hwinv] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  unfold jtpWeight
  have hexp_w : Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) = w ^ m := by
    dsimp only [w]
    rw [← Complex.exp_int_mul]
    congr 1; ring
  have hexp_m : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
    obtain ⟨k, hk⟩ := (Int.even_mul_pred_self m).two_dvd
    have hk' : (m + 1) * m = 2 * (k + m) := by linear_combination hk
    omega
  rw [hexp_w, ← hwinv, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, zpow_add₀ hw_ne, zpow_one]
  have hw_cancel : w ^ m * w * w⁻¹ = w ^ m := by
    rw [mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
  calc (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * (1 + q ^ m) * w ^ m
      = (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * w ^ m +
          (-1 : ℂ) ^ m * (q ^ (m * (m - 1) / 2) * q ^ m) * (w ^ m * w * w⁻¹) := by
        rw [hw_cancel]; ring
    _ = _ := by
        rw [← zpow_add₀ hq0, hexp_m]; ring

/-- Trigonometric generating function for Rogers--Szegő polynomials:
$\sum_{p=0}^\infty \frac{u^p}{(q; q)_p} e^{-ip\theta} h_p(e^{2i\theta} \mid q) =
\frac{1}{(u e^{i\theta}, u e^{-i\theta}; q)_\infty}$. -/
theorem hasSum_inv_qPochhammer_pair_trig {q u : ℂ} (hq1 : ‖q‖ < 1) (hu1 : ‖u‖ < 1) (θ : ℝ) :
    HasSum
      (fun p : ℕ ↦ (u ^ p / TauCeti.qPochhammer q q p) *
        (Complex.exp (-(p : ℂ) * (θ : ℂ) * Complex.I) *
          rogersSzegoR p (Complex.exp (2 * (θ : ℂ) * Complex.I)) q))
      ((TauCeti.qPochhammerInf (u * Complex.exp ((θ : ℂ) * Complex.I)) q *
        TauCeti.qPochhammerInf (u * Complex.exp (-((θ : ℂ) * Complex.I))) q)⁻¹) := by
  have hu_pos : ‖u * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hu1
  have hu_neg : ‖u * Complex.exp (-((θ : ℂ) * Complex.I))‖ < 1 := by
    rw [norm_mul, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hu1
  have hs1 := QCalculus.hasSum_inv_qPochhammer_mul_pow hq1 hu_pos
  have hs2 := QCalculus.hasSum_inv_qPochhammer_mul_pow hq1 hu_neg
  have hsn1 : Summable fun m : ℕ ↦
      ‖(u * Complex.exp ((θ : ℂ) * Complex.I)) ^ m / TauCeti.qPochhammer q q m‖ :=
    (QCalculus.summable_norm_qBinomial_term (0 : ℂ) hq1 hu_pos).congr fun m ↦ by
      simp [div_eq_mul_inv, mul_comm]
  have hsn2 : Summable fun m : ℕ ↦
      ‖(u * Complex.exp (-((θ : ℂ) * Complex.I))) ^ m / TauCeti.qPochhammer q q m‖ :=
    (QCalculus.summable_norm_qBinomial_term (0 : ℂ) hq1 hu_neg).congr fun m ↦ by
      simp [div_eq_mul_inv, mul_comm]
  have hnorm : Summable fun x : ℕ × ℕ ↦
      ‖(u * Complex.exp ((θ : ℂ) * Complex.I)) ^ x.1 / TauCeti.qPochhammer q q x.1‖ *
        ‖(u * Complex.exp (-((θ : ℂ) * Complex.I))) ^ x.2 / TauCeti.qPochhammer q q x.2‖ :=
    hsn1.mul_of_nonneg hsn2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hnorm' : Summable fun x : ℕ × ℕ ↦
      ((u * Complex.exp ((θ : ℂ) * Complex.I)) ^ x.1 / TauCeti.qPochhammer q q x.1) *
        ((u * Complex.exp (-((θ : ℂ) * Complex.I))) ^ x.2 / TauCeti.qPochhammer q q x.2) :=
    (hnorm.congr fun x ↦ (norm_mul _ _).symm).of_norm
  have hmul := hs1.mul hs2 hnorm'
  rw [one_div_mul_one_div, one_div] at hmul
  let e : (Σ p : ℕ, Finset.antidiagonal p) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ s.2.1
      invFun := fun x ↦ ⟨x.1 + x.2, ⟨x, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨p, ⟨x, hx⟩⟩ ↦ by
        obtain rfl := Finset.mem_antidiagonal.mp hx
        rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsigma : HasSum
      (fun s : Σ p : ℕ, Finset.antidiagonal p ↦
        ((u * Complex.exp ((θ : ℂ) * Complex.I)) ^ s.2.1.1 / TauCeti.qPochhammer q q s.2.1.1) *
          ((u * Complex.exp (-((θ : ℂ) * Complex.I))) ^ s.2.1.2 / TauCeti.qPochhammer q q s.2.1.2))
      ((TauCeti.qPochhammerInf (u * Complex.exp ((θ : ℂ) * Complex.I)) q *
        TauCeti.qPochhammerInf (u * Complex.exp (-((θ : ℂ) * Complex.I))) q)⁻¹) :=
    e.hasSum_iff.mpr hmul
  have hanti := hsigma.sigma fun p ↦
    (Finset.antidiagonal p).hasSum fun x ↦
      ((u * Complex.exp ((θ : ℂ) * Complex.I)) ^ x.1 / TauCeti.qPochhammer q q x.1) *
        ((u * Complex.exp (-((θ : ℂ) * Complex.I))) ^ x.2 / TauCeti.qPochhammer q q x.2)
  refine hanti.congr_fun fun p ↦ ?_
  symm
  unfold rogersSzegoR
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l ↦
      (((u * Complex.exp ((θ : ℂ) * Complex.I)) ^ j / TauCeti.qPochhammer q q j) *
        ((u * Complex.exp (-((θ : ℂ) * Complex.I))) ^ l / TauCeti.qPochhammer q q l) : ℂ)) p]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkp : k ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 k
  have hqpk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (p - k)
  have hqp := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 p
  rw [QCalculus.qBinom_eq_qPochhammer_div hkp hqk hqpk, mul_pow, mul_pow, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp_eq :
      Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp (((p - k : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)) =
      Complex.exp (-(p : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hcast : (((p - k : ℕ) : ℂ)) = (p : ℂ) - (k : ℂ) := Nat.cast_sub hkp
    rw [hcast]
    ring
  have hupow : u ^ p = u ^ k * u ^ (p - k) := by rw [← pow_add, Nat.add_sub_of_le hkp]
  calc (u ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) / TauCeti.qPochhammer q q k) *
        (u ^ (p - k) * Complex.exp (((p - k : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)) /
          TauCeti.qPochhammer q q (p - k))
      = (u ^ k * u ^ (p - k)) *
          (Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (((p - k : ℕ) : ℂ) * -((θ : ℂ) * Complex.I))) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (p - k)) := by ring
    _ = (u ^ p / TauCeti.qPochhammer q q p) *
          (Complex.exp (-(p : ℂ) * (θ : ℂ) * Complex.I) *
            ((TauCeti.qPochhammer q q p /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (p - k))) *
              Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)))) := by
        rw [hupow, hexp_eq]
        field_simp [hqk, hqpk, hqp]

private lemma integral_exp_int_mul_I (N : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I)) =
      if N = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hN : N = 0
  · subst hN
    simp [two_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hN h))]
    have hN' : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hN
    have hk : (N : ℂ) * Complex.I ≠ 0 := mul_ne_zero hN' Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((N : ℂ) * (t : ℂ) * Complex.I) /
          ((N : ℂ) * Complex.I))
          (Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ (N : ℂ) * (t : ℂ) * Complex.I)
          ((N : ℂ) * Complex.I) θ := by
        convert ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((N : ℂ) * Complex.I)) using 1
        · ext t; simp [Complex.ofRealCLM_apply]; ring
        · simp [Complex.ofRealCLM_apply]
      convert (Complex.hasDerivAt_exp _ |>.comp θ h1).div_const ((N : ℂ) * Complex.I) using 1
      · ext t; simp
      · field_simp [hk]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)) _ _)]
    have hpos : Complex.exp ((N : ℂ) * (Real.pi : ℂ) * Complex.I) =
        (Real.cos ((N : ℝ) * Real.pi) : ℂ) := by
      rw [show (N : ℂ) * (Real.pi : ℂ) * Complex.I = (((N : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.sin_int_mul_pi N]
      simp
    have hneg : Complex.exp ((N : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) =
        (Real.cos ((N : ℝ) * Real.pi) : ℂ) := by
      rw [show (N : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I =
        ((-((N : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.sin_int_mul_pi N]
      simp
    rw [hpos, hneg, sub_self]

private lemma norm_rogersSzegoR_exp_le (q : ℂ) (n : ℕ) (θ : ℝ) :
    ‖rogersSzegoR n (Complex.exp (2 * (θ : ℂ) * Complex.I)) q‖ ≤
      ∑ k ∈ Finset.range (n + 1), ‖QAnalogue.qBinom q n k‖ := by
  unfold rogersSzegoR
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_pow,
    show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]

/-- Orthogonality of Rogers--Szegő polynomials against the Jacobi triple product weight on
$[-\pi, \pi]$:
$\int_{-\pi}^\pi (q, e^{2i\theta}, e^{-2i\theta}; q)_\infty\,e^{-i(p+r)\theta}\,
h_p(e^{2i\theta} \mid q)\,h_r(e^{2i\theta} \mid q)\,d\theta = \delta_{p,r}\,4\pi\,(q; q)_p$. -/
theorem integral_jtp_mul_rogersSzego_trig {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (p r : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi,
        (TauCeti.qPochhammerInf q q *
          TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) q *
          TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) q) *
        (Complex.exp (-((p + r : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          rogersSzegoR p (Complex.exp (2 * (θ : ℂ) * Complex.I)) q *
          rogersSzegoR r (Complex.exp (2 * (θ : ℂ) * Complex.I)) q)) =
      if p = r then (2 * Real.pi : ℂ) * (2 * TauCeti.qPochhammer q q p) else 0 := by
  suffices hle : ∀ a b : ℕ, b ≤ a →
      (∫ θ in (-Real.pi)..Real.pi,
          (TauCeti.qPochhammerInf q q *
            TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) q *
            TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) q) *
          (Complex.exp (-((a + b : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
            rogersSzegoR a (Complex.exp (2 * (θ : ℂ) * Complex.I)) q *
            rogersSzegoR b (Complex.exp (2 * (θ : ℂ) * Complex.I)) q)) =
        if a = b then (2 * Real.pi : ℂ) * (2 * TauCeti.qPochhammer q q a) else 0 by
    rcases le_or_gt r p with hrp | hpr
    · exact hle p r hrp
    · have hsym := hle r p hpr.le
      rw [ite_eq_right_iff.mpr (by omega)] at hsym
      rw [ite_eq_right_iff.mpr (by omega)]
      convert hsym using 2
      ext θ
      have hcomm : p + r = r + p := Nat.add_comm p r
      rw [hcomm]
      ring
  intro a b hba
  let B : ℝ := (∑ k ∈ Finset.range (a + 1), ‖QAnalogue.qBinom q a k‖) *
    (∑ k ∈ Finset.range (b + 1), ‖QAnalogue.qBinom q b k‖)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  let F : ℤ → ℝ → ℂ := fun m θ ↦
    jtpWeight q m * Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) *
      (Complex.exp (-((a + b : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
        rogersSzegoR a (Complex.exp (2 * (θ : ℂ) * Complex.I)) q *
        rogersSzegoR b (Complex.exp (2 * (θ : ℂ) * Complex.I)) q)
  have hF_cont : ∀ m : ℤ, Continuous (F m) := fun m ↦ by
    dsimp only [F, rogersSzegoR]
    fun_prop
  have hF_bound : ∀ m : ℤ, ∀ θ : ℝ, ‖F m θ‖ ≤ ‖jtpWeight q m‖ * B := fun m θ ↦ by
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      show 2 * (m : ℂ) * (θ : ℂ) * Complex.I = ((2 * (m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show -((a + b : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
        ((-(a + b : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_rogersSzegoR_exp_le q a θ) (norm_rogersSzegoR_exp_le q b θ)
        (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (norm_nonneg _)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (fun m (_ : ℝ) ↦ ‖jtpWeight q m‖ * B)
    (fun m ↦ (hF_cont m).aestronglyMeasurable)
    (fun m ↦ Filter.Eventually.of_forall fun θ _ ↦ hF_bound m θ)
    (Filter.Eventually.of_forall fun _ _ ↦ (summable_norm_jtpWeight hq0 hq1).mul_right B)
    (continuous_const.intervalIntegrable (-Real.pi) Real.pi)
    (Filter.Eventually.of_forall fun θ _ ↦ (hasSum_jtp_trig hq0 hq1 θ).mul_right _)
  rw [← hdom.tsum_eq]
  have hint_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ → ℂ),
      (∀ i ∈ s, Continuous (g i)) →
      (∫ θ in (-Real.pi)..Real.pi, ∑ i ∈ s, g i θ) =
        ∑ i ∈ s, ∫ θ in (-Real.pi)..Real.pi, g i θ := by
    intro ι s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      have hcont_s : Continuous fun θ ↦ ∑ i ∈ s, g i θ := by
        have := fun i (hi : i ∈ s) ↦ hg i (Finset.mem_insert_of_mem hi)
        fun_prop
      rw [intervalIntegral.integral_add
        ((hg x (Finset.mem_insert_self x s)).intervalIntegrable _ _)
        (hcont_s.intervalIntegrable _ _),
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]
  have hterm_int : ∀ m : ℤ, (∫ θ in (-Real.pi)..Real.pi, F m θ) =
      jtpWeight q m * ∑ k ∈ Finset.range (b + 1),
        QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
          ∑ j ∈ Finset.range (a + b - 2 * k + 1),
            QAnalogue.qBinom q (a + b - 2 * k) j *
              (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                  ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro m
    have hlin : ∀ θ : ℝ, F m θ =
        ∑ k ∈ Finset.range (b + 1),
          ∑ j ∈ Finset.range (a + b - 2 * k + 1),
            jtpWeight q m *
              (QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
                QAnalogue.qBinom q (a + b - 2 * k) j) *
              Complex.exp ((((2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                ((a + b : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      intro θ
      dsimp only [F]
      rw [mul_assoc (Complex.exp (-((a + b : ℕ) : ℂ) * (θ : ℂ) * Complex.I)),
        rogersSzegoR_mul_rogersSzegoR]
      simp_rw [rogersSzegoR_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.exp_nat_mul (2 * (θ : ℂ) * Complex.I) k,
        ← Complex.exp_nat_mul (2 * (θ : ℂ) * Complex.I) j]
      have hexp4 :
          Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-((a + b : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)) *
            Complex.exp ((j : ℂ) * (2 * (θ : ℂ) * Complex.I)) =
          Complex.exp ((((2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
            ((a + b : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast; ring
      calc jtpWeight q m * Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) *
            (Complex.exp (-((a + b : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
              (QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
                Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)) *
                (QAnalogue.qBinom q (a + b - 2 * k) j *
                  Complex.exp ((j : ℂ) * (2 * (θ : ℂ) * Complex.I)))))
          = jtpWeight q m *
              (QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
                QAnalogue.qBinom q (a + b - 2 * k) j) *
              (Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp (-((a + b : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)) *
                Complex.exp ((j : ℂ) * (2 * (θ : ℂ) * Complex.I))) := by ring
        _ = _ := by rw [hexp4]
    simp_rw [hlin]
    rw [hint_sum _ _ (fun k _ ↦ by fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hint_sum _ _ (fun j _ ↦ by fun_prop), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    ring
  simp_rw [hterm_int]
  rcases Nat.even_or_odd (a + b) with ⟨M, hM⟩ | ⟨M, hM⟩
  · have hsum_m :
        (∑' m : ℤ, jtpWeight q m * ∑ k ∈ Finset.range (b + 1),
            QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
              ∑ j ∈ Finset.range (a + b - 2 * k + 1),
                QAnalogue.qBinom q (a + b - 2 * k) j *
                  (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                      ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
        (2 * Real.pi : ℂ) * ∑ k ∈ Finset.range (b + 1),
            QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
              ∑ j ∈ Finset.range (2 * (M - k) + 1),
                jtpWeight q (((M - k : ℕ) : ℤ) - (j : ℤ)) *
                  QAnalogue.qBinom q (2 * (M - k)) j := by
      have hswap :
          (∑' m : ℤ, jtpWeight q m * ∑ k ∈ Finset.range (b + 1),
              QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
                ∑ j ∈ Finset.range (a + b - 2 * k + 1),
                  QAnalogue.qBinom q (a + b - 2 * k) j *
                    (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                        ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
          ∑ k ∈ Finset.range (b + 1),
            QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
              ∑ j ∈ Finset.range (a + b - 2 * k + 1),
                QAnalogue.qBinom q (a + b - 2 * k) j *
                  ∑' m : ℤ, jtpWeight q m *
                    (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                        ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
        have h1 : ∀ k ∈ Finset.range (b + 1),
            Summable fun m : ℤ ↦ jtpWeight q m *
              (QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
                ∑ j ∈ Finset.range (a + b - 2 * k + 1),
                  QAnalogue.qBinom q (a + b - 2 * k) j *
                    (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                        ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) := fun k _ ↦ by
          let C1 : ℝ :=
            ‖QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k‖ *
            ∑ j ∈ Finset.range (a + b - 2 * k + 1),
              ‖QAnalogue.qBinom q (a + b - 2 * k) j‖ * (2 * Real.pi)
          refine Summable.of_norm_bounded ((summable_norm_jtpWeight hq0 hq1).mul_right C1)
            fun m ↦ ?_
          dsimp only [C1]
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          split_ifs <;> simp [Real.pi_nonneg]
        conv_lhs =>
          arg 1
          ext m
          rw [Finset.mul_sum]
        rw [Summable.tsum_finsetSum h1]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h2 : ∀ j ∈ Finset.range (a + b - 2 * k + 1),
            Summable fun m : ℤ ↦ jtpWeight q m *
              (QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
                (QAnalogue.qBinom q (a + b - 2 * k) j *
                  (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                      ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0))) := fun j _ ↦ by
          let C2 : ℝ :=
            ‖QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k‖ *
            (‖QAnalogue.qBinom q (a + b - 2 * k) j‖ * (2 * Real.pi))
          refine Summable.of_norm_bounded ((summable_norm_jtpWeight hq0 hq1).mul_right C2)
            fun m ↦ ?_
          dsimp only [C2]
          rw [norm_mul, norm_mul (QAnalogue.qBinom _ _ _ * _ * _),
            norm_mul (QAnalogue.qBinom _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          split_ifs <;> simp [Real.pi_nonneg]
        conv_lhs =>
          arg 1
          ext m
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [Summable.tsum_finsetSum h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h3 : (fun m : ℤ ↦ jtpWeight q m *
            (QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
              (QAnalogue.qBinom q (a + b - 2 * k) j *
                (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                    ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)))) =
            fun m : ℤ ↦ (QAnalogue.qBinom q a k * QAnalogue.qBinom q b k *
              TauCeti.qPochhammer q q k * QAnalogue.qBinom q (a + b - 2 * k) j) *
              (jtpWeight q m * (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) :=
          funext fun m ↦ by ring
        rw [h3, tsum_mul_left (a := QAnalogue.qBinom q a k * QAnalogue.qBinom q b k *
          TauCeti.qPochhammer q q k * QAnalogue.qBinom q (a + b - 2 * k) j)]
        ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkb : k ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hkM : k ≤ M := by omega
      have habk : a + b - 2 * k = 2 * (M - k) := by omega
      rw [habk, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htsum_single :
          (∑' m : ℤ, jtpWeight q m *
              (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
                  ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
            jtpWeight q (((M - k : ℕ) : ℤ) - (j : ℤ)) * (2 * Real.pi : ℂ) := by
        rw [tsum_eq_single (((M - k : ℕ) : ℤ) - (j : ℤ))]
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
        · intro m hm
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm (by omega))), mul_zero]
      rw [htsum_single]
      ring
    rw [hsum_m]
    simp_rw [sum_jtpWeight_mul_qBinom_even hq0]
    by_cases hab : a = b
    · subst hab
      have hM_eq : M = a := by omega
      subst hM_eq
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Finset.sum_eq_single M]
      · simp only [Nat.sub_self, ite_true, QAnalogue.qBinom_self]
        ring
      · intro k hk hne
        have hk' : k < M := by have := Finset.mem_range.mp hk; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self M)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h))]
      suffices hzero : (∑ k ∈ Finset.range (b + 1),
          QAnalogue.qBinom q a k * QAnalogue.qBinom q b k * TauCeti.qPochhammer q q k *
            if M - k = 0 then (2 : ℂ) else 0) = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkb : k ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]
  · have hne_ab : a ≠ b := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_ab h))]
    have hzero_j : ∀ (m : ℤ) (k j : ℕ),
        (if (2 : ℤ) * m + (2 : ℤ) * (j : ℤ) + (2 : ℤ) * (k : ℤ) -
            ((a + b : ℕ) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) = 0 := fun m k j ↦
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))
    simp_rw [hzero_j, mul_zero]
    simp

end RogersSzegoOrthogonality

end Papers.arxiv_2212_13601
