module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2204_05046.SeriesExpansion
public import Papers.arxiv_2204_05046.TierStratification

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Single-Tier Clustering and the Main Root-Structure Theorem

Formalizes , ,
, , and the sharpness construction of
`arXiv:2204.05046` (Secs. 1 and 5, `main.tex` L102--114, L348--491): dual tier exponent sets,
clustering matrix invertibility, within-tier clustering bounds, regime-dependent and unconditional
root structure theorems, and the `tierSharpPoly` sharpness family.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial

section DualExponents

/-- Dual exponent set `D - Dtilde`. -/
def dualExpSet (D : ℕ) (Dtilde : Finset ℕ) : Finset ℕ :=
  Dtilde.image (fun d ↦ D - d)

theorem dualExpSet_def (D : ℕ) (Dtilde : Finset ℕ) :
    dualExpSet D Dtilde = Dtilde.image (fun d ↦ D - d) := by rfl

@[simp] theorem mem_dualExpSet_iff (D : ℕ) (Dtilde : Finset ℕ) (e : ℕ) :
    e ∈ dualExpSet D Dtilde ↔ ∃ d ∈ Dtilde, D - d = e := by simp [dualExpSet_def]

theorem le_of_mem_dualExpSet {D : ℕ} {Dtilde : Finset ℕ} {e : ℕ}
    (he : e ∈ dualExpSet D Dtilde) : e ≤ D := by
  obtain ⟨_, _, rfl⟩ := (mem_dualExpSet_iff D Dtilde e).mp he; exact Nat.sub_le _ _

theorem zero_mem_dualExpSet {D : ℕ} {Dtilde : Finset ℕ} (hD : D ∈ Dtilde) :
    0 ∈ dualExpSet D Dtilde :=
  (mem_dualExpSet_iff D Dtilde 0).mpr ⟨D, hD, Nat.sub_self D⟩

theorem self_mem_dualExpSet {D : ℕ} {Dtilde : Finset ℕ} (h0 : 0 ∈ Dtilde) :
    D ∈ dualExpSet D Dtilde :=
  (mem_dualExpSet_iff D Dtilde D).mpr ⟨0, h0, Nat.sub_zero D⟩

theorem card_dualExpSet {D : ℕ} {Dtilde : Finset ℕ} (hle : ∀ d ∈ Dtilde, d ≤ D) :
    (dualExpSet D Dtilde).card = Dtilde.card := by
  rw [dualExpSet_def, Finset.card_image_of_injOn]
  intro a ha b hb hab; dsimp only at hab; have := hle a ha; have := hle b hb; omega

theorem dualExpSet_dualExpSet {D : ℕ} {Dtilde : Finset ℕ} (hle : ∀ d ∈ Dtilde, d ≤ D) :
    dualExpSet D (dualExpSet D Dtilde) = Dtilde := by
  ext d; simp only [mem_dualExpSet_iff]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rw [Nat.sub_sub_self (hle a ha)]; exact ha
  · intro hd; exact ⟨D - d, ⟨d, hd, rfl⟩, Nat.sub_sub_self (hle d hd)⟩

/-- Distinguished dual exponents `k_j(T_r) = D(T_r) - D_{l(r) - j}(T_r)` inside tier `r`. -/
def tierDistExp {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) (r : Fin s) (j : ℕ) : ℕ :=
  tierDegree k l r - tierCumGapDeg k l r (l r - j)

theorem tierDistExp_def {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) (r : Fin s) (j : ℕ) :
    tierDistExp k l r j = tierDegree k l r - tierCumGapDeg k l r (l r - j) := by rfl

@[simp] theorem tierDistExp_zero {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) (r : Fin s) :
    tierDistExp k l r 0 = 0 := by
  rw [tierDistExp_def, Nat.sub_zero, tierCumGapDeg_last, Nat.sub_self]

theorem tierDistExp_last {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) (r : Fin s) :
    tierDistExp k l r (l r) = tierDegree k l r := by
  rw [tierDistExp_def, Nat.sub_self, tierCumGapDeg_zero, Nat.sub_zero]

theorem tierDistExp_le {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) (r : Fin s) (j : ℕ) :
    tierDistExp k l r j ≤ tierDegree k l r := Nat.sub_le _ _

theorem tierDistExp_eq_sub {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {l : Fin s → ℕ} {r : Fin s} (hsum : tierPrefix l r.succ ≤ L) {j : ℕ} (hj : j ≤ l r) :
    tierDistExp k l r j =
      k ⟨L - tierPrefix l r.succ + j, by have := tierPrefix_succ l r; omega⟩ -
        k ⟨L - tierPrefix l r.succ, by omega⟩ := by
  have hps := tierPrefix_succ l r
  rw [tierDistExp_def, tierDegree_def, tierCumGapDeg_def, cumGapDeg_of_le k hsum,
    cumGapDeg_of_le k (by omega : tierPrefix l r.castSucc ≤ L),
    cumGapDeg_of_le k (by omega : tierPrefix l r.castSucc + (l r - j) ≤ L)]
  have hidx : (⟨L - (tierPrefix l r.castSucc + (l r - j)), by omega⟩ : Fin (L + 1)) =
      ⟨L - tierPrefix l r.succ + j, by omega⟩ := by ext; dsimp; omega
  rw [hidx]
  have hk1 := hk.monotone (Fin.mk_le_mk.mpr (by omega) :
    (⟨L - tierPrefix l r.succ, by omega⟩ : Fin (L + 1)) ≤
      ⟨L - tierPrefix l r.succ + j, by omega⟩)
  have hk2 := hk.monotone (Fin.mk_le_mk.mpr (by omega) :
    (⟨L - tierPrefix l r.succ + j, by omega⟩ : Fin (L + 1)) ≤
      ⟨L - tierPrefix l r.castSucc, by omega⟩)
  have hk3 := hk.monotone (Fin.le_last (⟨L - tierPrefix l r.castSucc, by omega⟩ : Fin (L + 1)))
  omega

theorem tierDistExp_strictMonoOn {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {l : Fin s → ℕ} {r : Fin s} (hsum : tierPrefix l r.succ ≤ L) :
    StrictMonoOn (tierDistExp k l r) (Set.Iic (l r)) := by
  have hps := tierPrefix_succ l r
  intro i hi j hj hij; rw [Set.mem_Iic] at hi hj
  rw [tierDistExp_eq_sub hk hsum hi, tierDistExp_eq_sub hk hsum hj]
  have hlt := hk (Fin.mk_lt_mk.mpr (by omega) :
    (⟨L - tierPrefix l r.succ + i, by omega⟩ : Fin (L + 1)) <
      ⟨L - tierPrefix l r.succ + j, by omega⟩)
  have hle := hk.monotone (Fin.mk_le_mk.mpr (by omega) :
    (⟨L - tierPrefix l r.succ, by omega⟩ : Fin (L + 1)) ≤
      ⟨L - tierPrefix l r.succ + i, by omega⟩)
  omega

/-- Dual critical exponent set `K(T_r) = D(T_r) - D(T_r)` inside tier `r`. -/
def tierDistExpSet {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) (r : Fin s) : Finset ℕ :=
  (tierCriticalIndexSet k l r).image (fun d ↦ tierDegree k l r - d)

theorem tierDistExpSet_def {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) (r : Fin s) :
    tierDistExpSet k l r = (tierCriticalIndexSet k l r).image (fun d ↦ tierDegree k l r - d) :=
  by rfl

theorem tierDistExpSet_eq_dualExpSet {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) (r : Fin s) :
    tierDistExpSet k l r = dualExpSet (tierDegree k l r) (tierCriticalIndexSet k l r) := by rfl

@[simp] theorem mem_tierDistExpSet_iff {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ)
    (r : Fin s) (e : ℕ) :
    e ∈ tierDistExpSet k l r ↔ ∃ d ∈ tierCriticalIndexSet k l r, tierDegree k l r - d = e := by
  simp [tierDistExpSet_def]

theorem mem_tierDistExpSet_iff_exists_tierDistExp {L s : ℕ} (k : Fin (L + 1) → ℕ)
    (l : Fin s → ℕ) (r : Fin s) (e : ℕ) :
    e ∈ tierDistExpSet k l r ↔ ∃ j ≤ l r, tierDistExp k l r j = e := by
  rw [mem_tierDistExpSet_iff]; constructor
  · rintro ⟨d, hd, rfl⟩; obtain ⟨m, hm, rfl⟩ := (mem_tierCriticalIndexSet_iff k l r d).mp hd
    exact ⟨l r - m, Nat.sub_le _ _, by rw [tierDistExp_def, Nat.sub_sub_self hm]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨tierCumGapDeg k l r (l r - j),
      (mem_tierCriticalIndexSet_iff k l r _).mpr ⟨l r - j, Nat.sub_le _ _, rfl⟩, rfl⟩

end DualExponents

section ClusterMatrix

/-- Clustering matrix `M(m, b) = (-1)^(kTilde b + m) / m! * ∏_{i=1}^m (kTilde b - i)`. -/
noncomputable def clusterMatrix {n : ℕ} (kTilde : Fin (n + 1) → ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun m b ↦ (-1 : ℂ) ^ (kTilde b + m.1) / (m.1.factorial : ℂ) *
    ∏ i ∈ Finset.Icc (1 : ℕ) m.1, ((kTilde b : ℂ) - (i : ℂ))

theorem clusterMatrix_def {n : ℕ} (kTilde : Fin (n + 1) → ℕ) : clusterMatrix kTilde =
    Matrix.of (fun m b ↦ (-1 : ℂ) ^ (kTilde b + m.1) / (m.1.factorial : ℂ) *
      ∏ i ∈ Finset.Icc (1 : ℕ) m.1, ((kTilde b : ℂ) - (i : ℂ))) := by rfl

@[simp] theorem clusterMatrix_apply {n : ℕ} (kTilde : Fin (n + 1) → ℕ) (m b : Fin (n + 1)) :
    clusterMatrix kTilde m b = (-1 : ℂ) ^ (kTilde b + m.1) / (m.1.factorial : ℂ) *
      ∏ i ∈ Finset.Icc (1 : ℕ) m.1, ((kTilde b : ℂ) - (i : ℂ)) := by rfl

theorem clusterMatrix_eq_one_of_zero {n : ℕ} {kTilde : Fin (n + 1) → ℕ} {b : Fin (n + 1)}
    (hk0 : kTilde b = 0) (m : Fin (n + 1)) : clusterMatrix kTilde m b = 1 := by
  rw [clusterMatrix_apply, hk0, zero_add, Nat.cast_zero]
  have hprod : ∏ i ∈ Finset.Icc (1 : ℕ) m.1, ((0 : ℂ) - (i : ℂ)) =
      (-1 : ℂ) ^ m.1 * (m.1.factorial : ℂ) := by
    rw [show (∏ i ∈ Finset.Icc (1 : ℕ) m.1, ((0 : ℂ) - (i : ℂ))) =
          ∏ i ∈ Finset.Icc (1 : ℕ) m.1, (-1 : ℂ) * (i : ℂ) from
        Finset.prod_congr rfl fun i _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]
    congr 1
    rw [show Finset.Icc (1 : ℕ) m.1 = Finset.Ico 1 (m.1 + 1) by
        ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hfac : (m.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (-1 : ℂ) ^ m.1 * (-1 : ℂ) ^ m.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hprod]
  calc (-1 : ℂ) ^ m.1 / (m.1.factorial : ℂ) * ((-1 : ℂ) ^ m.1 * (m.1.factorial : ℂ))
      = ((-1 : ℂ) ^ m.1 * (-1 : ℂ) ^ m.1) * ((m.1.factorial : ℂ) / (m.1.factorial : ℂ)) :=
          by ring
    _ = 1 := by rw [hpow, div_self hfac, one_mul]

theorem clusterMatrix_eq_zero_of_pos_of_le {n : ℕ} {kTilde : Fin (n + 1) → ℕ}
    {b m : Fin (n + 1)} (hkpos : 1 ≤ kTilde b) (hkm : kTilde b ≤ m.1) :
    clusterMatrix kTilde m b = 0 := by
  rw [clusterMatrix_apply,
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hkpos, hkm⟩) (sub_self _), mul_zero]

theorem clusterMatrix_eq_neg_one_of_eq {n : ℕ} {kTilde : Fin (n + 1) → ℕ}
    {b m : Fin (n + 1)} (hkm : kTilde b = m.1 + 1) : clusterMatrix kTilde m b = -1 := by
  rw [clusterMatrix_apply, hkm]
  have hnat : ∏ i ∈ Finset.Icc (1 : ℕ) m.1, (m.1 + 1 - i) = m.1.factorial := by
    trans ∏ j ∈ Finset.Icc 1 m.1, j
    · refine Finset.prod_bij (fun i _ ↦ m.1 + 1 - i) (fun i hi ↦ ?_) (fun a ha b hb _ ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hi ⊢; omega
      · rw [Finset.mem_Icc] at ha hb; omega
      · rw [Finset.mem_Icc] at hj
        exact ⟨m.1 + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [show Finset.Icc (1 : ℕ) m.1 = Finset.Ico 1 (m.1 + 1) by
        ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
      exact Finset.prod_Ico_id_eq_factorial m.1
  have hcast : ∏ i ∈ Finset.Icc (1 : ℕ) m.1, (((m.1 + 1 : ℕ) : ℂ) - (i : ℂ)) =
      (m.1.factorial : ℂ) := by
    rw [← hnat, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi ↦
      (Nat.cast_sub (by have := (Finset.mem_Icc.mp hi).2; omega)).symm
  have hfac : (m.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (-1 : ℂ) ^ (m.1 + 1 + m.1) = -1 := by
    rw [show m.1 + 1 + m.1 = 2 * m.1 + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [hcast, hpow, div_mul_cancel₀ _ hfac]

theorem clusterMatrix_eq_distinguishedCoeff {n : ℕ} {kTilde : Fin (n + 1) → ℕ}
    {b m : Fin (n + 1)} (hkm : m.1 + 1 < kTilde b) :
    clusterMatrix kTilde m b =
      (distinguishedCoeff (m.1 + 1) (kTilde b - (m.1 + 1)) : ℂ) := by
  rw [clusterMatrix_apply, distinguishedCoeff_def]
  set j := kTilde b - (m.1 + 1)
  have h1 : ∏ i ∈ Finset.Icc (1 : ℕ) m.1, (kTilde b - i) =
      ∏ q ∈ Finset.range m.1, (kTilde b - 1 - q) :=
    Finset.prod_bij (fun i _ ↦ i - 1) (fun i hi ↦ by rw [Finset.mem_Icc] at hi; simp; omega)
      (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun q hq ↦ ⟨q + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hq; omega⟩,
        by omega⟩)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega)
  have hnat : ∏ i ∈ Finset.Icc (1 : ℕ) m.1, (kTilde b - i) =
      m.1.factorial * (kTilde b - 1).choose m.1 := by
    rw [h1, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  have hcast : ∏ i ∈ Finset.Icc (1 : ℕ) m.1, ((kTilde b : ℂ) - (i : ℂ)) =
      ((m.1.factorial * (kTilde b - 1).choose m.1 : ℕ) : ℂ) := by
    rw [← hnat, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi ↦
      (Nat.cast_sub (by have := (Finset.mem_Icc.mp hi).2; omega)).symm
  have hpow : (-1 : ℂ) ^ (kTilde b + m.1) = (-1 : ℂ) ^ (j - 1) := by
    rw [show kTilde b + m.1 = 2 * (m.1 + 1) + (j - 1) by omega, pow_add, pow_mul]; norm_num
  have hfac : (m.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hcast, hpow, show m.1 + 1 - 1 = m.1 by omega, show m.1 + j = kTilde b - 1 by omega]
  push_cast; field_simp [hfac]

/-- Invertibility of `clusterMatrix kTilde` for injective `kTilde` (`main.tex:458--490`). -/
theorem det_clusterMatrix_ne_zero {n : ℕ} {kTilde : Fin (n + 1) → ℕ}
    (hk : Function.Injective kTilde) : (clusterMatrix kTilde).det ≠ 0 := by
  let p : Fin (n + 1) → ℂ[X] := fun m ↦ ∏ i ∈ Finset.Icc (1 : ℕ) m.1, (X - C (i : ℂ))
  have hmonic : ∀ m : Fin (n + 1), (p m).Monic := fun m ↦
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : ∀ m : Fin (n + 1), (p m).natDegree = m.1 := fun m ↦ by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Nat.card_Icc,
      add_tsub_cancel_right, smul_eq_mul, mul_one]
  let D₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.diagonal fun m ↦ (-1 : ℂ) ^ m.1 / (m.1.factorial : ℂ)
  let D₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun b ↦ (-1 : ℂ) ^ (kTilde b)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun b m ↦ (p m).eval (kTilde b : ℂ)
  have hfac : clusterMatrix kTilde = D₁ * B.transpose * D₂ := by
    ext m b
    simp only [clusterMatrix_apply, D₁, D₂, B, p, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.of_apply, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, pow_add]
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_transpose, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ p hdeg hmonic]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · rw [Finset.prod_ne_zero_iff]; intro m _
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hk)
  · rw [Finset.prod_ne_zero_iff]; intro b _; exact pow_ne_zero _ (by norm_num)

theorem isUnit_det_clusterMatrix {n : ℕ} {kTilde : Fin (n + 1) → ℕ}
    (hk : Function.Injective kTilde) : IsUnit (clusterMatrix kTilde).det :=
  (det_clusterMatrix_ne_zero hk).isUnit

end ClusterMatrix

section SingleTierStructure

private lemma choose_le_two_pow_nat (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private noncomputable def invRowZeroNormSum {n : ℕ} (kTilde : Fin (n + 1) → ℕ) : ℝ :=
  ∑ m : Fin (n + 1), ‖(clusterMatrix kTilde)⁻¹ 0 m‖

private lemma one_le_invRowZeroNormSum {n : ℕ} {kTilde : Fin (n + 1) → ℕ}
    (hk : Function.Injective kTilde) (hk0 : kTilde 0 = 0) : 1 ≤ invRowZeroNormSum kTilde := by
  have hmul : ((clusterMatrix kTilde)⁻¹ * clusterMatrix kTilde) 0 0 = 1 := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_det_clusterMatrix hk), Matrix.one_apply_eq]
  have hterm : ∀ m, (clusterMatrix kTilde)⁻¹ 0 m * clusterMatrix kTilde m 0 =
      (clusterMatrix kTilde)⁻¹ 0 m := fun m ↦ by rw [clusterMatrix_eq_one_of_zero hk0, mul_one]
  rw [Matrix.mul_apply] at hmul
  simp only [hterm] at hmul
  calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    _ = ‖∑ m : Fin (n + 1), (clusterMatrix kTilde)⁻¹ 0 m‖ := by rw [hmul]
    _ ≤ invRowZeroNormSum kTilde := norm_sum_le _ _

private lemma orderEmbOfFin_zero_of_mem {B : Finset ℕ} {n : ℕ} (hn : B.card = n + 1)
    (h0 : 0 ∈ B) : B.orderEmbOfFin hn 0 = 0 := by
  have himg : (Finset.univ : Finset (Fin (n + 1))).image (B.orderEmbOfFin hn) = B :=
    Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ let ⟨r, _, hr⟩ := Finset.mem_image.mp hx; hr ▸ Finset.orderEmbOfFin_mem B hn r)
      (by rw [Finset.card_image_of_injective _ (B.orderEmbOfFin hn).injective, Finset.card_fin, hn])
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg.symm ▸ h0)
  exact Nat.le_zero.mp (((B.orderEmbOfFin hn).monotone (Fin.zero_le i)).trans_eq hi)

private noncomputable def dualInvRowNormSum (D : ℕ) (Dtilde : Finset ℕ) : ℝ :=
  if h : 0 ∈ Dtilde ∧ D ∈ Dtilde ∧ (∀ d ∈ Dtilde, d ≤ D) ∧ Dtilde.card - 1 < D ∧ 1 ≤ D then
    have hcard : (dualExpSet D Dtilde).card = (Dtilde.card - 1) + 1 := by
      have h2 : 2 ≤ Dtilde.card := (Finset.card_pair (by omega : 0 ≠ D)) ▸
        Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨h.1, Finset.singleton_subset_iff.mpr h.2.1⟩)
      rw [card_dualExpSet h.2.2.1]; omega
    invRowZeroNormSum ((dualExpSet D Dtilde).orderEmbOfFin hcard)
  else 1

private noncomputable def singleTierInvNormBound (D : ℕ) : ℝ :=
  let fam := (Finset.Icc 0 D).powerset.filter fun S ↦ 0 ∈ S ∧ D ∈ S ∧ S.card - 1 < D
  if hne : fam.Nonempty then max 1 (fam.sup' hne (dualInvRowNormSum D)) else 1

private lemma one_le_singleTierInvNormBound (D : ℕ) : 1 ≤ singleTierInvNormBound D := by
  dsimp [singleTierInvNormBound]; split_ifs; exacts [le_max_left 1 _, le_rfl]

private lemma invRowZeroNormSum_le_singleTierInvNormBound {D : ℕ} {Dtilde : Finset ℕ}
    (h0 : 0 ∈ Dtilde) (hD : D ∈ Dtilde) (hle : ∀ d ∈ Dtilde, d ≤ D)
    (hlt : Dtilde.card - 1 < D) (hD1 : 1 ≤ D)
    (hcard : (dualExpSet D Dtilde).card = (Dtilde.card - 1) + 1) :
    invRowZeroNormSum ((dualExpSet D Dtilde).orderEmbOfFin hcard) ≤ singleTierInvNormBound D := by
  let fam := (Finset.Icc 0 D).powerset.filter fun S ↦ 0 ∈ S ∧ D ∈ S ∧ S.card - 1 < D
  have hmem : Dtilde ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun d hd ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle d hd⟩,
      h0, hD, hlt⟩
  have hd_eq : dualInvRowNormSum D Dtilde =
      invRowZeroNormSum ((dualExpSet D Dtilde).orderEmbOfFin hcard) := by
    rw [dualInvRowNormSum, dite_eq_left ⟨h0, hD, hle, hlt, hD1⟩]
  rw [singleTierInvNormBound, dite_eq_left ⟨Dtilde, hmem⟩, ← hd_eq]
  exact (Finset.le_sup' (dualInvRowNormSum D) hmem).trans (le_max_right 1 _)

private lemma exists_subset_card_eq_of_mem {ι : Type*} {u : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ u) {m : ℕ} (hm1 : 1 ≤ m) (hmu : m ≤ u.card) :
    ∃ s : Finset ι, s ⊆ u ∧ i₀ ∈ s ∧ s.card = m := by
  classical
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_erase_of_mem hi₀]; omega : m - 1 ≤ (u.erase i₀).card)
  have hnot : i₀ ∉ t := fun h ↦ Finset.notMem_erase i₀ u (htsub h)
  exact ⟨insert i₀ t, Finset.insert_subset_iff.mpr ⟨hi₀, htsub.trans (Finset.erase_subset _ _)⟩,
    Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem hnot, htcard]; omega⟩

private lemma norm_prod_sub_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) (c : ℂ) {H δ : ℝ}
    (hH : 0 ≤ H) (hf : ∀ i ∈ s, ‖f i‖ ≤ H) (hc : ‖c‖ ≤ H) (hfc : ∀ i ∈ s, ‖f i - c‖ ≤ δ) :
    ‖∏ i ∈ s, f i - c ^ s.card‖ ≤ (s.card : ℝ) * δ * H ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hfca := hfc a (Finset.mem_insert_self a t)
    by_cases ht : t = ∅
    · subst ht; simpa using hfca
    · have ht_pos : 1 ≤ t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
      have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfc i (Finset.mem_insert_of_mem hi))
      have hPf : ‖∏ i ∈ t, f i‖ ≤ H ^ t.card := by
        rw [norm_prod]; simpa using Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [show f a * ∏ i ∈ t, f i - c * c ^ t.card =
          (f a - c) * ∏ i ∈ t, f i + c * (∏ i ∈ t, f i - c ^ t.card) by ring]
      calc ‖(f a - c) * ∏ i ∈ t, f i + c * (∏ i ∈ t, f i - c ^ t.card)‖
          ≤ δ * H ^ t.card + H * ((t.card : ℝ) * δ * H ^ (t.card - 1)) :=
            (norm_add_le _ _).trans (by
              rw [norm_mul, norm_mul]
              exact add_le_add (mul_le_mul hfca hPf (norm_nonneg _) ((norm_nonneg _).trans hfca))
                (mul_le_mul hc hih (norm_nonneg _) hH))
        _ = ((t.card + 1 : ℕ) : ℝ) * δ * H ^ (t.card + 1 - 1) := by
            have hpow : H * H ^ (t.card - 1) = H ^ t.card := by
              conv_rhs => rw [show t.card = (t.card - 1) + 1 by omega, pow_succ']
            rw [Nat.add_sub_cancel]; push_cast; linear_combination (t.card : ℝ) * δ * hpow

private lemma norm_zpow_le_pow_mul_h_zpow {w : ℂ} {h M_in : ℝ} (hh : 0 < h) (hMin : 1 ≤ M_in)
    (hw_lo : h ≤ M_in * ‖w‖) (hw_hi : ‖w‖ ≤ h) (D : ℕ) {t : ℤ} (ht_lo : -(D : ℤ) ≤ t) :
    ‖w ^ t‖ ≤ M_in ^ D * h ^ t := by
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hMin
  have hw_pos : 0 < ‖w‖ := by nlinarith
  rw [norm_zpow]
  rcases le_or_gt 0 t with ht | ht
  · lift t to ℕ using ht; rw [zpow_natCast, zpow_natCast]
    exact (pow_le_pow_left₀ (norm_nonneg w) hw_hi t).trans
      (le_mul_of_one_le_left (pow_nonneg hh.le t) (one_le_pow₀ hMin))
  · have hinv_le : (‖w‖ ^ (-t).toNat)⁻¹ ≤ ((h / M_in) ^ (-t).toNat)⁻¹ :=
      inv_anti₀ (pow_pos (by positivity) _)
        (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hMin_pos).mpr (by linarith)) _)
    rw [div_pow, inv_div, div_eq_mul_inv] at hinv_le
    rw [show t = -(((-t).toNat : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    exact hinv_le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hMin (by omega : (-t).toNat ≤ D)) (by positivity))

private lemma singleTier_matrix_eq {D n : ℕ} {Dtilde : Finset ℕ} {kTilde : Fin (n + 1) → ℕ}
    (hk_strict : StrictMono kTilde) (hk0 : kTilde 0 = 0)
    (hk_le : ∀ b : Fin (n + 1), kTilde b ≤ D)
    (hmem_k : ∀ e ≤ D, (∃ b : Fin (n + 1), kTilde b = e) ↔ D - e ∈ Dtilde)
    {z : Fin D → ℂ} {i₀ : Fin D} (hzi₀ : z i₀ ≠ 0) (uTop : Finset (Fin D))
    (m : Fin (n + 1)) {u_m : Finset (Fin D)} (hu_card : u_m.card = m.1 + 1) :
    let v : Finset (Fin D) := Finset.univ
    let w₁ : ℂ := -z i₀
    let m₁ : ℕ := m.1 + 1
    let N : ℕ := D - m₁
    let vVec : Fin (n + 1) → ℂ := fun b ↦
      if b = 0 then ∏ i ∈ v \ uTop, (-z i)
      else w₁ ^ ((kTilde b : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) (D - kTilde b)
    let R := esymmNeg (v.val.map z) N - esymmNeg ((v \ u_m).val.map z) N -
      ∑ j ∈ Finset.Icc 1 N,
        (distinguishedCoeff m₁ j : ℂ) * w₁ ^ j * esymmNeg (v.val.map z) (N - j)
    let E := esymmNeg ((v \ u_m).val.map z) N - w₁ ^ ((n + 1) - m₁) * ∏ i ∈ v \ uTop, (-z i)
    let nonCritSum := ∑ j ∈ (Finset.Icc 1 N).filter (fun j ↦ N - j ∉ Dtilde),
      (distinguishedCoeff m₁ j : ℂ) * w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) *
        esymmNeg (v.val.map z) (N - j)
    let nonCritDiag : ℂ :=
      if N ∈ Dtilde then 0 else -(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) N)
    Matrix.mulVec (clusterMatrix kTilde) vVec m =
      -(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * (R + E)) - nonCritSum - nonCritDiag := by
  intro v w₁ m₁ N vVec R E nonCritSum nonCritDiag
  have hw₁ : w₁ ≠ 0 := neg_ne_zero.mpr hzi₀
  have hm₁_leD : m₁ ≤ D := by
    have := Finset.card_le_univ u_m; simp only [Fintype.card_fin] at this; omega
  have hm₁_le_n : m₁ ≤ n + 1 := Nat.succ_le_of_lt m.isLt
  have hw_cancel : w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * w₁ ^ ((n + 1) - m₁) = 1 := by
    rw [← zpow_natCast w₁ ((n + 1) - m₁), ← zpow_add₀ hw₁,
      show ((m₁ : ℤ) - (n + 1 : ℤ)) + (((n + 1) - m₁ : ℕ) : ℤ) = 0 by omega, zpow_zero]
  have hmul_sum : w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * ∑ j ∈ Finset.Icc 1 N,
        (distinguishedCoeff m₁ j : ℂ) * w₁ ^ j * esymmNeg (v.val.map z) (N - j) =
      ∑ j ∈ Finset.Icc 1 N, (distinguishedCoeff m₁ j : ℂ) *
        w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) (N - j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast w₁ j,
      show (j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ) = (m₁ : ℤ) - (n + 1 : ℤ) + (j : ℤ) by ring,
      zpow_add₀ hw₁]; ring
  have hSdiff : esymmNeg ((v \ u_m).val.map z) N =
      w₁ ^ ((n + 1) - m₁) * ∏ i ∈ v \ uTop, (-z i) + E := by dsimp [E]; ring
  have hrhs : -(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * (R + E)) - nonCritSum - nonCritDiag =
      vVec 0 + (-(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) N) - nonCritDiag) +
        (∑ j ∈ (Finset.Icc 1 N).filter (fun j ↦ N - j ∈ Dtilde),
          (distinguishedCoeff m₁ j : ℂ) * w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) *
            esymmNeg (v.val.map z) (N - j)) := by
    have hsplit : ∑ j ∈ Finset.Icc 1 N, (distinguishedCoeff m₁ j : ℂ) *
          w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) (N - j) =
        (∑ j ∈ (Finset.Icc 1 N).filter (fun j ↦ N - j ∈ Dtilde),
          (distinguishedCoeff m₁ j : ℂ) * w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) *
            esymmNeg (v.val.map z) (N - j)) + nonCritSum :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [show R = esymmNeg (v.val.map z) N - esymmNeg ((v \ u_m).val.map z) N -
        ∑ j ∈ Finset.Icc 1 N, (distinguishedCoeff m₁ j : ℂ) * w₁ ^ j *
          esymmNeg (v.val.map z) (N - j) from rfl,
      mul_add, mul_sub, mul_sub, hmul_sum, hsplit, hSdiff, mul_add, ← mul_assoc, hw_cancel, one_mul]
    simp only [vVec, ↓reduceIte]; ring
  rw [hrhs, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
    clusterMatrix_eq_one_of_zero hk0 m, one_mul, add_assoc]
  congr 1
  have hdiag : (if N ∈ Dtilde then -(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) *
      esymmNeg (v.val.map z) N) else 0) =
      -(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) N) - nonCritDiag := by
    dsimp [nonCritDiag]; split_ifs <;> ring
  rw [← hdiag, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0) (fun b ↦ kTilde b ≤ m₁)]
  have hlt_split : ∑ b ∈ (Finset.univ.erase 0).filter (fun b ↦ kTilde b ≤ m₁),
        clusterMatrix kTilde m b * vVec b =
      ∑ b ∈ (Finset.univ.erase 0).filter (fun b ↦ kTilde b = m₁),
        clusterMatrix kTilde m b * vVec b := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ.erase 0).filter (fun b ↦ kTilde b ≤ m₁)) (fun b ↦ kTilde b = m₁)]
    have hzero : ∑ b ∈ ((Finset.univ.erase 0).filter (fun b ↦ kTilde b ≤ m₁)).filter
        (fun b ↦ ¬kTilde b = m₁), clusterMatrix kTilde m b * vVec b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb
        have hpos : 1 ≤ kTilde b := by
          have h0lt := hk_strict (Fin.pos_of_ne_zero hb.1.1); omega
        rw [clusterMatrix_eq_zero_of_pos_of_le hpos (by dsimp [m₁] at hb; omega), zero_mul]
    rw [hzero, add_zero, Finset.filter_filter]
    exact Finset.sum_congr (by
      ext b; simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> [exact ⟨h1, h2.2⟩; exact ⟨h1, le_of_eq h2, h2⟩])
      fun _ _ ↦ rfl
  rw [hlt_split, show (Finset.univ.erase 0).filter (fun b ↦ ¬kTilde b ≤ m₁) =
      (Finset.univ.erase 0).filter (fun b ↦ m₁ < kTilde b) by ext; simp [not_le]]
  congr 1
  · by_cases hNm : N ∈ Dtilde
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hNm h]
      obtain ⟨b, hb⟩ := (hmem_k m₁ hm₁_leD).mpr hNm
      have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, hk0] at hb; dsimp [m₁] at hb; omega
      have hfilt : (Finset.univ.erase 0).filter (fun b' ↦ kTilde b' = m₁) = {b} := by
        ext b'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_singleton]
        exact ⟨fun h ↦ hk_strict.injective (h.2.trans hb.symm), fun h ↦ h ▸ ⟨hb0, hb⟩⟩
      rw [hfilt, Finset.sum_singleton, clusterMatrix_eq_neg_one_of_eq hb]
      simp [vVec, hb0, hb, N]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hNm]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb
      exact absurd ((hmem_k m₁ hm₁_leD).mp ⟨b, hb.2⟩) (by simpa [N] using hNm)
  · refine Finset.sum_bij (fun b _ ↦ kTilde b - m₁) (fun b hb ↦ ?_)
      (fun b₁ hb₁ b₂ hb₂ _ ↦ ?_) (fun j hj ↦ ?_) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
      have hkb_le := hk_le b
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [N]; omega⟩, ?_⟩
      simpa [N, show D - m₁ - (kTilde b - m₁) = D - kTilde b by omega] using
        (hmem_k (kTilde b) hkb_le).mp ⟨b, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb₁ hb₂
      exact hk_strict.injective (by omega)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      obtain ⟨b, hb⟩ := (hmem_k (m₁ + j) (by dsimp [N] at hj; omega)).mpr
        (by simpa [N, show D - (m₁ + j) = D - m₁ - j by omega] using hj.2)
      have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, hk0] at hb; dsimp [m₁] at hb; omega
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩, by omega⟩,
        by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb
      rw [clusterMatrix_eq_distinguishedCoeff hb.2]
      simp only [vVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hb.1), m₁, N]
      have hkb_le := hk_le b
      rw [show D - m₁ - (kTilde b - (m.1 + 1)) = D - kTilde b by dsimp [m₁]; omega,
        show ((kTilde b - (m.1 + 1) : ℕ) : ℤ) + ((m.1 + 1 : ℕ) : ℤ) - (n + 1 : ℤ) =
          (kTilde b : ℤ) - (n + 1 : ℤ) by omega]; ring

private lemma singleTier_eps_bound {D n : ℕ} {M_in h ε δ : ℝ} (hh : 0 < h) (hMin : 1 ≤ M_in)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {z : Fin D → ℂ}
    (hz_bd : ∀ i : Fin D, h ≤ M_in * ‖z i‖ ∧ ‖z i‖ ≤ h) {Dtilde : Finset ℕ}
    (hsmall : ∀ j ≤ D, j ∉ Dtilde → ‖esymmNeg (Finset.univ.val.map z) j‖ ≤ δ * h ^ j)
    {kTilde : Fin (n + 1) → ℕ} (hk_strict : StrictMono kTilde) (hk0 : kTilde 0 = 0)
    (hk_le : ∀ b : Fin (n + 1), kTilde b ≤ D)
    (hmem_k : ∀ e ≤ D, (∃ b : Fin (n + 1), kTilde b = e) ↔ D - e ∈ Dtilde)
    {i₀ : Fin D} (hzi₀ : z i₀ ≠ 0) {uTop u_m : Finset (Fin D)} (huTop_card : uTop.card = n + 1)
    (hu_sub : u_m ⊆ uTop) (hi₀_u_m : i₀ ∈ u_m) (m : Fin (n + 1)) (hu_card : u_m.card = m.1 + 1)
    (hdist_top : ∀ i ∈ uTop, dist (z i) (z i₀) ≤ ε * h) :
    let v : Finset (Fin D) := Finset.univ
    let w₁ : ℂ := -z i₀
    let vVec : Fin (n + 1) → ℂ := fun b ↦
      if b = 0 then ∏ i ∈ v \ uTop, (-z i)
      else w₁ ^ ((kTilde b : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) (D - kTilde b)
    ‖Matrix.mulVec (clusterMatrix kTilde) vVec m‖ ≤
      (((2 : ℝ) ^ (3 * D) + D) * M_in ^ D * ε + ((D : ℝ) + 1) * (2 : ℝ) ^ D * M_in ^ D * δ) *
        h ^ (D - (n + 1)) := by
  intro v w₁ vVec
  let m₁ := m.1 + 1; let N := D - m₁
  let R := esymmNeg (v.val.map z) N - esymmNeg ((v \ u_m).val.map z) N -
    ∑ j ∈ Finset.Icc 1 N, (distinguishedCoeff m₁ j : ℂ) * w₁ ^ j * esymmNeg (v.val.map z) (N - j)
  let E := esymmNeg ((v \ u_m).val.map z) N - w₁ ^ ((n + 1) - m₁) * ∏ i ∈ v \ uTop, (-z i)
  let nonCritSum := ∑ j ∈ (Finset.Icc 1 N).filter (fun j ↦ N - j ∉ Dtilde),
    (distinguishedCoeff m₁ j : ℂ) * w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) *
      esymmNeg (v.val.map z) (N - j)
  let nonCritDiag : ℂ :=
    if N ∈ Dtilde then 0 else -(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) N)
  have hmeq : Matrix.mulVec (clusterMatrix kTilde) vVec m =
      -(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * (R + E)) - nonCritSum - nonCritDiag :=
    singleTier_matrix_eq hk_strict hk0 hk_le hmem_k hzi₀ uTop m hu_card
  have hw₁_lo : h ≤ M_in * ‖w₁‖ := by simpa [w₁, norm_neg] using (hz_bd i₀).1
  have hw₁_hi : ‖w₁‖ ≤ h := by simpa [w₁, norm_neg] using (hz_bd i₀).2
  have hn_le_D : n + 1 ≤ D := by
    have := Finset.card_le_univ uTop; simp only [Fintype.card_fin] at this; omega
  have hR_bd : ‖R‖ ≤ (2 : ℝ) ^ (3 * D) * ε * h ^ N := by
    by_cases hmD : m₁ = D
    · have hex := series_expansion_distinguished_exact (Finset.subset_univ u_m) z hi₀_u_m
        (Or.inr (by rw [Finset.card_univ, Fintype.card_fin, hu_card, ← hmD]))
      have hR0 : R = 0 := by
        have hvc : v.card - u_m.card = D - (m.1 + 1) := by
          rw [Finset.card_univ, Fintype.card_fin, hu_card]
        rw [hvc, hu_card, show Finset.univ = v from rfl] at hex
        change esymmNeg (v.val.map z) (D - (m.1 + 1)) -
          esymmNeg ((v \ u_m).val.map z) (D - (m.1 + 1)) -
          ∑ j ∈ Finset.Icc 1 (D - (m.1 + 1)),
            (distinguishedCoeff (m.1 + 1) j : ℂ) * (-z i₀) ^ j *
              esymmNeg (v.val.map z) (D - (m.1 + 1) - j) = 0
        rw [hex]; ring
      rw [hR0, norm_zero]; positivity
    · have hN1 : 1 ≤ N := by have := m.isLt; omega
      have hbd := norm_series_expansion_distinguished_le (Finset.subset_univ u_m) z hi₀_u_m
        (fun i _ ↦ (hz_bd i).2) (mul_nonneg hε hh.le) fun i hi ↦ by
          simpa [dist_eq_norm] using hdist_top i (hu_sub hi)
      have hpow : h * h ^ (N - 1) = h ^ N := by
        conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ']; ring
      rw [Finset.card_univ, Fintype.card_fin, hu_card] at hbd
      refine hbd.trans_eq ?_
      change (2 : ℝ) ^ (3 * D) * (ε * h) * h ^ (N - 1) = (2 : ℝ) ^ (3 * D) * ε * h ^ N
      rw [← hpow]; ring
  have hE_bd : ‖E‖ ≤ (D : ℝ) * ε * h ^ N := by
    have hsdiff : esymmNeg ((v \ u_m).val.map z) N =
        (∏ i ∈ v \ uTop, (-z i)) * (∏ i ∈ uTop \ u_m, (-z i)) := by
      have hvc : v.card - u_m.card = N := by rw [Finset.card_univ, Fintype.card_fin, hu_card]
      rw [← hvc, esymmNeg_sdiff_card (Finset.subset_univ u_m) z]
      have hpart : v \ u_m = (v \ uTop) ∪ (uTop \ u_m) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, v]
        constructor
        · intro hi; by_cases htop : i ∈ uTop <;> tauto
        · rintro (h1 | h2); exacts [fun hmem ↦ h1 (hu_sub hmem), h2.2]
      rw [hpart, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)]
    have hcard_um : (uTop \ u_m).card = n + 1 - m₁ := by
      rw [Finset.card_sdiff_of_subset hu_sub, huTop_card, hu_card]
    rw [show E = (∏ i ∈ v \ uTop, (-z i)) *
        ((∏ i ∈ uTop \ u_m, (-z i)) - w₁ ^ ((n + 1) - m₁)) by
      rw [show E = esymmNeg ((v \ u_m).val.map z) N - w₁ ^ ((n + 1) - m₁) * ∏ i ∈ v \ uTop, (-z i)
        from rfl, hsdiff]; ring, norm_mul]
    by_cases hmn : m₁ = n + 1
    · rw [Finset.card_eq_zero.mp (by omega : (uTop \ u_m).card = 0), hmn, Nat.sub_self,
        Finset.prod_empty, pow_zero, sub_self, norm_zero, mul_zero]; positivity
    · have hmn_lt : m₁ < n + 1 := by have := m.isLt; omega
      have hP1 : ‖∏ i ∈ v \ uTop, (-z i)‖ ≤ h ^ (D - (n + 1)) := by
        rw [norm_prod]
        calc ∏ i ∈ v \ uTop, ‖-z i‖ ≤ ∏ _i ∈ v \ uTop, h :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun i _ ↦ by simpa [norm_neg] using (hz_bd i).2
          _ = h ^ (D - (n + 1)) := by
              rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ uTop),
                huTop_card]; simp
      have hP2 : ‖(∏ i ∈ uTop \ u_m, (-z i)) - w₁ ^ ((n + 1) - m₁)‖ ≤
          ((n + 1 - m₁ : ℕ) : ℝ) * (ε * h) * h ^ ((n + 1 - m₁) - 1) := by
        rw [← hcard_um]
        exact norm_prod_sub_pow_le (uTop \ u_m) (fun i ↦ -z i) w₁ hh.le
          (fun i _ ↦ by simpa [norm_neg] using (hz_bd i).2) hw₁_hi fun i hi ↦ by
            rw [show -z i - w₁ = -(z i - z i₀) by dsimp [w₁]; ring, norm_neg]
            simpa [dist_eq_norm] using hdist_top i (Finset.mem_sdiff.mp hi).1
      have hpow_tot : h ^ (D - (n + 1)) * (h * h ^ ((n + 1 - m₁) - 1)) = h ^ N := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), ← pow_add]; congr 1; omega
      exact (mul_le_mul hP1 hP2 (norm_nonneg _) (pow_nonneg hh.le _)).trans (by
        calc h ^ (D - (n + 1)) * (((n + 1 - m₁ : ℕ) : ℝ) * (ε * h) * h ^ ((n + 1 - m₁) - 1))
            = ((n + 1 - m₁ : ℕ) : ℝ) * ε * h ^ N := by rw [← hpow_tot]; ring
          _ ≤ (D : ℝ) * ε * h ^ N := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 1 - m₁ ≤ D)) hε)
              (pow_nonneg hh.le _))
  have hRE_norm : ‖-(w₁ ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * (R + E))‖ ≤
      ((2 : ℝ) ^ (3 * D) + D) * M_in ^ D * ε * h ^ (D - (n + 1)) := by
    rw [norm_neg, norm_mul]
    have hw_bd := norm_zpow_le_pow_mul_h_zpow hh hMin hw₁_lo hw₁_hi D
      (t := (m₁ : ℤ) - (n + 1 : ℤ)) (by omega)
    have hpow_z : h ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * h ^ N = h ^ (D - (n + 1)) := by
      rw [← zpow_natCast h N, ← zpow_add₀ hh.ne',
        show ((m₁ : ℤ) - (n + 1 : ℤ)) + (N : ℤ) = ((D - (n + 1) : ℕ) : ℤ) by omega, zpow_natCast]
    have hRE_sum : ‖R + E‖ ≤ ((2 : ℝ) ^ (3 * D) + D) * ε * h ^ N :=
      (norm_add_le R E).trans ((add_le_add hR_bd hE_bd).trans_eq (by ring))
    exact (mul_le_mul hw_bd hRE_sum (norm_nonneg _)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hMin) _) (zpow_nonneg hh.le _))).trans_eq (by
      calc M_in ^ D * h ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * (((2 : ℝ) ^ (3 * D) + D) * ε * h ^ N)
          = ((2 : ℝ) ^ (3 * D) + D) * M_in ^ D * ε * (h ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * h ^ N) :=
            by ring
        _ = _ := by rw [hpow_z])
  have hncSum_bd : ‖nonCritSum‖ ≤ (D : ℝ) * (2 : ℝ) ^ D * M_in ^ D * δ * h ^ (D - (n + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.Icc 1 N).filter (fun j ↦ N - j ∉ Dtilde),
        ‖(distinguishedCoeff m₁ j : ℂ) * w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) *
          esymmNeg (v.val.map z) (N - j)‖ ≤
          (2 : ℝ) ^ D * M_in ^ D * δ * h ^ (D - (n + 1)) := fun j hj ↦ by
      obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      rw [norm_mul, norm_mul, distinguishedCoeff_def]
      have hch : ‖(((-1 : ℤ) ^ (j - 1) * ((m₁ - 1 + j).choose (m₁ - 1) : ℤ) : ℤ) : ℂ)‖ ≤
          (2 : ℝ) ^ D := by
        push_cast
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
        exact_mod_cast (choose_le_two_pow_nat (m₁ - 1 + j) (m₁ - 1)).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hw_bd := norm_zpow_le_pow_mul_h_zpow hh hMin hw₁_lo hw₁_hi D
        (t := (j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) (by omega)
      have hpow_z : h ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) * h ^ (N - j) = h ^ (D - (n + 1)) := by
        rw [← zpow_natCast h (N - j), ← zpow_add₀ hh.ne',
          show ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) + ((N - j : ℕ) : ℤ) =
            ((D - (n + 1) : ℕ) : ℤ) by omega, zpow_natCast]
      have hsm_j : ‖esymmNeg (v.val.map z) (N - j)‖ ≤ δ * h ^ (N - j) :=
        hsmall (N - j) (by omega) (Finset.mem_filter.mp hj).2
      have hleft :
          ‖(((-1 : ℤ) ^ (j - 1) * ((m₁ - 1 + j).choose (m₁ - 1) : ℤ) : ℤ) : ℂ)‖ *
            ‖w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ))‖ ≤
          (2 : ℝ) ^ D * (M_in ^ D * h ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ))) :=
        mul_le_mul hch hw_bd (norm_nonneg _) (by positivity)
      have hprod_bd :
          ‖(((-1 : ℤ) ^ (j - 1) * ((m₁ - 1 + j).choose (m₁ - 1) : ℤ) : ℤ) : ℂ)‖ *
            ‖w₁ ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ))‖ *
            ‖esymmNeg (v.val.map z) (N - j)‖ ≤
          ((2 : ℝ) ^ D * (M_in ^ D * h ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)))) *
            (δ * h ^ (N - j)) :=
        mul_le_mul hleft hsm_j (norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (zpow_nonneg hh.le _)))
      exact hprod_bd.trans_eq
        (by calc (2 : ℝ) ^ D * (M_in ^ D * h ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ))) *
              (δ * h ^ (N - j))
              = (2 : ℝ) ^ D * M_in ^ D * δ *
                  (h ^ ((j : ℤ) + (m₁ : ℤ) - (n + 1 : ℤ)) * h ^ (N - j)) := by ring
            _ = _ := by rw [hpow_z])
    refine (Finset.sum_le_sum hterm).trans ?_
    have hcard_le : (((Finset.Icc 1 N).filter (fun j ↦ N - j ∉ Dtilde)).card : ℝ) ≤ D := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc]; omega)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring)
  have hncDiag_bd : ‖nonCritDiag‖ ≤ (2 : ℝ) ^ D * M_in ^ D * δ * h ^ (D - (n + 1)) := by
    dsimp [nonCritDiag]; split_ifs with hNm
    · rw [norm_zero]; positivity
    · rw [norm_neg, norm_mul]
      have hw_bd := norm_zpow_le_pow_mul_h_zpow hh hMin hw₁_lo hw₁_hi D
        (t := (m₁ : ℤ) - (n + 1 : ℤ)) (by omega)
      have hpow_z : h ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * h ^ N = h ^ (D - (n + 1)) := by
        rw [← zpow_natCast h N, ← zpow_add₀ hh.ne',
          show ((m₁ : ℤ) - (n + 1 : ℤ)) + (N : ℤ) = ((D - (n + 1) : ℕ) : ℤ) by omega, zpow_natCast]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      exact (mul_le_mul hw_bd (by simpa [v] using hsmall N (by omega) hNm) (norm_nonneg _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hMin) _) (zpow_nonneg hh.le _))).trans
        (by rw [show M_in ^ D * h ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * (δ * h ^ N) =
                1 * M_in ^ D * δ * (h ^ ((m₁ : ℤ) - (n + 1 : ℤ)) * h ^ N) by ring, hpow_z]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity)) hδ) (by positivity))
  rw [hmeq]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hRE_norm hncSum_bd) hncDiag_bd).trans_eq (by ring))

/-- Quantitative single-tier clustering theorem (,
`main.tex:348--349, 396--491`). -/
theorem singleTierStruc (D : ℕ) (hD : 1 ≤ D) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    ∃ δ > 0, ∃ ε > 0, ∀ (z : Fin D → ℂ) (h : ℝ), 0 < h →
      (∀ i : Fin D, h ≤ M_in * ‖z i‖ ∧ ‖z i‖ ≤ h) →
      ∀ (Dtilde : Finset ℕ), 0 ∈ Dtilde → D ∈ Dtilde →
        (∀ d ∈ Dtilde, d ≤ D) →
        (∀ j ≤ D, j ∉ Dtilde → ‖esymmNeg (Finset.univ.val.map z) j‖ ≤ δ * h ^ j) →
        ∀ i₀ : Fin D,
          (Finset.univ.filter fun i : Fin D ↦ dist (z i) (z i₀) < ε * h).card ≤
            Dtilde.card - 1 := by
  classical
  let C_max := singleTierInvNormBound D
  have hC_ge : 1 ≤ C_max := one_le_singleTierInvNormBound D
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hMin
  let A : ℝ := ((2 : ℝ) ^ (3 * D) + D) * M_in ^ D
  let B : ℝ := ((D : ℝ) + 1) * (2 : ℝ) ^ D * M_in ^ D
  let δ : ℝ := (1 / M_in) ^ D / (4 * C_max * B)
  let ε : ℝ := (1 / M_in) ^ D / (4 * C_max * A)
  refine ⟨δ, by positivity, ε, by positivity, fun z h hh hz_bd Dtilde h0 hD_mem hle hsmall i₀ ↦ ?_⟩
  by_contra hbig; push Not at hbig
  set n := Dtilde.card - 1
  have h2_card : 2 ≤ Dtilde.card := (Finset.card_pair (by omega : 0 ≠ D)) ▸
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr hD_mem⟩)
  have hcard_eq : Dtilde.card = n + 1 := by omega
  let u : Finset (Fin D) := Finset.univ.filter fun i ↦ dist (z i) (z i₀) < ε * h
  have hu_leD : u.card ≤ D := by simpa using Finset.card_le_univ u
  have hlt_u : n < u.card := hbig
  have hltD : n < D := by omega
  have hi₀_u : i₀ ∈ u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using mul_pos (by positivity) hh⟩
  obtain ⟨uTop, huTop_sub, hi₀_uTop, huTop_card⟩ :=
    exists_subset_card_eq_of_mem hi₀_u (by omega : 1 ≤ n + 1) hlt_u
  have hdual_card : (dualExpSet D Dtilde).card = n + 1 := by rw [card_dualExpSet hle, hcard_eq]
  let kTilde : Fin (n + 1) → ℕ := (dualExpSet D Dtilde).orderEmbOfFin hdual_card
  have hk_strict : StrictMono kTilde := (dualExpSet D Dtilde).orderEmbOfFin hdual_card |>.strictMono
  have hk_inj : Function.Injective kTilde := hk_strict.injective
  have hk0 : kTilde 0 = 0 := orderEmbOfFin_zero_of_mem hdual_card (zero_mem_dualExpSet hD_mem)
  have hk_le : ∀ b : Fin (n + 1), kTilde b ≤ D := fun b ↦
    le_of_mem_dualExpSet (Finset.orderEmbOfFin_mem (dualExpSet D Dtilde) hdual_card b)
  have himg_k : (Finset.univ : Finset (Fin (n + 1))).image kTilde = dualExpSet D Dtilde :=
    Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ let ⟨r, _, hr⟩ := Finset.mem_image.mp hx
        hr ▸ Finset.orderEmbOfFin_mem (dualExpSet D Dtilde) hdual_card r)
      (by rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin, hdual_card])
  have hmem_k : ∀ e ≤ D, (∃ b : Fin (n + 1), kTilde b = e) ↔ D - e ∈ Dtilde := fun e he ↦ by
    rw [show (∃ b : Fin (n + 1), kTilde b = e) ↔ e ∈ dualExpSet D Dtilde by rw [← himg_k]; simp,
      mem_dualExpSet_iff]
    exact ⟨fun ⟨d, hd, hde⟩ ↦ hde ▸ (by rwa [Nat.sub_sub_self (hle d hd)]),
      fun hde ↦ ⟨D - e, hde, Nat.sub_sub_self he⟩⟩
  have hzi₀ : z i₀ ≠ 0 := fun h0 ↦ by
    have := (hz_bd i₀).1; rw [h0, norm_zero, mul_zero] at this; linarith
  let v : Finset (Fin D) := Finset.univ
  let vVec : Fin (n + 1) → ℂ := fun b ↦
    if b = 0 then ∏ i ∈ v \ uTop, (-z i)
    else (-z i₀) ^ ((kTilde b : ℤ) - (n + 1 : ℤ)) * esymmNeg (v.val.map z) (D - kTilde b)
  let epsVec : Fin (n + 1) → ℂ := fun m ↦ Matrix.mulVec (clusterMatrix kTilde) vVec m
  have heps_bd : ∀ m : Fin (n + 1), ‖epsVec m‖ ≤ (A * ε + B * δ) * h ^ (D - (n + 1)) := fun m ↦ by
    obtain ⟨u_m, hu_sub, hi₀_u_m, hu_card⟩ :=
      exists_subset_card_eq_of_mem hi₀_uTop (Nat.succ_pos m.1)
        (by rw [huTop_card]; exact Nat.succ_le_of_lt m.isLt)
    exact (singleTier_eps_bound hh hMin (by positivity) (by positivity) hz_bd hsmall hk_strict
      hk0 hk_le hmem_k hzi₀ huTop_card hu_sub hi₀_u_m m hu_card
      fun i hi ↦ (Finset.mem_filter.mp (huTop_sub hi)).2.le)
  let _inst : Invertible (clusterMatrix kTilde) :=
    Matrix.invertibleOfIsUnitDet (clusterMatrix kTilde) (isUnit_det_clusterMatrix hk_inj)
  have hv0_eq : vVec 0 = ∑ m : Fin (n + 1), (clusterMatrix kTilde)⁻¹ 0 m * epsVec m := by
    have hmul := congrFun
      (@Matrix.inv_mulVec_eq_vec _ _ _ _ _ (clusterMatrix kTilde) _inst epsVec vVec rfl) 0
    simpa [Matrix.mulVec, dotProduct] using hmul.symm
  have hinv_le : invRowZeroNormSum kTilde ≤ C_max :=
    invRowZeroNormSum_le_singleTierInvNormBound h0 hD_mem hle hltD hD hdual_card
  have hv0_upper : ‖vVec 0‖ ≤ C_max * (A * ε + B * δ) * h ^ (D - (n + 1)) :=
    calc ‖vVec 0‖
        ≤ ∑ m : Fin (n + 1), ‖(clusterMatrix kTilde)⁻¹ 0 m‖ * ‖epsVec m‖ := by
          rw [hv0_eq]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ m : Fin (n + 1),
            ‖(clusterMatrix kTilde)⁻¹ 0 m‖ * ((A * ε + B * δ) * h ^ (D - (n + 1))) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (heps_bd m) (norm_nonneg _)
      _ = invRowZeroNormSum kTilde * ((A * ε + B * δ) * h ^ (D - (n + 1))) := by
          rw [← Finset.sum_mul, invRowZeroNormSum]
      _ ≤ C_max * (A * ε + B * δ) * h ^ (D - (n + 1)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_le (by positivity)) (by positivity)
  have hv0_lower : (h / M_in) ^ (D - (n + 1)) ≤ ‖vVec 0‖ := by
    have hcard_sdiff : (v \ uTop).card = D - (n + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ uTop), huTop_card]; simp
    rw [show ‖vVec 0‖ = ∏ i ∈ v \ uTop, ‖z i‖ by simp [vVec], ← hcard_sdiff, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
      (div_le_iff₀ hMin_pos).mpr (by linarith [(hz_bd i).1])
  have hpow_ge : (1 / M_in) ^ D ≤ (1 / M_in) ^ (D - (n + 1)) :=
    pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hMin hMin_pos.le) (Nat.sub_le D (n + 1))
  have hA0 : A ≠ 0 := by positivity
  have hB0 : B ≠ 0 := by positivity
  have hmid : C_max * (A * ε + B * δ) = (1 / 2 : ℝ) * (1 / M_in) ^ D := by
    dsimp [ε, δ]; field_simp; ring
  have hpos1 : 0 < (1 / M_in) ^ D * h ^ (D - (n + 1)) := by positivity
  have hcontr : (h / M_in) ^ (D - (n + 1)) < (h / M_in) ^ (D - (n + 1)) :=
    calc (h / M_in) ^ (D - (n + 1)) ≤ ‖vVec 0‖ := hv0_lower
      _ ≤ C_max * (A * ε + B * δ) * h ^ (D - (n + 1)) := hv0_upper
      _ = (1 / 2 : ℝ) * (1 / M_in) ^ D * h ^ (D - (n + 1)) := by rw [hmid]
      _ < (1 / M_in) ^ D * h ^ (D - (n + 1)) := by linarith
      _ ≤ (1 / M_in) ^ (D - (n + 1)) * h ^ (D - (n + 1)) :=
          mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      _ = (h / M_in) ^ (D - (n + 1)) := by rw [← mul_pow]; ring_nf
  exact lt_irrefl _ hcontr

private lemma singleTierStruc_uniform (K : ℕ) (hK : 1 ≤ K) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    ∃ δ > 0, ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ (D : ℕ), 1 ≤ D → D ≤ K →
      ∀ (z : Fin D → ℂ) (h : ℝ), 0 < h →
        (∀ i : Fin D, h ≤ M_in * ‖z i‖ ∧ ‖z i‖ ≤ h) →
        ∀ (Dtilde : Finset ℕ), 0 ∈ Dtilde → D ∈ Dtilde →
          (∀ d ∈ Dtilde, d ≤ D) →
          (∀ j ≤ D, j ∉ Dtilde → ‖esymmNeg (Finset.univ.val.map z) j‖ ≤ δ * h ^ j) →
          ∀ i₀ : Fin D,
            (Finset.univ.filter fun i : Fin D ↦ dist (z i) (z i₀) < ε * h).card ≤
              Dtilde.card - 1 := by
  classical
  let δOf : ℕ → ℝ := fun D ↦
    if hD : 1 ≤ D then Classical.choose (singleTierStruc D hD hMin) else 1
  let εOf : ℕ → ℝ := fun D ↦
    if hD : 1 ≤ D then
      Classical.choose (Classical.choose_spec (singleTierStruc D hD hMin)).2
    else 1
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  let δ := (Finset.Icc 1 K).inf' hne δOf
  let ε := min (1 / 2 : ℝ) ((Finset.Icc 1 K).inf' hne εOf)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun D hD ↦ by
    have hD1 : 1 ≤ D := (Finset.mem_Icc.mp hD).1
    dsimp [δOf]; rw [dite_eq_left hD1]
    exact (Classical.choose_spec (singleTierStruc D hD1 hMin)).1
  have hε_pos : 0 < ε := lt_min (by norm_num) ((Finset.lt_inf'_iff hne).mpr fun D hD ↦ by
    have hD1 : 1 ≤ D := (Finset.mem_Icc.mp hD).1
    dsimp [εOf]; rw [dite_eq_left hD1]
    exact (Classical.choose_spec (Classical.choose_spec (singleTierStruc D hD1 hMin)).2).1)
  refine ⟨δ, hδ_pos, ε, hε_pos, min_le_left _ _,
    fun D hD1 hDK z h hh hz_bd Dtilde h0 hD hle hsmall i₀ ↦ ?_⟩
  have hDIcc : D ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hD1, hDK⟩
  have hδ_le : δ ≤ Classical.choose (singleTierStruc D hD1 hMin) := by
    calc δ ≤ δOf D := Finset.inf'_le δOf hDIcc
      _ = Classical.choose (singleTierStruc D hD1 hMin) := by
          dsimp only [δOf]; exact dite_eq_left hD1
  have hε_le : ε ≤ Classical.choose (Classical.choose_spec (singleTierStruc D hD1 hMin)).2 := by
    calc ε ≤ (Finset.Icc 1 K).inf' hne εOf := min_le_right _ _
      _ ≤ εOf D := Finset.inf'_le εOf hDIcc
      _ = _ := by dsimp only [εOf]; exact dite_eq_left hD1
  have hbd := (Classical.choose_spec (Classical.choose_spec (singleTierStruc D hD1 hMin)).2).2
    z h hh hz_bd Dtilde h0 hD hle (fun j hj hnot ↦ (hsmall j hj hnot).trans
      (mul_le_mul_of_nonneg_right hδ_le (by positivity))) i₀
  have hsub : (Finset.univ.filter fun i : Fin D ↦ dist (z i) (z i₀) < ε * h) ⊆
      (Finset.univ.filter fun i : Fin D ↦
        dist (z i) (z i₀) <
          Classical.choose (Classical.choose_spec (singleTierStruc D hD1 hMin)).2 * h) :=
    fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans_le (mul_le_mul_of_nonneg_right hε_le hh.le)
  exact (Finset.card_le_card hsub).trans hbd

end SingleTierStructure

section TierRegimeClustering

/-- Every tier block size in an `IsTierRegime` satisfies `1 ≤ l r ∧ l r ≤ L`. -/
theorem IsTierRegime.l_le {L s : ℕ} {k : Fin (L + 1) → ℕ} {z : Fin (k (Fin.last L)) → ℂ}
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep) (r : Fin s) :
    1 ≤ l r ∧ l r ≤ L :=
  ⟨hreg.l_pos r, (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans_eq
    hreg.sum_l⟩

/-- Relaxing `M_in` upward and `M_sep` downward preserves `IsTierRegime`. -/
theorem IsTierRegime.mono_bounds {L s : ℕ} {k : Fin (L + 1) → ℕ} {z : Fin (k (Fin.last L)) → ℂ}
    {l : Fin s → ℕ} {M_in M_sep M_in' M_sep' : ℝ} (hreg : IsTierRegime k z l M_in M_sep)
    (hin : M_in ≤ M_in') (hsep1 : 1 ≤ M_sep') (hsep : M_sep' ≤ M_sep) :
    IsTierRegime k z l M_in' M_sep' where
  s_pos := hreg.s_pos
  s_le := hreg.s_le
  l_pos := hreg.l_pos
  sum_l := hreg.sum_l
  one_le_in := hreg.one_le_in.trans hin
  one_le_sep := hsep1
  within_tier r i hi :=
    ⟨(hreg.within_tier r i hi).1.trans (mul_le_mul_of_nonneg_right hin (norm_nonneg _)),
      (hreg.within_tier r i hi).2⟩
  between_tier r hr :=
    (mul_le_mul_of_nonneg_right hsep (tierRefHeight_nonneg k z l _)).trans (hreg.between_tier r hr)

/-- Every root index belongs to a tier in an `IsTierRegime`. -/
theorem exists_tierRootIdxSet {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk0 : k 0 = 0)
    {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) (i : Fin (k (Fin.last L))) :
    ∃ r : Fin s, i ∈ tierRootIdxSet k l r := by
  have hlt : i.1 < cumGapDeg k (tierPrefix l (Fin.last s)) := by
    rw [tierPrefix_last, hreg.sum_l, cumGapDeg_last hk0]; exact i.isLt
  obtain ⟨r, _, hr⟩ := exists_tier_of_lt_cumGapDeg k l (Fin.last s) hlt; exact ⟨r, hr⟩

/-- Distinct tiers have disjoint root index sets when `k` is monotone. -/
theorem disjoint_tierRootIdxSet {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k)
    (l : Fin s → ℕ) {r₁ r₂ : Fin s} (hne : r₁ ≠ r₂) :
    Disjoint (tierRootIdxSet k l r₁) (tierRootIdxSet k l r₂) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂; rw [mem_tierRootIdxSet_iff] at hi₁ hi₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := cumGapDeg_monotone hk (tierPrefix_monotone l (Fin.succ_le_castSucc_iff.mpr hlt)); omega
  · have := cumGapDeg_monotone hk (tierPrefix_monotone l (Fin.succ_le_castSucc_iff.mpr hlt)); omega

/-- Root-level tier separation: for `r₁ < r₂`, `i₁ ∈ T_{r₁}`, `i₂ ∈ T_{r₂}`,
`(M_sep / M_in) * ‖z i₂‖ ≤ ‖z i₁‖`. -/
theorem tier_root_norm_sep {L s : ℕ} {k : Fin (L + 1) → ℕ} {z : Fin (k (Fin.last L)) → ℂ}
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep)
    {r₁ r₂ : Fin s} (hr : r₁ < r₂) {i₁ i₂ : Fin (k (Fin.last L))}
    (hi₁ : i₁ ∈ tierRootIdxSet k l r₁) (hi₂ : i₂ ∈ tierRootIdxSet k l r₂) :
    (M_sep / M_in) * ‖z i₂‖ ≤ ‖z i₁‖ := by
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hsep_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
  rw [div_mul_eq_mul_div, div_le_iff₀ hMin_pos, mul_comm _ M_in]
  calc M_sep * ‖z i₂‖ ≤ M_sep * tierRefHeight k z l r₂ :=
        mul_le_mul_of_nonneg_left (hreg.within_tier r₂ i₂ hi₂).2 hsep_pos.le
    _ ≤ tierRefHeight k z l r₁ := mul_tierRefHeight_le_of_lt hreg hr
    _ ≤ M_in * ‖z i₁‖ := (hreg.within_tier r₁ i₁ hi₁).1

private lemma tierDegree_bounds {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) (r : Fin s) :
    1 ≤ tierDegree k l r ∧ tierDegree k l r ≤ k (Fin.last L) := by
  have hr_sum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r.succ
  have hr_lt : tierPrefix l r.castSucc < tierPrefix l r.succ := by
    rw [tierPrefix_succ]; have := hreg.l_pos r; omega
  have hlt := cumGapDeg_strictMono hk (by omega : tierPrefix l r.castSucc ≤ L) hr_sum hr_lt
  have hle := cumGapDeg_le_last k (tierPrefix l r.succ)
  rw [tierDegree_def]; exact ⟨by omega, by omega⟩

/-- Tier-root corollary of `singleTierStruc`: bounds clustering inside `tierRootIdxSet k l r`
for any exceptional critical index set `Dtilde`. -/
theorem singleTierStruc_tierRoots {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    ∃ δ > 0, ∃ ε > 0, ε ≤ 1 / 2 ∧
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z →
          ∀ {s : ℕ} {l : Fin s → ℕ} {M_sep : ℝ},
            IsTierRegime k z l M_in M_sep →
            ∀ (r : Fin s) (Dtilde : Finset ℕ),
              0 ∈ Dtilde → tierDegree k l r ∈ Dtilde →
              (∀ d ∈ Dtilde, d ≤ tierDegree k l r) →
              (∀ j ≤ tierDegree k l r, j ∉ Dtilde →
                ‖esymmNeg (tierRoots k z l r) j‖ ≤ δ * (tierRefHeight k z l r) ^ j) →
              ∀ i₀ ∈ tierRootIdxSet k l r,
                ((tierRootIdxSet k l r).filter fun i ↦
                  dist (z i) (z i₀) < ε * tierRefHeight k z l r).card ≤ Dtilde.card - 1 := by
  classical
  have hK1 : 1 ≤ k (Fin.last L) := by
    have hlt := hk (Fin.lt_def.mpr (by simp; omega) : (0 : Fin (L + 1)) < Fin.last L)
    omega
  obtain ⟨δ, hδ, ε, hε, hεhalf, hspec⟩ := singleTierStruc_uniform (k (Fin.last L)) hK1 hMin
  refine ⟨δ, hδ, ε, hε, hεhalf, fun {c} hc0 _ {z} hz {s} {l} {M_sep} hreg r Dtilde
      h0 hD_mem hle hsmall i₀ hi₀ ↦ ?_⟩
  set D := tierDegree k l r
  obtain ⟨hD1, hDK⟩ := tierDegree_bounds hk hreg r
  have hcard_eq : (tierRootIdxSet k l r).card = D := by
    simpa [D, tierRoots_def] using card_tierRoots k z l r
  let e : Fin D ≃ tierRootIdxSet k l r := (Finset.equivFinOfCardEq hcard_eq).symm
  let w : Fin D → ℂ := fun p ↦ z (e p).1
  have hw_roots : Finset.univ.val.map w = tierRoots k z l r := by
    have heq : (Finset.univ : Finset (Fin D)).val.map (fun p ↦ (e p).1) =
        (tierRootIdxSet k l r).val := by
      have h1 : (Finset.univ : Finset (Fin D)).image (fun p ↦ (e p).1) =
          tierRootIdxSet k l r := by
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (e p).2, fun hi ↦ ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
      rw [← Finset.image_val_of_injOn (fun a _ b _ hab ↦ e.injective (Subtype.ext hab)), h1]
    rw [tierRoots_def, ← heq, Multiset.map_map]; rfl
  have hh_pos : 0 < tierRefHeight k z l r := by
    have hr_sum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r.succ
    have := hreg.l_pos r; rw [tierPrefix_succ] at hr_sum; rw [tierRefHeight_def]
    exact refHeight_pos hk hk0 hc0 hz (Nat.succ_pos _) (by omega)
  have hbd := hspec D hD1 hDK w (tierRefHeight k z l r) hh_pos
    (fun p ↦ hreg.within_tier r (e p).1 (e p).2) Dtilde h0 hD_mem hle
    (fun j hj hnot ↦ by rw [hw_roots]; exact hsmall j hj hnot) (e.symm ⟨i₀, hi₀⟩)
  refine (Finset.card_le_card_of_injOn
    (fun i ↦ if hi : i ∈ tierRootIdxSet k l r then e.symm ⟨i, hi⟩ else ⟨0, hD1⟩)
    (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)).trans hbd
  · obtain ⟨hi_mem, hi_dist⟩ := Finset.mem_filter.mp hi
    simp only [dite_eq_left hi_mem, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [w] using hi_dist
  · obtain ⟨ha_mem, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    obtain ⟨hb_mem, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    simp only [dite_eq_left ha_mem, dite_eq_left hb_mem] at hab
    exact congrArg Subtype.val (e.symm.injective hab)

/-- Full-polynomial clustering corollary when `2 * M_in ≤ M_sep`. -/
theorem singleTierStruc_tierRoots_univ {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    ∃ δ > 0, ∃ ε > 0,
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z →
          ∀ {s : ℕ} {l : Fin s → ℕ} {M_sep : ℝ},
            IsTierRegime k z l M_in M_sep → 2 * M_in ≤ M_sep →
            ∀ (r : Fin s) (Dtilde : Finset ℕ),
              0 ∈ Dtilde → tierDegree k l r ∈ Dtilde →
              (∀ d ∈ Dtilde, d ≤ tierDegree k l r) →
              (∀ j ≤ tierDegree k l r, j ∉ Dtilde →
                ‖esymmNeg (tierRoots k z l r) j‖ ≤ δ * (tierRefHeight k z l r) ^ j) →
              ∀ i₀ ∈ tierRootIdxSet k l r,
                (Finset.univ.filter fun i ↦ dist (z i) (z i₀) < ε * ‖z i₀‖).card ≤
                  Dtilde.card - 1 := by
  obtain ⟨δ, hδ, ε, hε, hεhalf, hspec⟩ := singleTierStruc_tierRoots hL hk hk0 hMin
  refine ⟨δ, hδ, ε, hε, fun {c} hc0 hcL {z} hz {s} {l} {M_sep} hreg hsep2 r Dtilde
      h0 hD_mem hle hsmall i₀ hi₀ ↦ ?_⟩
  have hsub : (Finset.univ.filter fun i ↦ dist (z i) (z i₀) < ε * ‖z i₀‖) ⊆
      ((tierRootIdxSet k l r).filter fun i ↦ dist (z i) (z i₀) < ε * tierRefHeight k z l r) := by
    intro j hj; obtain ⟨_, hj_dist⟩ := Finset.mem_filter.mp hj
    have hj_tier : j ∈ tierRootIdxSet k l r := by
      by_contra hj_not
      obtain ⟨r', hr'⟩ := exists_tierRootIdxSet hk0 hreg j
      have hne : r' ≠ r := fun heq ↦ hj_not (heq ▸ hr')
      have h2_le : 2 ≤ M_sep / M_in := (le_div_iff₀ (zero_lt_one.trans_le hMin)).mpr hsep2
      have hdist_ge : (1 / 2 : ℝ) * ‖z i₀‖ ≤ dist (z j) (z i₀) := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h2norm : 2 * ‖z i₀‖ ≤ ‖z j‖ :=
            (mul_le_mul_of_nonneg_right h2_le (norm_nonneg _)).trans
              (tier_root_norm_sep hreg hlt hr' hi₀)
          have htri : ‖z j‖ - ‖z i₀‖ ≤ dist (z j) (z i₀) := by
            rw [dist_eq_norm]; exact norm_sub_norm_le (z j) (z i₀)
          linarith [norm_nonneg (z i₀)]
        · have h2norm : 2 * ‖z j‖ ≤ ‖z i₀‖ :=
            (mul_le_mul_of_nonneg_right h2_le (norm_nonneg _)).trans
              (tier_root_norm_sep hreg hlt hi₀ hr')
          have htri : ‖z i₀‖ - ‖z j‖ ≤ dist (z j) (z i₀) := by
            rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le (z i₀) (z j)
          linarith
      linarith [mul_le_mul_of_nonneg_right hεhalf (norm_nonneg (z i₀))]
    exact Finset.mem_filter.mpr ⟨hj_tier,
      hj_dist.trans_le (mul_le_mul_of_nonneg_left (hreg.within_tier r i₀ hi₀).2 hε.le)⟩
  exact (Finset.card_le_card hsub).trans
    (hspec hc0 hcL hz hreg r Dtilde h0 hD_mem hle hsmall i₀ hi₀)

/-- Regime-dependent root structure theorem (,
`main.tex:352--361`). -/
theorem tierStrucGivenRegime {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    ∃ M_sep_min ≥ 1, ∃ ε > 0,
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
          ∀ {s : ℕ} {l : Fin s → ℕ} {M_sep : ℝ},
            IsTierRegime k z l M_in M_sep → M_sep_min ≤ M_sep →
            (∀ r₁ r₂ : Fin s, r₁ < r₂ →
              ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂,
                (M_sep / M_in) * ‖z i₂‖ ≤ ‖z i₁‖) ∧
            (∀ r : Fin s, 1 ≤ l r ∧ l r ≤ L) ∧
            (∀ r : Fin s, ∀ i ∈ tierRootIdxSet k l r,
              (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ l r) := by
  obtain ⟨δ, hδ, ε, hε, hspec⟩ := singleTierStruc_tierRoots_univ hL hk hk0 hMin
  let M_sep_min := max (2 * M_in) ((2 : ℝ) ^ k (Fin.last L) * M_in / δ)
  refine ⟨M_sep_min, le_trans (by linarith) (le_max_left _ _), ε, hε,
    fun {c} hc0 hcL {z} hz hanti {s} {l} {M_sep} hreg hMsep ↦ ?_⟩
  refine ⟨fun r₁ r₂ hr i₁ hi₁ i₂ hi₂ ↦ tier_root_norm_sep hreg hr hi₁ hi₂,
    fun r ↦ hreg.l_le r, fun r i hi ↦ ?_⟩
  have hsep2 : 2 * M_in ≤ M_sep := (le_max_left _ _).trans hMsep
  have hsep_delta : (2 : ℝ) ^ k (Fin.last L) * M_in / M_sep ≤ δ := by
    have hM_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
    have h1 := ((le_max_right _ _).trans hMsep : (2 : ℝ) ^ k (Fin.last L) * M_in / δ ≤ M_sep)
    rw [div_le_iff₀ hδ] at h1; rw [div_le_iff₀ hM_pos]; linarith
  have hsum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r.succ
  have hps := tierPrefix_succ l r
  have h0 : 0 ∈ tierCriticalIndexSet k l r := zero_mem_tierCriticalIndexSet k l r
  have hD_mem : tierDegree k l r ∈ tierCriticalIndexSet k l r := by
    rw [← tierCumGapDeg_last k l r]
    exact (mem_tierCriticalIndexSet_iff k l r _).mpr ⟨l r, le_rfl, rfl⟩
  have hle : ∀ d ∈ tierCriticalIndexSet k l r, d ≤ tierDegree k l r := fun d hd ↦ by
    obtain ⟨m, hm, rfl⟩ := (mem_tierCriticalIndexSet_iff k l r d).mp hd
    rw [← tierCumGapDeg_last k l r, tierCumGapDeg_def, tierCumGapDeg_def, ← tierPrefix_succ]
    have hcm := cumGapDeg_monotone hk.monotone
      (by omega : tierPrefix l r.castSucc + m ≤ tierPrefix l r.succ)
    omega
  have hsmall : ∀ j ≤ tierDegree k l r, j ∉ tierCriticalIndexSet k l r →
      ‖esymmNeg (tierRoots k z l r) j‖ ≤ δ * (tierRefHeight k z l r) ^ j := fun j _ hnot ↦ by
    refine (norm_esymmNeg_tierRoots_le_of_notMem hk hk0 hc0 hcL hz hanti hreg r hnot).trans ?_
    have hch : ((k (Fin.last L)).choose (cumGapDeg k (tierPrefix l r.castSucc) + j) : ℝ) ≤
        (2 : ℝ) ^ k (Fin.last L) := by exact_mod_cast choose_le_two_pow_nat (k (Fin.last L)) _
    have hMnn : 0 ≤ M_in / M_sep :=
      div_nonneg (zero_le_one.trans hMin) (zero_le_one.trans hreg.one_le_sep)
    have h1 : ((k (Fin.last L)).choose (cumGapDeg k (tierPrefix l r.castSucc) + j) : ℝ) *
          (M_in / M_sep) ≤ δ :=
      ((mul_le_mul_of_nonneg_right hch hMnn).trans_eq (by ring)).trans hsep_delta
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (tierRefHeight_nonneg k z l r) _)
  have hcard_crit : (tierCriticalIndexSet k l r).card = l r + 1 := by
    rw [tierCriticalIndexSet_def, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab; rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have hcm1 := cumGapDeg_monotone hk.monotone (Nat.le_add_right (tierPrefix l r.castSucc) a)
    have hcm2 := cumGapDeg_monotone hk.monotone (Nat.le_add_right (tierPrefix l r.castSucc) b)
    rw [tierCumGapDeg_def, tierCumGapDeg_def] at hab
    have hinj := (cumGapDeg_strictMono hk).injOn (by omega : tierPrefix l r.castSucc + a ≤ L)
      (by omega : tierPrefix l r.castSucc + b ≤ L) (by omega)
    omega
  have hbd := hspec hc0 hcL hz hreg hsep2 r (tierCriticalIndexSet k l r) h0 hD_mem hle hsmall i hi
  rwa [hcard_crit, Nat.add_sub_cancel] at hbd

/-- Real-polynomial corollary of `tierStrucGivenRegime`. -/
theorem tierStrucGivenRegimeReal {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    ∃ M_sep_min ≥ 1, ∃ ε > 0,
      ∀ {c : Fin (L + 1) → ℝ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePolyReal k c) z → Antitone (fun i ↦ ‖z i‖) →
          ∀ {s : ℕ} {l : Fin s → ℕ} {M_sep : ℝ},
            IsTierRegime k z l M_in M_sep → M_sep_min ≤ M_sep →
            (∀ r₁ r₂ : Fin s, r₁ < r₂ →
              ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂,
                (M_sep / M_in) * ‖z i₂‖ ≤ ‖z i₁‖) ∧
            (∀ r : Fin s, 1 ≤ l r ∧ l r ≤ L) ∧
            (∀ r : Fin s, ∀ i ∈ tierRootIdxSet k l r,
              (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ l r) := by
  obtain ⟨M_sep_min, hM, ε, hε, hspec⟩ := tierStrucGivenRegime hL hk hk0 hMin
  exact ⟨M_sep_min, hM, ε, hε, fun {c} hc0 hcL {z} hz hanti {s} {l} {M_sep} hreg hMsep ↦
    hspec (Complex.ofReal_ne_zero.mpr hc0) (Complex.ofReal_ne_zero.mpr hcL)
      ((isRootEnumeration_sparsePolyReal_iff k c z).mp hz) hanti hreg hMsep⟩

end TierRegimeClustering

section MainTierStructure

/-- Main sparse-polynomial root structure theorem (,
`main.tex:102--109`). -/
theorem tierStruc {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {S : ℝ} (hS : 1 ≤ S) :
    ∃ M_in ≥ 1, ∃ ε > 0,
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
          ∃ (s : ℕ) (l : Fin s → ℕ) (M_loc : ℝ),
            1 ≤ M_loc ∧ M_loc ≤ M_in ∧ IsTierRegime k z l M_loc (S * M_loc) ∧
            IsTierRegime k z l M_in S ∧
            (∀ r₁ r₂ : Fin s, r₁ < r₂ →
              ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂,
                S * ‖z i₂‖ ≤ ‖z i₁‖) ∧
            (∀ r : Fin s, 1 ≤ l r ∧ l r ≤ L) ∧
            (∀ r : Fin s, ∀ i ∈ tierRootIdxSet k l r,
              (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ l r) := by
  classical
  let K := k (Fin.last L)
  let sepFn : ℝ → ℝ := fun x ↦
    if hx : 1 ≤ x then Classical.choose (tierStrucGivenRegime hL hk hk0 hx) else 1
  let epsFn : ℝ → ℝ := fun x ↦
    if hx : 1 ≤ x then
      Classical.choose (Classical.choose_spec (tierStrucGivenRegime hL hk hk0 hx)).2
    else 1
  let G : ℝ → ℝ := fun x ↦ max (max x ((2 : ℝ) ^ K ^ 2)) (max (S * x) (sepFn x))
  have hG_ge : ∀ x ≥ 1, max x ((2 : ℝ) ^ K ^ 2) ≤ G x := fun _ _ ↦ le_max_left _ _
  let M_in : ℝ := tierScaleSeq L K G (Fin.last L)
  let bScale : Fin L → ℝ := fun q ↦ tierScaleSeq L K G q.castSucc ^ L * tierScaleSeq L K G 0
  have hFinL : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let ε : ℝ := (Finset.univ : Finset (Fin L)).inf' hFinL (fun q ↦ epsFn (bScale q))
  have hb_ge1 : ∀ q : Fin L, 1 ≤ bScale q := fun q ↦
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_tierScaleSeq L K hG_ge q.castSucc))
      (one_le_tierScaleSeq L K hG_ge 0)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hFinL).mpr fun q _ ↦ by
    have hq := hb_ge1 q
    dsimp [epsFn]; rw [dite_eq_left hq]
    exact (Classical.choose_spec (Classical.choose_spec (tierStrucGivenRegime hL hk hk0 hq)).2).1
  refine ⟨M_in, one_le_tierScaleSeq L K hG_ge (Fin.last L), ε, hε_pos,
    fun {c} hc0 hcL {z} hz hanti ↦ ?_⟩
  obtain ⟨s, l, m, hreg⟩ := exists_isTierRegime_of_growth hL hk hk0 hc0 hcL hz hanti hG_ge
  let M_loc := bScale m
  have hM_loc1 : 1 ≤ M_loc := hb_ge1 m
  have hM_loc_le : M_loc ≤ M_in := tierScaleSeq_in_le_last hL K hG_ge m
  have hS_le_G : S * M_loc ≤ G M_loc := (le_max_left _ _).trans (le_max_right _ _)
  have hreg_S : IsTierRegime k z l M_loc (S * M_loc) :=
    hreg.mono_bounds le_rfl (one_le_mul_of_one_le_of_one_le hS hM_loc1) hS_le_G
  have hS_le_M : S ≤ S * M_loc :=
    (mul_one S).symm.trans_le (mul_le_mul_of_nonneg_left hM_loc1 (zero_le_one.trans hS))
  have hreg_Min : IsTierRegime k z l M_in S :=
    hreg.mono_bounds hM_loc_le hS (hS_le_M.trans hS_le_G)
  have hsep_min_le : Classical.choose (tierStrucGivenRegime hL hk hk0 hM_loc1) ≤ G M_loc := by
    calc Classical.choose (tierStrucGivenRegime hL hk hk0 hM_loc1)
        = sepFn M_loc := by dsimp only [sepFn]; rw [dite_eq_left hM_loc1]
      _ ≤ max (S * M_loc) (sepFn M_loc) := le_max_right _ _
      _ ≤ G M_loc := le_max_right _ _
  obtain ⟨_, hl_bd, hclust⟩ := (Classical.choose_spec (Classical.choose_spec
    (tierStrucGivenRegime hL hk hk0 hM_loc1)).2).2 hc0 hcL hz hanti hreg hsep_min_le
  have hε_le : ε ≤ Classical.choose (Classical.choose_spec
      (tierStrucGivenRegime hL hk hk0 hM_loc1)).2 := by
    calc ε ≤ epsFn M_loc := Finset.inf'_le (fun q ↦ epsFn (bScale q)) (Finset.mem_univ m)
      _ = _ := by dsimp only [epsFn]; exact dite_eq_left hM_loc1
  refine ⟨s, l, M_loc, hM_loc1, hM_loc_le, hreg_S, hreg_Min, ?_, hl_bd, ?_⟩
  · intro r₁ r₂ hr i₁ hi₁ i₂ hi₂
    have hsep := tier_root_norm_sep hreg_S hr hi₁ hi₂
    rwa [mul_div_cancel_right₀ S (zero_lt_one.trans_le hM_loc1).ne'] at hsep
  · intro r i hi
    have hsub : (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖) ⊆
        (Finset.univ.filter fun j ↦ dist (z j) (z i) < Classical.choose (Classical.choose_spec
          (tierStrucGivenRegime hL hk hk0 hM_loc1)).2 * ‖z i‖) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans_le (mul_le_mul_of_nonneg_right hε_le (norm_nonneg _))
    exact (Finset.card_le_card hsub).trans (hclust r i hi)

/-- Real-polynomial main root structure theorem (, `main.tex:102--109`). -/
theorem tierStrucReal {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {S : ℝ} (hS : 1 ≤ S) :
    ∃ M_in ≥ 1, ∃ ε > 0,
      ∀ {c : Fin (L + 1) → ℝ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePolyReal k c) z → Antitone (fun i ↦ ‖z i‖) →
          ∃ (s : ℕ) (l : Fin s → ℕ) (M_loc : ℝ),
            1 ≤ M_loc ∧ M_loc ≤ M_in ∧ IsTierRegime k z l M_loc (S * M_loc) ∧
            IsTierRegime k z l M_in S ∧
            (∀ r₁ r₂ : Fin s, r₁ < r₂ →
              ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂,
                S * ‖z i₂‖ ≤ ‖z i₁‖) ∧
            (∀ r : Fin s, 1 ≤ l r ∧ l r ≤ L) ∧
            (∀ r : Fin s, ∀ i ∈ tierRootIdxSet k l r,
              (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ l r) := by
  obtain ⟨M_in, hMin, ε, hε, hspec⟩ := tierStruc hL hk hk0 hS
  exact ⟨M_in, hMin, ε, hε, fun {c} hc0 hcL {z} hz hanti ↦
    hspec (Complex.ofReal_ne_zero.mpr hc0) (Complex.ofReal_ne_zero.mpr hcL)
      ((isRootEnumeration_sparsePolyReal_iff k c z).mp hz) hanti⟩

end MainTierStructure

section Sharpness

/-- Sharpness polynomial `∏_r (X^k - h_r^k)^{l_r}` (`main.tex:111--114`). -/
noncomputable def tierSharpPoly {s : ℕ} (k : ℕ) (h : Fin s → ℝ) (l : Fin s → ℕ) : ℂ[X] :=
  ∏ r : Fin s, (X ^ k - C ((h r : ℂ) ^ k)) ^ l r

theorem tierSharpPoly_def {s : ℕ} (k : ℕ) (h : Fin s → ℝ) (l : Fin s → ℕ) :
    tierSharpPoly k h l = ∏ r : Fin s, (X ^ k - C ((h r : ℂ) ^ k)) ^ l r := by rfl

theorem tierSharpPoly_eq_map_real {s : ℕ} (k : ℕ) (h : Fin s → ℝ) (l : Fin s → ℕ) :
    tierSharpPoly k h l =
      (∏ r : Fin s, (X ^ k - C (h r ^ k)) ^ l r).map Complex.ofRealHom := by
  simp [tierSharpPoly_def, Polynomial.map_prod, Polynomial.map_pow]

theorem tierSharpPoly_eq_sparsePoly {s : ℕ} (k : ℕ) (h : Fin s → ℝ) (l : Fin s → ℕ) :
    let L := ∑ r : Fin s, l r
    let P : ℂ[X] := ∏ r : Fin s, (X - C ((h r : ℂ) ^ k)) ^ l r
    tierSharpPoly k h l = sparsePoly (fun j : Fin (L + 1) ↦ j.1 * k) (fun j ↦ P.coeff j.1) := by
  intro L P
  have hcomp : tierSharpPoly k h l = P.comp (X ^ k) := by
    rw [tierSharpPoly_def]
    simp only [P, Polynomial.prod_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
  have hdeg : P.natDegree = L := by
    dsimp [P, L]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C _).pow _]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsum : P = ∑ j : Fin (L + 1), C (P.coeff j.1) * X ^ j.1 := by
    conv_lhs => rw [Polynomial.as_sum_range' P (L + 1) (by omega)]
    symm; rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (P.coeff i) * X ^ i)]
    exact Finset.sum_congr rfl fun j _ ↦ Polynomial.C_mul_X_pow_eq_monomial
  rw [hcomp]; conv_lhs => rw [hsum, Polynomial.sum_comp]
  rw [sparsePoly_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, mul_comm k j.1]

theorem coeff_tierSharpPoly_eq_zero_of_not_dvd {s : ℕ} (k : ℕ) (h : Fin s → ℝ)
    (l : Fin s → ℕ) {m : ℕ} (hm : ¬ k ∣ m) : (tierSharpPoly k h l).coeff m = 0 := by
  rw [tierSharpPoly_eq_sparsePoly k h l]
  exact coeff_sparsePoly_eq_zero _ fun j hjk ↦ hm ⟨j.1, by rw [← hjk, mul_comm]⟩

theorem roots_tierSharpPoly {s : ℕ} {k : ℕ} (hk : 1 ≤ k) (h : Fin s → ℝ) (l : Fin s → ℕ) :
    (tierSharpPoly k h l).roots = ∑ r : Fin s, l r • (X ^ k - C ((h r : ℂ) ^ k)).roots := by
  rw [tierSharpPoly_def]
  have hq : ∀ r : Fin s, (X ^ k - C ((h r : ℂ) ^ k)) ^ l r ≠ 0 :=
    fun r ↦ pow_ne_zero _ (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero
  classical
  have hind : ∀ t : Finset (Fin s), (∏ r ∈ t, (X ^ k - C ((h r : ℂ) ^ k)) ^ l r).roots =
      ∑ r ∈ t, l r • (X ^ k - C ((h r : ℂ) ^ k)).roots := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Polynomial.roots_mul (mul_ne_zero (hq a) (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hq r)),
        ih, Polynomial.roots_pow]
  exact hind Finset.univ

theorem norm_eq_of_mem_roots_X_pow_sub_C {k : ℕ} (hk : 1 ≤ k) {hr : ℝ} (hhr : 0 < hr) {w : ℂ}
    (hw : w ∈ (X ^ k - C ((hr : ℂ) ^ k)).roots) : ‖w‖ = hr := by
  have hne : (X ^ k - C ((hr : ℂ) ^ k)) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero
  have hev : w ^ k = (hr : ℂ) ^ k := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using (Polynomial.mem_roots hne).mp hw
  have hpow : ‖w‖ ^ k = hr ^ k := by
    rw [← norm_pow, hev, norm_pow, Complex.norm_real, Real.norm_of_nonneg hhr.le]
  exact (pow_left_inj₀ (norm_nonneg w) hhr.le (by omega)).mp hpow

private lemma two_pow_pred_le_factorial : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | j + 2, _ => by
    have ih := two_pow_pred_le_factorial (j + 1) (by omega)
    rw [show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma sum_Icc_half_pow_lt_one (k : ℕ) :
    ∑ j ∈ Finset.Icc 2 k, (1 / 2 : ℝ) ^ (j - 1) < 1 := by
  rcases k with _ | _ | m
  · norm_num
  · norm_num
  · have hpow : (∑ j ∈ Finset.Icc 2 (m + 2), (1 / 2 : ℝ) ^ (j - 1)) =
        1 - (1 / 2 : ℝ) ^ (m + 1) := by
      induction m with
      | zero => norm_num
      | succ p ihp =>
        rw [show Finset.Icc 2 (p + 3) = insert (p + 3) (Finset.Icc 2 (p + 2)) by
            ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ihp, show p + 3 - 1 = p + 2 by omega]; ring
    rw [hpow]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) by positivity]

private lemma inv_lt_norm_sub_one_of_pow_eq_one {k : ℕ} (hk : 1 ≤ k) {ζ : ℂ} (hpow : ζ ^ k = 1)
    (hne : ζ ≠ 1) : 1 / (k : ℝ) < ‖ζ - 1‖ := by
  by_contra hle; push Not at hle
  set δ := ζ - 1
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hne
  have hbin : (δ + 1) ^ k - 1 = ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℂ) * δ ^ j := by
    rw [add_pow, show Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) by
        ext; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one,
      add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hzero : δ * ((k : ℂ) + ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℂ) * δ ^ (j - 1)) = 0 := by
    have hsplit : ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℂ) * δ ^ j =
        (k : ℂ) * δ + ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℂ) * δ ^ j := by
      rw [show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) by
          ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.choose_one_right, pow_one, mul_comm]
    calc δ * ((k : ℂ) + ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℂ) * δ ^ (j - 1))
        = (k : ℂ) * δ + ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℂ) * (δ * δ ^ (j - 1)) := by
          rw [mul_add, Finset.mul_sum]; congr 1
          · ring
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (k : ℂ) * δ + ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℂ) * δ ^ j := by
          congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
            rw [← pow_succ', Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hj).1; omega)]
      _ = (δ + 1) ^ k - 1 := by rw [← hsplit, ← hbin]
      _ = 0 := by rw [show δ + 1 = ζ by dsimp [δ]; ring, hpow, sub_self]
  have hsum_eq : (k : ℂ) = -∑ j ∈ Finset.Icc 2 k, (k.choose j : ℂ) * δ ^ (j - 1) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_left hδ0)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnorm_le : (k : ℝ) ≤ ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * ‖δ‖ ^ (j - 1) := by
    calc (k : ℝ) = ‖(k : ℂ)‖ := by simp
      _ = ‖∑ j ∈ Finset.Icc 2 k, (k.choose j : ℂ) * δ ^ (j - 1)‖ := by rw [hsum_eq, norm_neg]
      _ ≤ ∑ j ∈ Finset.Icc 2 k, ‖(k.choose j : ℂ) * δ ^ (j - 1)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * ‖δ‖ ^ (j - 1) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [norm_pow]
  have hterm_le : ∀ j ∈ Finset.Icc 2 k,
      (k.choose j : ℝ) * ‖δ‖ ^ (j - 1) ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := fun j hj ↦ by
    have hj2 := (Finset.mem_Icc.mp hj).1
    have hnat : k.choose j * j.factorial ≤ k ^ j := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow k j
    have hch_real : (k.choose j : ℝ) ≤ (k : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))]
      exact_mod_cast hnat
    have hfac_ge : (2 : ℝ) ^ (j - 1) ≤ j.factorial := by
      exact_mod_cast two_pow_pred_le_factorial j (by omega)
    have hkpow : (k : ℝ) ^ j = (k : ℝ) ^ (j - 1) * k := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    calc (k.choose j : ℝ) * ‖δ‖ ^ (j - 1)
        ≤ ((k : ℝ) ^ j / (j.factorial : ℝ)) * (1 / (k : ℝ)) ^ (j - 1) :=
          mul_le_mul hch_real (pow_le_pow_left₀ (norm_nonneg _) hle _)
            (by positivity) (by positivity)
      _ = (k : ℝ) / (j.factorial : ℝ) := by
          rw [hkpow, one_div, inv_pow]; field_simp [hk_pos.ne']
      _ ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
          rw [one_div, inv_pow, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hk_pos.le (by positivity) hfac_ge
  have hlt : (k : ℝ) < (k : ℝ) :=
    calc (k : ℝ) ≤ ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * ‖δ‖ ^ (j - 1) := hnorm_le
      _ ≤ ∑ j ∈ Finset.Icc 2 k, (k : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := Finset.sum_le_sum hterm_le
      _ = (k : ℝ) * ∑ j ∈ Finset.Icc 2 k, (1 / 2 : ℝ) ^ (j - 1) := (Finset.mul_sum _ _ _).symm
      _ < (k : ℝ) * 1 := mul_lt_mul_of_pos_left (sum_Icc_half_pow_lt_one k) hk_pos
      _ = k := mul_one _
  exact lt_irrefl _ hlt

private lemma two_pow_mul_le_of_step {s : ℕ} {h : Fin s → ℝ} (hh_nonneg : ∀ r : Fin s, 0 ≤ h r)
    (hstep : ∀ r : Fin s, ∀ hr : r.1 + 1 < s, 2 * h ⟨r.1 + 1, hr⟩ ≤ h r) :
    ∀ {a b : Fin s}, a.1 < b.1 → 2 * h b ≤ h a := by
  intro a ⟨m, hm⟩ hab; change a.1 < m at hab
  induction m with
  | zero => omega
  | succ d ih =>
    have hd : d < s := by omega
    by_cases had : a.1 = d
    · exact (Fin.ext had : a = ⟨d, hd⟩) ▸ hstep ⟨d, hd⟩ hm
    · have h1 := hstep ⟨d, hd⟩ hm; dsimp only at h1
      have h2 := ih hd (by omega)
      linarith [hh_nonneg ⟨d + 1, hm⟩]

/-- Sharpness of `tierStruc`: at every root `w` in tier `r` of `tierSharpPoly k h l`,
the ball `B(w, ε ‖w‖)` contains exactly `l r` roots (`main.tex:111--114`). -/
theorem tierSharpPoly_roots_ball_card {s k : ℕ} (hk : 1 ≤ k) (h : Fin s → ℝ)
    (l : Fin s → ℕ) (hh_pos : ∀ r, 0 < h r)
    (hstep : ∀ r : Fin s, ∀ hr : r.1 + 1 < s, 2 * h ⟨r.1 + 1, hr⟩ ≤ h r)
    {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ min (1 / (k : ℝ)) (1 / 2))
    (r : Fin s) {w : ℂ} (hw : w ∈ (X ^ k - C ((h r : ℂ) ^ k)).roots) :
    ‖w‖ = h r ∧
      ((tierSharpPoly k h l).roots.filter fun z ↦ dist z w < ε * ‖w‖).card = l r := by
  have hwnorm : ‖w‖ = h r := norm_eq_of_mem_roots_X_pow_sub_C hk (hh_pos r) hw
  have hwpos : 0 < ‖w‖ := hwnorm.symm ▸ hh_pos r
  have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
  refine ⟨hwnorm, ?_⟩
  let q : Fin s → ℂ[X] := fun r' ↦ X ^ k - C ((h r' : ℂ) ^ k)
  let P : ℂ → Prop := fun z ↦ dist z w < ε * ‖w‖
  classical
  have hfilt_sum : ∀ t : Finset (Fin s),
      ((∑ r' ∈ t, l r' • (q r').roots).filter P).card =
        ∑ r' ∈ t, l r' * ((q r').roots.filter P).card := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, Multiset.card_add,
        Multiset.filter_nsmul, Multiset.card_nsmul, ih]
  rw [roots_tierSharpPoly hk h l, hfilt_sum Finset.univ]
  have hother : ∀ r' : Fin s, r' ≠ r → ((q r').roots.filter P).card = 0 := fun r' hne ↦ by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz hP
    have hznorm : ‖z‖ = h r' := norm_eq_of_mem_roots_X_pow_sub_C hk (hh_pos r') hz
    have hε_half : ε ≤ 1 / 2 := hε_le.trans (min_le_right _ _)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h2 := two_pow_mul_le_of_step (fun r ↦ (hh_pos r).le) hstep hlt
      have htri : ‖z‖ - ‖w‖ ≤ dist z w := by rw [dist_eq_norm]; exact norm_sub_norm_le z w
      linarith [mul_le_mul_of_nonneg_right hε_half hwpos.le, (hP : dist z w < ε * ‖w‖)]
    · have h2 := two_pow_mul_le_of_step (fun r ↦ (hh_pos r).le) hstep hlt
      have htri : ‖w‖ - ‖z‖ ≤ dist z w := by
        rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le w z
      linarith [mul_le_mul_of_nonneg_right hε_half hwpos.le, (hP : dist z w < ε * ‖w‖)]
  have hsame : ((q r).roots.filter P).card = 1 := by
    have hfilt_eq : (q r).roots.filter P = (q r).roots.filter (fun z ↦ z = w) := by
      refine Multiset.filter_congr fun z hz ↦ ?_
      change dist z w < ε * ‖w‖ ↔ z = w; constructor
      · intro hdist; by_contra hzw
        have hqne : q r ≠ 0 := (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero
        have hzk : z ^ k = (h r : ℂ) ^ k := by
          simpa [q, Polynomial.IsRoot, sub_eq_zero] using (Polynomial.mem_roots hqne).mp hz
        have hwk : w ^ k = (h r : ℂ) ^ k := by
          simpa [q, Polynomial.IsRoot, sub_eq_zero] using (Polynomial.mem_roots hqne).mp hw
        have hwk0 : (h r : ℂ) ^ k ≠ 0 :=
          pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hh_pos r).ne')
        have hpow1 : (z / w) ^ k = 1 := by rw [div_pow, hzk, hwk, div_self hwk0]
        have hsep := inv_lt_norm_sub_one_of_pow_eq_one hk hpow1
          fun h1 ↦ hzw ((div_eq_one_iff_eq hw0).mp h1)
        rw [show z / w - 1 = (z - w) / w by field_simp [hw0], norm_div, ← dist_eq_norm,
          lt_div_iff₀ hwpos] at hsep
        linarith [mul_le_mul_of_nonneg_right (hε_le.trans (min_le_left _ _)) hwpos.le]
      · rintro rfl; simpa [P] using mul_pos hε0 hwpos
    have hcnt : ∀ t : Multiset ℂ, (t.filter (fun z ↦ z = w)).card = t.count w := fun t ↦ by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        by_cases h : a = w
        · simp [h, ih]
        · simp [h, Ne.symm h, ih]
    rw [hfilt_eq, hcnt, Polynomial.count_roots]
    have hpos : 0 < (q r).rootMultiplicity w := by
      rw [← Polynomial.count_roots]; exact Multiset.count_pos.mpr hw
    have hsep : (q r).Separable := Polynomial.separable_X_pow_sub_C ((h r : ℂ) ^ k)
      (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hh_pos r).ne'))
    have hle1 : (q r).rootMultiplicity w ≤ 1 :=
      Polynomial.rootMultiplicity_le_one_of_separable hsep w
    omega
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)
      (fun r' _ hne ↦ by rw [hother r' hne, mul_zero]),
    hsame, mul_one]

end Sharpness

end Papers.arxiv_2204_05046
