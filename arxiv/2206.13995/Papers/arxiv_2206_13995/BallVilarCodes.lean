module

public import Papers.arxiv_2206_13995.Defs
public import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
public import PaperLib.InformationTheory.Coding.ReedSolomon

import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.Finite.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Coset.Card

/-!
# Ball–Vilar MDS Hermitian Self-Orthogonal Codes and Polynomial Criteria

Finite-field power sums, Hermitian self-orthogonality criteria for `TauCeti.grsCode` and
`TauCeti.extendedGRSCode`, and Section 2 of Hao Chen, "New MDS Entanglement-Assisted Quantum Codes
from MDS Hermitian Self-Orthogonal Codes" (`arXiv:2206.13995v1`), under standard Lean axioms:
* `sum_pow_eq_zero_of_not_dvd`, `sum_pow_eq_zero_of_lt`, `sum_pow_eq_neg_one_of_dvd`
* `grsCode_isHermitianSelfOrthogonal_iff`, `extendedGRSCode_isHermitianSelfOrthogonal_iff`
* `theorem_2_2` (`main.tex:163`), `theorem_2_3` (`main.tex:166`)
* `theorem_2_4_of_poly`, `theorem_2_4_grs` (`main.tex:169`, repaired; see `Errata.lean`)
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

open Polynomial

/-! ### 1. Finite-field power sums over `𝔽_{q^2}` -/

private lemma pow_q_sq_eq_self {F : Type*} [Field F] [Finite F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    (x : F) : x ^ (q ^ 2) = x := by
  let := Fintype.ofFinite F; rw [← (Nat.card_eq_fintype_card (α := F)).symm.trans hq,
    FiniteField.pow_card]

private lemma pow_q_succ_fixed {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (u : F) : (u ^ (q + 1)) ^ q = u ^ (q + 1) := by
  rw [← pow_mul, show (q + 1) * q = q ^ 2 + q by ring, pow_add, pow_q_sq_eq_self hq, ← pow_succ']

private lemma pow_base_q_swap {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x : F) (a b : ℕ) : (x ^ (a * q + b)) ^ q = x ^ (b * q + a) := by
  rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, show a * q * q = q ^ 2 * a by ring, pow_mul,
    pow_q_sq_eq_self hq, ← pow_add, add_comm]

private lemma add_pow_q_fixed {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x : F) : (x + x ^ q) ^ q = x + x ^ q := by
  rw [← FiniteField.qFrobeniusEquiv_apply hq, map_add, FiniteField.qFrobeniusEquiv_apply,
    FiniteField.qFrobeniusEquiv_apply, ← pow_mul, ← sq, pow_q_sq_eq_self hq, add_comm]

private lemma sum_pow_eq_ite {F : Type*} [Field F] [Fintype F] {q m : ℕ} (hq : Nat.card F = q ^ 2)
    (hm0 : m ≠ 0) : ∑ x : F, x ^ m = if q ^ 2 - 1 ∣ m then -1 else 0 := by
  classical
  have hcard : Fintype.card F = q ^ 2 := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  have hmap : Finset.univ.map ⟨Units.val, Units.val_injective⟩ = Finset.univ \ {(0 : F)} := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
  rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hm0,
    add_zero, ← hmap, Finset.sum_map]
  exact hcard ▸ FiniteField.sum_pow_units F m

/-- Over a finite field `F` of cardinality `q ^ 2`, `∑ x : F, x ^ m = 0` whenever `m = 0` or
`q ^ 2 - 1` does not divide `m`. -/
theorem sum_pow_eq_zero_of_not_dvd {F : Type*} [Field F] [Fintype F] {q m : ℕ}
    (hq : Nat.card F = q ^ 2) (hm : m = 0 ∨ ¬ (q ^ 2 - 1 ∣ m)) : ∑ x : F, x ^ m = 0 := by
  have hq4 : 4 ≤ q ^ 2 := by have := FiniteField.one_lt_of_natCard_eq_sq hq; nlinarith
  have hcard : Fintype.card F = q ^ 2 := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  rcases eq_or_ne m 0 with rfl | hm0
  · exact FiniteField.sum_pow_lt_card_sub_one F 0 (by rw [hcard]; omega)
  · rw [sum_pow_eq_ite hq hm0, ite_eq_right_iff.mpr fun h ↦ absurd h (hm.resolve_left hm0)]

/-- Over a finite field `F` of cardinality `q ^ 2`, `∑ x : F, x ^ m = 0` for every
`m < q ^ 2 - 1`. -/
theorem sum_pow_eq_zero_of_lt {F : Type*} [Field F] [Fintype F] {q m : ℕ}
    (hq : Nat.card F = q ^ 2) (hm : m < q ^ 2 - 1) : ∑ x : F, x ^ m = 0 :=
  FiniteField.sum_pow_lt_card_sub_one F m (by rwa [← Nat.card_eq_fintype_card, hq])

/-- Over a finite field `F` of cardinality `q ^ 2`, `∑ x : F, x ^ m = -1` whenever `m ≠ 0` and
`q ^ 2 - 1 ∣ m`. -/
theorem sum_pow_eq_neg_one_of_dvd {F : Type*} [Field F] [Fintype F] {q m : ℕ}
    (hq : Nat.card F = q ^ 2) (hm0 : m ≠ 0) (hm : q ^ 2 - 1 ∣ m) : ∑ x : F, x ^ m = -1 := by
  rw [sum_pow_eq_ite hq hm0, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

private lemma sum_eval_eq_neg_coeff_of_natDegree_lt {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {f : F[X]} (hf : f.natDegree < q ^ 2) :
    ∑ x : F, f.eval x = -f.coeff (q ^ 2 - 1) := by
  have hq4 : 4 ≤ q ^ 2 := by have := FiniteField.one_lt_of_natCard_eq_sq hq; nlinarith
  simp_rw [Polynomial.eval_eq_sum_range' hf]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (q ^ 2 - 1) (fun j hj _ ↦ by
      rw [sum_pow_eq_zero_of_lt hq (by rw [Finset.mem_range] at hj; omega), mul_zero])
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
    sum_pow_eq_neg_one_of_dvd hq (by omega) dvd_rfl, mul_neg_one]

/-! ### 2. Hermitian self-orthogonality criteria for GRS and extended GRS codes -/

private lemma isHermitianSelfOrthogonal_span_range_iff {F ι κ : Type*}
    [Field F] [Finite F] [Fintype ι] {q : ℕ} (hq : Nat.card F = q ^ 2) (e : κ → (ι → F)) :
    (Submodule.span F (Set.range e)).IsHermitianSelfOrthogonal q hq ↔
      ∀ i j : κ, CodingTheory.hermitianInner q (e i) (e j) = 0 := by
  rw [Submodule.isHermitianSelfOrthogonal_iff hq]
  refine ⟨fun h i j ↦ h _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩),
    fun h x hx y hy ↦ ?_⟩
  have hxb : ∀ j : κ, CodingTheory.hermitianInner q x (e j) = 0 := Submodule.span_induction
    (p := fun u _ ↦ ∀ j, CodingTheory.hermitianInner q u (e j) = 0)
    (by rintro _ ⟨i, rfl⟩ j; exact h i j) (fun _ ↦ CodingTheory.hermitianInner_zero_left hq _)
    (fun _ _ _ _ h₁ h₂ j ↦ by rw [CodingTheory.hermitianInner_add_left hq, h₁ j, h₂ j, add_zero])
    (fun _ _ _ h₁ j ↦ by rw [CodingTheory.hermitianInner_smul_left, h₁ j, mul_zero]) hx
  exact Submodule.span_induction (p := fun v _ ↦ CodingTheory.hermitianInner q x v = 0)
    (by rintro _ ⟨j, rfl⟩; exact hxb j) (CodingTheory.hermitianInner_zero_right q x)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [CodingTheory.hermitianInner_add_right, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by rw [CodingTheory.hermitianInner_smul_right, h₁, mul_zero]) hy

/-- Characterization of Hermitian self-orthogonality for `TauCeti.grsCode α v k` via weighted
coordinate power sums `(v i) ^ (q + 1) * (α i) ^ (b * q + a)`. -/
theorem grsCode_isHermitianSelfOrthogonal_iff {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq ↔
      ∀ a b : ℕ, a < k → b < k → ∑ i : ι, (v i : F) ^ (q + 1) * α i ^ (b * q + a) = 0 := by
  rw [← TauCeti.generatedBy_grsVandermonde, Matrix.generatedBy_eq_span_rows,
    isHermitianSelfOrthogonal_span_range_iff hq]
  have hinner (b a : Fin k) : CodingTheory.hermitianInner q
      ((TauCeti.grsVandermonde α v k).row b) ((TauCeti.grsVandermonde α v k).row a) =
      ∑ i : ι, (v i : F) ^ (q + 1) * α i ^ ((b : ℕ) * q + (a : ℕ)) := by
    rw [CodingTheory.hermitianInner_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.row_apply, TauCeti.grsVandermonde_apply, mul_pow, ← pow_mul, pow_succ',
      pow_add]; ring
  simp_rw [hinner]
  exact ⟨fun h a b ha hb ↦ h ⟨b, hb⟩ ⟨a, ha⟩, fun h b a ↦ h a.1 b.1 a.2 b.2⟩

private def extGRSBasisVec {F ι : Type*} [Field F] (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    (i : Fin k) : Option ι → F
  | none => if (i : ℕ) < k - 1 then 0 else 1
  | some l => (v l : F) * α l ^ (i : ℕ)

private lemma extendedGRSCode_eq_span_extGRSBasisVec {F ι : Type*} [Field F]
    (α : ι → F) (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) :
    TauCeti.extendedGRSCode α v k = Submodule.span F (Set.range (extGRSBasisVec α v k)) := by
  apply le_antisymm
  · intro x hx; obtain ⟨f, hf, hnone, hsome⟩ := TauCeti.mem_extendedGRSCode.mp hx
    have hfdeg : f.natDegree < k := (eq_or_ne f 0).elim
      (fun h ↦ by simpa [h] using Nat.succ_le_iff.mp hk1)
      fun h0 ↦ (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hf)
    have hsum : x = ∑ i : Fin k, f.coeff (i : ℕ) • extGRSBasisVec α v k i := by
      ext o; rw [Finset.sum_apply]; cases o with
      | none =>
        rw [← hnone, Finset.sum_eq_single ⟨k - 1, by omega⟩ (fun i _ hi ↦ by
          have : (i : ℕ) ≠ k - 1 := fun h ↦ hi (Fin.ext h)
          simp [extGRSBasisVec, show (i : ℕ) < k - 1 by omega])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [extGRSBasisVec]
      | some l =>
        rw [← hsome l, Polynomial.eval_eq_sum_range' hfdeg, ← Fin.sum_univ_eq_sum_range,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, extGRSBasisVec]; ring
    exact hsum ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    refine TauCeti.mem_extendedGRSCode.mpr ⟨X ^ (i : ℕ), Polynomial.mem_degreeLT.mpr
      ((Polynomial.degree_X_pow_le _).trans_lt (Nat.cast_lt.mpr i.2)), ?_,
      fun l ↦ by simp [extGRSBasisVec]⟩
    rw [Polynomial.coeff_X_pow]; by_cases hi : (i : ℕ) < k - 1
    · simp [extGRSBasisVec, hi, show k - 1 ≠ (i : ℕ) by omega]
    · simp [extGRSBasisVec, show k - 1 = (i : ℕ) by omega]

/-- Characterization of Hermitian self-orthogonality for `TauCeti.extendedGRSCode α v k` (`1 ≤ k`)
via orthogonality on the basis codewords `((i < k - 1 ? 0 : 1), fun l ↦ v l * α l ^ i)`. -/
theorem extendedGRSCode_isHermitianSelfOrthogonal_iff {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] {q : ℕ} (hq : Nat.card F = q ^ 2) (α : ι → F) (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) :
    (TauCeti.extendedGRSCode α v k).IsHermitianSelfOrthogonal q hq ↔
      ∀ a b : ℕ, a < k → b < k → (if a = k - 1 ∧ b = k - 1 then (1 : F) else 0) +
        ∑ l : ι, (v l : F) ^ (q + 1) * α l ^ (b * q + a) = 0 := by
  have hq0 : q ≠ 0 := FiniteField.ne_zero_of_natCard_eq_sq hq
  rw [extendedGRSCode_eq_span_extGRSBasisVec α v hk1, isHermitianSelfOrthogonal_span_range_iff hq]
  simp_rw [show ∀ b a : Fin k, CodingTheory.hermitianInner q (extGRSBasisVec α v k b)
      (extGRSBasisVec α v k a) = (if (a : ℕ) = k - 1 ∧ (b : ℕ) = k - 1 then (1 : F) else 0) +
      ∑ l : ι, (v l : F) ^ (q + 1) * α l ^ ((b : ℕ) * q + (a : ℕ)) from fun b a ↦ by
    rw [CodingTheory.hermitianInner_def, Fintype.sum_option]; congr 1
    · dsimp only [extGRSBasisVec]
      have ha_lt : (a : ℕ) = k - 1 ↔ ¬ (a : ℕ) < k - 1 := by omega
      have hb_lt : (b : ℕ) = k - 1 ↔ ¬ (b : ℕ) < k - 1 := by omega
      by_cases ha : (a : ℕ) < k - 1 <;> by_cases hb : (b : ℕ) < k - 1 <;>
        simp [ha, hb, ha_lt, hb_lt, zero_pow hq0]
    · exact Finset.sum_congr rfl fun l _ ↦ by
        dsimp only [extGRSBasisVec]; rw [mul_pow, ← pow_mul, pow_succ', pow_add]; ring]
  exact ⟨fun h a b ha hb ↦ h ⟨b, hb⟩ ⟨a, ha⟩, fun h b a ↦ h a.1 b.1 a.2 b.2⟩

/-! ### 3. Ball's theorem (Theorem 2.2) -/

/-- **Theorem 2.2** (Ball 2021, Theorem 4): over a finite field `F` of cardinality `q ^ 2`, for
every integer `k` with `1 ≤ k ≤ q` and `k ≠ q - 1`, there exists a Hermitian self-orthogonal
`[q ^ 2 + 1, k, q ^ 2 + 2 - k]_{q^2}` MDS linear code on `Option F`. -/
theorem theorem_2_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q k : ℕ}
    (hq : Nat.card F = q ^ 2) (hk1 : 1 ≤ k) (hkq : k ≤ q) (hkne : k ≠ q - 1) :
    ∃ C : TauCeti.LinearCode F (Option F),
      C.IsHermitianSelfOrthogonal q hq ∧ TauCeti.IsMDS C ∧ Module.finrank F C = k := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hcard : Fintype.card F = q ^ 2 := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  have hq4 : 4 ≤ q ^ 2 := by nlinarith
  have hle_opt : k ≤ Fintype.card F + 1 := by rw [hcard]; nlinarith
  rcases eq_or_lt_of_le hkq with rfl | hlt
  · refine ⟨TauCeti.extendedReedSolomonCode id k, ?_,
      TauCeti.isMDS_extendedReedSolomonCode Function.injective_id hk1 hle_opt,
      TauCeti.finrank_extendedReedSolomonCode Function.injective_id hle_opt⟩
    rw [TauCeti.extendedReedSolomonCode_def,
      extendedGRSCode_isHermitianSelfOrthogonal_iff hq id 1 hk1]
    intro a b ha hb; simp only [Pi.one_apply, Units.val_one, one_pow, one_mul, id_eq]
    have hmul : (k - 1) * k + (k - 1) = k ^ 2 - 1 := by zify [hk1, show 1 ≤ k ^ 2 by omega]; ring
    by_cases hab : a = k - 1 ∧ b = k - 1
    · obtain ⟨rfl, rfl⟩ := hab; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), hmul,
        sum_pow_eq_neg_one_of_dvd hq (by omega) dvd_rfl, add_neg_cancel]
    · have ⟨ha1, hb1⟩ : a ≤ k - 1 ∧ b ≤ k - 1 := by omega
      have hlt_exp : b * k + a < k ^ 2 - 1 := by
        rw [← hmul]; rcases show a < k - 1 ∨ b < k - 1 by omega with h | h <;> nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), sum_pow_eq_zero_of_lt hq hlt_exp, add_zero]
  · let K := fixedSubfield q hq
    obtain ⟨P, hPmon, hPirr, hPdeg⟩ :=
      TauCeti.exists_monic_irreducible_natDegree_eq K (q - k) (by omega)
    let Q : F[X] := (P.map K.subtype).comp (X ^ (q + 1))
    have hQmon : Q.Monic := (hPmon.map K.subtype).comp (monic_X_pow (q + 1)) (by simp)
    have hQdeg : Q.natDegree = (q - k) * (q + 1) := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective K.subtype_injective,
        hPdeg, Polynomial.natDegree_X_pow]
    have hxK : ∀ x : F, x ^ (q + 1) ∈ K := fun x ↦
      (mem_fixedSubfield hq).mpr (pow_q_succ_fixed hq x)
    have hQev : ∀ x : F, Q.eval x = K.subtype (P.eval ⟨x ^ (q + 1), hxK x⟩) := fun x ↦ by
      rw [Polynomial.eval_comp, Polynomial.eval_X_pow]
      exact Polynomial.eval_map_apply K.subtype ⟨x ^ (q + 1), hxK x⟩
    choose v_raw hv_ne hv_pow using fun x : F ↦ FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero hq
      (show (Q.eval x) ^ q = Q.eval x by rw [← mem_fixedSubfield hq, hQev x]; exact (P.eval _).2)
      (fun hx0 ↦ hPirr.not_isRoot_of_natDegree_ne_one (by omega)
        (K.subtype_injective (by rwa [← hQev x])))
    let v : F → Fˣ := fun x ↦ Units.mk0 (v_raw x) (hv_ne x)
    refine ⟨TauCeti.extendedGRSCode id v k, ?_,
      TauCeti.isMDS_extendedGRSCode Function.injective_id v hk1 hle_opt,
      TauCeti.finrank_extendedGRSCode Function.injective_id v hle_opt⟩
    rw [extendedGRSCode_isHermitianSelfOrthogonal_iff hq id v hk1]
    intro a b ha hb; simp only [id_eq]
    let R : F[X] := Q * X ^ (b * q + a)
    have hRmon : R.Monic := hQmon.mul (monic_X_pow _)
    have hRdeg : R.natDegree = (q - k) * (q + 1) + (b * q + a) := by
      rw [Polynomial.natDegree_mul hQmon.ne_zero (pow_ne_zero _ X_ne_zero), hQdeg]; simp
    have hsum_eq : (q - k) * (q + 1) + (k - 1) * (q + 1) = q ^ 2 - 1 := by
      rw [← add_mul, show q - k + (k - 1) = q - 1 by omega]
      zify [hq1.le, show 1 ≤ q ^ 2 by omega]; ring
    have ⟨ha1, hb1⟩ : a ≤ k - 1 ∧ b ≤ k - 1 := by omega
    have hba_le : b * q + a ≤ (k - 1) * (q + 1) := by nlinarith
    rw [show ∑ x : F, (v x : F) ^ (q + 1) * x ^ (b * q + a) = ∑ x : F, R.eval x from
        Finset.sum_congr rfl fun x _ ↦ by simp [R, v, hv_pow x],
      sum_eval_eq_neg_coeff_of_natDegree_lt hq (by rw [hRdeg]; omega)]
    by_cases hab : a = k - 1 ∧ b = k - 1
    · obtain ⟨rfl, rfl⟩ := hab
      have hR_eq : R.natDegree = q ^ 2 - 1 := by
        rw [hRdeg, show (k - 1) * q + (k - 1) = (k - 1) * (q + 1) by ring, hsum_eq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), ← hR_eq, hRmon.coeff_natDegree,
        add_neg_cancel]
    · have hba_lt : b * q + a < (k - 1) * (q + 1) := by
        rcases show a < k - 1 ∨ b < k - 1 by omega with h | h <;> nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hRdeg]; omega), neg_zero, add_zero]

/-! ### 4. Ball–Vilar's theorem in even characteristic (Theorem 2.3) -/

private lemma charP_two_of_natCard_eq_pow_two {F : Type*} [Field F] [Finite F] {q r : ℕ}
    (hq2 : q = 2 ^ r) (hq : Nat.card F = q ^ 2) : CharP F 2 := by
  let := Fintype.ofFinite F; obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hdvd : ringChar F ∣ 2 ^ (2 * r) := ⟨ringChar F ^ ((n : ℕ) - 1), by
    rw [← pow_succ', Nat.sub_add_cancel n.pos, ← hcard, ← Nat.card_eq_fintype_card, hq, hq2,
      ← pow_mul, mul_comm]⟩
  have h2 := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd) |>.resolve_left hp.ne_one
  have hchar := ringChar.charP F; rwa [h2] at hchar

private lemma two_pow_odd_mod_three : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2
  | 0 => rfl
  | m + 1 => by rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, pow_add, Nat.mul_mod,
    two_pow_odd_mod_three m]; decide

private lemma exists_sq_add_self_eq_of_pow_eq {F : Type*} [Field F] [Finite F] [CharP F 2] {q r : ℕ}
    (hq2 : q = 2 ^ r) (hr1 : 1 ≤ r) (hq : Nat.card F = q ^ 2) {t : F} (ht : t ^ q = t) :
    ∃ w : F, w ^ 2 + w = t := by
  classical
  let := Fintype.ofFinite F
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hadd2 : ∀ x : F, x + x = 0 := fun x ↦ by rw [← two_mul, htwo, zero_mul]
  have hneg : ∀ x : F, -x = x := fun x ↦ neg_eq_iff_add_eq_zero.mpr (hadd2 x)
  have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by rw [add_sq, htwo]; ring
  have hpow2 : ∀ (i : ℕ) (x y : F), (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) := fun i x y ↦ by
    induction i with | zero => simp | succ i ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, hsq]
  let φ : F →+ F :=
    { toFun := fun w ↦ w ^ 2 + w, map_zero' := by simp, map_add' := fun x y ↦ by rw [hsq]; ring }
  let T : F → F := fun x ↦ ∑ i ∈ Finset.range (2 * r), x ^ (2 ^ i)
  have hT_mem : ∀ w : F, T (φ w) = 0 := fun w ↦ by
    simp_rw [T, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, show ∀ i : ℕ, (w ^ 2 + w) ^ (2 ^ i) =
      w ^ (2 ^ (i + 1)) - w ^ (2 ^ i) from fun i ↦ by rw [hpow2, ← pow_mul, ← pow_succ',
      sub_eq_add_neg, hneg]]
    rw [Finset.sum_range_sub (fun i ↦ w ^ (2 ^ i)) (2 * r), show 2 ^ (2 * r) = q ^ 2 by
      rw [hq2, ← pow_mul, mul_comm], pow_q_sq_eq_self hq, pow_zero, pow_one, sub_self]
  have hTt : T t = 0 := by
    have hshift : ∑ i ∈ Finset.range r, t ^ (2 ^ (r + i)) = ∑ i ∈ Finset.range r, t ^ (2 ^ i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, pow_mul, ← hq2, ht]
    simp only [T, two_mul, Finset.sum_range_add, hshift]; exact hadd2 _
  let S₁ : Finset F := Finset.univ.filter (· ∈ φ.range)
  let S₂ : Finset F := Finset.univ.filter fun x : F ↦ T x = 0
  have hker_card : Nat.card φ.ker = 2 := by
    have hker : (Finset.univ.filter fun w : F ↦ w ∈ φ.ker) = ({0, 1} : Finset F) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.mem_ker,
        Finset.mem_insert, Finset.mem_singleton, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [show w ^ 2 + w = w * (w - 1) by rw [mul_sub, mul_one, ← sq, sub_eq_add_neg, hneg],
        mul_eq_zero, sub_eq_zero]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hker, Finset.card_pair zero_ne_one]
  have hS1_card : S₁.card = 2 ^ (2 * r - 1) := by
    have hmul := φ.ker.index_mul_card
    rw [AddSubgroup.index_eq_card, hker_card, show Nat.card F = 2 ^ (2 * r - 1) * 2 by
        rw [hq, hq2, ← pow_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)],
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_subtype] at hmul
    change S₁.card * 2 = _ at hmul; omega
  let PT : F[X] := ∑ i ∈ Finset.range (2 * r), X ^ (2 ^ i)
  have hPT0 : PT ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : F[X] ↦ p.coeff 1) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0 (fun i _ hi ↦ by
        rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h1 ↦
          (by have : 2 ≤ 2 ^ i := Nat.le_self_pow hi 2; omega)])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)] at hc
    simp at hc
  have hS2_card : S₂.card ≤ 2 ^ (2 * r - 1) := (Finset.card_le_card fun x hx ↦ by
      rw [Finset.mem_filter] at hx; rw [Multiset.mem_toFinset, Polynomial.mem_roots hPT0]
      simpa [PT, Polynomial.IsRoot.def, Polynomial.eval_finsetSum, T] using hx.2).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' PT).trans
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
        rw [Polynomial.natDegree_X_pow]; rw [Finset.mem_range] at hi
        exact Nat.pow_le_pow_right (by omega) (by omega))))
  have hS_eq : S₁ = S₂ := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨w, rfl⟩ := hx.2; exact ⟨Finset.mem_univ _, hT_mem w⟩) (by omega)
  exact (Finset.mem_filter.mp (by
    rw [hS_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hTt⟩ : t ∈ S₁)).2

private lemma theorem_2_3_a_noncube {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq8 : 8 ≤ q) (hdvd3 : 3 ∣ q + 1) (hndvd3 : ¬ 3 ∣ q - 1)
    {g : Fˣ} (hord : orderOf g = q ^ 2 - 1) (u : F) :
    u ^ 3 ≠ ((g ^ (q - 1) : Fˣ) : F) := fun hu ↦ by
  let := Fintype.ofFinite F
  have hu0 : u ≠ 0 := by rintro rfl; exact (g ^ (q - 1)).ne_zero (by simpa using hu.symm)
  obtain ⟨s, hs⟩ := hdvd3
  have hs_pos : 0 < s := by nlinarith
  have hval : ((g ^ ((q - 1) * ((q - 1) * s)) : Fˣ) : F) = 1 := calc
    _ = ((g ^ (q - 1) : Fˣ) : F) ^ ((q - 1) * s) := by push_cast; rw [← pow_mul]
    _ = u ^ ((q - 1) * (3 * s)) := by rw [← hu, ← pow_mul]; ring_nf
    _ = u ^ (Fintype.card F - 1) := by
        rw [← Nat.card_eq_fintype_card, hq, ← hs]; congr 1
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    _ = 1 := FiniteField.pow_card_sub_one_eq_one u hu0
  have hdvd_ord : q ^ 2 - 1 ∣ (q - 1) * ((q - 1) * s) :=
    hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext hval)
  rw [show q ^ 2 - 1 = (q - 1) * (3 * s) by
    rw [← hs]; zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring] at hdvd_ord
  exact hndvd3 (Nat.dvd_of_mul_dvd_mul_right hs_pos
    (Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd_ord))

private lemma theorem_2_3_L_ne_zero {F : Type*} [Field F] [Finite F] [CharP F 2] {q r : ℕ}
    (hq2 : q = 2 ^ r) (hr3 : 3 ≤ r) (hq : Nat.card F = q ^ 2) (a : Fˣ)
    (ha_noncube : ∀ u : F, u ^ 3 ≠ (a : F)) (x : F) :
    x ^ (q + 1) + (a : F) * x ^ 3 + (a : F)⁻¹ * x ^ (3 * q) + 1 ≠ 0 := by
  intro hx0
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hadd2 : ∀ z : F, z + z = 0 := fun z ↦ by rw [← two_mul, htwo, zero_mul]
  have hneg : ∀ z : F, -z = z := fun z ↦ neg_eq_iff_add_eq_zero.mpr (hadd2 z)
  have hq0 : q ≠ 0 := by rw [hq2]; exact pow_ne_zero _ two_ne_zero
  by_cases hx : x = 0
  · subst hx; simp only [zero_pow (Nat.succ_ne_zero q), zero_pow (by decide : 3 ≠ 0),
      zero_pow (mul_ne_zero (by decide : 3 ≠ 0) hq0), mul_zero, add_zero, zero_add] at hx0
    exact one_ne_zero hx0
  · let t : F := x ^ (q + 1); let U : F := (a : F) * x ^ 3
    obtain ⟨w, hw⟩ := exists_sq_add_self_eq_of_pow_eq hq2 (by omega) hq (pow_q_succ_fixed hq x)
    have hquad : U ^ 2 + (t + 1) * U + t ^ 3 = 0 := by
      have h3 : ((a : F) * (a : F)⁻¹) * (x ^ (3 * q) * x ^ 3) = t ^ 3 := by
        rw [mul_inv_cancel₀ a.ne_zero, one_mul]; dsimp only [t]; rw [← pow_add, ← pow_mul]; ring_nf
      rw [← h3, show U ^ 2 + (t + 1) * U + ((a : F) * (a : F)⁻¹) * (x ^ (3 * q) * x ^ 3) =
        U * (x ^ (q + 1) + (a : F) * x ^ 3 + (a : F)⁻¹ * x ^ (3 * q) + 1) by dsimp [U, t]; ring,
        hx0, mul_zero]
    have hfac : (U + w ^ 3) * (U + (w + 1) ^ 3) = U ^ 2 + (t + 1) * U + t ^ 3 := by
      have h3 : (w + 1) ^ 3 = w ^ 3 + t + 1 := by
        rw [show (w + 1) ^ 3 = w ^ 3 + (w ^ 2 + w) + (w ^ 2 + w ^ 2) + (w + w) + 1 by ring,
          hw, hadd2, hadd2]; ring
      have hsum : w ^ 3 + (w + 1) ^ 3 = t + 1 := by
        rw [h3, show w ^ 3 + (w ^ 3 + t + 1) = (w ^ 3 + w ^ 3) + t + 1 by ring, hadd2, zero_add]
      rw [← hsum, ← show w ^ 3 * (w + 1) ^ 3 = t ^ 3 by
        rw [← mul_pow, show w * (w + 1) = w ^ 2 + w by ring, hw]]; ring
    have hcube_of : ∀ z : F, U + z ^ 3 = 0 → False := fun z hz ↦ ha_noncube (z * x⁻¹) (by
      have heq : U = z ^ 3 := by have := add_eq_zero_iff_eq_neg.mp hz; rwa [hneg] at this
      rw [mul_pow, inv_pow, ← heq]; exact mul_inv_cancel_right₀ (pow_ne_zero 3 hx) _)
    rw [← hfac, mul_eq_zero] at hquad; exact hquad.elim (hcube_of w) (hcube_of (w + 1))

private lemma theorem_2_3_sum_pow_three_q {F : Type*} [Field F] [Fintype F] {q i j : ℕ}
    (hq : Nat.card F = q ^ 2) (hq8 : 8 ≤ q) (hi : i < q - 1) (hj : j < q - 1) :
    ∑ x : F, x ^ ((j + 3) * q + i) = 0 := by
  have hi2 : i + 2 ≤ q := by omega
  rcases show j + 4 ≤ q ∨ j + 3 = q ∨ j + 2 = q by omega with h | h | h
  · exact sum_pow_eq_zero_of_lt hq (Nat.lt_sub_iff_add_lt.mpr (by nlinarith [sq q]))
  · simp_rw [show ∀ x : F, x ^ ((j + 3) * q + i) = x ^ (i + 1) from fun x ↦ by
      rw [show (j + 3) * q + i = q ^ 2 + i by rw [h, sq], pow_add, pow_q_sq_eq_self hq,
        ← pow_succ']]
    exact sum_pow_eq_zero_of_lt hq (Nat.lt_sub_iff_add_lt.mpr (by nlinarith))
  · simp_rw [show ∀ x : F, x ^ ((j + 3) * q + i) = x ^ (q + i + 1) from fun x ↦ by
      rw [show (j + 3) * q + i = q ^ 2 + (q + i) by rw [show j + 3 = (j + 2) + 1 by omega, h,
        add_mul, one_mul, sq, add_assoc], pow_add, pow_q_sq_eq_self hq, ← pow_succ',
        add_assoc]]
    exact sum_pow_eq_zero_of_lt hq (Nat.lt_sub_iff_add_lt.mpr (by nlinarith))

/-- **Theorem 2.3** (Ball–Vilar 2022, Theorem 5.2): for `q = 2 ^ r` with `r ≥ 3` odd and a finite
field `F` of cardinality `q ^ 2`, there exists a Hermitian self-orthogonal
`[q ^ 2 + 1, q - 1, q ^ 2 - q + 3]_{q^2}` MDS linear code on `Option F`. -/
theorem theorem_2_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q r : ℕ}
    (hq2 : q = 2 ^ r) (hr3 : 3 ≤ r) (hrodd : Odd r) (hq : Nat.card F = q ^ 2) :
    ∃ C : TauCeti.LinearCode F (Option F),
      C.IsHermitianSelfOrthogonal q hq ∧ TauCeti.IsMDS C ∧ Module.finrank F C = q - 1 := by
  have hchar2 : CharP F 2 := charP_two_of_natCard_eq_pow_two hq2 hq
  have hq8 : 8 ≤ q := hq2 ▸ le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) hr3)
  have hq64 : 64 ≤ q ^ 2 := by nlinarith
  have hcard : Fintype.card F = q ^ 2 := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  have hk1 : 1 ≤ q - 1 := by omega
  have hle_opt : q - 1 ≤ Fintype.card F + 1 := by
    rw [hcard]; exact le_trans (Nat.sub_le q 1) (by nlinarith)
  have hmod3 : q % 3 = 2 := by obtain ⟨m, rfl⟩ := hrodd; rw [hq2]; exact two_pow_odd_mod_three m
  have hdvd3 : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hndvd3 : ¬ (3 ∣ q - 1) := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hq]
  let a : Fˣ := g ^ (q - 1)
  have ha_q : (a : F) ^ q = (a : F)⁻¹ := by
    have ha_pow : a ^ (q + 1) = 1 := by
      dsimp only [a]; rw [← pow_mul, show (q - 1) * (q + 1) = q ^ 2 - 1 by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by omega]; ring, ← hord, pow_orderOf_eq_one]
    exact eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using congrArg Units.val ha_pow)
  let L : F → F := fun x ↦ x ^ (q + 1) + (a : F) * x ^ 3 + (a : F)⁻¹ * x ^ (3 * q) + 1
  have hL_fixed : ∀ x : F, (L x) ^ q = L x := fun x ↦ by
    rw [← FiniteField.qFrobeniusEquiv_apply hq (L x)]; dsimp only [L]
    simp only [map_add, map_mul, map_one, FiniteField.qFrobeniusEquiv_apply]
    rw [ha_q, inv_pow, ha_q, inv_inv, pow_q_succ_fixed hq, show (x ^ (3 * q)) ^ q = x ^ 3 by
      rw [← pow_mul, show 3 * q * q = q ^ 2 * 3 by ring, pow_mul, pow_q_sq_eq_self hq],
      ← pow_mul]; ring
  choose v_raw hv_ne hv_pow using fun x : F ↦ FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero hq
    (hL_fixed x) (theorem_2_3_L_ne_zero hq2 hr3 hq a
      (theorem_2_3_a_noncube hq hq8 hdvd3 hndvd3 hord) x)
  let v : F → Fˣ := fun x ↦ Units.mk0 (v_raw x) (hv_ne x)
  refine ⟨TauCeti.extendedGRSCode id v (q - 1), ?_,
    TauCeti.isMDS_extendedGRSCode Function.injective_id v hk1 hle_opt,
    TauCeti.finrank_extendedGRSCode Function.injective_id v hle_opt⟩
  rw [extendedGRSCode_isHermitianSelfOrthogonal_iff hq id v hk1]
  intro i j hi hj; simp only [id_eq]
  have hL_split : ∑ x : F, (v x : F) ^ (q + 1) * x ^ (j * q + i) =
      ∑ x : F, x ^ ((j + 1) * q + (i + 1)) + (a : F) * ∑ x : F, x ^ (j * q + i + 3) +
        (a : F)⁻¹ * ∑ x : F, x ^ ((j + 3) * q + i) + ∑ x : F, x ^ (j * q + i) := by
    simp_rw [show ∀ x : F, (v x : F) ^ (q + 1) * x ^ (j * q + i) = x ^ ((j + 1) * q + (i + 1)) +
        (a : F) * x ^ (j * q + i + 3) + (a : F)⁻¹ * x ^ ((j + 3) * q + i) + x ^ (j * q + i) from
      fun x ↦ by simp only [v, Units.val_mk0, hv_pow x, L]; rw [add_mul, add_mul, add_mul,
        one_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← pow_add,
        show q + 1 + (j * q + i) = (j + 1) * q + (i + 1) by ring,
        show 3 + (j * q + i) = j * q + i + 3 by ring,
        show 3 * q + (j * q + i) = (j + 3) * q + i by ring],
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have ⟨hi2, hj2⟩ : i + 2 ≤ q ∧ j + 2 ≤ q := by omega
  have hm2 : ∑ x : F, x ^ (j * q + i + 3) = 0 :=
    sum_pow_eq_zero_of_lt hq (Nat.lt_sub_iff_add_lt.mpr (by nlinarith [sq q]))
  have hm4 : ∑ x : F, x ^ (j * q + i) = 0 :=
    sum_pow_eq_zero_of_lt hq (Nat.lt_sub_iff_add_lt.mpr (by nlinarith [sq q]))
  rw [hL_split, hm2, theorem_2_3_sum_pow_three_q hq hq8 hi hj, hm4]
  simp only [mul_zero, add_zero]
  by_cases hij : i = q - 2 ∧ j = q - 2
  · obtain ⟨rfl, rfl⟩ := hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h), show (q - 2 + 1) * q +
        (q - 2 + 1) = q ^ 2 - 1 by zify [show 2 ≤ q by omega, show 1 ≤ q ^ 2 by omega]; ring,
      sum_pow_eq_neg_one_of_dvd hq (by omega) dvd_rfl, add_neg_cancel]
  · have hm1 : (j + 1) * q + (i + 1) < q ^ 2 - 1 := Nat.lt_sub_iff_add_lt.mpr (by
      rcases show i + 3 ≤ q ∨ j + 3 ≤ q by omega with h | h <;> nlinarith [sq q])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ hij),
      sum_pow_eq_zero_of_lt hq hm1, add_zero]

/-! ### 5. Ball–Vilar polynomial characterization for GRS codes (Theorem 2.4) -/

private lemma lt_card_of_forall_weighted_pow_sum_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    {q k : ℕ} (hn1 : 1 ≤ Fintype.card ι) {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (hsum : ∀ a < k, ∑ i : ι, (v i : F) ^ (q + 1) * α i ^ a = 0) : k < Fintype.card ι := by
  classical
  by_contra! hle
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.arbitrary ι
  let r : ι → F := fun i ↦ if i = i₀ then 1 else 0
  let p : F[X] := Lagrange.interpolate Finset.univ α r
  have hp_ev : ∀ i : ι, p.eval (α i) = r i :=
    fun i ↦ Lagrange.eval_interpolate_at_node r hα.injOn (Finset.mem_univ i)
  have hp_ne : p ≠ 0 := fun h0 ↦ by have h1 := hp_ev i₀; simp [h0, r] at h1
  have hp_nat : p.natDegree < k := ((Polynomial.natDegree_lt_iff_degree_lt hp_ne).mpr
    (Lagrange.degree_interpolate_lt r hα.injOn)).trans_le (by simpa using hle)
  have hzero : ∑ i : ι, (v i : F) ^ (q + 1) * p.eval (α i) = 0 := by
    simp_rw [show ∀ i : ι, (v i : F) ^ (q + 1) * p.eval (α i) = ∑ a ∈ Finset.range k, p.coeff a
      * ((v i : F) ^ (q + 1) * α i ^ a) from fun i ↦ by
        rw [Polynomial.eval_eq_sum_range' hp_nat, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring]
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun a ha ↦ by
      rw [← Finset.mul_sum, hsum a (Finset.mem_range.mp ha), mul_zero]
  have hnonzero : ∑ i : ι, (v i : F) ^ (q + 1) * p.eval (α i) = (v i₀ : F) ^ (q + 1) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hp_ev i, r, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hp_ev i₀, r]
  exact pow_ne_zero (q + 1) (v i₀).ne_zero (hnonzero ▸ hzero)

private lemma exists_add_pow_eq_of_pow_eq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {c : F} (hc : c ^ q = c) : ∃ y : F, y + y ^ q = c := by
  classical
  let := Fintype.ofFinite F
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  let P : F[X] := X ^ q + X
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun p : F[X] ↦ p.coeff q) h0
    simp [P, Polynomial.coeff_X, show (1 : ℕ) ≠ q by omega] at hcoeff
  have hroots : (Finset.univ.filter fun y : F ↦ y ^ q + y = 0).card ≤ q :=
    (Finset.card_le_card fun y hy ↦ by rw [Finset.mem_filter] at hy; rw [Multiset.mem_toFinset,
        Polynomial.mem_roots hP0, Polynomial.IsRoot.def]; simpa [P] using hy.2).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
        ((Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_X, hq1.le]))))
  have hlt : (Finset.univ.filter fun y : F ↦ y ^ q + y = 0).card <
      (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hq]; nlinarith
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let s₀ : F := y₀ + y₀ ^ q
  have hs₀_ne : s₀ ≠ 0 := by simpa [s₀, add_comm] using hy₀
  exact ⟨c * s₀⁻¹ * y₀, by
    rw [mul_pow, mul_pow, inv_pow, hc, add_pow_q_fixed hq y₀, ← mul_add]
    exact inv_mul_cancel_right₀ hs₀_ne c⟩

/-- **Theorem 2.4 (polynomial to GRS code)** (Ball–Vilar 2022, Theorem 3.4): let `F` be a finite
field of cardinality `q ^ 2`, `1 ≤ n ≤ q ^ 2`, and `1 ≤ k ≤ q - 1`. If there exists `g : F[X]` of
degree at most `(q - k) * q - 1` such that `g.eval x + (g.eval x) ^ q = 0` has `q ^ 2 - n` roots
in `F`, then there exists a Hermitian self-orthogonal `[n, k, n - k + 1]_{q^2}` MDS generalized
Reed–Solomon code over `F`. -/
theorem theorem_2_4_of_poly {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q n k : ℕ}
    (hq : Nat.card F = q ^ 2) (hn1 : 1 ≤ n) (hnq : n ≤ q ^ 2) (hk1 : 1 ≤ k) (hkq : k ≤ q - 1)
    (hg : ∃ g : F[X], g.natDegree ≤ (q - k) * q - 1 ∧
      (Finset.univ.filter fun x : F ↦ g.eval x + (g.eval x) ^ q = 0).card = q ^ 2 - n) :
    ∃ (α : Fin n → F) (v : Fin n → Fˣ), Function.Injective α ∧
      (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq ∧
      TauCeti.IsMDS (TauCeti.grsCode α v k) ∧ Module.finrank F (TauCeti.grsCode α v k) = k := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hq4 : 4 ≤ q ^ 2 := by nlinarith
  have hcard : Fintype.card F = q ^ 2 := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  obtain ⟨g, hg_deg, hg_roots⟩ := hg
  let Z : Finset F := Finset.univ.filter fun x : F ↦ g.eval x + (g.eval x) ^ q = 0
  let S : Finset F := Finset.univ \ Z
  have hcardS : S.card = n := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z),
    Finset.card_univ, hcard, hg_roots]; omega
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hcardS)
  let α : Fin n → F := fun i ↦ (e.symm i : F)
  have hα : Function.Injective α := Subtype.coe_injective.comp e.symm.injective
  choose v_raw hv_ne hv_pow using fun i : Fin n ↦
    FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero hq (add_pow_q_fixed hq (g.eval (α i))) (by
      have hmem : α i ∈ S := (e.symm i).2; simpa only [S, Z, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_filter, true_and] using hmem)
  let v : Fin n → Fˣ := fun i ↦ Units.mk0 (v_raw i) (hv_ne i)
  have hsum : ∀ a b : ℕ, a < k → b < k →
      ∑ i : Fin n, (v i : F) ^ (q + 1) * α i ^ (b * q + a) = 0 := by
    have hpart1 : ∀ a b : ℕ, a < k → b < k → ∑ x : F, g.eval x * x ^ (b * q + a) = 0 := by
      intro a b ha hb; let P : F[X] := g * X ^ (b * q + a)
      have hP_lt : P.natDegree < q ^ 2 - 1 := by
        refine (Polynomial.natDegree_mul_le).trans_lt ?_; rw [Polynomial.natDegree_X_pow]
        have hqk1 : 1 ≤ (q - k) * q := by nlinarith [show 1 ≤ q - k by omega]
        have : (q - k) * q - 1 + (b * q + a) + 1 = (q - k + b) * q + a := by
          rw [Nat.add_right_comm, Nat.sub_add_cancel hqk1]; ring
        have : (q - k + b) * q + q ≤ q ^ 2 := by nlinarith [sq q, show q - k + b + 1 ≤ q by omega]
        exact Nat.lt_sub_iff_add_lt.mpr (by omega)
      rw [show ∑ x : F, g.eval x * x ^ (b * q + a) = ∑ x : F, P.eval x from
          Finset.sum_congr rfl fun x _ ↦ by simp [P],
        sum_eval_eq_neg_coeff_of_natDegree_lt hq (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt hP_lt, neg_zero]
    intro a b ha hb
    have hcoe_sum : ∑ i : Fin n, (v i : F) ^ (q + 1) * α i ^ (b * q + a) =
        ∑ x : F, (g.eval x + (g.eval x) ^ q) * x ^ (b * q + a) := by
      rw [show ∑ i : Fin n, (v i : F) ^ (q + 1) * α i ^ (b * q + a) = ∑ x ∈ S,
          (g.eval x + (g.eval x) ^ q) * x ^ (b * q + a) from by
        rw [← Finset.sum_coe_sort S]
        exact Fintype.sum_equiv e.symm _ _ fun i ↦ by simp [v, Units.val_mk0, hv_pow i, α]]
      rw [← Finset.sum_sdiff (Finset.subset_univ Z)]
      have hZ0 : ∑ x ∈ Z, (g.eval x + (g.eval x) ^ q) * x ^ (b * q + a) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_filter] at hx; rw [hx.2, zero_mul]
      change ∑ x ∈ Finset.univ \ Z, _ = ∑ x ∈ Finset.univ \ Z, _ + ∑ x ∈ Z, _; rw [hZ0, add_zero]
    rw [hcoe_sum]; simp_rw [add_mul, Finset.sum_add_distrib]; rw [hpart1 a b ha hb, zero_add]
    apply (FiniteField.qFrobeniusEquiv F q hq).injective; rw [map_sum, map_zero]
    rw [Finset.sum_congr rfl fun x _ ↦ by
      rw [map_mul, ← FiniteField.qFrobeniusEquiv_apply hq (g.eval x),
        FiniteField.qFrobeniusEquiv_involutive hq (g.eval x),
        FiniteField.qFrobeniusEquiv_apply hq (x ^ (b * q + a)), pow_base_q_swap hq x b a]]
    exact hpart1 b a hb ha
  have hk_lt : k < Fintype.card (Fin n) := lt_card_of_forall_weighted_pow_sum_eq_zero
    (by simpa using hn1) hα v fun a ha ↦ by simpa using hsum a 0 ha hk1
  refine ⟨α, v, hα, (grsCode_isHermitianSelfOrthogonal_iff hq α v k).mpr hsum,
    TauCeti.isMDS_grsCode hα v hk1 hk_lt.le, TauCeti.finrank_grsCode hα v hk_lt.le⟩

private lemma sum_sq_range_eq_diag_add_triangle {F : Type*} [AddCommMonoid F] {q m : ℕ}
    (hm : m ≤ q) (f : ℕ → ℕ → F) (hf : ∀ a b, m ≤ a → a < q → m ≤ b → b < q → f a b = 0) :
    ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, f a b =
      ∑ a ∈ Finset.range m, (f a a + ∑ b ∈ Finset.Ioo a q, (f a b + f b a)) := by
  have h1 : ∀ a ∈ Finset.range q, ∑ b ∈ Finset.range q, f a b =
      (∑ b ∈ Finset.range q, if b < a then f a b else 0) + f a a +
        ∑ b ∈ Finset.range q, if a < b then f a b else 0 := fun a ha ↦ by
    have heq : ∑ b ∈ Finset.range q, f a b = ∑ b ∈ Finset.range q,
        ((if b < a then f a b else 0) + (if a = b then f a b else 0) +
        (if a < b then f a b else 0)) := Finset.sum_congr rfl fun b _ ↦ by
      rcases lt_trichotomy a b with h | rfl | h <;> [simp [h, h.ne, h.not_gt]; simp;
        simp [h, h.ne.symm, h.not_gt]]
    rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  rw [Finset.sum_congr rfl h1]; simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.range q) (t := Finset.range q) (f := fun a b ↦ if b < a then
    f a b else 0), add_assoc, add_comm (∑ a ∈ Finset.range q, f a a), ← add_assoc,
    ← Finset.sum_add_distrib, add_comm _ (∑ a ∈ Finset.range q, f a a), ← Finset.sum_add_distrib]
  have hfilt : ∀ a, (Finset.range q).filter (a < ·) = Finset.Ioo a q := fun a ↦ by
    ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
  have h2 : ∑ a ∈ Finset.range q, (f a a + ((∑ b ∈ Finset.range q, if a < b then f b a else 0) +
        ∑ b ∈ Finset.range q, if a < b then f a b else 0)) = ∑ a ∈ Finset.range q, (f a a +
      ∑ b ∈ Finset.Ioo a q, (f a b + f b a)) := Finset.sum_congr rfl fun a _ ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ add_comm _ _
  rw [h2, ← Finset.sum_sdiff (Finset.range_mono hm), Finset.sum_eq_zero fun a ha ↦ by
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at ha
    rw [hf a a (by omega) ha.1 (by omega) ha.1, zero_add]
    exact Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_Ioo] at hb; rw [hf a b (by omega)
      ha.1 (by omega) hb.2, hf b a (by omega) hb.2 (by omega) ha.1, add_zero], zero_add]
  simp only [Finset.sum_add_distrib]

/-- **Theorem 2.4 (GRS code to polynomial)** (Ball–Vilar 2022, Theorem 3.4): let `F` be a finite
field of cardinality `q ^ 2`, `1 ≤ k ≤ q - 1`, `α : ι → F` injective, and `v : ι → Fˣ`. If
`TauCeti.grsCode α v k` is Hermitian self-orthogonal, then there exists `g : F[X]` of degree at
most `(q - k) * q - 1` such that `g.eval x + (g.eval x) ^ q = 0` has `q ^ 2 - Fintype.card ι`
roots in `F`. -/
theorem theorem_2_4_grs {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {q k : ℕ} (hq : Nat.card F = q ^ 2) (hk1 : 1 ≤ k) (hkq : k ≤ q - 1)
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (hso : (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq) :
    ∃ g : F[X], g.natDegree ≤ (q - k) * q - 1 ∧
      (Finset.univ.filter fun x : F ↦ g.eval x + (g.eval x) ^ q = 0).card =
        q ^ 2 - Fintype.card ι := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hq4 : 4 ≤ q ^ 2 := by nlinarith
  have hcard : Fintype.card F = q ^ 2 := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  have hsum : ∀ a b : ℕ, a < k → b < k → ∑ i : ι, (v i : F) ^ (q + 1) * α i ^ (b * q + a) = 0 :=
    (grsCode_isHermitianSelfOrthogonal_iff hq α v k).mp hso
  let H : F[X] := ∑ i : ι, C ((v i : F) ^ (q + 1)) * (1 - (X - C (α i)) ^ (q ^ 2 - 1))
  have hH_deg : H.natDegree ≤ q ^ 2 - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_pow]))
  have hpow_ne : ∀ {y : F}, y ≠ 0 → y ^ (q ^ 2 - 1) = 1 := fun {y} hy ↦ by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one y hy
  have hH_apply : ∀ i : ι, H.eval (α i) = (v i : F) ^ (q + 1) := fun i ↦ by
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [hpow_ne (sub_ne_zero.mpr fun h ↦ hji (hα h).symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [zero_pow (by omega : q ^ 2 - 1 ≠ 0)]
  have hH_not_mem : ∀ {x : F}, x ∉ Set.range α → H.eval x = 0 := fun {x} hx ↦ by
    rw [Polynomial.eval_finsetSum]; exact Finset.sum_eq_zero fun i _ ↦ by
      simp [hpow_ne (sub_ne_zero.mpr fun h ↦ hx ⟨i, h.symm⟩)]
  have hH_coeff : ∀ r : ℕ, 1 ≤ r → r ≤ q ^ 2 - 1 →
      H.coeff r = - ∑ i : ι, (v i : F) ^ (q + 1) * α i ^ (q ^ 2 - 1 - r) := fun r hr1 hr2 ↦ by
    let s : ℕ := q ^ 2 - 1 - r
    have hlhs : ∑ x : F, H.eval x * x ^ s = ∑ i : ι, (v i : F) ^ (q + 1) * α i ^ s := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image α)), Finset.sum_eq_zero
          fun x hx ↦ by rw [Finset.mem_sdiff, Finset.mem_image] at hx; rw [hH_not_mem fun ⟨i, hi⟩ ↦
            hx.2 ⟨i, Finset.mem_univ i, hi⟩, zero_mul], zero_add,
        Finset.sum_image fun i _ j _ h ↦ hα h]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hH_apply i]
    have hrhs : ∑ x : F, H.eval x * x ^ s = -H.coeff r := by
      simp_rw [Polynomial.eval_eq_sum_range' (by omega : H.natDegree < q ^ 2), Finset.sum_mul,
        mul_assoc, ← pow_add]
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [Finset.sum_eq_single r]
      · rw [show r + s = q ^ 2 - 1 by omega, sum_pow_eq_neg_one_of_dvd hq (by omega) dvd_rfl,
          mul_neg_one]
      · intro j hj hjr; rw [Finset.mem_range] at hj
        rcases lt_or_gt_of_ne hjr with hjr | hjr
        · rw [sum_pow_eq_zero_of_lt hq (by omega), mul_zero]
        · rw [sum_pow_eq_zero_of_not_dvd hq (Or.inr fun ⟨m, hm⟩ ↦ by
            have hlt2 : j + s < 2 * (q ^ 2 - 1) := by omega
            have hm_le : m ≤ 1 := by nlinarith
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl <;> omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    linear_combination hrhs - hlhs
  have hmul_le : ∀ a b : ℕ, a < q → b < q → a * q + b ≤ q ^ 2 - 1 := fun a b ha hb ↦
    Nat.le_sub_one_of_lt (by nlinarith)
  have hexp_sub : ∀ a b : ℕ, a < q → b < q →
      q ^ 2 - 1 - (a * q + b) = (q - 1 - a) * q + (q - 1 - b) := fun a b ha hb ↦ by
    zify [hq1.le, show 1 ≤ q ^ 2 by omega, hmul_le a b ha hb,
      show a ≤ q - 1 by omega, show b ≤ q - 1 by omega]; ring
  have hcoeff_zero : ∀ a b : ℕ, q - k ≤ a → a < q → q - k ≤ b → b < q → H.coeff (a * q + b) = 0
    := fun a b ha1 ha2 hb1 hb2 ↦ by
      have : 1 ≤ a := by omega
      rw [hH_coeff (a * q + b) (by nlinarith) (hmul_le a b ha2 hb2), hexp_sub a b ha2 hb2,
        hsum (q - 1 - b) (q - 1 - a) (by omega) (by omega), neg_zero]
  have hcoeff_conj : ∀ a b : ℕ, a < q → b < q →
      (H.coeff (a * q + b)) ^ q = H.coeff (b * q + a) := fun a b ha hb ↦ by
    by_cases hab0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab0; simp only [zero_mul, add_zero, Polynomial.coeff_zero_eq_eval_zero]
      by_cases h0 : (0 : F) ∈ Set.range α
      · obtain ⟨i₀, hi₀⟩ := h0; rw [← hi₀, hH_apply i₀, pow_q_succ_fixed hq]
      · rw [hH_not_mem h0, zero_pow (by omega)]
    · have hab1 : 1 ≤ a * q + b := by rcases Nat.eq_zero_or_pos a <;> [omega; nlinarith]
      have hba1 : 1 ≤ b * q + a := by rcases Nat.eq_zero_or_pos b <;> [omega; nlinarith]
      rw [hH_coeff _ hab1 (hmul_le a b ha hb), hH_coeff _ hba1 (hmul_le b a hb ha),
        ← FiniteField.qFrobeniusEquiv_apply hq, map_neg, map_sum, neg_inj]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, FiniteField.qFrobeniusEquiv_apply,
        FiniteField.qFrobeniusEquiv_apply, pow_q_succ_fixed hq, hexp_sub a b ha hb,
        hexp_sub b a hb ha, pow_base_q_swap hq]
  choose y hy using fun a : ℕ ↦ exists_add_pow_eq_of_pow_eq hq
    (c := if h : a < q - k then H.coeff (a * q + a) else 0) (by
      split_ifs with h
      · exact hcoeff_conj a a (by omega) (by omega)
      · exact zero_pow (by omega))
  let g : F[X] := ∑ a ∈ Finset.range (q - k), (C (y a) * X ^ (a * q + a) +
    ∑ b ∈ Finset.Ioo a q, C (H.coeff (a * q + b)) * X ^ (a * q + b))
  have hg_deg : g.natDegree ≤ (q - k) * q - 1 := by
    have hbd : ∀ a b : ℕ, a < q - k → b < q → a * q + b ≤ (q - k) * q - 1 := fun a b ha hb ↦
      Nat.le_sub_one_of_lt (by nlinarith)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha ↦ ?_
    rw [Finset.mem_range] at ha; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [hbd a a ha (by omega)])
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun b hb ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp [hbd a b ha (Finset.mem_Ioo.mp hb).2])
  have hg_eval : ∀ x : F, g.eval x + (g.eval x) ^ q = H.eval x := fun x ↦ by
    have hgx : g.eval x = ∑ a ∈ Finset.range (q - k), (y a * x ^ (a * q + a) +
        ∑ b ∈ Finset.Ioo a q, H.coeff (a * q + b) * x ^ (a * q + b)) := by
      dsimp only [g]; simp [Polynomial.eval_finsetSum]
    have hgq : (g.eval x) ^ q = ∑ a ∈ Finset.range (q - k), ((y a) ^ q * x ^ (a * q + a) +
        ∑ b ∈ Finset.Ioo a q, (H.coeff (a * q + b)) ^ q * x ^ (b * q + a)) := by
      rw [← FiniteField.qFrobeniusEquiv_apply hq (g.eval x), hgx, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [map_add, map_mul, map_sum, FiniteField.qFrobeniusEquiv_apply,
        pow_base_q_swap hq x a]
    rw [hgq, hgx, ← Finset.sum_add_distrib]
    trans ∑ a ∈ Finset.range (q - k), (H.coeff (a * q + a) * x ^ (a * q + a) +
        ∑ b ∈ Finset.Ioo a q, (H.coeff (a * q + b) * x ^ (a * q + b) +
          H.coeff (b * q + a) * x ^ (b * q + a)))
    · refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mem_range] at ha
      have hy_a : y a + (y a) ^ q = H.coeff (a * q + a) := by simpa [ha] using hy a
      rw [add_add_add_comm, ← add_mul, hy_a, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [hcoeff_conj a b (by omega) (Finset.mem_Ioo.mp hb).2]
    · rw [← sum_sq_range_eq_diag_add_triangle (show q - k ≤ q by omega)
        (fun a b ↦ H.coeff (a * q + b) * x ^ (a * q + b))
        (fun a b ha1 ha2 hb1 hb2 ↦ by rw [hcoeff_zero a b ha1 ha2 hb1 hb2, zero_mul]),
        Polynomial.eval_eq_sum_range' (by omega : H.natDegree < q ^ 2), sq, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ p.1 * q + p.2) (fun p hp ↦ Finset.mem_range.mpr (by
          simp only [Finset.mem_product, Finset.mem_range] at hp; nlinarith))
        (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h ↦ by
          simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
          have : a₁ = a₂ := by
            by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
          subst this; exact Prod.ext rfl (Nat.add_left_cancel h))
        (fun j hj ↦ ⟨(j / q, j % q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.div_lt_of_lt_mul (Finset.mem_range.mp hj)), Finset.mem_range.mpr
          (Nat.mod_lt j (by omega))⟩, by rw [mul_comm, Nat.div_add_mod]⟩) fun _ _ ↦ rfl
  refine ⟨g, hg_deg, ?_⟩
  have hfilt_eq : (Finset.univ.filter fun x : F ↦ g.eval x + (g.eval x) ^ q = 0) =
      Finset.univ \ Finset.univ.image α := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image, hg_eval x]
    exact ⟨fun hx ⟨i, hi⟩ ↦ pow_ne_zero (q + 1) (v i).ne_zero (by rwa [← hi, hH_apply i] at hx),
      fun hx ↦ hH_not_mem fun ⟨i, hi⟩ ↦ hx ⟨i, hi⟩⟩
  rw [hfilt_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
    Finset.card_image_of_injective _ hα, Finset.card_univ]

end
end
end Papers.arxiv_2206_13995
