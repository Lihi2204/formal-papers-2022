module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.FermionicFock
import Mathlib.Tactic.Abel

/-!
# Quadratic Fermion Operators on Finite-Mode Fock Space

Defines number-conserving quadratic fermion operators $Q(A) = \sum_{j,k} A_{jk} c_j^\dagger c_k$
on `QuantumInformation.FermionicFock ι` (Eq. 2.1) and establishes the exact Lie algebra
homomorphism $[Q(A), Q(B)] = Q([A, B])$.
-/

public section

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

namespace Papers.arxiv_2211_04510

/-! ### Quadratic fermion operators and Lie algebra homomorphism (Section 2.1, Eq. 2.1) -/

/-- Number-conserving quadratic fermion operator $Q(A) = \sum_{j,k} A_{jk} c_j^\dagger c_k$
(Eq. 2.1). -/
def quadFermionOp {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) :
    QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι :=
  ∑ j : ι, ∑ k : ι,
    A j k • (QuantumInformation.fermionCreate j ∘ₗ QuantumInformation.fermionAnnihilate k)

theorem quadFermionOp_def {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) :
    quadFermionOp A = ∑ j : ι, ∑ k : ι,
      A j k • (QuantumInformation.fermionCreate j ∘ₗ QuantumInformation.fermionAnnihilate k) := by
  rw [quadFermionOp]

private theorem create_annihilate_comm {ι : Type*} [Fintype ι] [LinearOrder ι] (j k l m : ι) :
    (QuantumInformation.fermionCreate j ∘ₗ QuantumInformation.fermionAnnihilate k) ∘ₗ
        (QuantumInformation.fermionCreate l ∘ₗ QuantumInformation.fermionAnnihilate m) -
      (QuantumInformation.fermionCreate l ∘ₗ QuantumInformation.fermionAnnihilate m) ∘ₗ
        (QuantumInformation.fermionCreate j ∘ₗ QuantumInformation.fermionAnnihilate k) =
    (if k = l then
        QuantumInformation.fermionCreate j ∘ₗ QuantumInformation.fermionAnnihilate m else 0) -
      (if j = m then
        QuantumInformation.fermionCreate l ∘ₗ QuantumInformation.fermionAnnihilate k else 0) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  have h1 : QuantumInformation.fermionAnnihilate k
      (QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate m x)) =
      (if k = l then QuantumInformation.fermionAnnihilate m x else 0) -
        QuantumInformation.fermionCreate l
          (QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionAnnihilate m x)) := by
    have hcar := LinearMap.congr_fun
      (QuantumInformation.fermionCreate_annihilate_anticomm l k)
      (QuantumInformation.fermionAnnihilate m x)
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
    have h1' := eq_sub_of_add_eq' hcar
    by_cases hk : k = l
    · subst hk
      simpa using h1'
    · have hlk : l ≠ k := Ne.symm hk
      simpa [hk, hlk] using h1'
  have h2 : QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate l
      (QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionAnnihilate m x))) =
      QuantumInformation.fermionCreate l (QuantumInformation.fermionCreate j
        (QuantumInformation.fermionAnnihilate m (QuantumInformation.fermionAnnihilate k x))) := by
    have hcc := LinearMap.congr_fun (QuantumInformation.fermionCreate_anticomm j l)
      (QuantumInformation.fermionAnnihilate k (QuantumInformation.fermionAnnihilate m x))
    have haa := LinearMap.congr_fun (QuantumInformation.fermionAnnihilate_anticomm k m) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hcc haa
    rw [eq_neg_of_add_eq_zero_left hcc, eq_neg_of_add_eq_zero_left haa]
    simp only [map_neg, neg_neg]
  have h3 : QuantumInformation.fermionCreate j
      (QuantumInformation.fermionAnnihilate m (QuantumInformation.fermionAnnihilate k x)) =
      (if j = m then QuantumInformation.fermionAnnihilate k x else 0) -
        QuantumInformation.fermionAnnihilate m
          (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x)) := by
    have hcar := LinearMap.congr_fun
      (QuantumInformation.fermionCreate_annihilate_anticomm j m)
      (QuantumInformation.fermionAnnihilate k x)
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
    have h3' := eq_sub_of_add_eq hcar
    by_cases hj : j = m
    · subst hj
      simpa using h3'
    · simpa [hj] using h3'
  rw [h1, map_sub, h2, h3, map_sub]
  rcases eq_or_ne k l with rfl | hkl <;> rcases eq_or_ne j m with rfl | hjm
  · simp only [↓reduceIte, LinearMap.comp_apply]
    abel
  · simp only [eq_false hjm, ↓reduceIte, map_zero, LinearMap.zero_apply, LinearMap.comp_apply]
    abel
  · simp only [eq_false hkl, ↓reduceIte, map_zero, LinearMap.zero_apply, LinearMap.comp_apply]
    abel
  · simp only [eq_false hkl, eq_false hjm, ↓reduceIte, map_zero, LinearMap.zero_apply]
    abel

/-- Exact Lie algebra homomorphism $[Q(A), Q(B)] = Q([A, B])$ for complex quadratic fermion
operators. -/
theorem quadFermionOp_comm {ι : Type*} [Fintype ι] [LinearOrder ι] (A B : Matrix ι ι ℂ) :
    quadFermionOp A ∘ₗ quadFermionOp B - quadFermionOp B ∘ₗ quadFermionOp A =
      quadFermionOp (A * B - B * A) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [quadFermionOp_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hterm : ∀ j k l m : ι,
      (A j k * B l m) •
        (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k
          (QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate m x))) -
         QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate m
          (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x)))) =
      (if k = l then (A j k * B k m) •
          QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate m x) else 0) -
        (if j = m then (B l j * A j k) •
          QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate k x) else 0) :=
    fun j k l m ↦ by
      have hc := LinearMap.congr_fun (create_annihilate_comm j k l m) x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc
      rw [hc]
      rcases eq_or_ne k l with rfl | hkl <;> rcases eq_or_ne j m with rfl | hjm
      · simp only [↓reduceIte, LinearMap.comp_apply, smul_sub, mul_comm (B k j) (A j k)]
      · simp [hjm]
      · simp [hkl, mul_comm (A j k) (B l j)]
      · simp [hkl, hjm]
  have hswap1 :
      (∑ l : ι, ∑ m : ι, ∑ j : ι, ∑ k : ι,
        (B l m * A j k) • QuantumInformation.fermionCreate l
          (QuantumInformation.fermionAnnihilate m
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x)))) =
      ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
        (A j k * B l m) • QuantumInformation.fermionCreate l
          (QuantumInformation.fermionAnnihilate m
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x))) := by
    calc (∑ l : ι, ∑ m : ι, ∑ j : ι, ∑ k : ι,
            (B l m * A j k) • QuantumInformation.fermionCreate l
              (QuantumInformation.fermionAnnihilate m
                (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x))))
        = ∑ l : ι, ∑ j : ι, ∑ m : ι, ∑ k : ι,
            (B l m * A j k) • QuantumInformation.fermionCreate l
              (QuantumInformation.fermionAnnihilate m
                (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : ι, ∑ l : ι, ∑ m : ι, ∑ k : ι,
            (B l m * A j k) • QuantumInformation.fermionCreate l
              (QuantumInformation.fermionAnnihilate m
                (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x))) :=
          Finset.sum_comm
      _ = ∑ j : ι, ∑ l : ι, ∑ k : ι, ∑ m : ι,
            (B l m * A j k) • QuantumInformation.fermionCreate l
              (QuantumInformation.fermionAnnihilate m
                (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
            (B l m * A j k) • QuantumInformation.fermionCreate l
              (QuantumInformation.fermionAnnihilate m
                (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
            (A j k * B l m) • QuantumInformation.fermionCreate l
              (QuantumInformation.fermionAnnihilate m
                (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  rw [hswap1]
  have hcombine :
      (∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
        (A j k * B l m) • QuantumInformation.fermionCreate j
          (QuantumInformation.fermionAnnihilate k
            (QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate m x)))) -
      (∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
        (A j k * B l m) • QuantumInformation.fermionCreate l
          (QuantumInformation.fermionAnnihilate m
            (QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x)))) =
      (∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
        if k = l then (A j k * B k m) •
          QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate m x) else 0) -
      (∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
        if j = m then (B l j * A j k) •
          QuantumInformation.fermionCreate l
            (QuantumInformation.fermionAnnihilate k x) else 0) := by
    conv_lhs => simp only [← Finset.sum_sub_distrib, ← smul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hcombine]
  have hrhs :
      (∑ j : ι, ∑ k : ι, (A * B - B * A) j k •
        QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate k x)) =
      (∑ j : ι, ∑ m : ι, (A * B) j m •
        QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate m x)) -
      (∑ l : ι, ∑ k : ι, (B * A) l k •
        QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate k x)) := by
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [hrhs]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ k : ι, ∑ l : ι, ∑ m : ι,
          (if k = l then (A j k * B k m) •
            QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate m x) else 0)
        = ∑ k : ι, ∑ m : ι, ∑ l : ι,
            (if k = l then (A j k * B k m) •
              QuantumInformation.fermionCreate j
                (QuantumInformation.fermionAnnihilate m x) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : ι, ∑ m : ι, (A j k * B k m) •
            QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate m x) := by
          simp
      _ = ∑ m : ι, ∑ k : ι, (A j k * B k m) •
            QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate m x) :=
          Finset.sum_comm
      _ = ∑ m : ι, (A * B) j m •
            QuantumInformation.fermionCreate j (QuantumInformation.fermionAnnihilate m x) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_smul, Matrix.mul_apply]
  · calc ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
          (if j = m then (B l j * A j k) •
            QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate k x) else 0)
        = ∑ j : ι, ∑ k : ι, ∑ l : ι, (B l j * A j k) •
            QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate k x) := by
          simp
      _ = ∑ j : ι, ∑ l : ι, ∑ k : ι, (B l j * A j k) •
            QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate k x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : ι, ∑ j : ι, ∑ k : ι, (B l j * A j k) •
            QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate k x) :=
          Finset.sum_comm
      _ = ∑ l : ι, ∑ k : ι, ∑ j : ι, (B l j * A j k) •
            QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate k x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : ι, ∑ k : ι, (B * A) l k •
            QuantumInformation.fermionCreate l (QuantumInformation.fermionAnnihilate k x) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_smul, Matrix.mul_apply]

end Papers.arxiv_2211_04510
