module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. R. Filimoshina, D. S. Shirokov, "On
   generalization of Lipschitz groups and spin groups", arXiv:2205.06045,
   https://arxiv.org/abs/2205.06045, DOI: https://doi.org/10.1002/mma.8530. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06045.QuaternionCheckStabilizers

import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Adjoint Stabilizers `Γ(C^{\overline{k}})` and Full Quaternion Stabilizer Chains

This module completes the formalization of Section 5 of `arXiv:2205.06045` (Remark 5.4, Equations
`(\ref{gkpgkp})`–`(\ref{n3q})`), determining the adjoint stabilizers `Γ(C^{\overline{k}})`
(`k : ZMod 4`), their relations `Γ̌(C^{\overline{k}}) = P^± ⊓ Γ(C^{\overline{k}})`,
`Γ(C^{\overline{k}}) = P ⊓ Γ(C^{\overline{k}})`, and
`Γ(C^{\overline{k}}) = Z^× ⊔ Γ̌(C^{\overline{k}})`, and the complete stabilizer group chains in
every dimension `n ≥ 1` (`1`, `2`, `3`, and `4 ≤ n` split modulo `4`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06045.gammaCheck_quatSubspace_le_pPlusMinus` and
  `gammaAdj_quatSubspace_le_pGroup`.
* `Papers.arxiv_2205_06045.gammaAdj_quatSubspace_eq_pGroup_inf`,
  `gammaAdj_quatSubspace_eq_pGroup_inf_of_one_or_two`,
  `gammaCheck_quatSubspace_eq_pPlusMinus_inf_gammaAdj`,
  `gammaCheck_quatSubspace_eq_pPlusMinus_inf_gammaAdj_of_zero_or_one`, and
  `gammaAdj_quatSubspace_eq_centerUnits_sup_gammaCheck`.
* `Papers.arxiv_2205_06045.quatStabilizer_chain_of_four_le_and_mod_four_odd`,
  `quatStabilizer_chain_of_four_le_and_mod_four_eq_two`,
  `quatStabilizer_chain_of_four_le_and_mod_four_eq_zero`,
  `quatStabilizer_chain_of_finrank_eq_one`, `quatStabilizer_chain_of_finrank_eq_two`, and
  `quatStabilizer_chain_of_finrank_eq_three`.

## Source correspondence

Corresponds to Theorem 5.3 (`\label{maintheoremQ*}`, `(\ref{gkpgkp})` for `Γ̌`) and Remark 5.4
(`\label{q*qsmall}`, Equations `(\ref{gkpgkp})`–`(\ref{n3q})`, `L943–976`) in Section 5 of
`arXiv:2205.06045` (`wileyNJD-Doc.tex`).
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module TauCeti
open scoped symmDiff

section Helpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma zmod4_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

private lemma even_of_mod_four {n : ℕ} (h : (n : ZMod 4) = 0 ∨ (n : ZMod 4) = 2) : Even n := by
  rw [Nat.even_iff]; rcases h with h0 | h2
  · have := congrArg ZMod.val h0; rw [ZMod.val_natCast, ZMod.val_zero] at this; omega
  · have := congrArg ZMod.val h2
    rw [ZMod.val_natCast, show (2 : ZMod 4).val = 2 from rfl] at this; omega

private lemma odd_of_mod_four {n : ℕ} (h : (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3) : Odd n := by
  rw [Nat.odd_iff]; rcases h with h1 | h3
  · have := congrArg ZMod.val h1
    rw [ZMod.val_natCast, show (1 : ZMod 4).val = 1 from rfl] at this; omega
  · have := congrArg ZMod.val h3
    rw [ZMod.val_natCast, show (3 : ZMod 4).val = 3 from rfl] at this; omega

private lemma isUnit_ι_of_ne_zero {Q : QuadraticForm K V} {v : V} (hv : Q v ≠ 0) :
    IsUnit (ι Q v) :=
  ⟨⟨ι Q v, (Q v)⁻¹ • ι Q v,
    by rw [Algebra.mul_smul_comm, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
         inv_mul_cancel₀ hv, one_smul],
    by rw [Algebra.smul_mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
         inv_mul_cancel₀ hv, one_smul]⟩, rfl⟩

private lemma exists_scalar_quad_ne_zero [CharZero K] {a b : K} (ha : a ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ a - t ^ 2 * b ≠ 0 := by
  by_cases h1 : a - 1 ^ 2 * b ≠ 0
  · exact ⟨1, one_ne_zero, h1⟩
  · push Not at h1; refine ⟨2, two_ne_zero, fun h2 ↦ ha ?_⟩
    have hb0 : b = 0 := (mul_eq_zero.mp (show (3 : K) * b = 0 by linear_combination h1 - h2)
      ).resolve_left (by norm_num)
    linear_combination h1 + hb0

private def commQuadUnit {Q : QuadraticForm K V} {u w : CliffordAlgebra Q} {s₁ s₂ : K}
    (hu : u * u = algebraMap K _ s₁) (hw : w * w = algebraMap K _ s₂) (hcomm : u * w = w * u)
    (t : K) (hd : s₁ - t ^ 2 * s₂ ≠ 0) : (CliffordAlgebra Q)ˣ :=
  have hmul₁ : (u + t • w) * (u - t • w) = (s₁ - t ^ 2 * s₂) • (1 : CliffordAlgebra Q) := by
    rw [add_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hcomm, hu, hw,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; module
  have hmul₂ : (u - t • w) * (u + t • w) = (s₁ - t ^ 2 * s₂) • (1 : CliffordAlgebra Q) := by
    rw [sub_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hcomm, hu, hw,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; module
  ⟨u + t • w, (s₁ - t ^ 2 * s₂)⁻¹ • (u - t • w),
    by rw [Algebra.mul_smul_comm, hmul₁, smul_smul, inv_mul_cancel₀ hd, one_smul],
    by rw [Algebra.smul_mul_assoc, hmul₂, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩

section WithInvTwo

variable [Invertible (2 : K)] {Q : QuadraticForm K V}

private lemma scalarUnits_le_qPlusMinus : scalarUnits Q ≤ qPlusMinus Q := fun _ hT ↦ by
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_scalarUnits_iff.mp hT)
  exact mem_qPlusMinus_iff.mpr ⟨pPlus_le_pPlusMinus Q (mem_pPlus_iff.mpr
    (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨r, hr⟩))),
    mem_aPlusMinus_iff.mpr
      (Submodule.mem_one.mpr ⟨r * r, by rw [← hr, reverse.commutes, ← map_mul]⟩)⟩

private lemma not_mem_pPlusMinus_of_even_add_odd {e o : CliffordAlgebra Q}
    (he : e ∈ evenOdd Q 0) (ho : o ∈ evenOdd Q 1) (he0 : e ≠ 0) (ho0 : o ≠ 0)
    {T : (CliffordAlgebra Q)ˣ} (hT : T.val = e + o) : T ∉ pPlusMinus Q := by
  intro hp
  have hinv : involute T.val = e - o := by
    rw [hT, map_add, involute_eq_of_mem_even he, involute_eq_of_mem_odd ho, sub_eq_add_neg]
  rcases mem_pPlusMinus_iff_involute.mp hp with hpos | hneg
  · rw [hinv, hT] at hpos
    exact ho0 ((isUnit_of_invertible (2 : K)).smul_eq_zero.mp
      (by rw [two_smul]; linear_combination (norm := abel) hpos.symm))
  · rw [hinv, hT, neg_add] at hneg
    exact he0 ((isUnit_of_invertible (2 : K)).smul_eq_zero.mp
      (by rw [two_smul]; linear_combination (norm := abel) hneg))

private lemma gradeProj_eq_zero_of_quatSubspace {j : ℕ} {k : ZMod 4} (hjk : (j : ZMod 4) ≠ k)
    {x : CliffordAlgebra Q} (hx : x ∈ quatSubspace Q k) : gradeProj Q j x = 0 := by
  have h1 : gradeProj Q j x ∈ quatSubspace Q (j : ZMod 4) :=
    gradeSubmodule_le_quatSubspace Q j (gradeProj_mem Q j x)
  have h2 : gradeProj Q j x ∈ quatSubspace Q k := by
    rw [mem_quatSubspace_iff, involute_gradeProj, ← gradeProj_involute, reverse_gradeProj,
      ← gradeProj_reverse, (mem_quatSubspace_iff.mp hx).1, (mem_quatSubspace_iff.mp hx).2,
      map_smul, map_smul]; exact ⟨rfl, rfl⟩
  have hbot : gradeProj Q j x ∈ quatSubspace Q (j : ZMod 4) ⊓ quatSubspace Q k := ⟨h1, h2⟩
  rwa [quatSubspace_inf_eq_bot Q hjk, Submodule.mem_bot] at hbot

private lemma quatSubspace_eq_gradeSubmodule_of_unique [FiniteDimensional K V] {k : ZMod 4} {m : ℕ}
    (hmk : (m : ZMod 4) = k) (hu : ∀ j ≤ finrank K V, (j : ZMod 4) = k → j = m) :
    quatSubspace Q k = gradeSubmodule Q m := by
  refine le_antisymm (fun x hx ↦ ?_) (hmk ▸ gradeSubmodule_le_quatSubspace Q m)
  rw [← sum_gradeProj_eq_self Q x]; refine Submodule.sum_mem _ fun j hj ↦ ?_
  by_cases hjk : (j : ZMod 4) = k
  · rw [hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk]; exact gradeProj_mem Q m x
  · rw [gradeProj_eq_zero_of_quatSubspace hjk hx]; exact Submodule.zero_mem _

private lemma quatSubspace_eq_bot_of_forall_ne [FiniteDimensional K V] {k : ZMod 4}
    (h : ∀ j ≤ finrank K V, (j : ZMod 4) ≠ k) : quatSubspace Q k = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot, ← sum_gradeProj_eq_self Q x]
  exact Finset.sum_eq_zero fun j hj ↦
    gradeProj_eq_zero_of_quatSubspace (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hx

private lemma quatSubspace_zero_of_finrank_le_three [FiniteDimensional K V]
    (hn : finrank K V ≤ 3) : quatSubspace Q 0 = gradeSubmodule Q 0 :=
  quatSubspace_eq_gradeSubmodule_of_unique rfl fun j hj hk ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rfl
    all_goals exact absurd hk (by decide)

private lemma quatSubspace_zero_of_finrank_eq_four [FiniteDimensional K V]
    (hn : finrank K V = 4) : quatSubspace Q 0 = gradePair Q 0 4 := by
  rw [gradePair_def]
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (gradeSubmodule_le_quatSubspace Q 0) (gradeSubmodule_le_quatSubspace Q 4))
  rw [← sum_gradeProj_eq_self Q x, hn]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rcases (show j = 0 ∨ j = 4 ∨ (j = 1 ∨ j = 2 ∨ j = 3) by omega) with rfl | rfl | hm
  · exact Submodule.mem_sup_left (gradeProj_mem Q 0 x)
  · exact Submodule.mem_sup_right (gradeProj_mem Q 4 x)
  · have hjk : (j : ZMod 4) ≠ 0 := by rcases hm with rfl | rfl | rfl <;> decide
    rw [gradeProj_eq_zero_of_quatSubspace hjk hx]; exact Submodule.zero_mem _

private lemma quatSubspace_three_of_finrank_le_two [FiniteDimensional K V]
    (hn : finrank K V ≤ 2) : quatSubspace Q 3 = ⊥ :=
  quatSubspace_eq_bot_of_forall_ne fun j hj ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide

private lemma quatSubspace_three_of_finrank_eq_three [FiniteDimensional K V]
    (hn : finrank K V = 3) : quatSubspace Q 3 = gradeSubmodule Q 3 :=
  quatSubspace_eq_gradeSubmodule_of_unique rfl fun j hj hk ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · rfl

end WithInvTwo

private lemma ortho_bivector_mem_quatSubspace_two {Q : QuadraticForm K V} {v₁ v₂ : V}
    (h12 : Q.IsOrtho v₁ v₂) : ι Q v₁ * ι Q v₂ ∈ quatSubspace Q 2 := by
  rw [mem_quatSubspace_two_iff, map_mul, involute_ι, involute_ι, neg_mul_neg,
    reverse.map_mul, reverse_ι, reverse_ι]
  exact ⟨rfl, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h12.symm⟩

private lemma ortho_trivector_mem_quatSubspace_three {Q : QuadraticForm K V} {v₁ v₂ v₃ : V}
    (h12 : Q.IsOrtho v₁ v₂) (h13 : Q.IsOrtho v₁ v₃) (h23 : Q.IsOrtho v₂ v₃) :
    ι Q v₁ * ι Q v₂ * ι Q v₃ ∈ quatSubspace Q 3 := by
  rw [mem_quatSubspace_three_iff, map_mul, map_mul, involute_ι, involute_ι, involute_ι,
    neg_mul_neg, mul_neg, reverse.map_mul, reverse.map_mul, reverse_ι, reverse_ι, reverse_ι]
  refine ⟨rfl, ?_⟩
  calc ι Q v₃ * (ι Q v₂ * ι Q v₁) = -(ι Q v₃ * ι Q v₁ * ι Q v₂) := by
        rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h12.symm, mul_neg, mul_assoc]
    _ = ι Q v₁ * (ι Q v₃ * ι Q v₂) := by
        rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h13.symm, neg_mul, neg_neg, mul_assoc]
    _ = -(ι Q v₁ * ι Q v₂ * ι Q v₃) := by
        rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h23.symm, mul_neg, mul_assoc]

private lemma ortho_quadvector_mem_quatSubspace_zero {Q : QuadraticForm K V} {v₁ v₂ v₃ v₄ : V}
    (h12 : Q.IsOrtho v₁ v₂) (h34 : Q.IsOrtho v₃ v₄) (h13 : Q.IsOrtho v₁ v₃)
    (h14 : Q.IsOrtho v₁ v₄) (h23 : Q.IsOrtho v₂ v₃) (h24 : Q.IsOrtho v₂ v₄) :
    (ι Q v₁ * ι Q v₂) * (ι Q v₃ * ι Q v₄) ∈ quatSubspace Q 0 := by
  have hb1 := ortho_bivector_mem_quatSubspace_two h12
  have hb2 := ortho_bivector_mem_quatSubspace_two h34
  have hcomm_biv : (ι Q v₃ * ι Q v₄) * (ι Q v₁ * ι Q v₂) =
      (ι Q v₁ * ι Q v₂) * (ι Q v₃ * ι Q v₄) := by
    have hc (w : V) (hw1 : Q.IsOrtho v₁ w) (hw2 : Q.IsOrtho v₂ w) :
        ι Q w * (ι Q v₁ * ι Q v₂) = (ι Q v₁ * ι Q v₂) * ι Q w := by
      calc ι Q w * (ι Q v₁ * ι Q v₂) = -(ι Q v₁ * (ι Q w * ι Q v₂)) := by
            rw [← mul_assoc, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hw1.symm, neg_mul, mul_assoc]
        _ = (ι Q v₁ * ι Q v₂) * ι Q w := by
            rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hw2.symm, mul_neg, neg_neg, mul_assoc]
    rw [mul_assoc, hc v₄ h14 h24, ← mul_assoc, hc v₃ h13 h23, mul_assoc]
  rw [mem_quatSubspace_zero_iff, map_mul, (mem_quatSubspace_two_iff.mp hb1).1,
    (mem_quatSubspace_two_iff.mp hb2).1, reverse.map_mul, (mem_quatSubspace_two_iff.mp hb1).2,
    (mem_quatSubspace_two_iff.mp hb2).2, neg_mul_neg, hcomm_biv]
  exact ⟨rfl, rfl⟩

private lemma exists_list_quatSubspace_three_prod_eq_ι {Q : QuadraticForm K V} {n : ℕ}
    {b : Basis (Fin n) K V} (hortho : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (haniso : ∀ i, Q (b i) ≠ 0) (hn : 4 ≤ n) (i : Fin n) :
    ∃ l : List (CliffordAlgebra Q), l.length = 3 ∧
      (∀ u ∈ l, u ∈ quatSubspace Q 3) ∧ l.prod = ι Q (b i) := by
  have herase : 3 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq herase
  obtain ⟨j₁, j₂, j₃, hj12, hj13, hj23, rfl⟩ := Finset.card_eq_three.mp ht_card
  have hne (x : Fin n) (hx : x ∈ ({j₁, j₂, j₃} : Finset (Fin n))) : i ≠ x := fun h ↦
    Finset.notMem_erase i Finset.univ (h ▸ ht_sub hx)
  have hi1 := hne j₁ (by simp); have hi2 := hne j₂ (by simp); have hi3 := hne j₃ (by simp)
  let c : K := Q (b j₂) * Q (b i) * Q (b j₃) * Q (b j₁)
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (haniso j₂) (haniso i))
    (haniso j₃)) (haniso j₁)
  let u₁ := ι Q (b i) * ι Q (b j₁) * ι Q (b j₂)
  let u₂ := ι Q (b j₂) * ι Q (b j₃) * ι Q (b i)
  let u₃ := ι Q (b i) * ι Q (b j₃) * ι Q (b j₁)
  have hprod : (u₁ * u₂) * u₃ = c • ι Q (b i) := by
    have h12 : u₁ * u₂ = Q (b j₂) • (ι Q (b i) * ι Q (b j₁) * ι Q (b j₃) * ι Q (b i)) := by
      calc (ι Q (b i) * ι Q (b j₁) * ι Q (b j₂)) * (ι Q (b j₂) * ι Q (b j₃) * ι Q (b i))
          = (ι Q (b i) * ι Q (b j₁)) * (ι Q (b j₂) * ι Q (b j₂)) *
              (ι Q (b j₃) * ι Q (b i)) := by simp only [mul_assoc]
        _ = Q (b j₂) • (ι Q (b i) * ι Q (b j₁) * ι Q (b j₃) * ι Q (b i)) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc]
    rw [h12, Algebra.smul_mul_assoc]
    have h23 : (ι Q (b i) * ι Q (b j₁) * ι Q (b j₃) * ι Q (b i)) * u₃ =
        (Q (b i) * Q (b j₃) * Q (b j₁)) • ι Q (b i) := by
      calc (ι Q (b i) * ι Q (b j₁) * ι Q (b j₃) * ι Q (b i)) *
              (ι Q (b i) * ι Q (b j₃) * ι Q (b j₁))
          = (ι Q (b i) * ι Q (b j₁) * ι Q (b j₃)) * (ι Q (b i) * ι Q (b i)) *
              (ι Q (b j₃) * ι Q (b j₁)) := by simp only [mul_assoc]
        _ = Q (b i) • ((ι Q (b i) * ι Q (b j₁)) * (ι Q (b j₃) * ι Q (b j₃)) * ι Q (b j₁)) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc]
        _ = (Q (b i) * Q (b j₃)) • (ι Q (b i) * (ι Q (b j₁) * ι Q (b j₁))) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc, smul_smul]
        _ = (Q (b i) * Q (b j₃) * Q (b j₁)) • ι Q (b i) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, mul_one, smul_smul]
    rw [h23, smul_smul]; congr 1; ring
  refine ⟨[c⁻¹ • u₁, u₂, u₃], rfl, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact Submodule.smul_mem _ _ (ortho_trivector_mem_quatSubspace_three
        (hortho _ _ hi1) (hortho _ _ hi2) (hortho _ _ hj12))
    · exact ortho_trivector_mem_quatSubspace_three
        (hortho _ _ hj23) (hortho _ _ hi2.symm) (hortho _ _ hi3.symm)
    · exact ortho_trivector_mem_quatSubspace_three
        (hortho _ _ hi3) (hortho _ _ hi1) (hortho _ _ hj13.symm)
  · rw [List.prod_cons, List.prod_cons, List.prod_singleton, Algebra.smul_mul_assoc, ← mul_assoc,
      hprod, smul_smul, inv_mul_cancel₀ hc0, one_smul]

private lemma exists_list_quatSubspace_zero_prod_eq_bivector {Q : QuadraticForm K V} {n : ℕ}
    {b : Basis (Fin n) K V} (hortho : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (haniso : ∀ i, Q (b i) ≠ 0) (hn : 5 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ l : List (CliffordAlgebra Q), l.length = 3 ∧
      (∀ u ∈ l, u ∈ quatSubspace Q 0) ∧ l.prod = ι Q (b i) * ι Q (b j) := by
  have hsdiff : 3 ≤ (Finset.univ \ {i, j}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton]; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hsdiff
  obtain ⟨k₁, k₂, k₃, hk12, hk13, hk23, rfl⟩ := Finset.card_eq_three.mp ht_card
  have hne (x : Fin n) (hx : x ∈ ({k₁, k₂, k₃} : Finset (Fin n))) : x ≠ i ∧ x ≠ j := by
    simpa [Finset.mem_sdiff] using ht_sub hx
  obtain ⟨h1i, h1j⟩ := hne k₁ (by simp)
  obtain ⟨h2i, h2j⟩ := hne k₂ (by simp)
  obtain ⟨h3i, h3j⟩ := hne k₃ (by simp)
  let c : K := Q (b k₂) * Q (b i) * Q (b j) * Q (b k₃) * Q (b k₁)
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (haniso k₂) (haniso i)) (haniso j)) (haniso k₃)) (haniso k₁)
  let u₁ := (ι Q (b i) * ι Q (b j)) * (ι Q (b k₁) * ι Q (b k₂))
  let u₂ := (ι Q (b k₂) * ι Q (b k₃)) * (ι Q (b j) * ι Q (b i))
  let u₃ := (ι Q (b i) * ι Q (b j)) * (ι Q (b k₃) * ι Q (b k₁))
  have hprod : (u₁ * u₂) * u₃ = c • (ι Q (b i) * ι Q (b j)) := by
    have h12 : u₁ * u₂ = Q (b k₂) •
        (ι Q (b i) * ι Q (b j) * ι Q (b k₁) * ι Q (b k₃) * ι Q (b j) * ι Q (b i)) := by
      calc ((ι Q (b i) * ι Q (b j)) * (ι Q (b k₁) * ι Q (b k₂))) *
              ((ι Q (b k₂) * ι Q (b k₃)) * (ι Q (b j) * ι Q (b i)))
          = (ι Q (b i) * ι Q (b j) * ι Q (b k₁)) * (ι Q (b k₂) * ι Q (b k₂)) *
              (ι Q (b k₃) * ι Q (b j) * ι Q (b i)) := by simp only [mul_assoc]
        _ = Q (b k₂) •
              (ι Q (b i) * ι Q (b j) * ι Q (b k₁) * ι Q (b k₃) * ι Q (b j) * ι Q (b i)) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc]
    rw [h12, Algebra.smul_mul_assoc]
    have h23 : (ι Q (b i) * ι Q (b j) * ι Q (b k₁) * ι Q (b k₃) * ι Q (b j) * ι Q (b i)) * u₃ =
        (Q (b i) * Q (b j) * Q (b k₃) * Q (b k₁)) • (ι Q (b i) * ι Q (b j)) := by
      calc (ι Q (b i) * ι Q (b j) * ι Q (b k₁) * ι Q (b k₃) * ι Q (b j) * ι Q (b i)) *
              ((ι Q (b i) * ι Q (b j)) * (ι Q (b k₃) * ι Q (b k₁)))
          = (ι Q (b i) * ι Q (b j) * ι Q (b k₁) * ι Q (b k₃) * ι Q (b j)) *
              (ι Q (b i) * ι Q (b i)) * (ι Q (b j) * ι Q (b k₃) * ι Q (b k₁)) := by
            simp only [mul_assoc]
        _ = Q (b i) • ((ι Q (b i) * ι Q (b j) * ι Q (b k₁) * ι Q (b k₃)) *
              (ι Q (b j) * ι Q (b j)) * (ι Q (b k₃) * ι Q (b k₁))) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc]
        _ = (Q (b i) * Q (b j)) • ((ι Q (b i) * ι Q (b j) * ι Q (b k₁)) *
              (ι Q (b k₃) * ι Q (b k₃)) * ι Q (b k₁)) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc, smul_smul]
        _ = (Q (b i) * Q (b j) * Q (b k₃)) •
              ((ι Q (b i) * ι Q (b j)) * (ι Q (b k₁) * ι Q (b k₁))) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc, smul_smul]
        _ = (Q (b i) * Q (b j) * Q (b k₃) * Q (b k₁)) • (ι Q (b i) * ι Q (b j)) := by
            rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
            simp only [Algebra.mul_smul_comm, mul_one, smul_smul]
    rw [h23, smul_smul]; congr 1; ring
  refine ⟨[c⁻¹ • u₁, u₂, u₃], rfl, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact Submodule.smul_mem _ _ (ortho_quadvector_mem_quatSubspace_zero
        (hortho _ _ hij) (hortho _ _ hk12) (hortho _ _ h1i.symm) (hortho _ _ h2i.symm)
        (hortho _ _ h1j.symm) (hortho _ _ h2j.symm))
    · exact ortho_quadvector_mem_quatSubspace_zero
        (hortho _ _ hk23) (hortho _ _ hij.symm) (hortho _ _ h2j) (hortho _ _ h2i)
        (hortho _ _ h3j) (hortho _ _ h3i)
    · exact ortho_quadvector_mem_quatSubspace_zero
        (hortho _ _ hij) (hortho _ _ hk13.symm) (hortho _ _ h3i.symm) (hortho _ _ h1i.symm)
        (hortho _ _ h3j.symm) (hortho _ _ h1j.symm)
  · rw [List.prod_cons, List.prod_cons, List.prod_singleton, Algebra.smul_mul_assoc, ← mul_assoc,
      hprod, smul_smul, inv_mul_cancel₀ hc0, one_smul]

private lemma comm_evenOdd_zero_of_comm_ortho_bivectors {Q : QuadraticForm K V} {I : Type*}
    {b : Basis I K V} {X : CliffordAlgebra Q}
    (hbiv : ∀ i j, i ≠ j → X * (ι Q (b i) * ι Q (b j)) = (ι Q (b i) * ι Q (b j)) * X) :
    ∀ Y ∈ evenOdd Q 0, X * Y = Y * X := by
  have hbiv_all (v₁ v₂ : V) : X * (ι Q v₁ * ι Q v₂) = (ι Q v₁ * ι Q v₂) * X := by
    let g : V →ₗ[K] V →ₗ[K] CliffordAlgebra Q :=
      { toFun := fun x ↦ (LinearMap.mulLeft K X - LinearMap.mulRight K X) ∘ₗ
          LinearMap.mulLeft K (ι Q x) ∘ₗ ι Q
        map_add' := fun x y ↦ by ext z; simp [add_mul, mul_add]; abel
        map_smul' := fun r x ↦ by ext z; simp [Algebra.smul_mul_assoc, smul_sub] }
    have hg0 : g = 0 := b.ext fun i ↦ b.ext fun j ↦ by
      change X * (ι Q (b i) * ι Q (b j)) - (ι Q (b i) * ι Q (b j)) * X = 0
      by_cases hij : i = j
      · subst hij; rw [ι_sq_scalar, Algebra.commutes, sub_self]
      · exact sub_eq_zero.mpr (hbiv i j hij)
    exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hg0 v₁) v₂)
  intro Y hY; induction Y, hY using CliffordAlgebra.even_induction with
  | algebraMap r => exact (Algebra.commutes r X).symm
  | add x z _ _ hx hz => rw [mul_add, add_mul, hx, hz]
  | ι_mul_ι_mul v₁ v₂ z _ hz =>
    calc X * (ι Q v₁ * ι Q v₂ * z)
        = (X * (ι Q v₁ * ι Q v₂)) * z := by simp only [mul_assoc]
      _ = (ι Q v₁ * ι Q v₂) * (X * z) := by rw [hbiv_all v₁ v₂]; simp only [mul_assoc]
      _ = (ι Q v₁ * ι Q v₂ * z) * X := by rw [hz]; simp only [mul_assoc]

end Helpers

/-! ### Adjoint stabilizers `Γ(C^{\overline{k}})`, equivalent definitions, and group chains -/

section StabilizerChains

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- For `3 ≤ finrank K V` and every `k : ZMod 4`, `Γ̌(C^{\overline{k}}) ≤ pPlusMinus Q`. -/
theorem gammaCheck_quatSubspace_le_pPlusMinus (hQ : Q.Nondegenerate) (hn : 3 ≤ finrank K V)
    (k : ZMod 4) : gammaCheck Q (quatSubspace Q k) ≤ pPlusMinus Q := by
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · rw [gammaCheck_quatSubspace_zero_of_three_le hQ hn]; split_ifs with hm
    · exact qPrime_le_pPlusMinus_of_even hQ (even_of_mod_four (Or.inl hm))
    · exact qPlusMinus_le_pPlusMinus Q
  · rw [gammaCheck_quatSubspace_one hQ]; exact qPlusMinus_le_pPlusMinus Q
  · rw [gammaCheck_quatSubspace_two_of_three_le hQ hn]; split_ifs with hm
    · exact qPrime_le_pPlusMinus_of_even hQ (even_of_mod_four (Or.inl hm))
    · exact qPlusMinus_le_pPlusMinus Q
  · rw [gammaCheck_quatSubspace_three_of_three_le hQ hn]; exact qPlusMinus_le_pPlusMinus Q

omit [Invertible (2 : K)] in
private lemma involute_inv_mul_comm_of_mem_gammaAdj_quatSubspace {k : ZMod 4}
    {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ gammaAdj Q (quatSubspace Q k))
    {U : CliffordAlgebra Q} (hU : U ∈ quatSubspace Q k) :
    (involute T⁻¹.val * T.val) * U = U * (involute T⁻¹.val * T.val) := by
  have hTU := (mem_quatSubspace_iff.mp (mem_gammaAdj_iff.mp hT U hU)).1
  rw [ad_apply, map_mul, map_mul, (mem_quatSubspace_iff.mp hU).1,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hTU
  have had : involute T.val * U * involute T⁻¹.val = T.val * U * T⁻¹.val :=
    (IsUnit.pow k.val isUnit_one.neg).smul_left_cancel.mp hTU
  calc (involute T⁻¹.val * T.val) * U
      = involute T⁻¹.val * (T.val * U) := by rw [mul_assoc]
    _ = involute T⁻¹.val * (T.val * U * (T⁻¹.val * T.val)) := by rw [Units.inv_mul, mul_one]
    _ = involute T⁻¹.val * (T.val * U * T⁻¹.val) * T.val := by simp only [mul_assoc]
    _ = (involute T⁻¹.val * involute T.val) * U * (involute T⁻¹.val * T.val) := by
        rw [← had]; simp only [mul_assoc]
    _ = U * (involute T⁻¹.val * T.val) := by
        rw [← map_mul, Units.inv_mul, map_one, one_mul]

private lemma mem_pGroup_of_comm_evenOdd_zero (hQ : Q.Nondegenerate) {T : (CliffordAlgebra Q)ˣ}
    (hcomm : ∀ Y ∈ evenOdd Q 0,
      (involute T⁻¹.val * T.val) * Y = Y * (involute T⁻¹.val * T.val)) : T ∈ pGroup Q := by
  suffices hinv : T⁻¹ ∈ pGroup Q by simpa using (pGroup Q).inv_mem hinv
  rw [← gammaCheck_gradePair_zero_top hQ, mem_gammaCheck_gradePair_zero_top_iff hQ, inv_inv]
  change involute T⁻¹.val * T.val ∈ (gradePair Q 0 (finrank K V) : Set _)
  rwa [← centralizer_evenOdd_zero hQ]

private lemma gammaAdj_quatSubspace_one_or_two_le_pGroup (hQ : Q.Nondegenerate) {k : ZMod 4}
    (hk : k = 1 ∨ k = 2) : gammaAdj Q (quatSubspace Q k) ≤ pGroup Q := fun T hT ↦ by
  obtain ⟨b, hortho, _⟩ := hQ.exists_orthogonal_basis
  refine mem_pGroup_of_comm_evenOdd_zero hQ
    (comm_evenOdd_zero_of_comm_ortho_bivectors (b := b) fun i j hij ↦ ?_)
  rcases hk with rfl | rfl
  · have hι (x : V) : ι Q x ∈ quatSubspace Q 1 :=
      gradeSubmodule_le_quatSubspace Q 1 (gradeSubmodule_one Q ▸ LinearMap.mem_range_self (ι Q) x)
    rw [← mul_assoc, involute_inv_mul_comm_of_mem_gammaAdj_quatSubspace hT (hι (b i)),
      mul_assoc, involute_inv_mul_comm_of_mem_gammaAdj_quatSubspace hT (hι (b j)), ← mul_assoc]
  · exact involute_inv_mul_comm_of_mem_gammaAdj_quatSubspace hT
      (ortho_bivector_mem_quatSubspace_two (hortho i j hij))

/-- For `4 ≤ finrank K V` and every `k : ZMod 4`, `Γ(C^{\overline{k}}) ≤ pGroup Q`. -/
theorem gammaAdj_quatSubspace_le_pGroup (hQ : Q.Nondegenerate) (hn : 4 ≤ finrank K V)
    (k : ZMod 4) : gammaAdj Q (quatSubspace Q k) ≤ pGroup Q := by
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · rcases eq_or_lt_of_le hn with h4 | h5
    · rw [quatSubspace_zero_of_finrank_eq_four h4.symm, h4,
        gammaAdj_gradePair_zero_top_of_even hQ (h4.symm ▸ by decide)]
      exact pPlusMinus_le_pGroup Q
    · intro T hT; obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
      exact mem_pGroup_of_comm_evenOdd_zero hQ
        (comm_evenOdd_zero_of_comm_ortho_bivectors (b := b) fun i j hij ↦ by
          obtain ⟨l, _, hl, hprod⟩ :=
            exists_list_quatSubspace_zero_prod_eq_bivector hortho haniso h5 hij
          rw [← hprod]; exact commute_list_prod_of_mem
            (fun U hU ↦ involute_inv_mul_comm_of_mem_gammaAdj_quatSubspace hT hU) hl)
  · exact gammaAdj_quatSubspace_one_or_two_le_pGroup hQ (Or.inl rfl)
  · exact gammaAdj_quatSubspace_one_or_two_le_pGroup hQ (Or.inr rfl)
  · intro T hT; obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
    refine mem_pGroup_of_comm_evenOdd_zero hQ
      (comm_evenOdd_zero_of_comm_ortho_bivectors (b := b) fun i j _ ↦ ?_)
    have hc (idx : Fin (finrank K V)) :
        (involute T⁻¹.val * T.val) * ι Q (b idx) = ι Q (b idx) * (involute T⁻¹.val * T.val) := by
      obtain ⟨l, _, hl, hprod⟩ := exists_list_quatSubspace_three_prod_eq_ι hortho haniso hn idx
      rw [← hprod]; exact commute_list_prod_of_mem
        (fun U hU ↦ involute_inv_mul_comm_of_mem_gammaAdj_quatSubspace hT hU) hl
    rw [← mul_assoc, hc i, mul_assoc, hc j, ← mul_assoc]

private lemma pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj (S : Submodule K (CliffordAlgebra Q)) :
    pPlusMinus Q ⊓ gammaCheck Q S = pPlusMinus Q ⊓ gammaAdj Q S := by
  ext T; rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_gammaCheck_iff, mem_gammaAdj_iff]
  refine and_congr_right fun hT ↦ ?_
  rcases twistedAd_eq_ad_or_neg_of_mem_pPlusMinus hT with hpos | hneg
  · simp_rw [hpos]
  · simp_rw [hneg, Submodule.neg_mem_iff]

omit [Invertible (2 : K)] in
private lemma centerUnits_le_gammaAdj (S : Submodule K (CliffordAlgebra Q)) :
    centerUnits Q ≤ gammaAdj Q S := fun W hW ↦ mem_gammaAdj_iff.mpr fun u hu ↦ by
  have hW' : W ∈ (centerUnits Q : Set _) := hW
  rw [← ker_ad_eq_centerUnits Q] at hW'; rwa [hW' u]

/-- When `finrank K V ≠ 2` and `finrank K V ≠ 3`, `Γ(C^{\overline{k}}) = P ⊓ Γ(C^{\overline{k}})`
for every `k : ZMod 4`. -/
theorem gammaAdj_quatSubspace_eq_pGroup_inf (hQ : Q.Nondegenerate)
    (hn2 : finrank K V ≠ 2) (hn3 : finrank K V ≠ 3) (k : ZMod 4) :
    gammaAdj Q (quatSubspace Q k) = pGroup Q ⊓ gammaAdj Q (quatSubspace Q k) := by
  rw [eq_comm, inf_eq_right]
  rcases le_or_gt (finrank K V) 1 with hle1 | hgt1
  · suffices hp : pGroup Q = ⊤ by rw [hp]; exact le_top
    rcases (show finrank K V = 0 ∨ finrank K V = 1 by omega) with h0 | h1
    · rw [eq_top_iff]; intro T _; refine pPlusMinus_le_pGroup Q (mem_pPlusMinus_iff.mpr (Or.inl ?_))
      rw [← sum_gradeProj_eq_self Q T.val, h0, Finset.range_one, Finset.sum_singleton]
      exact gradeSubmodule_le_evenOdd Q 0 (gradeProj_mem Q 0 T.val)
    · rw [pGroup_def, eq_top_iff]; intro T _
      refine Subgroup.mem_sup_left (mem_centerUnits_iff.mpr ?_)
      rw [← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ (h1 ▸ by decide),
        ← sum_gradeProj_eq_self Q T.val, h1, show Finset.range 2 = {0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      exact mem_gradePair_iff.mpr
        (Submodule.add_mem_sup (gradeProj_mem Q 0 _) (gradeProj_mem Q 1 _))
  · exact gammaAdj_quatSubspace_le_pGroup hQ (by omega) k

/-- For `k = 1` or `k = 2` (including `finrank K V = 2, 3`),
`Γ(C^{\overline{k}}) = P ⊓ Γ(C^{\overline{k}})`. -/
theorem gammaAdj_quatSubspace_eq_pGroup_inf_of_one_or_two (hQ : Q.Nondegenerate) {k : ZMod 4}
    (hk : k = 1 ∨ k = 2) :
    gammaAdj Q (quatSubspace Q k) = pGroup Q ⊓ gammaAdj Q (quatSubspace Q k) :=
  (inf_eq_right.mpr (gammaAdj_quatSubspace_one_or_two_le_pGroup hQ hk)).symm

/-- For `3 ≤ finrank K V`, `Γ̌(C^{\overline{k}}) = P^± ⊓ Γ(C^{\overline{k}})` for all
`k : ZMod 4`. -/
theorem gammaCheck_quatSubspace_eq_pPlusMinus_inf_gammaAdj (hQ : Q.Nondegenerate)
    (hn : 3 ≤ finrank K V) (k : ZMod 4) :
    gammaCheck Q (quatSubspace Q k) = pPlusMinus Q ⊓ gammaAdj Q (quatSubspace Q k) := by
  symm; rw [← pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj, inf_eq_right]
  exact gammaCheck_quatSubspace_le_pPlusMinus hQ hn k

/-- For `finrank K V ≤ 2` and `k = 0` or `1`,
`Γ̌(C^{\overline{k}}) = P^± ⊓ Γ(C^{\overline{k}})`. -/
theorem gammaCheck_quatSubspace_eq_pPlusMinus_inf_gammaAdj_of_zero_or_one (hQ : Q.Nondegenerate)
    (hn : finrank K V ≤ 2) {k : ZMod 4} (hk : k = 0 ∨ k = 1) :
    gammaCheck Q (quatSubspace Q k) = pPlusMinus Q ⊓ gammaAdj Q (quatSubspace Q k) := by
  symm; rw [← pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj, inf_eq_right]
  rcases hk with rfl | rfl
  · rw [quatSubspace_zero_of_finrank_le_three (by omega), gammaCheck_gradeSubmodule_zero Q]
  · rw [gammaCheck_quatSubspace_one hQ]; exact qPlusMinus_le_pPlusMinus Q

private lemma gammaAdj_eq_centerUnits_sup_gammaCheck_of_le
    {S : Submodule K (CliffordAlgebra Q)} (hadj : gammaAdj Q S ≤ pGroup Q)
    (hchk : gammaCheck Q S ≤ pPlusMinus Q) :
    gammaAdj Q S = centerUnits Q ⊔ gammaCheck Q S := by
  refine le_antisymm (fun T hT ↦ ?_) (sup_le (centerUnits_le_gammaAdj S) ?_)
  · obtain ⟨W, hW, U, hU, rfl⟩ := mem_pGroup_iff.mp (hadj hT)
    have hUa : U ∈ gammaAdj Q S := by
      simpa using (gammaAdj Q S).mul_mem ((gammaAdj Q S).inv_mem (centerUnits_le_gammaAdj S hW)) hT
    have hUc : U ∈ pPlusMinus Q ⊓ gammaCheck Q S := by
      rw [pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj]; exact ⟨hU, hUa⟩
    exact Subgroup.mul_mem_sup hW hUc.2
  · exact (inf_eq_right.mpr hchk).symm.trans
      (pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj S) ▸ inf_le_right

/-- For `4 ≤ finrank K V` and every `k : ZMod 4`,
`Γ(C^{\overline{k}}) = centerUnits Q ⊔ Γ̌(C^{\overline{k}})`. -/
theorem gammaAdj_quatSubspace_eq_centerUnits_sup_gammaCheck (hQ : Q.Nondegenerate)
    (hn : 4 ≤ finrank K V) (k : ZMod 4) :
    gammaAdj Q (quatSubspace Q k) = centerUnits Q ⊔ gammaCheck Q (quatSubspace Q k) :=
  gammaAdj_eq_centerUnits_sup_gammaCheck_of_le
    (gammaAdj_quatSubspace_le_pGroup hQ hn k)
    (gammaCheck_quatSubspace_le_pPlusMinus hQ (by omega) k)

private lemma qPlusMinus_lt_qGroup_of_odd (hQ : Q.Nondegenerate) [CharZero K]
    (hodd : Odd (finrank K V)) : qPlusMinus Q < qGroup Q := by
  refine lt_of_le_of_ne (qPlusMinus_le_qGroup Q) fun heq ↦ ?_
  have : Nontrivial (CliffordAlgebra Q) := (algebraMap_injective Q).nontrivial
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let ω := basis Q b Finset.univ
  obtain ⟨s, hsq⟩ : ∃ s : K, ω * ω = algebraMap K _ s := ⟨_, by
    rw [show ω = basis Q b Finset.univ from rfl, basis_mul_basis hb, symmDiff_self,
      Finset.bot_eq_empty, basis_empty, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero (K := K) (b := s) one_ne_zero
  let W := commQuadUnit (u := 1) (s₁ := 1) (by simp) hsq
    ((one_mul _).trans (mul_one _).symm) t (by simpa using hd)
  have hWc : W ∈ centerUnits Q := mem_centerUnits_iff.mpr (Subalgebra.add_mem _
    (Subalgebra.one_mem _) (Subalgebra.smul_mem _
      (basis_univ_mem_center_of_odd_card hb (by simpa using hodd)) t))
  have hodd_mod : (finrank K V : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod _ 2, Nat.odd_iff.mp hodd, Nat.cast_one]
  have hWp : W ∉ pPlusMinus Q := not_mem_pPlusMinus_of_even_add_odd
    (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩))
    (Submodule.smul_mem _ t (hodd_mod ▸ gradeSubmodule_le_evenOdd Q (finrank K V)
      (by simpa [ω] using basis_mem_gradeSubmodule Q b Finset.univ)))
    one_ne_zero (smul_ne_zero ht0
      (isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit).ne_zero) rfl
  exact hWp (qPlusMinus_le_pPlusMinus Q
    (heq.symm ▸ (qGroup_eq_centerUnits_sup_qPlusMinus hQ ▸ Subgroup.mem_sup_left hWc)))

private lemma pGroup_lt_top_of_two_le (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 2 ≤ finrank K V) : pGroup Q < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop; obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  let i₀ : Fin (finrank K V) := ⟨0, by omega⟩; let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let u := ι Q (b i₀); let B := ι Q (b i₀) * ι Q (b i₁)
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero (K := K) (b := Q (b i₀)) one_ne_zero
  let S := commQuadUnit (u := 1) (w := u) (s₁ := 1) (by simp) (ι_sq_scalar Q (b i₀))
    ((one_mul _).trans (mul_one _).symm) t (by simpa using hd)
  have hB_even : B ∈ evenOdd Q 0 := by
    simpa [B, show (0 : ZMod 2) = 1 + 1 from rfl] using evenOdd_mul_le Q 1 1
      (Submodule.mul_mem_mul (ι_mem_evenOdd_one Q _) (ι_mem_evenOdd_one Q _))
  have hadB : ad Q S B ∈ evenOdd Q 0 := mem_gammaAdj_iff.mp
    (by rw [gammaAdj_evenOdd_zero hQ, htop]; exact Subgroup.mem_top S) B hB_even
  have hBu : B * u = -(u * B) := by
    calc (ι Q (b i₀) * ι Q (b i₁)) * ι Q (b i₀) = ι Q (b i₀) * (ι Q (b i₁) * ι Q (b i₀)) :=
          mul_assoc _ _ _
      _ = -(u * B) := by
          rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₁ i₀ h01.symm), mul_neg]
  have huB : u * B = Q (b i₀) • ι Q (b i₁) := by
    change ι Q (b i₀) * (ι Q (b i₀) * ι Q (b i₁)) = _
    rw [← mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have heq_ad : (1 - t ^ 2 * Q (b i₀)) • ad Q S B =
      (1 + t ^ 2 * Q (b i₀)) • B + (2 * t * Q (b i₀)) • ι Q (b i₁) := by
    have huuB : u * (u * B) = Q (b i₀) • B := by
      rw [← mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hBuu : (u * B) * u = -(Q (b i₀) • B) := by
      rw [mul_assoc, hBu, mul_neg, huuB]
    calc (1 - t ^ 2 * Q (b i₀)) • ad Q S B
        = (1 - t ^ 2 * Q (b i₀)) •
            ((1 + t • u) * B * ((1 - t ^ 2 * Q (b i₀))⁻¹ • (1 - t • u))) := by rw [ad_apply]; rfl
      _ = (1 + t • u) * B * (1 - t • u) := by
          rw [Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ (by simpa using hd), one_smul]
      _ = B + t • (u * B) - t • (B * u + t • ((u * B) * u)) := by
          rw [add_mul, one_mul, mul_sub, mul_one, Algebra.mul_smul_comm, add_mul,
            Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
      _ = (1 + t ^ 2 * Q (b i₀)) • B + (2 * t * Q (b i₀)) • ι Q (b i₁) := by
          rw [hBu, hBuu, huB]; simp only [smul_add, smul_neg, smul_smul]; module
  have hmem : (2 * t * Q (b i₀)) • ι Q (b i₁) ∈ evenOdd Q 0 ⊓ evenOdd Q 1 :=
    ⟨by have hs := Submodule.smul_mem _ (1 - t ^ 2 * Q (b i₀)) hadB
        rw [heq_ad] at hs
        rw [← add_sub_cancel_left
          ((1 + t ^ 2 * Q (b i₀)) • B) ((2 * t * Q (b i₀)) • ι Q (b i₁))]
        exact Submodule.sub_mem _ hs (Submodule.smul_mem _ _ hB_even),
      Submodule.smul_mem _ _ (ι_mem_evenOdd_one Q _)⟩
  rw [(evenOdd_isCompl Q).inf_eq_bot, Submodule.mem_bot] at hmem
  exact (isUnit_ι_of_ne_zero (haniso i₁)).ne_zero ((smul_eq_zero.mp hmem).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero ht0) (haniso i₀)))

/-- Full stabilizer subgroup chain when `4 ≤ finrank K V` and `finrank K V ≡ 1` or `3 (mod 4)`
over a characteristic-zero field. -/
theorem quatStabilizer_chain_of_four_le_and_mod_four_odd (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 4 ≤ finrank K V)
    (hmod : (finrank K V : ZMod 4) = 1 ∨ (finrank K V : ZMod 4) = 3) :
    (∀ k : ZMod 4, gammaCheck Q (quatSubspace Q k) = qPlusMinus Q) ∧
      qPlusMinus Q < qGroup Q ∧
      (∀ k : ZMod 4, gammaAdj Q (quatSubspace Q k) = qGroup Q) ∧
      qGroup Q = qPrime Q hQ ∧ qGroup Q < ⊤ := by
  have hne0 : (finrank K V : ZMod 4) ≠ 0 := by rcases hmod with h | h <;> rw [h] <;> decide
  have hchk (k : ZMod 4) : gammaCheck Q (quatSubspace Q k) = qPlusMinus Q := by
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · rw [gammaCheck_quatSubspace_zero_of_three_le hQ (by omega), ite_eq_right hne0]
    · exact gammaCheck_quatSubspace_one hQ
    · rw [gammaCheck_quatSubspace_two_of_three_le hQ (by omega), ite_eq_right hne0]
    · exact gammaCheck_quatSubspace_three_of_three_le hQ (by omega)
  exact ⟨hchk, qPlusMinus_lt_qGroup_of_odd hQ (odd_of_mod_four hmod),
    fun k ↦ by rw [gammaAdj_quatSubspace_eq_centerUnits_sup_gammaCheck hQ hn k, hchk k,
                 qGroup_eq_centerUnits_sup_qPlusMinus hQ],
    qGroup_eq_qPrime_of_mod_four_ne_zero hQ hne0,
    lt_of_le_of_lt (qGroup_def Q ▸ inf_le_left) (pGroup_lt_top_of_two_le hQ (by omega))⟩

/-- Full stabilizer subgroup chain when `4 ≤ finrank K V` and `finrank K V ≡ 2 (mod 4)` over a
characteristic-zero field. -/
theorem quatStabilizer_chain_of_four_le_and_mod_four_eq_two (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 4 ≤ finrank K V) (hmod : (finrank K V : ZMod 4) = 2) :
    (∀ k : ZMod 4, gammaCheck Q (quatSubspace Q k) = qPlusMinus Q) ∧
      (∀ k : ZMod 4, gammaAdj Q (quatSubspace Q k) = qPlusMinus Q) ∧
      qGroup Q = qPlusMinus Q ∧ qPrime Q hQ = qPlusMinus Q ∧ qPlusMinus Q < ⊤ := by
  have hne0 : (finrank K V : ZMod 4) ≠ 0 := by rw [hmod]; decide
  have hqg : qGroup Q = qPlusMinus Q :=
    qGroup_eq_qPlusMinus_of_even hQ (even_of_mod_four (Or.inr hmod))
  have hchk (k : ZMod 4) : gammaCheck Q (quatSubspace Q k) = qPlusMinus Q := by
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · rw [gammaCheck_quatSubspace_zero_of_three_le hQ (by omega), ite_eq_right hne0]
    · exact gammaCheck_quatSubspace_one hQ
    · rw [gammaCheck_quatSubspace_two_of_three_le hQ (by omega), ite_eq_right hne0]
    · exact gammaCheck_quatSubspace_three_of_three_le hQ (by omega)
  exact ⟨hchk, fun k ↦ by rw [gammaAdj_quatSubspace_eq_centerUnits_sup_gammaCheck hQ hn k,
      hchk k, ← qGroup_eq_centerUnits_sup_qPlusMinus hQ, hqg],
    hqg, (qPlusMinus_eq_qPrime_of_mod_four_eq_two hQ hmod).symm,
    hqg ▸ lt_of_le_of_lt (qGroup_def Q ▸ inf_le_left) (pGroup_lt_top_of_two_le hQ (by omega))⟩

/-- Full stabilizer subgroup chain when `4 ≤ finrank K V` and `finrank K V ≡ 0 (mod 4)` over a
characteristic-zero field. -/
theorem quatStabilizer_chain_of_four_le_and_mod_four_eq_zero (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 4 ≤ finrank K V) (hmod : (finrank K V : ZMod 4) = 0) :
    gammaCheck Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 3) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 3) = qPlusMinus Q ∧
      qGroup Q = qPlusMinus Q ∧ qPlusMinus Q < qPrime Q hQ ∧
      gammaCheck Q (quatSubspace Q 0) = qPrime Q hQ ∧
      gammaCheck Q (quatSubspace Q 2) = qPrime Q hQ ∧
      gammaAdj Q (quatSubspace Q 0) = qPrime Q hQ ∧
      gammaAdj Q (quatSubspace Q 2) = qPrime Q hQ ∧ qPrime Q hQ < ⊤ := by
  have heven := even_of_mod_four (Or.inl hmod)
  have hqg : qGroup Q = qPlusMinus Q := qGroup_eq_qPlusMinus_of_even hQ heven
  have hg0 : gammaCheck Q (quatSubspace Q 0) = qPrime Q hQ := by
    rw [gammaCheck_quatSubspace_zero_of_three_le hQ (by omega), ite_eq_left hmod]
  have hg2 : gammaCheck Q (quatSubspace Q 2) = qPrime Q hQ := by
    rw [gammaCheck_quatSubspace_two_of_three_le hQ (by omega), ite_eq_left hmod]
  have hce : centerUnits Q ≤ qPrime Q hQ :=
    le_trans (centerUnits_eq_scalarUnits_of_even hQ heven ▸ scalarUnits_le_qPlusMinus)
      (qPlusMinus_le_qPrime hQ)
  exact ⟨gammaCheck_quatSubspace_one hQ, gammaCheck_quatSubspace_three_of_three_le hQ (by omega),
    by rw [gammaAdj_quatSubspace_eq_centerUnits_sup_gammaCheck hQ hn 1,
         gammaCheck_quatSubspace_one hQ, ← qGroup_eq_centerUnits_sup_qPlusMinus hQ, hqg],
    by rw [gammaAdj_quatSubspace_eq_centerUnits_sup_gammaCheck hQ hn 3,
         gammaCheck_quatSubspace_three_of_three_le hQ (by omega),
         ← qGroup_eq_centerUnits_sup_qPlusMinus hQ, hqg],
    hqg, lt_of_le_of_ne (qPlusMinus_le_qPrime hQ)
      (qPlusMinus_ne_qPrime_of_mod_four_eq_zero hQ hn hmod), hg0, hg2,
    by rw [gammaAdj_quatSubspace_eq_centerUnits_sup_gammaCheck hQ hn 0, hg0, sup_eq_right.mpr hce],
    by rw [gammaAdj_quatSubspace_eq_centerUnits_sup_gammaCheck hQ hn 2, hg2, sup_eq_right.mpr hce],
    lt_of_le_of_lt (fun _ h ↦ (mem_qPrime_iff hQ).mp h |>.1)
      (pGroup_lt_top_of_two_le hQ (by omega))⟩

/-- Full stabilizer subgroup chain in dimension `1` over a characteristic-zero field. -/
theorem quatStabilizer_chain_of_finrank_eq_one (hQ : Q.Nondegenerate) [CharZero K]
    (hn : finrank K V = 1) :
    gammaCheck Q (quatSubspace Q 0) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1) = qPlusMinus Q ∧ qPlusMinus Q < ⊤ ∧
      (∀ k : ZMod 4, gammaAdj Q (quatSubspace Q k) = ⊤) ∧
      gammaCheck Q (quatSubspace Q 2) = ⊤ ∧ gammaCheck Q (quatSubspace Q 3) = ⊤ ∧
      qGroup Q = ⊤ ∧ qPrime Q hQ = ⊤ := by
  obtain ⟨hg0, hg1, hqp, hne, hg2, hg3⟩ :=
    gammaCheck_quatSubspace_of_finrank_one_or_two hQ (Or.inl hn)
  have hcent_top : centerUnits Q = ⊤ := eq_top_iff.mpr fun T _ ↦ mem_centerUnits_iff.mpr (by
    rw [← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ (hn ▸ by decide),
      ← sum_gradeProj_eq_self Q T.val, hn, show Finset.range 2 = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    exact mem_gradePair_iff.mpr
      (Submodule.add_mem_sup (gradeProj_mem Q 0 _) (gradeProj_mem Q 1 _)))
  have hqg_top : qGroup Q = ⊤ := by
    rw [qGroup_eq_centerUnits_sup_qPlusMinus hQ, hcent_top, top_sup_eq]
  exact ⟨hg0, hg1, lt_top_iff_ne_top.mpr (hqp ▸ hne),
    fun _ ↦ eq_top_iff.mpr (hcent_top ▸ centerUnits_le_gammaAdj _), hg2, hg3, hqg_top,
    (qGroup_eq_qPrime_of_mod_four_ne_zero hQ (by rw [hn]; decide)).symm.trans hqg_top⟩

/-- Full stabilizer subgroup chain in dimension `2` over a characteristic-zero field. -/
theorem quatStabilizer_chain_of_finrank_eq_two (hQ : Q.Nondegenerate) [CharZero K]
    (hn : finrank K V = 2) :
    gammaCheck Q (quatSubspace Q 0) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 2) = qPlusMinus Q ∧
      qGroup Q = qPlusMinus Q ∧ qPrime Q hQ = qPlusMinus Q ∧ qPlusMinus Q < ⊤ ∧
      gammaCheck Q (quatSubspace Q 2) = ⊤ ∧ gammaAdj Q (quatSubspace Q 0) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 3) = ⊤ ∧ gammaCheck Q (quatSubspace Q 3) = ⊤ := by
  obtain ⟨hg0, hg1, hqp, hne, hg2, hg3⟩ :=
    gammaCheck_quatSubspace_of_finrank_one_or_two hQ (Or.inr hn)
  have heven : Even (finrank K V) := hn ▸ by decide
  have hqg : qGroup Q = qPlusMinus Q := qGroup_eq_qPlusMinus_of_even hQ heven
  have hq2 : quatSubspace Q 2 = gradeSubmodule Q 2 :=
    quatSubspace_eq_gradeSubmodule_of_unique rfl fun j hj hk ↦ by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · rfl
  exact ⟨hg0, hg1,
    by rw [gammaAdj_eq_centerUnits_sup_gammaCheck_of_le
         (gammaAdj_quatSubspace_one_or_two_le_pGroup hQ (Or.inl rfl))
         (hg1 ▸ qPlusMinus_le_pPlusMinus Q), hg1, ← qGroup_eq_centerUnits_sup_qPlusMinus hQ, hqg],
    by rw [hq2, ← hn, gammaAdj_gradeSubmodule_top_of_even hQ heven, hqp],
    hqg, (qPlusMinus_eq_qPrime_of_mod_four_eq_two hQ (by rw [hn]; rfl)).symm,
    lt_top_iff_ne_top.mpr (hqp ▸ hne), hg2,
    by rw [quatSubspace_zero_of_finrank_le_three (by omega), gammaAdj_gradeSubmodule_zero Q],
    by rw [quatSubspace_three_of_finrank_le_two (by omega), eq_top_iff]; intro T _
       exact mem_gammaAdj_iff.mpr fun u hu ↦ by rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero],
    hg3⟩

/-- Full stabilizer subgroup chain in dimension `3` over a characteristic-zero field. -/
theorem quatStabilizer_chain_of_finrank_eq_three (hQ : Q.Nondegenerate) [CharZero K]
    (hn : finrank K V = 3) :
    (∀ k : ZMod 4, gammaCheck Q (quatSubspace Q k) = qPlusMinus Q) ∧
      qPlusMinus Q < qGroup Q ∧ gammaAdj Q (quatSubspace Q 1) = qGroup Q ∧
      gammaAdj Q (quatSubspace Q 2) = qGroup Q ∧ qPrime Q hQ = qGroup Q ∧ qGroup Q < ⊤ ∧
      gammaAdj Q (quatSubspace Q 0) = ⊤ ∧ gammaAdj Q (quatSubspace Q 3) = ⊤ := by
  have hodd : Odd (finrank K V) := hn ▸ by decide
  have hne0 : (finrank K V : ZMod 4) ≠ 0 := by rw [hn]; decide
  have hchk (k : ZMod 4) : gammaCheck Q (quatSubspace Q k) = qPlusMinus Q := by
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · rw [gammaCheck_quatSubspace_zero_of_three_le hQ (by omega), ite_eq_right hne0]
    · exact gammaCheck_quatSubspace_one hQ
    · rw [gammaCheck_quatSubspace_two_of_three_le hQ (by omega), ite_eq_right hne0]
    · exact gammaCheck_quatSubspace_three_of_three_le hQ (by omega)
  exact ⟨hchk, qPlusMinus_lt_qGroup_of_odd hQ hodd,
    by rw [gammaAdj_eq_centerUnits_sup_gammaCheck_of_le
         (gammaAdj_quatSubspace_one_or_two_le_pGroup hQ (Or.inl rfl))
         (gammaCheck_quatSubspace_le_pPlusMinus hQ (by omega) 1), hchk 1,
         qGroup_eq_centerUnits_sup_qPlusMinus hQ],
    by rw [gammaAdj_eq_centerUnits_sup_gammaCheck_of_le
         (gammaAdj_quatSubspace_one_or_two_le_pGroup hQ (Or.inr rfl))
         (gammaCheck_quatSubspace_le_pPlusMinus hQ (by omega) 2), hchk 2,
         qGroup_eq_centerUnits_sup_qPlusMinus hQ],
    (qGroup_eq_qPrime_of_mod_four_ne_zero hQ hne0).symm,
    lt_of_le_of_lt (qGroup_def Q ▸ inf_le_left) (pGroup_lt_top_of_two_le hQ (by omega)),
    by rw [quatSubspace_zero_of_finrank_le_three (by omega), gammaAdj_gradeSubmodule_zero Q],
    by rw [quatSubspace_three_of_finrank_eq_three hn, ← hn,
         gammaAdj_gradeSubmodule_top_of_odd hQ hodd]⟩

end StabilizerChains

end Papers.arxiv_2205_06045
