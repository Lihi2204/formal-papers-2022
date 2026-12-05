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

public import Papers.arxiv_2205_06045.QuaternionStabilizers

import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Twisted-Adjoint Stabilizers `Γ̌(C^{\overline{k}})` of Quaternion-Type Subspaces

This module formalizes Theorem 5.3 of `arXiv:2205.06045`, determining the twisted-adjoint
stabilizer subgroups `Γ̌(C^{\overline{k}})` (`k : ZMod 4`) in all dimensions `n ≥ 1`, their
intersection `⋂ k, Γ̌(C^{\overline{k}}) = Γ̌(C^{\overline{1}}) = Q^±`, and the strictness
`Q^± ≠ Q'` for `n ≡ 0 (mod 4)` (`n ≥ 4`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06045.qPlusMinus_le_gammaCheck_quatSubspace` and
  `qPrime_le_gammaCheck_quatSubspace_zero_and_two`.
* `Papers.arxiv_2205_06045.gammaCheck_quatSubspace_one`,
  `gammaCheck_quatSubspace_three_of_three_le`,
  `gammaCheck_quatSubspace_two_of_three_le`, and
  `gammaCheck_quatSubspace_zero_of_three_le`.
* `Papers.arxiv_2205_06045.qPlusMinus_ne_qPrime_of_mod_four_eq_zero`,
  `gammaCheck_quatSubspace_of_finrank_one_or_two`,
  `gammaCheck_quatSubspace_one_le`, `iInf_gammaCheck_quatSubspace`, and
  `mem_qPlusMinus_iff_forall_quatSubspace`.

## Source correspondence

Corresponds to Theorem 5.3 (`\label{maintheoremQ*}`, `L809–938`) in Section 5 of
`arXiv:2205.06045` (`wileyNJD-Doc.tex`).
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module TauCeti
open scoped symmDiff

section Helpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def reverseUnit' {Q : QuadraticForm K V} (T : (CliffordAlgebra Q)ˣ) :
    (CliffordAlgebra Q)ˣ :=
  ⟨reverse T.val, reverse T⁻¹.val, by rw [← reverse.map_mul, Units.inv_mul, reverse.map_one],
    by rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]⟩

private lemma involute_reverse_eq' {Q : QuadraticForm K V} (x : CliffordAlgebra Q) :
    involute (reverse x) = reverse (involute x) := (star_def' x).symm.trans (star_def x)

private lemma star_involute_eq' {Q : QuadraticForm K V} (x : CliffordAlgebra Q) :
    star (involute x) = reverse x := by rw [star_def, involute_involute]

private lemma exists_scalar_quad_ne_zero' [CharZero K] {a b : K} (ha : a ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ a - t ^ 2 * b ≠ 0 := by
  by_cases h1 : a - 1 ^ 2 * b ≠ 0
  · exact ⟨1, one_ne_zero, h1⟩
  · push Not at h1; refine ⟨2, two_ne_zero, fun h2 ↦ ha ?_⟩
    have hb0 : b = 0 := (mul_eq_zero.mp (show (3 : K) * b = 0 by linear_combination h1 - h2)
      ).resolve_left (by norm_num)
    linear_combination h1 + hb0

private def commQuadUnit' {Q : QuadraticForm K V} {u w : CliffordAlgebra Q} {s₁ s₂ : K}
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

private lemma zmod4_cases' : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

private lemma even_of_mod_four' {n : ℕ} (h : (n : ZMod 4) = 0 ∨ (n : ZMod 4) = 2) : Even n := by
  rw [Nat.even_iff]; rcases h with h0 | h2
  · have := congrArg ZMod.val h0; rw [ZMod.val_natCast, ZMod.val_zero] at this; omega
  · have := congrArg ZMod.val h2
    rw [ZMod.val_natCast, show (2 : ZMod 4).val = 2 from rfl] at this; omega

private lemma odd_of_mod_four' {n : ℕ} (h : (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3) : Odd n := by
  rw [Nat.odd_iff]; rcases h with h1 | h3
  · have := congrArg ZMod.val h1
    rw [ZMod.val_natCast, show (1 : ZMod 4).val = 1 from rfl] at this; omega
  · have := congrArg ZMod.val h3
    rw [ZMod.val_natCast, show (3 : ZMod 4).val = 3 from rfl] at this; omega

section WithInvTwoFiniteDim

variable [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [FiniteDimensional K V] in
private lemma gradeProj_eq_zero_of_quatSubspace' {j : ℕ} {k : ZMod 4} (hjk : (j : ZMod 4) ≠ k)
    {x : CliffordAlgebra Q} (hx : x ∈ quatSubspace Q k) : gradeProj Q j x = 0 := by
  have h1 : gradeProj Q j x ∈ quatSubspace Q (j : ZMod 4) :=
    gradeSubmodule_le_quatSubspace Q j (gradeProj_mem Q j x)
  have h2 : gradeProj Q j x ∈ quatSubspace Q k := by
    rw [mem_quatSubspace_iff, involute_gradeProj, ← gradeProj_involute, reverse_gradeProj,
      ← gradeProj_reverse, (mem_quatSubspace_iff.mp hx).1, (mem_quatSubspace_iff.mp hx).2,
      map_smul, map_smul]; exact ⟨rfl, rfl⟩
  have hbot : gradeProj Q j x ∈ quatSubspace Q (j : ZMod 4) ⊓ quatSubspace Q k := ⟨h1, h2⟩
  rwa [quatSubspace_inf_eq_bot Q hjk, Submodule.mem_bot] at hbot

private lemma quatSubspace_eq_bot_of_forall_ne' {k : ZMod 4}
    (h : ∀ j ≤ finrank K V, (j : ZMod 4) ≠ k) : quatSubspace Q k = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot, ← sum_gradeProj_eq_self Q x]
  exact Finset.sum_eq_zero fun j hj ↦
    gradeProj_eq_zero_of_quatSubspace' (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hx

private lemma quatSubspace_eq_gradeSubmodule_of_unique' {k : ZMod 4} {m : ℕ}
    (hmk : (m : ZMod 4) = k) (hu : ∀ j ≤ finrank K V, (j : ZMod 4) = k → j = m) :
    quatSubspace Q k = gradeSubmodule Q m := by
  refine le_antisymm (fun x hx ↦ ?_) (hmk ▸ gradeSubmodule_le_quatSubspace Q m)
  rw [← sum_gradeProj_eq_self Q x]; refine Submodule.sum_mem _ fun j hj ↦ ?_
  by_cases hjk : (j : ZMod 4) = k
  · rw [hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk]; exact gradeProj_mem Q m x
  · rw [gradeProj_eq_zero_of_quatSubspace' hjk hx]; exact Submodule.zero_mem _

private lemma quatSubspace_zero_of_finrank_le_three' (hn : finrank K V ≤ 3) :
    quatSubspace Q 0 = gradeSubmodule Q 0 :=
  quatSubspace_eq_gradeSubmodule_of_unique' rfl fun j hj hk ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rfl
    all_goals exact absurd hk (by decide)

private lemma quatSubspace_zero_of_finrank_eq_four' (hn : finrank K V = 4) :
    quatSubspace Q 0 = gradePair Q 0 4 := by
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
    rw [gradeProj_eq_zero_of_quatSubspace' hjk hx]; exact Submodule.zero_mem _

private lemma quatSubspace_three_of_finrank_le_two' (hn : finrank K V ≤ 2) :
    quatSubspace Q 3 = ⊥ :=
  quatSubspace_eq_bot_of_forall_ne' fun j hj ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide

private lemma quatSubspace_three_of_finrank_eq_three' (hn : finrank K V = 3) :
    quatSubspace Q 3 = gradeSubmodule Q 3 :=
  quatSubspace_eq_gradeSubmodule_of_unique' rfl fun j hj hk ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · rfl

private lemma exists_volume_sq' (hQ : Q.Nondegenerate) :
    ∃ ω : CliffordAlgebra Q, ω ∈ gradeSubmodule Q (finrank K V) ∧
      gradeSubmodule Q (finrank K V) = K ∙ ω ∧ IsUnit ω ∧
      ∃ s : K, s ≠ 0 ∧ ω * ω = algebraMap K (CliffordAlgebra Q) s := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hunit : IsUnit ω := isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit
  have hspan : gradeSubmodule Q (finrank K V) = K ∙ ω := by
    rw [gradeSubmodule_eq_span_basis Q b (finrank K V)]; congr 1; ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨s, hs⟩, h⟩ ↦ h ▸ congrArg (basis Q b)
      (Finset.eq_univ_of_card s (by simpa using hs)), fun h ↦ ⟨⟨Finset.univ, by simp⟩, h.symm⟩⟩
  obtain ⟨s, hsq⟩ : ∃ s : K, ω * ω = algebraMap K (CliffordAlgebra Q) s := ⟨_, by
    rw [show ω = basis Q b Finset.univ from rfl, basis_mul_basis hb, symmDiff_self,
      Finset.bot_eq_empty, basis_empty, Algebra.algebraMap_eq_smul_one]⟩
  exact ⟨ω, by simpa [ω] using basis_mem_gradeSubmodule Q b Finset.univ, hspan, hunit,
    s, fun h0 ↦ (hunit.mul hunit).ne_zero (by rw [hsq, h0, map_zero]), hsq⟩

end WithInvTwoFiniteDim

end Helpers

/-! ### Twisted-adjoint stabilizers `Γ̌(C^{\overline{k}})` of quaternion-type subspaces -/

section TwistedStabilizers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [FiniteDimensional K V] in
private lemma involute_twistedAd_of_mem_pPlusMinus {T : (CliffordAlgebra Q)ˣ}
    (hT : T ∈ pPlusMinus Q) (U : CliffordAlgebra Q) :
    involute (twistedAd Q T U) = twistedAd Q T (involute U) := by
  rw [twistedAd_apply, twistedAd_apply, map_mul, map_mul, involute_involute]
  rcases mem_pPlusMinus_iff_involute.mp hT with he | ho
  · have hi : involute T⁻¹.val = T⁻¹.val := by
      calc involute T⁻¹.val = (involute T⁻¹.val * involute T.val) * T⁻¹.val := by
            rw [he, mul_assoc, Units.mul_inv, mul_one]
        _ = T⁻¹.val := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
    rw [he, hi]
  · have hi : involute T⁻¹.val = -T⁻¹.val := by
      calc involute T⁻¹.val = -(involute T⁻¹.val * involute T.val) * T⁻¹.val := by
            rw [ho, mul_neg, neg_neg, mul_assoc, Units.mul_inv, mul_one]
        _ = -T⁻¹.val := by rw [← map_mul, Units.inv_mul, map_one, neg_one_mul]
    rw [ho, hi, mul_neg, neg_mul, neg_mul]

omit [Invertible (2 : K)] [FiniteDimensional K V] in
private lemma reverse_inv_mul_reverse_eq_of_comm {T : (CliffordAlgebra Q)ˣ}
    {W : CliffordAlgebra Q} (hcomm : (reverse T.val * T.val) * W = W * (reverse T.val * T.val)) :
    reverse T⁻¹.val * W * reverse T.val = T.val * W * T⁻¹.val :=
  (Units.mul_right_inj (reverseUnit' T)).mp (by
    change reverse T.val * (reverse T⁻¹.val * W * reverse T.val) =
      reverse T.val * (T.val * W * T⁻¹.val)
    calc reverse T.val * (reverse T⁻¹.val * W * reverse T.val)
        = (reverse T.val * reverse T⁻¹.val) * W * reverse T.val := by simp only [mul_assoc]
      _ = W * (reverse T.val * T.val) * T⁻¹.val := by
          rw [← reverse.map_mul, Units.inv_mul, reverse.map_one, one_mul]
          simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = reverse T.val * (T.val * W * T⁻¹.val) := by rw [← hcomm]; simp only [mul_assoc])

/-- Inclusion `Q^± ≤ Γ̌(C^{\overline{k}})` for every `k : ZMod 4`. -/
theorem qPlusMinus_le_gammaCheck_quatSubspace (Q : QuadraticForm K V) (k : ZMod 4) :
    qPlusMinus Q ≤ gammaCheck Q (quatSubspace Q k) := fun T hT ↦
  mem_gammaCheck_iff.mpr fun U hU ↦ by
    obtain ⟨hp, ha⟩ := mem_qPlusMinus_iff.mp hT
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_aPlusMinus_iff.mp ha)
    have hcomm : (reverse T.val * T.val) * reverse U = reverse U * (reverse T.val * T.val) := by
      rw [← hr, Algebra.commutes]
    have hrev_ad : reverse (twistedAd Q T U) = twistedAd Q T (reverse U) := by
      rw [twistedAd_apply, twistedAd_apply, reverse.map_mul, reverse.map_mul]
      rcases mem_pPlusMinus_iff_involute.mp hp with he | ho
      · rw [he, ← mul_assoc, reverse_inv_mul_reverse_eq_of_comm hcomm]
      · rw [ho, map_neg, mul_neg, mul_neg, neg_mul, neg_mul, neg_inj, ← mul_assoc,
          reverse_inv_mul_reverse_eq_of_comm hcomm]
    rw [mem_quatSubspace_iff, involute_twistedAd_of_mem_pPlusMinus hp U, hrev_ad,
      (mem_quatSubspace_iff.mp hU).1, (mem_quatSubspace_iff.mp hU).2, map_smul, map_smul]
    exact ⟨rfl, rfl⟩

/-- When `finrank K V ≡ 0 (mod 4)`, `Q' ≤ Γ̌(C^{\overline{0}})` and `Q' ≤ Γ̌(C^{\overline{2}})`. -/
theorem qPrime_le_gammaCheck_quatSubspace_zero_and_two (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) = 0) :
    qPrime Q hQ ≤ gammaCheck Q (quatSubspace Q 0) ∧
      qPrime Q hQ ≤ gammaCheck Q (quatSubspace Q 2) := by
  have hev := even_of_mod_four' (Or.inl hmod)
  have hle {k : ZMod 4} (hk : k = 0 ∨ k = 2) : qPrime Q hQ ≤ gammaCheck Q (quatSubspace Q k) :=
    fun T hT ↦ mem_gammaCheck_iff.mpr fun U hU ↦ by
      have hp := qPrime_le_pPlusMinus_of_even hQ hev hT
      have hW : reverse T.val * T.val ∈ (gradePair Q 0 (finrank K V) : Set _) :=
        (mem_qPrime_iff hQ).mp hT |>.2
      rw [← centralizer_evenOdd_zero hQ] at hW
      have hre : reverse U ∈ evenOdd Q 0 := by
        rw [← involute_eq_self_iff, involute_reverse_eq']
        exact hk.elim (fun h0 ↦ by subst h0; rw [(mem_quatSubspace_zero_iff.mp hU).1])
          (fun h2 ↦ by subst h2; rw [(mem_quatSubspace_two_iff.mp hU).1])
      have hrev_ad : reverse (twistedAd Q T U) = twistedAd Q T (reverse U) := by
        rw [twistedAd_apply, twistedAd_apply, reverse.map_mul, reverse.map_mul]
        rcases mem_pPlusMinus_iff_involute.mp hp with he | ho
        · rw [he, ← mul_assoc, reverse_inv_mul_reverse_eq_of_comm (hW (reverse U) hre)]
        · rw [ho, map_neg, mul_neg, mul_neg, neg_mul, neg_mul, neg_inj, ← mul_assoc,
            reverse_inv_mul_reverse_eq_of_comm (hW (reverse U) hre)]
      rw [mem_quatSubspace_iff, involute_twistedAd_of_mem_pPlusMinus hp U, hrev_ad,
        (mem_quatSubspace_iff.mp hU).1, (mem_quatSubspace_iff.mp hU).2, map_smul, map_smul]
      exact ⟨rfl, rfl⟩
  exact ⟨hle (Or.inl rfl), hle (Or.inr rfl)⟩

omit [Invertible (2 : K)] in
private lemma twisted_norm_comm_of_mem_gammaCheck_quatSubspace {k : ZMod 4}
    {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ gammaCheck Q (quatSubspace Q k))
    {U : CliffordAlgebra Q} (hU : U ∈ quatSubspace Q k) :
    involute (reverse T.val * T.val) * U = U * (reverse T.val * T.val) ∧
      involute (star T.val * T.val) * U = U * (star T.val * T.val) := by
  have hTU := mem_gammaCheck_iff.mp hT U hU
  have hrev_pair : reverse T⁻¹.val * U * star T.val = involute T.val * U * T⁻¹.val := by
    have h1 := (mem_quatSubspace_iff.mp hTU).2
    rw [twistedAd_apply, reverse.map_mul, reverse.map_mul, (mem_quatSubspace_iff.mp hU).2,
      ← star_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_assoc] at h1
    exact (IsUnit.pow (k.val.choose 2) isUnit_one.neg).smul_left_cancel.mp h1
  have hstar_pair : star T⁻¹.val * U * reverse T.val = involute T.val * U * T⁻¹.val := by
    have hstar_eq (x : CliffordAlgebra Q) (hx : x ∈ quatSubspace Q k) :
        star x = ((-1 : K) ^ k.val * (-1 : K) ^ (k.val.choose 2)) • x := by
      rw [star_def, (mem_quatSubspace_iff.mp hx).1, map_smul,
        (mem_quatSubspace_iff.mp hx).2, smul_smul]
    have h1 := hstar_eq _ hTU
    rw [twistedAd_apply, star_mul, star_mul, hstar_eq U hU, star_involute_eq',
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_assoc] at h1
    exact ((IsUnit.pow _ isUnit_one.neg).mul (IsUnit.pow _ isUnit_one.neg)).smul_left_cancel.mp h1
  refine ⟨?_, ?_⟩
  · calc involute (reverse T.val * T.val) * U
        = star T.val * (involute T.val * U) := by
          rw [map_mul, ← star_def', mul_assoc]
      _ = star T.val * (involute T.val * U * (T⁻¹.val * T.val)) := by
          rw [Units.inv_mul, mul_one]
      _ = star T.val * (involute T.val * U * T⁻¹.val) * T.val := by
          simp only [mul_assoc]
      _ = (star T.val * star T⁻¹.val) * U * (reverse T.val * T.val) := by
          rw [← hstar_pair]; simp only [mul_assoc]
      _ = U * (reverse T.val * T.val) := by
          rw [← star_mul, Units.inv_mul, star_one, one_mul]
  · calc involute (star T.val * T.val) * U
        = reverse T.val * (involute T.val * U) := by
          rw [map_mul, star_def', involute_involute, mul_assoc]
      _ = reverse T.val * (involute T.val * U * (T⁻¹.val * T.val)) := by
          rw [Units.inv_mul, mul_one]
      _ = reverse T.val * (involute T.val * U * T⁻¹.val) * T.val := by
          simp only [mul_assoc]
      _ = (reverse T.val * reverse T⁻¹.val) * U * (star T.val * T.val) := by
          rw [← hrev_pair]; simp only [mul_assoc]
      _ = U * (star T.val * T.val) := by
          rw [← reverse.map_mul, Units.inv_mul, reverse.map_one, one_mul]

omit [FiniteDimensional K V] in
private lemma quatSubspace_subset_even_or_odd (k : ZMod 4) :
    ∀ U ∈ (quatSubspace Q k : Set (CliffordAlgebra Q)), U ∈ evenOdd Q 0 ∨ U ∈ evenOdd Q 1 := by
  intro U hU; rcases zmod4_cases' k with rfl | rfl | rfl | rfl
  · exact Or.inl (involute_eq_self_iff.mp (mem_quatSubspace_zero_iff.mp hU).1)
  · exact Or.inr (involute_eq_neg_iff.mp (mem_quatSubspace_one_iff.mp hU).1)
  · exact Or.inl (involute_eq_self_iff.mp (mem_quatSubspace_two_iff.mp hU).1)
  · exact Or.inr (involute_eq_neg_iff.mp (mem_quatSubspace_three_iff.mp hU).1)

omit [Invertible (2 : K)] [FiniteDimensional K V] in
private lemma ortho_bivector_mem_quatSubspace_two {v₁ v₂ : V} (h12 : Q.IsOrtho v₁ v₂) :
    ι Q v₁ * ι Q v₂ ∈ quatSubspace Q 2 := by
  rw [mem_quatSubspace_two_iff, map_mul, involute_ι, involute_ι, neg_mul_neg,
    reverse.map_mul, reverse_ι, reverse_ι]
  exact ⟨rfl, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h12.symm⟩

omit [Invertible (2 : K)] [FiniteDimensional K V] in
private lemma ortho_trivector_mem_quatSubspace_three {v₁ v₂ v₃ : V}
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

omit [Invertible (2 : K)] [FiniteDimensional K V] in
private lemma ortho_quadvector_mem_quatSubspace_zero {v₁ v₂ v₃ v₄ : V}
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

omit [Invertible (2 : K)] [FiniteDimensional K V] in
private lemma exists_list_quatSubspace_three_prod_eq_ι {n : ℕ} {b : Basis (Fin n) K V}
    (hortho : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (haniso : ∀ i, Q (b i) ≠ 0)
    (hn : 4 ≤ n) (i : Fin n) :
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

omit [Invertible (2 : K)] [FiniteDimensional K V] in
private lemma exists_list_quatSubspace_zero_prod_eq_bivector {n : ℕ} {b : Basis (Fin n) K V}
    (hortho : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (haniso : ∀ i, Q (b i) ≠ 0)
    (hn : 5 ≤ n) {i j : Fin n} (hij : i ≠ j) :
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

/-- The stabilizer `Γ̌(C^{\overline{1}})` equals `qPlusMinus Q`. -/
theorem gammaCheck_quatSubspace_one (hQ : Q.Nondegenerate) :
    gammaCheck Q (quatSubspace Q 1) = qPlusMinus Q := by
  refine le_antisymm (fun T hT ↦ ?_) (qPlusMinus_le_gammaCheck_quatSubspace Q 1)
  rw [qPlusMinus_eq_aPlusMinus_inf_bPlusMinus, Subgroup.mem_inf, mem_aPlusMinus_iff,
    mem_bPlusMinus_iff, ← gradeSubmodule_zero Q, ← mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ,
    ← mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ]
  have hι (v : V) : ι Q v ∈ quatSubspace Q 1 :=
    gradeSubmodule_le_quatSubspace Q 1 (gradeSubmodule_one Q ▸ LinearMap.mem_range_self (ι Q) v)
  exact ⟨fun v ↦ (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT (hι v)).1,
    fun v ↦ (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT (hι v)).2⟩

/-- For `3 ≤ finrank K V`, the stabilizer `Γ̌(C^{\overline{3}})` equals `qPlusMinus Q`. -/
theorem gammaCheck_quatSubspace_three_of_three_le (hQ : Q.Nondegenerate)
    (hn : 3 ≤ finrank K V) : gammaCheck Q (quatSubspace Q 3) = qPlusMinus Q := by
  rcases eq_or_lt_of_le hn with h3 | h4
  · rw [quatSubspace_three_of_finrank_eq_three' h3.symm, h3,
      gammaCheck_gradeSubmodule_top_of_odd hQ (h3.symm ▸ by decide),
      qPlusMinus_eq_pPlusMinus_of_finrank_le_three (by omega)]
  · refine le_antisymm (fun T hT ↦ ?_) (qPlusMinus_le_gammaCheck_quatSubspace Q 3)
    obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
    have hcomm_ι (X : CliffordAlgebra Q)
        (hX : ∀ U ∈ (quatSubspace Q 3 : Set _), involute X * U = U * X) :
        X ∈ gradeSubmodule Q 0 := by
      rw [← mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ]; intro v
      have hlin : (LinearMap.mulLeft K (involute X) - LinearMap.mulRight K X) ∘ₗ ι Q = 0 :=
        b.ext fun i ↦ sub_eq_zero.mpr (by
          obtain ⟨l, hlen, hl, hprod⟩ :=
            exists_list_quatSubspace_three_prod_eq_ι hortho haniso h4 i
          rw [← hprod]
          exact involute_mul_list_prod_eq (quatSubspace_subset_even_or_odd 3) hX hl
            ⟨1, by omega⟩)
      exact sub_eq_zero.mp (LinearMap.congr_fun hlin v)
    rw [qPlusMinus_eq_aPlusMinus_inf_bPlusMinus, Subgroup.mem_inf, mem_aPlusMinus_iff,
      mem_bPlusMinus_iff, ← gradeSubmodule_zero Q]
    exact ⟨hcomm_ι _ fun U hU ↦ (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT hU).1,
      hcomm_ι _ fun U hU ↦ (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT hU).2⟩

omit [Invertible (2 : K)] [FiniteDimensional K V] in
private lemma comm_evenOdd_zero_of_comm_ortho_bivectors {I : Type*}
    {b : Basis I K V} {X : CliffordAlgebra Q}
    (hbiv : ∀ i j, i ≠ j → X * (ι Q (b i) * ι Q (b j)) = (ι Q (b i) * ι Q (b j)) * X) :
    ∀ Y ∈ evenOdd Q 0, X * Y = Y * X := by
  have hbiv_all (v₁ v₂ : V) : X * (ι Q v₁ * ι Q v₂) = (ι Q v₁ * ι Q v₂) * X := by
    let g : V →ₗ[K] V →ₗ[K] CliffordAlgebra Q :=
      { toFun := fun x ↦ (LinearMap.mulLeft K X - LinearMap.mulRight K X) ∘ₗ
          LinearMap.mulLeft K (ι Q x) ∘ₗ ι Q
        map_add' := fun x y ↦ by ext z; simp [add_mul, mul_add]; abel
        map_smul' := fun r x ↦ by
          ext z; simp [Algebra.smul_mul_assoc, smul_sub] }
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

private lemma mem_qPrime_or_qPlusMinus_of_even_centralizer (hQ : Q.Nondegenerate)
    {T : (CliffordAlgebra Q)ˣ}
    (h1 : involute (reverse T.val * T.val) = reverse T.val * T.val)
    (h2 : involute (star T.val * T.val) = star T.val * T.val)
    (hc1 : ∀ Y ∈ evenOdd Q 0, (reverse T.val * T.val) * Y = Y * (reverse T.val * T.val))
    (hc2 : ∀ Y ∈ evenOdd Q 0, (star T.val * T.val) * Y = Y * (star T.val * T.val)) :
    T ∈ (if (finrank K V : ZMod 4) = 0 then qPrime Q hQ else qPlusMinus Q) := by
  have hp1 : T ∈ aPrimeSet Q := mem_aPrimeSet_iff.mpr (SetLike.mem_coe.mp (by
    rwa [← centralizer_evenOdd_zero hQ]))
  have hp2 : T ∈ bPrimeSet Q := mem_bPrimeSet_iff.mpr (SetLike.mem_coe.mp (by
    rwa [← centralizer_evenOdd_zero hQ]))
  have hqp : T ∈ qPrime Q hQ := (mem_qPrime_iff_mem_aPrimeSet_and_bPrimeSet hQ).mpr ⟨hp1, hp2⟩
  split_ifs with hmod
  · exact hqp
  · have hodd_case (ho : Odd (finrank K V)) : T ∈ qPlusMinus Q := by
      have ht1 : reverse T.val * T.val ∈ (gradeSubmodule Q 0 : Set _) := by
        rw [← twistedCentralizer_evenOdd_zero_of_odd hQ ho]; intro Y hY; rw [h1]; exact hc1 Y hY
      have ht2 : star T.val * T.val ∈ (gradeSubmodule Q 0 : Set _) := by
        rw [← twistedCentralizer_evenOdd_zero_of_odd hQ ho]; intro Y hY; rw [h2]; exact hc2 Y hY
      rw [qPlusMinus_eq_aPlusMinus_inf_bPlusMinus]
      exact ⟨mem_aPlusMinus_iff.mpr (gradeSubmodule_zero Q ▸ ht1),
        mem_bPlusMinus_iff.mpr (gradeSubmodule_zero Q ▸ ht2)⟩
    rcases zmod4_cases' (finrank K V : ZMod 4) with h0 | hmod1 | hmod2 | hmod3
    · exact absurd h0 hmod
    · exact hodd_case (odd_of_mod_four' (Or.inl hmod1))
    · rwa [qPlusMinus_eq_qPrime_of_mod_four_eq_two hQ hmod2]
    · exact hodd_case (odd_of_mod_four' (Or.inr hmod3))

/-- For `3 ≤ finrank K V`, `Γ̌(C^{\overline{2}})` equals `qPrime Q hQ` when
`(finrank K V : ZMod 4) = 0`, and `qPlusMinus Q` otherwise. -/
theorem gammaCheck_quatSubspace_two_of_three_le (hQ : Q.Nondegenerate)
    (hn : 3 ≤ finrank K V) :
    gammaCheck Q (quatSubspace Q 2) =
      if (finrank K V : ZMod 4) = 0 then qPrime Q hQ else qPlusMinus Q := by
  refine le_antisymm (fun T hT ↦ ?_) ?_
  · obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
    let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
    let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
    let i₂ : Fin (finrank K V) := ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
    have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
    have h20 : i₂ ≠ i₀ := Fin.ne_of_val_ne (by simp [i₂, i₀])
    let c : K := Q (b i₁) * Q (b i₂) * Q (b i₀)
    have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero (haniso i₁) (haniso i₂)) (haniso i₀)
    let l : List (CliffordAlgebra Q) :=
      [c⁻¹ • (ι Q (b i₀) * ι Q (b i₁)), ι Q (b i₁) * ι Q (b i₂), ι Q (b i₂) * ι Q (b i₀)]
    have hl : ∀ u ∈ l, u ∈ quatSubspace Q 2 := by
      intro u hu
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact Submodule.smul_mem _ _ (ortho_bivector_mem_quatSubspace_two (hortho _ _ h01))
      · exact ortho_bivector_mem_quatSubspace_two (hortho _ _ h12)
      · exact ortho_bivector_mem_quatSubspace_two (hortho _ _ h20)
    have hprod : l.prod = 1 := by
      have hp : (ι Q (b i₀) * ι Q (b i₁)) * (ι Q (b i₁) * ι Q (b i₂)) *
          (ι Q (b i₂) * ι Q (b i₀)) = c • (1 : CliffordAlgebra Q) := by
        calc (ι Q (b i₀) * ι Q (b i₁)) * (ι Q (b i₁) * ι Q (b i₂)) * (ι Q (b i₂) * ι Q (b i₀))
            = ι Q (b i₀) * (ι Q (b i₁) * ι Q (b i₁)) * (ι Q (b i₂) * ι Q (b i₂)) *
                ι Q (b i₀) := by simp only [mul_assoc]
          _ = (Q (b i₁) * Q (b i₂)) • (ι Q (b i₀) * ι Q (b i₀)) := by
              rw [ι_sq_scalar, ι_sq_scalar, Algebra.algebraMap_eq_smul_one,
                Algebra.algebraMap_eq_smul_one]
              simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul]
              rw [mul_comm (Q (b i₂)) (Q (b i₁))]
          _ = c • 1 := by
              rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul]
      simp only [l]
      rw [List.prod_cons, List.prod_cons, List.prod_singleton, Algebra.smul_mul_assoc, ← mul_assoc,
        hp, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hinv_eq (X : CliffordAlgebra Q)
        (hX : ∀ U ∈ (quatSubspace Q 2 : Set _), involute X * U = U * X) : involute X = X := by
      have h := involute_mul_list_prod_eq (quatSubspace_subset_even_or_odd 2) hX hl ⟨1, rfl⟩
      rwa [hprod, mul_one, one_mul] at h
    have h1 := hinv_eq _ fun U hU ↦ (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT hU).1
    have h2 := hinv_eq _ fun U hU ↦ (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT hU).2
    refine mem_qPrime_or_qPlusMinus_of_even_centralizer hQ h1 h2
      (comm_evenOdd_zero_of_comm_ortho_bivectors (b := b) fun i j hij ↦
        (congrArg (· * _) h1).symm.trans (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT
          (ortho_bivector_mem_quatSubspace_two (hortho i j hij))).1)
      (comm_evenOdd_zero_of_comm_ortho_bivectors (b := b) fun i j hij ↦
        (congrArg (· * _) h2).symm.trans (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT
          (ortho_bivector_mem_quatSubspace_two (hortho i j hij))).2)
  · split_ifs with hmod
    · exact (qPrime_le_gammaCheck_quatSubspace_zero_and_two hQ hmod).2
    · exact qPlusMinus_le_gammaCheck_quatSubspace Q 2

/-- For `3 ≤ finrank K V`, `Γ̌(C^{\overline{0}})` equals `qPrime Q hQ` when
`(finrank K V : ZMod 4) = 0`, and `qPlusMinus Q` otherwise. -/
theorem gammaCheck_quatSubspace_zero_of_three_le (hQ : Q.Nondegenerate)
    (hn : 3 ≤ finrank K V) :
    gammaCheck Q (quatSubspace Q 0) =
      if (finrank K V : ZMod 4) = 0 then qPrime Q hQ else qPlusMinus Q := by
  rcases eq_or_lt_of_le hn with h3 | h4
  · rw [ite_eq_right (by rw [← h3]; decide), quatSubspace_zero_of_finrank_le_three' (by omega),
      gammaCheck_gradeSubmodule_zero Q, qPlusMinus_eq_pPlusMinus_of_finrank_le_three (by omega)]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h4) with h4eq | h5
    · rw [ite_eq_left (by rw [← h4eq]; rfl)]
      refine le_antisymm (fun T hT ↦ ?_)
        (qPrime_le_gammaCheck_quatSubspace_zero_and_two hQ (by rw [← h4eq]; rfl)).1
      have h1mem : (1 : CliffordAlgebra Q) ∈ quatSubspace Q 0 := by simp
      have h1 : involute (reverse T.val * T.val) = reverse T.val * T.val := by
        simpa using (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT h1mem).1
      have h2 : involute (star T.val * T.val) = star T.val * T.val := by
        simpa using (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT h1mem).2
      have hrev2 : reverse (star T.val * T.val) = star T.val * T.val := by
        rw [← involute_involute (reverse _), ← star_def', mem_quatSubspace_zero_sup_three_iff.mp
          (star_mul_self_mem_quatSubspace_zero_sup_three T.val), h2]
      refine (mem_qPrime_iff_mem_aPrimeSet_and_bPrimeSet hQ).mpr ⟨?_, ?_⟩
      · rw [mem_aPrimeSet_iff, ← h4eq, ← quatSubspace_zero_of_finrank_eq_four' h4eq.symm]
        exact mem_quatSubspace_zero_iff.mpr ⟨h1, mem_quatSubspace_zero_sup_one_iff.mp
          (reverse_mul_self_mem_quatSubspace_zero_sup_one T.val)⟩
      · rw [mem_bPrimeSet_iff, ← h4eq, ← quatSubspace_zero_of_finrank_eq_four' h4eq.symm]
        exact mem_quatSubspace_zero_iff.mpr ⟨h2, hrev2⟩
    · refine le_antisymm (fun T hT ↦ ?_) ?_
      · obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
        have h1mem : (1 : CliffordAlgebra Q) ∈ quatSubspace Q 0 := by simp
        have h1 : involute (reverse T.val * T.val) = reverse T.val * T.val := by
          simpa using (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT h1mem).1
        have h2 : involute (star T.val * T.val) = star T.val * T.val := by
          simpa using (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT h1mem).2
        have hcomm_biv (X : CliffordAlgebra Q)
            (hX : ∀ U ∈ (quatSubspace Q 0 : Set _), X * U = U * X) :
            ∀ Y ∈ evenOdd Q 0, X * Y = Y * X :=
          comm_evenOdd_zero_of_comm_ortho_bivectors (b := b) fun i j hij ↦ by
            obtain ⟨l, _, hl, hprod⟩ :=
              exists_list_quatSubspace_zero_prod_eq_bivector hortho haniso h5 hij
            rw [← hprod]; exact commute_list_prod_of_mem hX hl
        exact mem_qPrime_or_qPlusMinus_of_even_centralizer hQ h1 h2
          (hcomm_biv _ fun U hU ↦ (congrArg (· * U) h1).symm.trans
            (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT hU).1)
          (hcomm_biv _ fun U hU ↦ (congrArg (· * U) h2).symm.trans
            (twisted_norm_comm_of_mem_gammaCheck_quatSubspace hT hU).2)
      · split_ifs with hmod
        · exact (qPrime_le_gammaCheck_quatSubspace_zero_and_two hQ hmod).1
        · exact qPlusMinus_le_gammaCheck_quatSubspace Q 0

/-- Over a characteristic-zero field, when `4 ≤ finrank K V` and `(finrank K V : ZMod 4) = 0`,
`qPlusMinus Q ≠ qPrime Q hQ`. -/
theorem qPlusMinus_ne_qPrime_of_mod_four_eq_zero (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 4 ≤ finrank K V) (hmod : (finrank K V : ZMod 4) = 0) :
    qPlusMinus Q ≠ qPrime Q hQ := by
  intro heq; obtain ⟨ω, hω_mem, _, hω_unit, s, _, hsq⟩ := exists_volume_sq' hQ
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero' (K := K) (b := s) one_ne_zero
  let T := commQuadUnit' (u := 1) (s₁ := 1) (by simp) hsq
    ((one_mul _).trans (mul_one _).symm) t (by simpa using hd)
  have heven_mod : (finrank K V : ZMod 2) = 0 := by
    rw [← ZMod.natCast_mod _ 2, Nat.even_iff.mp (even_of_mod_four' (Or.inl hmod)), Nat.cast_zero]
  have hTp : T ∈ pPlusMinus Q := mem_pPlusMinus_iff.mpr (Or.inl (Submodule.add_mem _
    (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩))
    (Submodule.smul_mem _ t (heven_mod ▸ gradeSubmodule_le_evenOdd Q (finrank K V) hω_mem))))
  have hrev_ω : reverse ω = ω :=
    (mem_quatSubspace_zero_iff.mp (hmod ▸ gradeSubmodule_le_quatSubspace Q _ hω_mem)).2
  have hTT : reverse T.val * T.val = algebraMap K _ (1 + t ^ 2 * s) + (2 * t) • ω := by
    change reverse (1 + t • ω) * (1 + t • ω) = _
    rw [map_add, reverse.map_one, map_smul, hrev_ω]
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq]; module
  have hTq : T ∈ qPrime Q hQ := (mem_qPrime_iff hQ).mpr ⟨pPlusMinus_le_pGroup Q hTp, by
    rw [hTT]; exact mem_gradePair_iff.mpr (Submodule.add_mem_sup
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩) (Submodule.smul_mem _ _ hω_mem))⟩
  have ha := mem_aPlusMinus_iff.mp (qPlusMinus_le_aPlusMinus Q (heq.symm ▸ hTq))
  have hproj0 : gradeProj Q (finrank K V) (reverse T.val * T.val) = 0 :=
    gradeProj_eq_zero_of_mem (by omega) (gradeSubmodule_zero Q ▸ ha)
  rw [hTT, map_add, gradeProj_eq_zero_of_mem (by omega)
    (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
    gradeProj_eq_self_of_mem hω_mem] at hproj0
  exact hω_unit.ne_zero ((smul_eq_zero.mp hproj0).resolve_left (mul_ne_zero two_ne_zero ht0))

/-- Exceptional small-dimension classification of `Γ̌(C^{\overline{k}})` for `finrank K V = 1` or
`2` over a characteristic-zero field. -/
theorem gammaCheck_quatSubspace_of_finrank_one_or_two (hQ : Q.Nondegenerate) [CharZero K]
    (hn : finrank K V = 1 ∨ finrank K V = 2) :
    gammaCheck Q (quatSubspace Q 0) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1) = qPlusMinus Q ∧
      qPlusMinus Q = pPlusMinus Q ∧ pPlusMinus Q ≠ ⊤ ∧
      gammaCheck Q (quatSubspace Q 2) = ⊤ ∧ gammaCheck Q (quatSubspace Q 3) = ⊤ := by
  have hqp : qPlusMinus Q = pPlusMinus Q :=
    qPlusMinus_eq_pPlusMinus_of_finrank_le_three (by omega)
  have hbot : gammaCheck Q ⊥ = ⊤ := eq_top_iff.mpr fun _ _ ↦
    mem_gammaCheck_iff.mpr fun u hu ↦ by rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero]
  have hg2 : gammaCheck Q (quatSubspace Q 2) = ⊤ := by
    rcases hn with h1 | h2
    · rw [quatSubspace_eq_bot_of_forall_ne' fun j hj ↦ by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide, hbot]
    · have hq2 : quatSubspace Q 2 = gradeSubmodule Q 2 := by
        refine quatSubspace_eq_gradeSubmodule_of_unique' rfl fun j hj hk ↦ ?_
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
        · rfl
      rw [hq2, ← h2, gammaCheck_gradeSubmodule_top_of_even hQ (h2 ▸ by decide)]
  exact ⟨by rw [quatSubspace_zero_of_finrank_le_three' (by omega),
              gammaCheck_gradeSubmodule_zero Q, hqp],
    gammaCheck_quatSubspace_one hQ, hqp,
    hqp ▸ (lt_of_lt_of_le (qPlusMinus_lt_bPlusMinus hQ (by omega)) le_top).ne,
    hg2, by rw [quatSubspace_three_of_finrank_le_two' (by omega), hbot]⟩

/-- For every `k : ZMod 4`, `Γ̌(C^{\overline{1}}) ≤ Γ̌(C^{\overline{k}})`. -/
theorem gammaCheck_quatSubspace_one_le (hQ : Q.Nondegenerate) (k : ZMod 4) :
    gammaCheck Q (quatSubspace Q 1) ≤ gammaCheck Q (quatSubspace Q k) :=
  gammaCheck_quatSubspace_one hQ ▸ qPlusMinus_le_gammaCheck_quatSubspace Q k

/-- The intersection `⨅ k : ZMod 4, Γ̌(C^{\overline{k}})` equals `Γ̌(C^{\overline{1}})`. -/
theorem iInf_gammaCheck_quatSubspace (hQ : Q.Nondegenerate) :
    (⨅ k : ZMod 4, gammaCheck Q (quatSubspace Q k)) = gammaCheck Q (quatSubspace Q 1) :=
  le_antisymm (iInf_le _ 1) (le_iInf (gammaCheck_quatSubspace_one_le hQ))

/-- Membership in `qPlusMinus Q` holds iff `twistedAd Q T` preserves all four quaternion-type
subspaces `quatSubspace Q k` (`k : ZMod 4`). -/
theorem mem_qPlusMinus_iff_forall_quatSubspace (hQ : Q.Nondegenerate)
    {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPlusMinus Q ↔ ∀ k : ZMod 4, ∀ U ∈ quatSubspace Q k,
      twistedAd Q T U ∈ quatSubspace Q k := by
  rw [← gammaCheck_quatSubspace_one hQ, ← iInf_gammaCheck_quatSubspace hQ, Subgroup.mem_iInf]
  simp only [mem_gammaCheck_iff]

end TwistedStabilizers

end Papers.arxiv_2205_06045
