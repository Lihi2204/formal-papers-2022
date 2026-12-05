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

public import Papers.arxiv_2205_06045.ParityStabilizers
public import Papers.arxiv_2205_06045.SpinDefs

import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Norm-Parity Subgroup `Q^±`, Prime Subgroup `Q'`, and Intersections

This module formalizes the norm-parity subgroup `qPlusMinus` (`Q^±`), its relation to `qGroup`
(`Q = Z^× Q^±`), its pairwise intersections and dimension-dependent strictness relations with
`aPlusMinus`, `bPlusMinus`, and `pPlusMinus`, and the prime sets `aPrimeSet` (`A'`) and
`bPrimeSet` (`B'`) and prime subgroup `qPrime` (`Q' = A' ∩ B'`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06045.qGroup_eq_centerUnits_sup_qPlusMinus` and
  `qGroup_eq_qPlusMinus_of_even`.
* `Papers.arxiv_2205_06045.qPlusMinus_eq_aPlusMinus_inf_pPlusMinus`,
  `qPlusMinus_eq_bPlusMinus_inf_pPlusMinus`, `qPlusMinus_eq_aPlusMinus_inf_bPlusMinus`, and
  `qPlusMinus_lt_bPlusMinus`.
* `Papers.arxiv_2205_06045.qPrime_coe_eq_aPrimeSet_inter_bPrimeSet`,
  `qPlusMinus_le_qPrime`, `qPrime_le_pPlusMinus_of_even`,
  `qPlusMinus_eq_qPrime_of_mod_four_eq_two`, `qPrime_eq_pPlusMinus_of_finrank_eq_four`, and
  `qGroup_eq_qPrime_of_mod_four_ne_zero`.

## Source correspondence

Corresponds to the first half of Section 5 (`\label{grQ*}`, `L714–818`) of `arXiv:2205.06045`
(`wileyNJD-Doc.tex`):
- Equations `(\ref{rel_Q})` and `(\ref{q=q})`: `qGroup_eq_centerUnits_sup_qPlusMinus`,
  `mem_qGroup_iff_exists_centerUnits_mul_qPlusMinus`, `qGroup_eq_qPlusMinus_of_even`.
- Lemma 5.1 (`\label{lemmaQABP}`, `(\ref{QABPcap})`–`(\ref{QABPcap4})`):
  `qPlusMinus_eq_aPlusMinus_inf_pPlusMinus`, `qPlusMinus_eq_bPlusMinus_inf_pPlusMinus`,
  `qPlusMinus_eq_aPlusMinus_inf_bPlusMinus`, `qPlusMinus_lt_bPlusMinus`,
  `qPlusMinus_relations_of_finrank_one_or_two`, `qPlusMinus_relations_of_finrank_eq_three`,
  `qPlusMinus_ne_pPlusMinus_of_four_le`.
- Equations `(\ref{aa*})`, `(\ref{bb*})`, `(\ref{a'b'q'})`, and Lemma 5.2
  (`\label{lemmaq*q'pp*}`, `(\ref{Q*Q'P*P})`, `(\ref{Q'=P*=P})`):
  `aPrimeSet_eq_aPlusMinus_of_mod_four`, `bPrimeSet_eq_bPlusMinus_of_mod_four`,
  `aPrimeSet_eq_aGroup_of_mod_four`, `bPrimeSet_eq_bGroup_of_mod_four`,
  `qPrime_coe_eq_aPrimeSet_inter_bPrimeSet`, `qPlusMinus_le_qPrime`,
  `qPrime_le_pPlusMinus_of_even`, `qPlusMinus_eq_qPrime_of_mod_four_eq_two`,
  `qPrime_eq_pPlusMinus_of_finrank_eq_four`.

## Formalization Notes

See `Papers/arxiv_2205_06045/Errata.lean` and `Papers/arxiv_2205_06045/README.md`
(`## Formalization Notes`): `aPrimeSet` and `bPrimeSet` are modeled as
`Set (CliffordAlgebra Q)ˣ` because multiplication is not closed when `4 ∣ finrank K V` and
`4 ≤ finrank K V`, whereas their intersection `qPrime Q hQ` forms a genuine `Subgroup`.
-/

public section
namespace Papers.arxiv_2205_06045
open CliffordAlgebra Module TauCeti
open scoped symmDiff

section GeneralHelpersAndIntersections
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def reverseUnit {Q : QuadraticForm K V} (T : (CliffordAlgebra Q)ˣ) : (CliffordAlgebra Q)ˣ :=
  ⟨reverse T.val, reverse T⁻¹.val, by rw [← reverse.map_mul, Units.inv_mul, reverse.map_one],
    by rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]⟩
private lemma involute_reverse_eq {Q : QuadraticForm K V} (x : CliffordAlgebra Q) :
    involute (reverse x) = reverse (involute x) := (star_def' x).symm.trans (star_def x)
private lemma reverse_star_eq {Q : QuadraticForm K V} (x : CliffordAlgebra Q) :
    reverse (star x) = involute x := by rw [star_def, reverse_reverse]
private lemma star_involute_eq {Q : QuadraticForm K V} (x : CliffordAlgebra Q) :
    star (involute x) = reverse x := by rw [star_def, involute_involute]
private lemma reverse_mem_center {Q : QuadraticForm K V} {z : CliffordAlgebra Q}
    (hz : z ∈ Subalgebra.center K (CliffordAlgebra Q)) :
    reverse z ∈ Subalgebra.center K (CliffordAlgebra Q) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ by
    simpa [reverse_reverse] using
      (congrArg reverse (Subalgebra.mem_center_iff.mp hz (reverse x))).symm
private lemma involute_mem_center {Q : QuadraticForm K V} {z : CliffordAlgebra Q}
    (hz : z ∈ Subalgebra.center K (CliffordAlgebra Q)) :
    involute z ∈ Subalgebra.center K (CliffordAlgebra Q) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ by
    simpa [involute_involute] using
      congrArg involute (Subalgebra.mem_center_iff.mp hz (involute x))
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

private lemma reverse_mul_self_mem_evenOdd_zero {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ pPlusMinus Q) :
    reverse T.val * T.val ∈ evenOdd Q 0 := by
  rw [← involute_eq_self_iff, map_mul, involute_reverse_eq]
  rcases mem_pPlusMinus_iff_involute.mp hT with he | ho
  · rw [he]
  · rw [ho, map_neg, neg_mul_neg]
private lemma scalarUnits_le_qPlusMinus : scalarUnits Q ≤ qPlusMinus Q := fun T hT ↦ by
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

/-- The subgroup `qPlusMinus Q` equals `aPlusMinus Q ⊓ pPlusMinus Q`. -/
theorem qPlusMinus_eq_aPlusMinus_inf_pPlusMinus (Q : QuadraticForm K V) :
    qPlusMinus Q = aPlusMinus Q ⊓ pPlusMinus Q := by rw [qPlusMinus_def, inf_comm]

/-- The subgroup `qPlusMinus Q` equals `bPlusMinus Q ⊓ pPlusMinus Q`. -/
theorem qPlusMinus_eq_bPlusMinus_inf_pPlusMinus (Q : QuadraticForm K V) :
    qPlusMinus Q = bPlusMinus Q ⊓ pPlusMinus Q := by
  ext T; rw [mem_qPlusMinus_iff, Subgroup.mem_inf, mem_aPlusMinus_iff, mem_bPlusMinus_iff]
  refine ⟨fun ⟨hp, ha⟩ ↦ ⟨?_, hp⟩, fun ⟨hb, hp⟩ ↦ ⟨hp, ?_⟩⟩
  · rcases mem_pPlusMinus_iff.mp hp with he | ho
    · rwa [star_mul_self_eq_reverse_mul_self_of_mem_even he]
    · rwa [star_mul_self_eq_neg_reverse_mul_self_of_mem_odd ho, Submodule.neg_mem_iff]
  · rcases mem_pPlusMinus_iff.mp hp with he | ho
    · rwa [star_mul_self_eq_reverse_mul_self_of_mem_even he] at hb
    · rwa [star_mul_self_eq_neg_reverse_mul_self_of_mem_odd ho, Submodule.neg_mem_iff] at hb

/-- The subgroup `qPlusMinus Q` equals `aPlusMinus Q ⊓ bPlusMinus Q`. -/
theorem qPlusMinus_eq_aPlusMinus_inf_bPlusMinus (Q : QuadraticForm K V) :
    qPlusMinus Q = aPlusMinus Q ⊓ bPlusMinus Q := by
  refine le_antisymm (le_inf (qPlusMinus_def Q ▸ inf_le_right)
    (qPlusMinus_eq_bPlusMinus_inf_pPlusMinus Q ▸ inf_le_left)) fun T ⟨ha, hb⟩ ↦ ?_
  refine mem_qPlusMinus_iff.mpr ⟨?_, ha⟩
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_one.mp (mem_aPlusMinus_iff.mp ha)
  obtain ⟨r₂, hr₂⟩ := Submodule.mem_one.mp (mem_bPlusMinus_iff.mp hb)
  have _ : Nontrivial (CliffordAlgebra Q) := ⟨1, 0, fun h10 ↦ one_ne_zero (α := K)
    (by simpa using congrArg (ExteriorAlgebra.algebraMapInv ∘ equivExterior Q) h10)⟩
  have hr₁0 : r₁ ≠ 0 := fun h0 ↦
    (reverseUnit T * T).ne_zero (by change reverse T.val * T.val = 0; simpa [h0] using hr₁.symm)
  have hrev_star : reverse T.val * involute T.val = algebraMap K _ r₂ := by
    have h := congrArg reverse hr₂.symm
    rwa [reverse.map_mul, reverse_star_eq, reverse.commutes] at h
  let α : K := r₂ * r₁⁻¹
  have hinvT : involute T.val = α • T.val := (Units.mul_right_inj (reverseUnit T)).mp (by
    change reverse T.val * involute T.val = reverse T.val * (α • T.val)
    rw [hrev_star, Algebra.mul_smul_comm, ← hr₁, Algebra.smul_def, ← map_mul, mul_assoc,
      inv_mul_cancel₀ hr₁0, mul_one])
  have hsq : (1 - α * α) • T.val = 0 := by
    have h2 := congrArg involute hinvT; rw [involute_involute, map_smul, hinvT, smul_smul] at h2
    linear_combination (norm := module) h2
  rcases smul_eq_zero.mp hsq with h1 | h0
  · exact mem_pPlusMinus_iff_involute.mpr ((mul_self_eq_one_iff.mp (sub_eq_zero.mp h1).symm).imp
      (fun h ↦ by simpa [h] using hinvT) (fun h ↦ by simpa [h] using hinvT))
  · exact absurd h0 T.ne_zero

/-- Inclusion `Q^± ≤ P^±`. -/
theorem qPlusMinus_le_pPlusMinus (Q : QuadraticForm K V) : qPlusMinus Q ≤ pPlusMinus Q :=
  qPlusMinus_def Q ▸ inf_le_left

/-- Inclusion `Q^± ≤ A_±`. -/
theorem qPlusMinus_le_aPlusMinus (Q : QuadraticForm K V) : qPlusMinus Q ≤ aPlusMinus Q :=
  qPlusMinus_def Q ▸ inf_le_right

/-- Inclusion `Q^± ≤ B_±`. -/
theorem qPlusMinus_le_bPlusMinus (Q : QuadraticForm K V) : qPlusMinus Q ≤ bPlusMinus Q :=
  qPlusMinus_eq_aPlusMinus_inf_bPlusMinus Q ▸ inf_le_right

/-- When `finrank K V ≡ 2` or `3 (mod 4)`, `aPrimeSet Q` coincides with `aPlusMinus Q`. -/
theorem aPrimeSet_eq_aPlusMinus_of_mod_four [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hmod : (finrank K V : ZMod 4) = 2 ∨ (finrank K V : ZMod 4) = 3) :
    aPrimeSet Q = (aPlusMinus Q : Set (CliffordAlgebra Q)ˣ) := by
  ext T; rw [mem_aPrimeSet_iff, SetLike.mem_coe, mem_aPlusMinus_iff]
  refine ⟨fun hT ↦ ?_, fun hT ↦
    mem_gradePair_iff.mpr (Submodule.mem_sup_left (gradeSubmodule_zero Q ▸ hT))⟩
  obtain ⟨a, ha, c, hc, hsum⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hT)
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (gradeSubmodule_zero Q ▸ ha)
  have hrev_c : reverse c = c := by
    have h := congrArg reverse hsum
    rw [mem_quatSubspace_zero_sup_one_iff.mp
      (reverse_mul_self_mem_quatSubspace_zero_sup_one T.val), map_add, reverse.commutes] at h
    exact add_left_cancel (h.trans hsum.symm)
  have hneg_c : reverse c = -c := mem_quatSubspace_two_sup_three_iff.mp (by
    have hq := gradeSubmodule_le_quatSubspace Q (finrank K V) hc
    exact hmod.elim (fun h2 ↦ Submodule.mem_sup_left (h2 ▸ hq))
      (fun h3 ↦ Submodule.mem_sup_right (h3 ▸ hq)))
  have hc0 : c = 0 := (isUnit_of_invertible (2 : K)).smul_eq_zero.mp (by
    rw [two_smul]
    calc c + c = reverse c + c := by rw [hrev_c]
      _ = -c + c := by rw [hneg_c]
      _ = 0 := neg_add_cancel c)
  rw [← hsum, hc0, add_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩

/-- When `finrank K V ≡ 1` or `2 (mod 4)`, `bPrimeSet Q` coincides with `bPlusMinus Q`. -/
theorem bPrimeSet_eq_bPlusMinus_of_mod_four [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hmod : (finrank K V : ZMod 4) = 1 ∨ (finrank K V : ZMod 4) = 2) :
    bPrimeSet Q = (bPlusMinus Q : Set (CliffordAlgebra Q)ˣ) := by
  ext T; rw [mem_bPrimeSet_iff, SetLike.mem_coe, mem_bPlusMinus_iff]
  refine ⟨fun hT ↦ ?_, fun hT ↦
    mem_gradePair_iff.mpr (Submodule.mem_sup_left (gradeSubmodule_zero Q ▸ hT))⟩
  obtain ⟨a, ha, c, hc, hsum⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hT)
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (gradeSubmodule_zero Q ▸ ha)
  have hstar_c : star c = c := by
    have h := congrArg star hsum
    rw [mem_quatSubspace_zero_sup_three_iff.mp
      (star_mul_self_mem_quatSubspace_zero_sup_three T.val), star_add, star_def,
      AlgHom.commutes, reverse.commutes] at h
    exact add_left_cancel (h.trans hsum.symm)
  have hneg_c : star c = -c := mem_quatSubspace_one_sup_two_iff.mp (by
    have hq := gradeSubmodule_le_quatSubspace Q (finrank K V) hc
    exact hmod.elim (fun h1 ↦ Submodule.mem_sup_left (h1 ▸ hq))
      (fun h2 ↦ Submodule.mem_sup_right (h2 ▸ hq)))
  have hc0 : c = 0 := (isUnit_of_invertible (2 : K)).smul_eq_zero.mp (by
    rw [two_smul]
    calc c + c = star c + c := by rw [hstar_c]
      _ = -c + c := by rw [hneg_c]
      _ = 0 := neg_add_cancel c)
  rw [← hsum, hc0, add_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩

end WithInvTwo
end GeneralHelpersAndIntersections

section FiniteDimensionalStabilizers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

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

private lemma quatSubspace_eq_bot_of_forall_ne {k : ZMod 4}
    (h : ∀ j ≤ finrank K V, (j : ZMod 4) ≠ k) : quatSubspace Q k = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot, ← sum_gradeProj_eq_self Q x]
  exact Finset.sum_eq_zero fun j hj ↦
    gradeProj_eq_zero_of_quatSubspace (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hx

private lemma quatSubspace_eq_gradeSubmodule_of_unique {k : ZMod 4} {m : ℕ}
    (hmk : (m : ZMod 4) = k) (hu : ∀ j ≤ finrank K V, (j : ZMod 4) = k → j = m) :
    quatSubspace Q k = gradeSubmodule Q m := by
  refine le_antisymm (fun x hx ↦ ?_) (hmk ▸ gradeSubmodule_le_quatSubspace Q m)
  rw [← sum_gradeProj_eq_self Q x]; refine Submodule.sum_mem _ fun j hj ↦ ?_
  by_cases hjk : (j : ZMod 4) = k
  · rw [hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk]; exact gradeProj_mem Q m x
  · rw [gradeProj_eq_zero_of_quatSubspace hjk hx]; exact Submodule.zero_mem _

private lemma quatSubspace_zero_of_finrank_le_three (hn : finrank K V ≤ 3) :
    quatSubspace Q 0 = gradeSubmodule Q 0 :=
  quatSubspace_eq_gradeSubmodule_of_unique rfl fun j hj hk ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rfl
    all_goals exact absurd hk (by decide)

private lemma quatSubspace_zero_of_finrank_eq_four (hn : finrank K V = 4) :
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
    rw [gradeProj_eq_zero_of_quatSubspace hjk hx]; exact Submodule.zero_mem _

private lemma quatSubspace_three_of_finrank_le_two (hn : finrank K V ≤ 2) :
    quatSubspace Q 3 = ⊥ :=
  quatSubspace_eq_bot_of_forall_ne fun j hj ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide

private lemma quatSubspace_three_of_finrank_eq_three (hn : finrank K V = 3) :
    quatSubspace Q 3 = gradeSubmodule Q 3 :=
  quatSubspace_eq_gradeSubmodule_of_unique rfl fun j hj hk ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · rfl

private lemma bPlusMinus_eq_top_of_finrank_le_two (hn : finrank K V ≤ 2) :
    bPlusMinus Q = ⊤ := by
  rw [eq_top_iff]; intro T _
  have hmem := star_mul_self_mem_quatSubspace_zero_sup_three T.val
  rw [quatSubspace_three_of_finrank_le_two hn, sup_bot_eq,
    quatSubspace_zero_of_finrank_le_three (by omega), gradeSubmodule_zero] at hmem
  exact mem_bPlusMinus_iff.mpr hmem

private lemma exists_volume_sq (hQ : Q.Nondegenerate) :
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

private lemma gradePair_zero_top_mul_and_inv (hQ : Q.Nondegenerate) :
    (∀ {x y : CliffordAlgebra Q}, x ∈ gradePair Q 0 (finrank K V) →
      y ∈ gradePair Q 0 (finrank K V) → x * y ∈ gradePair Q 0 (finrank K V)) ∧
    (∀ {u : (CliffordAlgebra Q)ˣ}, u.val ∈ gradePair Q 0 (finrank K V) →
      u⁻¹.val ∈ gradePair Q 0 (finrank K V)) := by
  obtain ⟨ω, _, hspan, _, s, _, hsq⟩ := exists_volume_sq hQ
  have hm {x : CliffordAlgebra Q} :
      x ∈ gradePair Q 0 (finrank K V) ↔ ∃ a c : K, x = algebraMap K _ a + c • ω := by
    rw [mem_gradePair_iff, gradeSubmodule_zero, Submodule.mem_sup, hspan]
    simp only [Submodule.mem_one]
    exact ⟨fun ⟨_, ⟨a, rfl⟩, _, hz, h⟩ ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz; exact ⟨a, c, h.symm⟩,
      fun ⟨a, c, h⟩ ↦ ⟨_, ⟨a, rfl⟩, _, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, h.symm⟩⟩
  refine ⟨fun hx hy ↦ ?_, fun {u} hu ↦ ?_⟩
  · obtain ⟨a₁, c₁, rfl⟩ := hm.mp hx; obtain ⟨a₂, c₂, rfl⟩ := hm.mp hy
    refine hm.mpr ⟨a₁ * a₂ + c₁ * c₂ * s, a₁ * c₂ + c₁ * a₂, ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, mul_one, smul_smul, hsq]; module
  · obtain ⟨a, c, hu_eq⟩ := hm.mp hu
    let v : CliffordAlgebra Q := algebraMap K _ a - c • ω
    by_cases hv0 : v = 0
    · have hs_mem : u ∈ scalarUnits Q := mem_scalarUnits_iff.mpr (Submodule.mem_one.mpr
        ⟨a + a, by rw [map_add, hu_eq, (sub_eq_zero.mp hv0).symm]⟩)
      exact mem_gradePair_iff.mpr (Submodule.mem_sup_left
        (gradeSubmodule_zero Q ▸ mem_scalarUnits_iff.mp ((scalarUnits Q).inv_mem hs_mem)))
    · have huv : u.val * v = algebraMap K _ (a ^ 2 - c ^ 2 * s) := by
        rw [hu_eq]
        simp only [v, Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, smul_mul_assoc,
          Algebra.mul_smul_comm, one_mul, mul_one, smul_smul, hsq]; module
      have hd : a ^ 2 - c ^ 2 * s ≠ 0 := fun hd0 ↦ hv0 ((Units.mul_right_inj u).mp
        (by change u.val * v = u.val * 0; rw [huv, hd0, map_zero, mul_zero]))
      have hinv : u⁻¹.val = (a ^ 2 - c ^ 2 * s)⁻¹ • v := (Units.mul_right_inj u).mp (by
        change u.val * u⁻¹.val = u.val * ((a ^ 2 - c ^ 2 * s)⁻¹ • v)
        rw [Units.mul_inv, Algebra.mul_smul_comm, huv, Algebra.algebraMap_eq_smul_one,
          smul_smul, inv_mul_cancel₀ hd, one_smul])
      rw [hinv]; refine hm.mpr ⟨(a ^ 2 - c ^ 2 * s)⁻¹ * a, -((a ^ 2 - c ^ 2 * s)⁻¹ * c), ?_⟩
      simp only [v, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]; module

/-! ### Relation between `Q` and `Q^±`, and intersections with `A_±`, `B_±`, `P^±` -/

omit [FiniteDimensional K V] in
private lemma centerUnits_le_qGroup : centerUnits Q ≤ qGroup Q := fun _ hW ↦
  mem_qGroup_iff.mpr ⟨pGroup_def Q ▸ Subgroup.mem_sup_left hW, mem_aGroup_iff.mpr
    (Subalgebra.mul_mem _ (reverse_mem_center (mem_centerUnits_iff.mp hW))
      (mem_centerUnits_iff.mp hW))⟩

private lemma pPlusMinus_inf_aGroup_le_qPlusMinus (hQ : Q.Nondegenerate) :
    pPlusMinus Q ⊓ aGroup Q ≤ qPlusMinus Q := fun U ⟨hUp, hUa⟩ ↦ by
  refine mem_qPlusMinus_iff.mpr ⟨hUp, mem_aPlusMinus_iff.mpr ?_⟩
  have hev := reverse_mul_self_mem_evenOdd_zero hUp
  have hcent := mem_aGroup_iff.mp hUa
  rcases Nat.even_or_odd (finrank K V) with heven | hodd
  · obtain ⟨r, hr⟩ := Algebra.mem_bot.mp ((isCentral_of_even_finrank hQ heven).out hcent)
    exact Submodule.mem_one.mpr ⟨r, hr⟩
  · rw [← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ hodd] at hcent
    obtain ⟨a, ha, c, hc, hsum⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hcent)
    have hodd_mod : (finrank K V : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod _ 2, Nat.odd_iff.mp hodd, Nat.cast_one]
    have hc_bot : c ∈ evenOdd Q 0 ⊓ evenOdd Q 1 :=
      ⟨by rw [eq_sub_of_add_eq' hsum]
          exact Submodule.sub_mem _ hev (gradeSubmodule_le_evenOdd Q 0 ha),
        hodd_mod ▸ gradeSubmodule_le_evenOdd Q (finrank K V) hc⟩
    rw [(evenOdd_isCompl Q).inf_eq_bot, Submodule.mem_bot] at hc_bot
    rwa [← hsum, hc_bot, add_zero, ← gradeSubmodule_zero Q]

/-- For a nondegenerate quadratic form, `qGroup Q` equals `centerUnits Q ⊔ qPlusMinus Q`. -/
theorem qGroup_eq_centerUnits_sup_qPlusMinus (hQ : Q.Nondegenerate) :
    qGroup Q = centerUnits Q ⊔ qPlusMinus Q := by
  refine le_antisymm (fun T hT ↦ ?_) (sup_le centerUnits_le_qGroup (qPlusMinus_le_qGroup Q))
  obtain ⟨W, hW, U, hU, rfl⟩ := mem_pGroup_iff.mp (mem_qGroup_iff.mp hT).1
  have hUq : U ∈ qGroup Q := by
    simpa using (qGroup Q).mul_mem ((qGroup Q).inv_mem (centerUnits_le_qGroup hW)) hT
  exact Subgroup.mul_mem_sup hW
    (pPlusMinus_inf_aGroup_le_qPlusMinus hQ ⟨hU, (mem_qGroup_iff.mp hUq).2⟩)

/-- Membership in `qGroup Q` holds iff `T = W * U` with `W ∈ centerUnits Q` and
`U ∈ qPlusMinus Q`. -/
theorem mem_qGroup_iff_exists_centerUnits_mul_qPlusMinus (hQ : Q.Nondegenerate)
    {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qGroup Q ↔ ∃ W ∈ centerUnits Q, ∃ U ∈ qPlusMinus Q, T = W * U := by
  refine ⟨fun hT ↦ ?_, fun ⟨W, hW, U, hU, hTU⟩ ↦
    hTU ▸ (qGroup Q).mul_mem (centerUnits_le_qGroup hW) (qPlusMinus_le_qGroup Q hU)⟩
  obtain ⟨W, hW, U, hU, rfl⟩ := mem_pGroup_iff.mp (mem_qGroup_iff.mp hT).1
  have hUq : U ∈ qGroup Q := by
    simpa using (qGroup Q).mul_mem ((qGroup Q).inv_mem (centerUnits_le_qGroup hW)) hT
  exact ⟨W, hW, U, pPlusMinus_inf_aGroup_le_qPlusMinus hQ ⟨hU, (mem_qGroup_iff.mp hUq).2⟩, rfl⟩

/-- In even dimension, `qGroup Q` coincides with `qPlusMinus Q`. -/
theorem qGroup_eq_qPlusMinus_of_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    qGroup Q = qPlusMinus Q := by
  rw [qGroup_eq_centerUnits_sup_qPlusMinus hQ, centerUnits_eq_scalarUnits_of_even hQ heven,
    sup_eq_right]
  exact scalarUnits_le_qPlusMinus

/-- For `finrank K V ≤ 3`, `qPlusMinus Q` coincides with `pPlusMinus Q`. -/
theorem qPlusMinus_eq_pPlusMinus_of_finrank_le_three (hn : finrank K V ≤ 3) :
    qPlusMinus Q = pPlusMinus Q :=
  qPlusMinus_def Q ▸ inf_eq_left.mpr fun T hT ↦ by
    have hq0 : reverse T.val * T.val ∈ quatSubspace Q 0 := mem_quatSubspace_zero_iff.mpr
      ⟨involute_eq_of_mem_even (reverse_mul_self_mem_evenOdd_zero hT),
        mem_quatSubspace_zero_sup_one_iff.mp
          (reverse_mul_self_mem_quatSubspace_zero_sup_one T.val)⟩
    rwa [quatSubspace_zero_of_finrank_le_three hn, gradeSubmodule_zero, ← mem_aPlusMinus_iff] at hq0

/-- Over a characteristic-zero field in positive dimension, `qPlusMinus Q < bPlusMinus Q`. -/
theorem qPlusMinus_lt_bPlusMinus (hQ : Q.Nondegenerate) [CharZero K] (hn : 1 ≤ finrank K V) :
    qPlusMinus Q < bPlusMinus Q := by
  refine lt_of_le_of_ne (qPlusMinus_le_bPlusMinus Q) fun heq ↦ ?_
  obtain ⟨b, _, haniso⟩ := hQ.exists_orthogonal_basis
  let i₀ : Fin (finrank K V) := ⟨0, hn⟩
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero (K := K) (b := Q (b i₀)) one_ne_zero
  let S : (CliffordAlgebra Q)ˣ :=
    commQuadUnit (u := 1) (w := ι Q (b i₀)) (s₁ := 1) (by simp) (ι_sq_scalar Q (b i₀))
      ((one_mul _).trans (mul_one _).symm) t (by simpa using hd)
  have hSb : S ∈ bPlusMinus Q := mem_bPlusMinus_iff.mpr (Submodule.mem_one.mpr
    ⟨1 - t ^ 2 * Q (b i₀), by
      change algebraMap K _ _ = star (1 + t • ι Q (b i₀)) * (1 + t • ι Q (b i₀))
      rw [star_add, star_one, CliffordAlgebra.star_smul, star_def, involute_ι, map_neg, reverse_ι,
        smul_neg, ← sub_eq_add_neg, sub_mul, one_mul, mul_add, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ι_sq_scalar]
      simp only [Algebra.algebraMap_eq_smul_one, smul_smul]; module⟩)
  have hSp : S ∉ pPlusMinus Q := not_mem_pPlusMinus_of_even_add_odd
    (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩))
    (Submodule.smul_mem _ t (ι_mem_evenOdd_one Q (b i₀)))
    (one_ne_zero' _) (by simpa [ht0] using (isUnit_ι_of_ne_zero (haniso i₀)).ne_zero) rfl
  exact hSp (qPlusMinus_le_pPlusMinus Q (heq.symm ▸ hSb))

/-- In dimensions `1` and `2` over a characteristic-zero field,
`Q^± = P^± = A_± ≠ B_± = ⊤`. -/
theorem qPlusMinus_relations_of_finrank_one_or_two (hQ : Q.Nondegenerate) [CharZero K]
    (hn : finrank K V = 1 ∨ finrank K V = 2) :
    qPlusMinus Q = pPlusMinus Q ∧ pPlusMinus Q = aPlusMinus Q ∧
      aPlusMinus Q ≠ bPlusMinus Q ∧ bPlusMinus Q = ⊤ := by
  have hb_top : bPlusMinus Q = ⊤ := bPlusMinus_eq_top_of_finrank_le_two (by omega)
  have hqp : qPlusMinus Q = pPlusMinus Q :=
    qPlusMinus_eq_pPlusMinus_of_finrank_le_three (by omega)
  have hqa : qPlusMinus Q = aPlusMinus Q := by
    rw [qPlusMinus_eq_aPlusMinus_inf_bPlusMinus, hb_top, inf_top_eq]
  exact ⟨hqp, hqp.symm.trans hqa, hqa ▸ (qPlusMinus_lt_bPlusMinus hQ (by omega)).ne, hb_top⟩

/-- In dimension `3` over a characteristic-zero field, `Q^± = P^±`, `Q^± ≠ B_±`, and
`Q^± ≠ A_±`. -/
theorem qPlusMinus_relations_of_finrank_eq_three (hQ : Q.Nondegenerate) [CharZero K]
    (hn : finrank K V = 3) :
    qPlusMinus Q = pPlusMinus Q ∧ qPlusMinus Q ≠ bPlusMinus Q ∧
      qPlusMinus Q ≠ aPlusMinus Q := by
  refine ⟨qPlusMinus_eq_pPlusMinus_of_finrank_le_three (by omega),
    (qPlusMinus_lt_bPlusMinus hQ (by omega)).ne, fun hqa ↦ ?_⟩
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
  let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
  let i₂ : Fin (finrank K V) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
  let u := ι Q (b i₀); let v := ι Q (b i₁) * ι Q (b i₂)
  have ha12 := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₂ i₁ h12.symm)
  have hu_sq : u * u = algebraMap K _ (Q (b i₀)) := ι_sq_scalar Q (b i₀)
  have hv_sq : v * v = algebraMap K _ (-(Q (b i₁) * Q (b i₂))) := by
    calc (ι Q (b i₁) * ι Q (b i₂)) * (ι Q (b i₁) * ι Q (b i₂))
        = ι Q (b i₁) * (ι Q (b i₂) * ι Q (b i₁)) * ι Q (b i₂) := by simp only [mul_assoc]
      _ = -(ι Q (b i₁) * ι Q (b i₁) * (ι Q (b i₂) * ι Q (b i₂))) := by
          rw [ha12]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = algebraMap K _ (-(Q (b i₁) * Q (b i₂))) := by
          rw [ι_sq_scalar, ι_sq_scalar, ← map_mul, map_neg]
  have huv_comm : u * v = v * u := by
    calc ι Q (b i₀) * (ι Q (b i₁) * ι Q (b i₂))
        = -(ι Q (b i₁) * (ι Q (b i₀) * ι Q (b i₂))) := by
          rw [← mul_assoc, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₀ i₁ h01),
            neg_mul, mul_assoc]
      _ = (ι Q (b i₁) * ι Q (b i₂)) * ι Q (b i₀) := by
          rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₀ i₂ h02),
            mul_neg, neg_neg, mul_assoc]
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero (K := K)
    (b := -(Q (b i₁) * Q (b i₂))) (haniso i₀)
  let T := commQuadUnit hu_sq hv_sq huv_comm t hd
  have hTa : T ∈ aPlusMinus Q := mem_aPlusMinus_iff.mpr (Submodule.mem_one.mpr
    ⟨Q (b i₀) - t ^ 2 * (-(Q (b i₁) * Q (b i₂))), by
      have hrev_u : reverse u = u := reverse_ι _
      have hrev_v : reverse v = -v := by
        dsimp only [v]; rw [reverse.map_mul, reverse_ι, reverse_ι, ha12]
      change algebraMap K _ _ = reverse (u + t • v) * (u + t • v)
      rw [map_add, hrev_u, map_smul, hrev_v, smul_neg, ← sub_eq_add_neg]
      simp only [sub_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, huv_comm,
        hu_sq, hv_sq, Algebra.algebraMap_eq_smul_one, smul_smul]; module⟩)
  have hTp : T ∉ pPlusMinus Q := not_mem_pPlusMinus_of_even_add_odd
    (Submodule.smul_mem _ t (by
      simpa [v, show (0 : ZMod 2) = 1 + 1 from rfl] using evenOdd_mul_le Q 1 1
        (Submodule.mul_mem_mul (ι_mem_evenOdd_one Q _) (ι_mem_evenOdd_one Q _))))
    (ι_mem_evenOdd_one Q (b i₀))
    (by simpa [ht0] using ((isUnit_ι_of_ne_zero (haniso i₁)).mul
      (isUnit_ι_of_ne_zero (haniso i₂))).ne_zero)
    (isUnit_ι_of_ne_zero (haniso i₀)).ne_zero (add_comm _ _)
  exact hTp (qPlusMinus_le_pPlusMinus Q (hqa.symm ▸ hTa))

/-- For `4 ≤ finrank K V` over a characteristic-zero field, `qPlusMinus Q ≠ pPlusMinus Q`. -/
theorem qPlusMinus_ne_pPlusMinus_of_four_le (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 4 ≤ finrank K V) : qPlusMinus Q ≠ pPlusMinus Q := by
  intro heq; obtain ⟨b, hortho, _⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let s₄ : Finset (Fin (finrank K V)) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  have hs₄_card : s₄.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
  let w := basis Q b s₄
  obtain ⟨c, hw_sq⟩ : ∃ c : K, w * w = algebraMap K _ c := ⟨_, by
    rw [show w = basis Q b s₄ from rfl, basis_mul_basis hb, symmDiff_self,
      Finset.bot_eq_empty, basis_empty, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero (K := K) (b := c) one_ne_zero
  let T := commQuadUnit (u := 1) (s₁ := 1) (by simp) hw_sq
    ((one_mul _).trans (mul_one _).symm) t (by simpa using hd)
  have hw_mem4 : w ∈ gradeSubmodule Q 4 := hs₄_card ▸ basis_mem_gradeSubmodule Q b s₄
  have hTp : T ∈ pPlusMinus Q := mem_pPlusMinus_iff.mpr (Or.inl (Submodule.add_mem _
    (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩))
    (Submodule.smul_mem _ t (gradeSubmodule_le_evenOdd Q 4 hw_mem4))))
  have hrev_w : reverse w = w := by
    rw [reverse_eq_of_mem_gradeSubmodule hw_mem4, show Nat.choose 4 2 = 6 from rfl,
      Even.neg_one_pow (by decide : Even 6), one_smul]
  have hTT : reverse T.val * T.val = algebraMap K _ (1 + t ^ 2 * c) + (2 * t) • w := by
    change reverse (1 + t • w) * (1 + t • w) = _
    rw [map_add, reverse.map_one, map_smul, hrev_w]
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hw_sq]; module
  have ha := mem_aPlusMinus_iff.mp (qPlusMinus_le_aPlusMinus Q (heq.symm ▸ hTp))
  have hproj0 : gradeProj Q 4 (reverse T.val * T.val) = 0 :=
    gradeProj_eq_zero_of_mem (by decide : 4 ≠ 0) (gradeSubmodule_zero Q ▸ ha)
  rw [hTT, map_add, gradeProj_eq_zero_of_mem (by decide : 4 ≠ 0)
    (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
    gradeProj_eq_self_of_mem hw_mem4] at hproj0
  exact (basis Q b).ne_zero s₄ ((smul_eq_zero.mp hproj0).resolve_left
    (mul_ne_zero two_ne_zero ht0))

/-! ### Prime sets `A'`, `B'`, subgroup `Q'`, and relations with `Q^±` and `P^±` -/

/-- When `(finrank K V : ZMod 4) ≠ 0`, `aPrimeSet Q` coincides with `aGroup Q`. -/
theorem aPrimeSet_eq_aGroup_of_mod_four (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) :
    aPrimeSet Q = (aGroup Q : Set (CliffordAlgebra Q)ˣ) := by
  rcases zmod4_cases (finrank K V : ZMod 4) with h0 | h1 | h2 | h3
  · exact absurd h0 hmod
  · ext T; rw [mem_aPrimeSet_iff, SetLike.mem_coe, mem_aGroup_iff,
      gradePair_zero_top_eq_center Q hQ (odd_of_mod_four (Or.inl h1)), Subalgebra.mem_toSubmodule]
  · rw [aPrimeSet_eq_aPlusMinus_of_mod_four Q (Or.inl h2)]; ext T
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_aPlusMinus_iff, mem_aGroup_iff]
    exact ⟨fun h ↦ by
        obtain ⟨r, hr⟩ := Submodule.mem_one.mp h; exact hr ▸ Subalgebra.algebraMap_mem _ r,
      fun h ↦ by
        obtain ⟨r, hr⟩ := Algebra.mem_bot.mp
          ((isCentral_of_even_finrank hQ (even_of_mod_four (Or.inr h2))).out h)
        exact Submodule.mem_one.mpr ⟨r, hr⟩⟩
  · ext T; rw [mem_aPrimeSet_iff, SetLike.mem_coe, mem_aGroup_iff,
      gradePair_zero_top_eq_center Q hQ (odd_of_mod_four (Or.inr h3)), Subalgebra.mem_toSubmodule]

/-- When `(finrank K V : ZMod 4) ≠ 0`, `bPrimeSet Q` coincides with `bGroup Q`. -/
theorem bPrimeSet_eq_bGroup_of_mod_four (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) :
    bPrimeSet Q = (bGroup Q : Set (CliffordAlgebra Q)ˣ) := by
  rcases zmod4_cases (finrank K V : ZMod 4) with h0 | h1 | h2 | h3
  · exact absurd h0 hmod
  · ext T; rw [mem_bPrimeSet_iff, SetLike.mem_coe, mem_bGroup_iff,
      gradePair_zero_top_eq_center Q hQ (odd_of_mod_four (Or.inl h1)), Subalgebra.mem_toSubmodule]
  · rw [bPrimeSet_eq_bPlusMinus_of_mod_four Q (Or.inr h2)]; ext T
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_bPlusMinus_iff, mem_bGroup_iff]
    exact ⟨fun h ↦ by
        obtain ⟨r, hr⟩ := Submodule.mem_one.mp h; exact hr ▸ Subalgebra.algebraMap_mem _ r,
      fun h ↦ by
        obtain ⟨r, hr⟩ := Algebra.mem_bot.mp
          ((isCentral_of_even_finrank hQ (even_of_mod_four (Or.inr h2))).out h)
        exact Submodule.mem_one.mpr ⟨r, hr⟩⟩
  · ext T; rw [mem_bPrimeSet_iff, SetLike.mem_coe, mem_bGroup_iff,
      gradePair_zero_top_eq_center Q hQ (odd_of_mod_four (Or.inr h3)), Subalgebra.mem_toSubmodule]

/-- The carrier of `qPrime Q hQ` equals the intersection `aPrimeSet Q ∩ bPrimeSet Q`. -/
theorem qPrime_coe_eq_aPrimeSet_inter_bPrimeSet (hQ : Q.Nondegenerate) :
    (qPrime Q hQ : Set (CliffordAlgebra Q)ˣ) = aPrimeSet Q ∩ bPrimeSet Q := by
  ext T
  rw [SetLike.mem_coe, mem_qPrime_iff, Set.mem_inter_iff, mem_aPrimeSet_iff, mem_bPrimeSet_iff]
  refine ⟨fun ⟨hp, ha⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, hb⟩ ↦ ⟨?_, ha⟩⟩
  · rcases Nat.even_or_odd (finrank K V) with heven | hodd
    · rcases mem_pPlusMinus_iff.mp ((pPlusMinus_eq_pGroup_of_even hQ heven).symm ▸ hp) with
        he | ho
      · rwa [star_mul_self_eq_reverse_mul_self_of_mem_even he]
      · rw [star_mul_self_eq_neg_reverse_mul_self_of_mem_odd ho]; exact Submodule.neg_mem _ ha
    · rw [gradePair_zero_top_eq_center Q hQ hodd, Subalgebra.mem_toSubmodule] at ha ⊢
      obtain ⟨W, hW, U, hU, rfl⟩ := (mem_qGroup_iff_exists_centerUnits_mul_qPlusMinus hQ).mp
        (mem_qGroup_iff.mpr ⟨hp, mem_aGroup_iff.mpr ha⟩)
      exact mem_bGroup_iff.mp ((bGroup Q).mul_mem (mem_bGroup_iff.mpr (Subalgebra.mul_mem _
        (star_def W.val ▸ reverse_mem_center (involute_mem_center (mem_centerUnits_iff.mp hW)))
        (mem_centerUnits_iff.mp hW))) (bPlusMinus_le_bGroup Q (qPlusMinus_le_bPlusMinus Q hU)))
  · suffices hinv : T⁻¹ ∈ pGroup Q by simpa using (pGroup Q).inv_mem hinv
    rw [← gammaCheck_gradePair_zero_top hQ, mem_gammaCheck_gradePair_zero_top_iff hQ, inv_inv]
    obtain ⟨hmul, hinv_gp⟩ := gradePair_zero_top_mul_and_inv hQ
    let Xu : (CliffordAlgebra Q)ˣ := reverseUnit T * T
    have hrev_b : reverse T.val * involute T.val ∈ gradePair Q 0 (finrank K V) := by
      obtain ⟨u, hu, v, hv, hsum⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hb)
      have h := mem_gradePair_iff.mpr (Submodule.add_mem_sup
        ((reverse_mem_gradeSubmodule_iff Q).mpr hu) ((reverse_mem_gradeSubmodule_iff Q).mpr hv))
      rwa [← map_add, hsum, reverse.map_mul, reverse_star_eq] at h
    have hprod : T⁻¹.val * involute T.val ∈ gradePair Q 0 (finrank K V) := by
      have heq : Xu⁻¹.val * (reverse T.val * involute T.val) = T⁻¹.val * involute T.val := by
        change (T⁻¹.val * reverse T⁻¹.val) * (reverse T.val * involute T.val) = _
        rw [mul_assoc, ← mul_assoc (reverse T⁻¹.val), ← reverse.map_mul, Units.mul_inv,
          reverse.map_one, one_mul]
      exact heq ▸ hmul (hinv_gp ha) hrev_b
    obtain ⟨u, hu, v, hv, hsum⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hprod)
    have hinv_p := mem_gradePair_iff.mpr (Submodule.add_mem_sup
      ((involute_mem_gradeSubmodule_iff Q).mpr hu) ((involute_mem_gradeSubmodule_iff Q).mpr hv))
    rwa [← map_add, hsum, map_mul, involute_involute] at hinv_p

/-- Membership in `qPrime Q hQ` holds iff `T ∈ aPrimeSet Q` and `T ∈ bPrimeSet Q`. -/
theorem mem_qPrime_iff_mem_aPrimeSet_and_bPrimeSet (hQ : Q.Nondegenerate)
    {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPrime Q hQ ↔ T ∈ aPrimeSet Q ∧ T ∈ bPrimeSet Q := by
  rw [← SetLike.mem_coe, qPrime_coe_eq_aPrimeSet_inter_bPrimeSet, Set.mem_inter_iff]

/-- Inclusion `Q^± ≤ Q'`. -/
theorem qPlusMinus_le_qPrime (hQ : Q.Nondegenerate) : qPlusMinus Q ≤ qPrime Q hQ :=
  fun _ hT ↦ (mem_qPrime_iff hQ).mpr ⟨pPlusMinus_le_pGroup Q (qPlusMinus_le_pPlusMinus Q hT),
    mem_gradePair_iff.mpr (Submodule.mem_sup_left
      (gradeSubmodule_zero Q ▸ mem_aPlusMinus_iff.mp (qPlusMinus_le_aPlusMinus Q hT)))⟩

/-- In even dimension, `Q' ≤ P^±`. -/
theorem qPrime_le_pPlusMinus_of_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    qPrime Q hQ ≤ pPlusMinus Q :=
  fun _ hT ↦ pPlusMinus_eq_pGroup_of_even hQ heven ▸ (mem_qPrime_iff hQ).mp hT |>.1

/-- When `finrank K V ≡ 2 (mod 4)`, `qPlusMinus Q` coincides with `qPrime Q hQ`. -/
theorem qPlusMinus_eq_qPrime_of_mod_four_eq_two (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) = 2) : qPlusMinus Q = qPrime Q hQ := by
  apply SetLike.coe_injective
  rw [qPrime_coe_eq_aPrimeSet_inter_bPrimeSet,
    aPrimeSet_eq_aPlusMinus_of_mod_four Q (Or.inl hmod),
    bPrimeSet_eq_bPlusMinus_of_mod_four Q (Or.inr hmod),
    qPlusMinus_eq_aPlusMinus_inf_bPlusMinus, Subgroup.coe_inf]

/-- In dimension `4`, `qPrime Q hQ` coincides with `pPlusMinus Q`. -/
theorem qPrime_eq_pPlusMinus_of_finrank_eq_four (hQ : Q.Nondegenerate) (hn : finrank K V = 4) :
    qPrime Q hQ = pPlusMinus Q := by
  refine le_antisymm (qPrime_le_pPlusMinus_of_even hQ (hn ▸ by decide)) fun T hT ↦
    (mem_qPrime_iff hQ).mpr ⟨pPlusMinus_le_pGroup Q hT, ?_⟩
  rw [hn, ← quatSubspace_zero_of_finrank_eq_four hn, mem_quatSubspace_zero_iff]
  exact ⟨involute_eq_of_mem_even (reverse_mul_self_mem_evenOdd_zero hT),
    mem_quatSubspace_zero_sup_one_iff.mp (reverse_mul_self_mem_quatSubspace_zero_sup_one T.val)⟩

/-- When `(finrank K V : ZMod 4) ≠ 0`, `qGroup Q` coincides with `qPrime Q hQ`. -/
theorem qGroup_eq_qPrime_of_mod_four_ne_zero (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) : qGroup Q = qPrime Q hQ := by
  ext T; rw [mem_qGroup_iff, mem_qPrime_iff, ← SetLike.mem_coe, ← mem_aPrimeSet_iff,
    ← SetLike.mem_coe, aPrimeSet_eq_aGroup_of_mod_four hQ hmod, SetLike.mem_coe, SetLike.mem_coe]

end FiniteDimensionalStabilizers
end Papers.arxiv_2205_06045
