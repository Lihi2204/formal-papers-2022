module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Papers.arxiv_2209_10124.AdditiveCommuting
public import Papers.arxiv_2209_10124.AdditiveNilpotent
public import Papers.arxiv_2209_10124.BlockOperatorsDiag
public import Papers.arxiv_2209_10124.PeirceUpperTriangular

import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2209_10124.Basic
import Papers.arxiv_2209_10124.HilbertDrazin
import Papers.arxiv_2209_10124.KeyLemmas

/-!
# Block-Operator Pseudo-Core Invertibility on Hilbert Spaces (Section 4)

Lean 4 formalization under standard Lean axioms of Section 4 of Huanyin Chen and Marjan Sheibani,
*Pseudo core invertibility in Banach \*-algebras and its applications* (`arXiv:2209.10124v1`,
`main.tex`), proved for `2 × 2` bounded block operators
`ContinuousLinearMap.blockOp A B C D` on orthogonal direct sums `WithLp 2 (X × Y)` of complex
Hilbert spaces `X` and `Y`.

## Main declarations

- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_isNilpotent_pseudoCoreInverse_mul`
  and
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_isNilpotent_mul_pseudoCoreInverse`:
  additive block-operator criteria via `P = blockOp A 0 0 D` and `Q = blockOp 0 B C 0`.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_left`:
  strengthened off-diagonal nilpotency criterion without the unused
  `B.adjoint ∘L A = D ∘L B.adjoint` hypothesis.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_right` and
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_dual`:
  well-typed repaired counterparts to literal Corollary 4.4.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower`,
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower_posDrazinIndex`,
  and `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOp_of_mul_eq_zero_upper`:
  triangular splitting criteria when `B ∘L C = 0` and `C ∘L B = 0`.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_pseudoCoreInverse_mul`,
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_mul_pseudoCoreInverse`,
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_left`,
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_right`,
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower`, and
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower_posDrazinIndex`:
  non-`C*`-collapsing Peirce-block generalizations of Theorems 4.1, 4.3, 4.5 and Corollaries 4.2,
  4.4 across arbitrary unital `StarRing`s with a star projection `p`.

## Source correspondence

- `main.tex`:
  - Section 4, Theorem 4.1 (lines 450–494):
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_pseudoCoreInverse_mul`,
    `isPseudoCoreInvertible_peirce_of_isNilpotent_pseudoCoreInverse_mul`.
  - Section 4, Corollary 4.2 (lines 499–507):
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_mul_pseudoCoreInverse`,
    `isPseudoCoreInvertible_peirce_of_isNilpotent_mul_pseudoCoreInverse`.
  - Section 4, Theorem 4.3 (lines 511–607):
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_left`,
    `isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_left`.
  - Section 4, Corollary 4.4 (lines 609–610):
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_right`,
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_dual`,
    `isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_right`.
  - Section 4, Theorem 4.5 (lines 612–653):
    `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower`,
    `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower_posDrazinIndex`,
    `isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower`,
    `isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower_posDrazinIndex`.
  - Section 4, Corollary 4.6 (lines 655–656):
    `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_upper`.

## Formalization Notes

- Section 4 (`arXiv:2209.10124v1`, line 448) swaps the domains/codomains of `B` and `C` and states
  the section over Banach spaces, whereas `*` on `B(X ⊕ Y)` requires Hilbert-space adjoints
  (since the Banach dual `T* : Y* → X*` on line 496 changes codomains). Theorems 4.1, 4.3, 4.5
  and Corollaries 4.2, 4.4 are also proved in non-`C*`-collapsing Peirce-block generality over
  arbitrary unital `StarRing`s (`PeirceBlockStarRing`), while `BlockOperatorsWitnesses.lean`
  shows that Corollary 4.6 and the `M*` duality step fail in non-`C*` complex Banach `*-algebras`.
- Theorem 4.3's proof (`main.tex`, lines 537–543) claims `Q* P = P Q*` without `C* D = A C*`
  (refuted in `BlockOperatorsWitnesses.lean`); on Hilbert spaces Theorem 4.3 holds without
  `B* A = D B*` via `1 + Q^D P`, and in arbitrary unital `StarRing`s it holds under the symmetric
  `Q* P = P Q*` hypotheses `B* A = D B*` and `C* D = A C*`.
- Corollary 4.4 (`main.tex`, line 609) swaps `(BC)` and `(CB)` inside
  `A (CB)^{\textcircled{D}} B D (BC)^{\textcircled{D}} C` and writes `C* A = D C*`, making both
  ill-typed for `X ≠ Y` and false even for `X = Y` (`BlockOperatorsWitnesses.lean`); repaired in
  `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_right`,
  `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_dual`, and
  `isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_right`.
- Theorem 4.5 (`main.tex`, line 612) leaves `m` unbound in
  `∑_{i=1}^{i(A)} A^{i-1} A^π B D^{m-i} = 0`; repaired via `∃ m ≥ posDrazinIndex A, ... = 0`
  together with the `m = posDrazinIndex A` specialization.
-/

public section

namespace Papers.arxiv_2209_10124

open scoped InnerProductSpace
open StarRing StarProjectionCorner ContinuousLinearMap

section AlgebraicBlockHelpers

private lemma comp_pow_succ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : Y →L[ℂ] X) (B : X →L[ℂ] Y) :
    ∀ k : ℕ, (B ∘L A) ^ (k + 1) = B ∘L ((A ∘L B) ^ k) ∘L A
  | 0 => by ext x; simp
  | k + 1 => by rw [pow_succ, comp_pow_succ A B k, pow_succ]; ext x; simp [mul_def]

private lemma isNilpotent_comp_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (U : Y →L[ℂ] X) (V : X →L[ℂ] Y) :
    IsNilpotent (U ∘L V) ↔ IsNilpotent (V ∘L U) :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [comp_pow_succ U V k, hk]; simp⟩,
   fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [comp_pow_succ V U k, hk]; simp⟩⟩

private lemma eq_pow_mul_drazinSpectralIdempotent_of_pseudoCore {R : Type*} [Ring R] [StarRing R]
    {q : R} (hq : IsPseudoCoreInvertible q) :
    pseudoCoreInverse q * (q * drazinInverse q) = drazinInverse q := by
  set y := pseudoCoreInverse q
  set d := drazinInverse q
  set m := pseudoCoreIndex q
  have hpc := hq.isPseudoCoreInverseOf_pseudoCoreInverse
  have hm : 1 ≤ m := hpc.1
  have hmeq : m = posDrazinIndex q := hq.pseudoCoreIndex_eq_posDrazinIndex
  have hd_spec := hq.isDrazinInvertible.isDrazinInverseOf_posDrazinIndex
  have hq_y : q * y = q ^ m * y ^ m := (pow_mul_pow_eq_mul_of_mul_sq hpc.2.2.1 hm).symm
  have hq_d : q * d = q ^ m * d ^ m := by
    dsimp only [d]; rw [hmeq] at hm ⊢
    exact (pow_mul_pow_eq_mul_of_commute_of_mul_self hd_spec.1 hd_spec.2.1 hm).symm
  have hqy_idem : (q * y) * (q * d) = q * d := by
    have hm3 : q ^ m * y ^ m * q ^ m = q ^ m := (hpc.isOneThreeInverse_pow le_rfl).1
    calc (q * y) * (q * d) = (q ^ m * y ^ m) * (q ^ m * d ^ m) := by rw [hq_y, hq_d]
      _ = (q ^ m * y ^ m * q ^ m) * d ^ m := by noncomm_ring
      _ = q * d := by rw [hm3, ← hq_d]
  have hy_fac : y = d * (q * y) := by
    have hy_eq := eq_pow_succ_mul_pow_two_mul_pow_of_pow_mul_and_mul_sq
      hm hpc.2.1 hpc.2.2.1 le_rfl
    dsimp only [y, d, m] at hq_y hy_eq ⊢
    rw [← hpc.isDrazinInverseOf.eq_drazinInverse]
    rwa [hq_y]
  calc y * (q * d) = d * ((q * y) * (q * d)) := by conv_lhs => rw [hy_fac]; rw [mul_assoc]
    _ = d := by rw [hqy_idem]; dsimp only [d]; rw [← mul_assoc d q d, hd_spec.2.1]

private lemma isNilpotent_drazinInverse_mul_of_commute_of_isNilpotent_pseudoCoreInverse_mul
    {R : Type*} [Ring R] [StarRing R] {p q : R} (hq : IsPseudoCoreInvertible q)
    (hqp : Commute q p) (hnil : IsNilpotent (pseudoCoreInverse q * p)) :
    IsNilpotent (drazinInverse q * p) := by
  set y := pseudoCoreInverse q
  set d := drazinInverse q
  set eq := q * d
  have hd_spec := hq.isDrazinInvertible.isDrazinInverseOf_posDrazinIndex
  have hy_eq : y * eq = d := eq_pow_mul_drazinSpectralIdempotent_of_pseudoCore hq
  have heq_d : eq * d = d := by dsimp only [eq, d]; rw [hd_spec.1.eq, hd_spec.2.1]
  have hpeq : Commute eq p := hqp.mul_left (hd_spec.commute_of_commute hqp)
  have hpow : ∀ k : ℕ, (y * p) ^ (k + 1) * eq = (d * p) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp only [zero_add, pow_one, mul_assoc, ← hpeq.eq]; rw [← mul_assoc, hy_eq]
    | succ k ih =>
      calc (y * p) ^ (k + 2) * eq
          = (y * p) ^ (k + 1) * (y * p * eq) := by rw [pow_succ, mul_assoc]
        _ = (y * p) ^ (k + 1) * (d * p) := by
            rw [mul_assoc y p eq, ← hpeq.eq, ← mul_assoc y eq p, hy_eq]
        _ = (y * p) ^ (k + 1) * (eq * (d * p)) := by rw [← mul_assoc eq d p, heq_d]
        _ = ((y * p) ^ (k + 1) * eq) * (d * p) := (mul_assoc _ _ _).symm
        _ = (d * p) ^ (k + 2) := by rw [ih, ← pow_succ]
  obtain ⟨k, hk⟩ := hnil
  exact ⟨k + 1, by rw [← hpow k, pow_succ, hk, zero_mul, zero_mul]⟩

private lemma isNilpotent_drazin_mul_of_commute_of_pseudoCore_sq
    {R : Type*} [Ring R] [StarRing R] {p q : R} (hq2 : IsPseudoCoreInvertible (q ^ 2))
    (hqp : Commute q p) (hnil : IsNilpotent (pseudoCoreInverse (q ^ 2) * q * p)) :
    IsNilpotent (drazinInverse q * p) := by
  have hq : IsDrazinInvertible q :=
    (isDrazinInvertible_pow_iff (by decide : 1 ≤ 2)).mp hq2.isDrazinInvertible
  set dq := drazinInverse q
  set dq2 := drazinInverse (q ^ 2)
  set y2 := pseudoCoreInverse (q ^ 2)
  set e := q ^ 2 * dq2
  have hdq_spec := hq.isDrazinInverseOf_drazinInverse
  have hqd_q : drazinInverse q = dq2 * q := by
    rw [show dq2 = dq ^ 2 from drazinInverse_pow q 2, sq dq, mul_assoc dq dq q,
      ← hdq_spec.1.eq, ← mul_assoc dq q dq, hdq_spec.2.1]
  have hy2_e : y2 * e = dq2 := eq_pow_mul_drazinSpectralIdempotent_of_pseudoCore hq2
  have he_dq2 : e * dq2 = dq2 := by
    dsimp only [e, dq2]
    have hs := hq2.isDrazinInvertible.isDrazinInverseOf_posDrazinIndex
    rw [hs.1.eq, hs.2.1]
  have he_q : Commute e q := by
    have hq_q2 : Commute (q ^ 2) q := (Commute.refl q).pow_left 2
    exact hq_q2.mul_left (hq2.isDrazinInvertible.commute_drazinInverse_of_commute hq_q2)
  have he_p : Commute e p := by
    have hq2p : Commute (q ^ 2) p := hqp.pow_left 2
    exact hq2p.mul_left (hq2.isDrazinInvertible.commute_drazinInverse_of_commute hq2p)
  have hstep : (y2 * q * p) * e = dq * p := by
    calc (y2 * q * p) * e = y2 * (q * (p * e)) := by noncomm_ring
      _ = y2 * (q * (e * p)) := by rw [he_p.symm.eq]
      _ = y2 * ((q * e) * p) := by rw [← mul_assoc q e p]
      _ = y2 * ((e * q) * p) := by rw [he_q.symm.eq]
      _ = (y2 * e) * q * p := by noncomm_ring
      _ = dq * p := by rw [hy2_e, ← hqd_q]
  have he_dq_p : e * (dq * p) = dq * p := by
    dsimp only [dq]; rw [hqd_q, mul_assoc dq2 q p, ← mul_assoc e dq2 (q * p), he_dq2]
  have hpow : ∀ k : ℕ, (y2 * q * p) ^ (k + 1) * e = (dq * p) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa only [zero_add, pow_one] using hstep
    | succ k ih =>
      calc (y2 * q * p) ^ (k + 2) * e
          = (y2 * q * p) ^ (k + 1) * ((y2 * q * p) * e) := by rw [pow_succ, mul_assoc]
        _ = (y2 * q * p) ^ (k + 1) * (dq * p) := by rw [hstep]
        _ = (y2 * q * p) ^ (k + 1) * (e * (dq * p)) := by rw [he_dq_p]
        _ = ((y2 * q * p) ^ (k + 1) * e) * (dq * p) := (mul_assoc _ _ _).symm
        _ = (dq * p) ^ (k + 2) := by rw [ih, ← pow_succ]
  obtain ⟨k, hk⟩ := hnil
  exact ⟨k + 1, by rw [← hpow k, pow_succ, hk, zero_mul, zero_mul]⟩

private lemma isNilpotent_blockOffDiag_of_isNilpotent_comp
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {U : Y →L[ℂ] X} {V : X →L[ℂ] Y} (hUV : IsNilpotent (U ∘L V)) :
    IsNilpotent (blockOp (0 : X →L[ℂ] X) U V (0 : Y →L[ℂ] Y)) := by
  obtain ⟨k₁, hk₁⟩ := hUV
  obtain ⟨k₂, hk₂⟩ := (isNilpotent_comp_iff U V).mp ⟨k₁, hk₁⟩
  refine ⟨2 * max k₁ k₂, ?_⟩
  rw [pow_mul, blockOp_offDiag_sq, blockOp_diag_pow]
  have h1 : (U ∘L V) ^ max k₁ k₂ = 0 := by
    rw [← Nat.add_sub_of_le (le_max_left k₁ k₂), pow_add, hk₁, zero_mul]
  have h2 : (V ∘L U) ^ max k₁ k₂ = 0 := by
    rw [← Nat.add_sub_of_le (le_max_right k₁ k₂), pow_add, hk₂, zero_mul]
  rw [h1, h2, blockOp_zero]

private lemma pseudoCoreInverse_adjoint_eq_adjoint_dualPseudoCoreInverse
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (T : Z →L[ℂ] Z) :
    pseudoCoreInverse T.adjoint = (dualPseudoCoreInverse T).adjoint := by
  have h := (star_pseudoCoreInverse_eq_dualPseudoCoreInverse_star T.adjoint).1
  rw [star_eq_adjoint, star_eq_adjoint, adjoint_adjoint] at h
  simpa only [adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint h

private lemma add_pow_eq_of_mul_eq_zero' {R : Type*} [Ring R] {a b : R}
    (hab : a * b = 0) (hba : b * a = 0) :
    ∀ k : ℕ, 1 ≤ k → (a + b) ^ k = a ^ k + b ^ k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := add_pow_eq_of_mul_eq_zero' hab hba (k + 1) (Nat.succ_pos k)
    have hba_k : b ^ (k + 1) * a = 0 := by rw [pow_succ b k, mul_assoc, hba, mul_zero]
    have hab_k : a ^ (k + 1) * b = 0 := by rw [pow_succ a k, mul_assoc, hab, mul_zero]
    rw [pow_succ (a + b) (k + 1), ih, add_mul, mul_add, mul_add, hba_k, hab_k,
      pow_succ a (k + 1), pow_succ b (k + 1)]
    simp

private lemma isDrazinInvertible_orthogonal_add {R : Type*} [Ring R] {a b : R}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b)
    (hab : a * b = 0) (hba : b * a = 0) : IsDrazinInvertible (a + b) := by
  obtain ⟨hk₁, da, hda⟩ := ha.one_le_and_exists_posDrazinIndex
  obtain ⟨_, db, hdb⟩ := hb.one_le_and_exists_posDrazinIndex
  set m := max (posDrazinIndex a) (posDrazinIndex b)
  have hm1 : 1 ≤ m := le_trans hk₁ (le_max_left _ _)
  have hda' := hda.mono (le_max_left (posDrazinIndex a) (posDrazinIndex b))
  have hdb' := hdb.mono (le_max_right (posDrazinIndex a) (posDrazinIndex b))
  have hda_fac : da = a * da ^ 2 := by
    simpa using eq_pow_mul_pow_succ_of_commute_of_mul_self hda'.1 hda'.2.1 1
  have hda_fac' : da = da ^ 2 * a := by
    simpa using eq_pow_succ_mul_pow_of_commute_of_mul_self hda'.1 hda'.2.1 1
  have hdb_fac : db = b * db ^ 2 := by
    simpa using eq_pow_mul_pow_succ_of_commute_of_mul_self hdb'.1 hdb'.2.1 1
  have hdb_fac' : db = db ^ 2 * b := by
    simpa using eq_pow_succ_mul_pow_of_commute_of_mul_self hdb'.1 hdb'.2.1 1
  have hdab : da * b = 0 := by rw [hda_fac', mul_assoc, hab, mul_zero]
  have hbda : b * da = 0 := by rw [hda_fac, ← mul_assoc, hba, zero_mul]
  have hadb : a * db = 0 := by rw [hdb_fac, ← mul_assoc, hab, zero_mul]
  have hdba : db * a = 0 := by rw [hdb_fac', mul_assoc, hba, mul_zero]
  have ham_db : a ^ m * db = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm1)
    rw [hr, pow_succ, mul_assoc, hadb, mul_zero]
  have hbm_da : b ^ m * da = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm1)
    rw [hr, pow_succ, mul_assoc, hbda, mul_zero]
  have hcomm : Commute (a + b) (da + db) := by
    change (a + b) * (da + db) = (da + db) * (a + b)
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hadb, hdab, hbda, hdba,
      hda'.1.eq, hdb'.1.eq]
  refine ⟨da + db, m, hcomm, ?_, ?_⟩
  · calc (da + db) * (a + b) * (da + db)
        = (da * a + da * b + db * a + db * b) * (da + db) := by noncomm_ring
      _ = da * a * da + da * (a * db) + db * (b * da) + db * b * db := by
          rw [hdab, hdba, add_zero, add_zero]; noncomm_ring
      _ = da + db := by rw [hadb, hbda, mul_zero, mul_zero, add_zero, add_zero, hda'.2.1, hdb'.2.1]
  · rw [add_pow_eq_of_mul_eq_zero' hab hba m hm1]
    calc (a ^ m + b ^ m) * (da + db) * (a + b)
        = (a ^ m * da + a ^ m * db + b ^ m * da + b ^ m * db) * (a + b) := by noncomm_ring
      _ = a ^ m * da * a + a ^ m * (da * b) + b ^ m * (db * a) + b ^ m * db * b := by
          rw [ham_db, hbm_da, add_zero, add_zero]; noncomm_ring
      _ = a ^ m + b ^ m := by
          dsimp only [m] at hda' hdb' ⊢
          rw [hdab, hdba, mul_zero, mul_zero, add_zero, add_zero, hda'.2.2, hdb'.2.2]

private lemma isDrazinInvertible_idempotent_mul {R : Type*} [Ring R] {q : R}
    (hq : IsDrazinInvertible q) : IsDrazinInvertible ((q * drazinInverse q) * q) := by
  set d := drazinInverse q
  have hd_spec := hq.isDrazinInverseOf_drazinInverse
  have hdqd : d * q * d = d := hd_spec.2.1
  have hqd : q * d = d * q := hd_spec.1.eq
  refine ⟨d, 1, ?_, ?_, ?_⟩
  · change ((q * d) * q) * d = d * ((q * d) * q)
    calc ((q * d) * q) * d = q * (d * q * d) := by noncomm_ring
      _ = d * q := by rw [hdqd, hqd]
      _ = (d * q * d) * q := by rw [hdqd]
      _ = d * ((q * d) * q) := by noncomm_ring
  · calc d * ((q * d) * q) * d = (d * q * d) * (q * d) := by noncomm_ring
      _ = d := by rw [hdqd, ← mul_assoc, hdqd]
  · calc ((q * d) * q) ^ 1 * d * ((q * d) * q)
        = q * (d * q * d) * (q * d * q) := by rw [pow_one]; noncomm_ring
      _ = q * d * (q * d * q) := by rw [hdqd]
      _ = q * (d * q * d) * q := by noncomm_ring
      _ = ((q * d) * q) ^ 1 := by rw [hdqd, pow_one]

private lemma isDrazinInvertible_add_of_isNilpotent_of_commute {R : Type*} [Ring R] {a n : R}
    (ha : IsDrazinInvertible a) (hn : IsNilpotent n) (han : Commute a n) :
    IsDrazinInvertible (a + n) := by
  set d := drazinInverse a
  set f := a * d
  have hf : IsIdempotentElem f := isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self a)
  have hd_spec := ha.isDrazinInverseOf_drazinInverse
  have hdn : Commute d n := hd_spec.commute_of_commute han
  have hfa : Commute f a := (Commute.refl a).mul_left hd_spec.1.symm
  have hfn : Commute f n := han.mul_left hdn
  have hfan : Commute f (a + n) := hfa.add_right hfn
  have hp1_eq : f * (a + n) = (f * a) * (1 + d * n) := by
    have hfad : (f * a) * d = f := by
      calc (a * d * a) * d = a * (d * a * d) := by noncomm_ring
        _ = f := by rw [hd_spec.2.1]
    rw [mul_add (f * a) 1 (d * n), mul_one, ← mul_assoc (f * a) d n, hfad, mul_add f a n]
  have hp1_comm : Commute (f * a) (1 + d * n) :=
    (Commute.one_right _).add_right
      (((hd_spec.1.mul_left (Commute.refl d)).mul_left hd_spec.1).mul_right (hfn.mul_left han))
  have hp1_unit : IsUnit (1 + d * n) := (Commute.isNilpotent_mul_left hdn hn).isUnit_one_add
  have hp1_drz : IsDrazinInvertible (f * (a + n)) := by
    rw [hp1_eq]
    exact (isDrazinInvertible_idempotent_mul ha).mul_of_commute hp1_unit.isDrazinInvertible hp1_comm
  have hp2_drz : IsDrazinInvertible ((1 - f) * (a + n)) := by
    have h1fa : (1 - f) * a = a * drazinSpectralIdempotent a := by
      rw [drazinSpectralIdempotent_def]; exact ((Commute.one_left a).sub_left hfa).eq
    have h1fn_comm : Commute (1 - f) n := (Commute.one_left n).sub_left hfn
    have ha_nil : IsNilpotent ((1 - f) * a) := by
      rw [h1fa]; exact ha.isNilpotent_mul_drazinSpectralIdempotent
    have hn_nil : IsNilpotent ((1 - f) * n) := Commute.isNilpotent_mul_left h1fn_comm hn
    have hcomm_p2 : Commute ((1 - f) * a) ((1 - f) * n) :=
      ((Commute.refl _).mul_right h1fn_comm).mul_left
        (((Commute.one_left a).sub_left hfa).symm.mul_right han)
    rw [mul_add]
    exact (hcomm_p2.isNilpotent_add ha_nil hn_nil).isDrazinInvertible
  have horth1 : (f * (a + n)) * ((1 - f) * (a + n)) = 0 := by
    calc (f * (a + n)) * ((1 - f) * (a + n))
        = f * ((a + n) * (1 - f)) * (a + n) := by noncomm_ring
      _ = (f * (1 - f)) * (a + n) * (a + n) := by
          rw [((Commute.one_left _).sub_left hfan).symm.eq]; noncomm_ring
      _ = 0 := by rw [hf.mul_one_sub_self, zero_mul, zero_mul]
  have horth2 : ((1 - f) * (a + n)) * (f * (a + n)) = 0 := by
    calc ((1 - f) * (a + n)) * (f * (a + n))
        = (1 - f) * ((a + n) * f) * (a + n) := by noncomm_ring
      _ = ((1 - f) * f) * (a + n) * (a + n) := by rw [← hfan.eq]; noncomm_ring
      _ = 0 := by rw [hf.one_sub_mul_self, zero_mul, zero_mul]
  have hsum : f * (a + n) + (1 - f) * (a + n) = a + n := by rw [← add_mul, add_sub_cancel, one_mul]
  rw [← hsum]
  exact isDrazinInvertible_orthogonal_add hp1_drz hp2_drz horth1 horth2

private lemma isDrazinInvertible_add_of_commute_of_isUnit_drazinInverse_mul {R : Type*} [Ring R]
    {p q : R} (hp : IsDrazinInvertible p) (hq : IsDrazinInvertible q)
    (hpq : Commute p q) (hu : IsUnit (1 + drazinInverse q * p)) :
    IsDrazinInvertible (p + q) := by
  set d := drazinInverse q
  set e := q * d
  have he : IsIdempotentElem e := isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self q)
  have hq_spec := hq.isDrazinInverseOf_drazinInverse
  have hdp : Commute d p := hq_spec.commute_of_commute hpq.symm
  have he_q : Commute e q := (Commute.refl q).mul_left hq_spec.1.symm
  have he_p : Commute e p := hpq.symm.mul_left hdp
  have he_pq : Commute e (p + q) := he_p.add_right he_q
  have hepq_eq : e * (p + q) = (e * q) * (1 + d * p) := by
    have heqd : (e * q) * d = e := by
      calc (q * d * q) * d = q * (d * q * d) := by noncomm_ring
        _ = e := by rw [hq_spec.2.1]
    rw [mul_add (e * q) 1 (d * p), mul_one, ← mul_assoc (e * q) d p, heqd, mul_add e p q,
      add_comm (e * p) (e * q)]
  have heq_comm : Commute (e * q) (1 + d * p) :=
    (Commute.one_right _).add_right
      (((hq_spec.1.mul_left (Commute.refl d)).mul_left hq_spec.1).mul_right
        (he_p.mul_left hpq.symm))
  have h1_drz : IsDrazinInvertible (e * (p + q)) := by
    rw [hepq_eq]
    exact (isDrazinInvertible_idempotent_mul hq).mul_of_commute hu.isDrazinInvertible heq_comm
  have h2_drz : IsDrazinInvertible ((1 - e) * (p + q)) := by
    have h1ep : IsDrazinInvertible ((1 - e) * p) :=
      he.one_sub.isDrazinInvertible.mul_of_commute hp ((Commute.one_left p).sub_left he_p)
    have h1eq_eq : (1 - e) * q = q * drazinSpectralIdempotent q := by
      rw [drazinSpectralIdempotent_def]; exact ((Commute.one_left q).sub_left he_q).eq
    have h1eq_nil : IsNilpotent ((1 - e) * q) := by
      rw [h1eq_eq]; exact hq.isNilpotent_mul_drazinSpectralIdempotent
    have hcomm_1ep_q : Commute ((1 - e) * p) ((1 - e) * q) :=
      ((Commute.refl _).mul_right ((Commute.one_left q).sub_left he_q)).mul_left
        (((Commute.one_left p).sub_left he_p).symm.mul_right hpq)
    rw [mul_add]
    exact isDrazinInvertible_add_of_isNilpotent_of_commute h1ep h1eq_nil hcomm_1ep_q
  have horth1 : (e * (p + q)) * ((1 - e) * (p + q)) = 0 := by
    calc (e * (p + q)) * ((1 - e) * (p + q))
        = e * ((p + q) * (1 - e)) * (p + q) := by noncomm_ring
      _ = (e * (1 - e)) * (p + q) * (p + q) := by
          rw [((Commute.one_left _).sub_left he_pq).symm.eq]; noncomm_ring
      _ = 0 := by rw [he.mul_one_sub_self, zero_mul, zero_mul]
  have horth2 : ((1 - e) * (p + q)) * (e * (p + q)) = 0 := by
    calc ((1 - e) * (p + q)) * (e * (p + q))
        = (1 - e) * ((p + q) * e) * (p + q) := by noncomm_ring
      _ = ((1 - e) * e) * (p + q) * (p + q) := by rw [← he_pq.eq]; noncomm_ring
      _ = 0 := by rw [he.one_sub_mul_self, zero_mul, zero_mul]
  have hsum : e * (p + q) + (1 - e) * (p + q) = p + q := by rw [← add_mul, add_sub_cancel, one_mul]
  rw [← hsum]
  exact isDrazinInvertible_orthogonal_add h1_drz h2_drz horth1 horth2

private lemma telescoping_sum_one_sub {R : Type*} [Ring R] (a : R) :
    ∀ k : ℕ, (∑ i ∈ Finset.Icc 1 k, a ^ (i - 1)) * (1 - a) = 1 - a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), add_mul, telescoping_sum_one_sub a k]
    simp only [Nat.add_sub_cancel, mul_sub, mul_one, ← pow_succ]
    abel

end AlgebraicBlockHelpers

section Section4Theorems

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- On orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces, if `A`, `D`,
`B ∘L C`, and `C ∘L B` are pseudo-core invertible, `A ∘L B = B ∘L D`, `D ∘L C = C ∘L A`,
`A.adjoint ∘L B = B ∘L D.adjoint`, `D.adjoint ∘L C = C ∘L A.adjoint`, and
`pseudoCoreInverse A ∘L B ∘L pseudoCoreInverse D ∘L C` is nilpotent, then `blockOp A B C D` is
pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOp_of_isNilpotent_pseudoCoreInverse_mul
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (B ∘L C)) (hCB : IsPseudoCoreInvertible (C ∘L B))
    (hAB : A ∘L B = B ∘L D) (hDC : D ∘L C = C ∘L A)
    (hABAdj : A.adjoint ∘L B = B ∘L D.adjoint) (hDCAdj : D.adjoint ∘L C = C ∘L A.adjoint)
    (hNil : IsNilpotent (pseudoCoreInverse A ∘L B ∘L pseudoCoreInverse D ∘L C)) :
    IsPseudoCoreInvertible (blockOp A B C D) := by
  set P := blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D
  set Q := blockOp (0 : X →L[ℂ] X) B C (0 : Y →L[ℂ] Y)
  have hM : blockOp A B C D = P + Q := by rw [← blockOp_add]; simp
  have hP : IsPseudoCoreInvertible P := isPseudoCoreInvertible_blockDiag_iff.mpr ⟨hA, hD⟩
  have hQ : IsPseudoCoreInvertible Q := isPseudoCoreInvertible_blockOffDiag_of_sq hBC hCB
  have hPQ : P * Q = Q * P := by
    change blockOp A 0 0 D * blockOp 0 B C 0 = blockOp 0 B C 0 * blockOp A 0 0 D
    rw [blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp [hAB, hDC]
  have hsPQ : star P * Q = Q * star P := by
    change star (blockOp A 0 0 D) * blockOp 0 B C 0 = blockOp 0 B C 0 * star (blockOp A 0 0 D)
    rw [star_blockOp, blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp [star_eq_adjoint, hABAdj, hDCAdj]
  set U : Y →L[ℂ] X := pseudoCoreInverse A ∘L B
  set V : X →L[ℂ] Y := pseudoCoreInverse D ∘L C
  have hUV : IsNilpotent (U ∘L V) := by simpa only [U, V, comp_assoc] using hNil
  have hN : IsNilpotent (blockOp (0 : X →L[ℂ] X) U V 0) :=
    isNilpotent_blockOffDiag_of_isNilpotent_comp hUV
  have hw_eq : 1 + pseudoCoreInverse P * Q = 1 + blockOp (0 : X →L[ℂ] X) U V 0 := by
    rw [pseudoCoreInverse_blockDiag hA hD, blockOp_mul_blockOp]
    simp [U, V]
  have hw_unit : IsUnit (1 + pseudoCoreInverse P * Q) := by
    rw [hw_eq]; exact hN.isUnit_one_add
  have hw_pc : IsPseudoCoreInvertible (1 + pseudoCoreInverse P * Q) :=
    let ⟨x, hx⟩ := isCoreInvertible_of_isUnit hw_unit
    ⟨x, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hx⟩
  have hpi : drazinSpectralIdempotent (1 + pseudoCoreInverse P * Q) = 0 :=
    hw_unit.drazinSpectralIdempotent_eq_zero
  rw [hM]
  exact ((isPseudoCoreInvertible_add_iff_of_commute hP hQ hPQ hsPQ).mpr
    ⟨hw_pc, posDrazinIndex (1 + pseudoCoreInverse P * Q), le_rfl, by simp [hpi]⟩).1

/-- On orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces, if `A`, `D`,
`B ∘L C`, and `C ∘L B` are pseudo-core invertible, `A ∘L B = B ∘L D`, `D ∘L C = C ∘L A`,
`D.adjoint ∘L C = C ∘L A.adjoint`, `A.adjoint ∘L B = B ∘L D.adjoint`, and
`B ∘L pseudoCoreInverse D ∘L C ∘L pseudoCoreInverse A` is nilpotent, then `blockOp A B C D` is
pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOp_of_isNilpotent_mul_pseudoCoreInverse
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (B ∘L C)) (hCB : IsPseudoCoreInvertible (C ∘L B))
    (hAB : A ∘L B = B ∘L D) (hDC : D ∘L C = C ∘L A)
    (hDCAdj : D.adjoint ∘L C = C ∘L A.adjoint) (hABAdj : A.adjoint ∘L B = B ∘L D.adjoint)
    (hNil : IsNilpotent (B ∘L pseudoCoreInverse D ∘L C ∘L pseudoCoreInverse A)) :
    IsPseudoCoreInvertible (blockOp A B C D) := by
  have hNil' : IsNilpotent (pseudoCoreInverse A ∘L B ∘L pseudoCoreInverse D ∘L C) := by
    have h := (isNilpotent_comp_iff (B ∘L pseudoCoreInverse D ∘L C) (pseudoCoreInverse A)).mp
      (by simpa only [comp_assoc] using hNil)
    simpa only [comp_assoc] using h
  exact isPseudoCoreInvertible_blockOp_of_isNilpotent_pseudoCoreInverse_mul
    hA hD hBC hCB hAB hDC hABAdj hDCAdj hNil'

/-- On orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces, if `A`, `D`,
`B ∘L C`, and `C ∘L B` are pseudo-core invertible, `A ∘L B = B ∘L D`, `D ∘L C = C ∘L A`, and
`B ∘L pseudoCoreInverse (C ∘L B) ∘L D ∘L C ∘L pseudoCoreInverse (B ∘L C) ∘L A` is nilpotent, then
`blockOp A B C D` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_left
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (B ∘L C)) (hCB : IsPseudoCoreInvertible (C ∘L B))
    (hAB : A ∘L B = B ∘L D) (hDC : D ∘L C = C ∘L A)
    (hNil : IsNilpotent (B ∘L pseudoCoreInverse (C ∘L B) ∘L D ∘L C ∘L
      pseudoCoreInverse (B ∘L C) ∘L A)) :
    IsPseudoCoreInvertible (blockOp A B C D) := by
  set P := blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D
  set Q := blockOp (0 : X →L[ℂ] X) B C (0 : Y →L[ℂ] Y)
  have hM : blockOp A B C D = P + Q := by rw [← blockOp_add]; simp
  have hP_pc : IsPseudoCoreInvertible P := isPseudoCoreInvertible_blockDiag_iff.mpr ⟨hA, hD⟩
  have hQ_pc : IsPseudoCoreInvertible Q := isPseudoCoreInvertible_blockOffDiag_of_sq hBC hCB
  have hPQ : Commute P Q := by
    change blockOp A 0 0 D * blockOp 0 B C 0 = blockOp 0 B C 0 * blockOp A 0 0 D
    rw [blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp [hAB, hDC]
  set U : Y →L[ℂ] X := B ∘L pseudoCoreInverse (C ∘L B) ∘L D
  set V : X →L[ℂ] Y := C ∘L pseudoCoreInverse (B ∘L C) ∘L A
  have hUV : IsNilpotent (U ∘L V) := by simpa only [U, V, comp_assoc] using hNil
  have hQP_nil : IsNilpotent (pseudoCoreInverse Q * P) := by
    rw [pseudoCoreInverse_blockOffDiag hBC hCB]
    have hmul : blockOp (0 : X →L[ℂ] X) (B ∘L pseudoCoreInverse (C ∘L B))
        (C ∘L pseudoCoreInverse (B ∘L C)) 0 * P =
        blockOp (0 : X →L[ℂ] X) U V 0 := by
      rw [blockOp_mul_blockOp]
      simp [U, V, comp_assoc]
    rw [hmul]
    exact isNilpotent_blockOffDiag_of_isNilpotent_comp hUV
  have hdQP_nil : IsNilpotent (drazinInverse Q * P) :=
    isNilpotent_drazinInverse_mul_of_commute_of_isNilpotent_pseudoCoreInverse_mul
      hQ_pc hPQ.symm hQP_nil
  rw [hM, ← isDrazinInvertible_iff_isPseudoCoreInvertible]
  exact isDrazinInvertible_add_of_commute_of_isUnit_drazinInverse_mul
    hP_pc.isDrazinInvertible hQ_pc.isDrazinInvertible hPQ hdQP_nil.isUnit_one_add

/-- On orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces, if `A`, `D`,
`B ∘L C`, and `C ∘L B` are pseudo-core invertible, `A ∘L B = B ∘L D`, `D ∘L C = C ∘L A`, and
`A ∘L pseudoCoreInverse (B ∘L C) ∘L B ∘L D ∘L pseudoCoreInverse (C ∘L B) ∘L C` is nilpotent, then
`blockOp A B C D` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_right
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (B ∘L C)) (hCB : IsPseudoCoreInvertible (C ∘L B))
    (hAB : A ∘L B = B ∘L D) (hDC : D ∘L C = C ∘L A)
    (hNil : IsNilpotent (A ∘L pseudoCoreInverse (B ∘L C) ∘L B ∘L D ∘L
      pseudoCoreInverse (C ∘L B) ∘L C)) :
    IsPseudoCoreInvertible (blockOp A B C D) := by
  set P := blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D
  set Q := blockOp (0 : X →L[ℂ] X) B C (0 : Y →L[ℂ] Y)
  have hM : blockOp A B C D = P + Q := by rw [← blockOp_add]; simp
  have hP_pc : IsPseudoCoreInvertible P := isPseudoCoreInvertible_blockDiag_iff.mpr ⟨hA, hD⟩
  have hQ2_pc : IsPseudoCoreInvertible (Q ^ 2) := by
    rw [blockOp_offDiag_sq]
    exact isPseudoCoreInvertible_blockDiag_iff.mpr ⟨hBC, hCB⟩
  have hQ_pc : IsPseudoCoreInvertible Q := isPseudoCoreInvertible_of_sq hQ2_pc
  have hPQ : Commute P Q := by
    change blockOp A 0 0 D * blockOp 0 B C 0 = blockOp 0 B C 0 * blockOp A 0 0 D
    rw [blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp [hAB, hDC]
  set U : Y →L[ℂ] X := pseudoCoreInverse (B ∘L C) ∘L B ∘L D
  set V : X →L[ℂ] Y := pseudoCoreInverse (C ∘L B) ∘L C ∘L A
  have hUV : IsNilpotent (U ∘L V) := by
    have hrot := (isNilpotent_comp_iff
      A (pseudoCoreInverse (B ∘L C) ∘L B ∘L D ∘L pseudoCoreInverse (C ∘L B) ∘L C)).mp
      (by simpa only [comp_assoc] using hNil)
    simpa only [U, V, comp_assoc] using hrot
  have hQ2QP_nil : IsNilpotent (pseudoCoreInverse (Q ^ 2) * Q * P) := by
    have hmul : pseudoCoreInverse (Q ^ 2) * Q * P = blockOp (0 : X →L[ℂ] X) U V 0 := by
      rw [blockOp_offDiag_sq, pseudoCoreInverse_blockDiag hBC hCB, blockOp_mul_blockOp,
        blockOp_mul_blockOp]
      simp [U, V, comp_assoc]
    rw [hmul]
    exact isNilpotent_blockOffDiag_of_isNilpotent_comp hUV
  have hdQP_nil : IsNilpotent (drazinInverse Q * P) :=
    isNilpotent_drazin_mul_of_commute_of_pseudoCore_sq hQ2_pc hPQ.symm hQ2QP_nil
  rw [hM, ← isDrazinInvertible_iff_isPseudoCoreInvertible]
  exact isDrazinInvertible_add_of_commute_of_isUnit_drazinInverse_mul
    hP_pc.isDrazinInvertible hQ_pc.isDrazinInvertible hPQ hdQP_nil.isUnit_one_add

/-- Dual-inverse counterpart on `WithLp 2 (X × Y)`: if `A`, `D`, `B ∘L C`, and `C ∘L B` are
pseudo-core invertible, `A ∘L B = B ∘L D`, `D ∘L C = C ∘L A`, and
`A ∘L dualPseudoCoreInverse (B ∘L C) ∘L B ∘L D ∘L dualPseudoCoreInverse (C ∘L B) ∘L C` is
nilpotent, then `blockOp A B C D` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_dual
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (B ∘L C)) (hCB : IsPseudoCoreInvertible (C ∘L B))
    (hAB : A ∘L B = B ∘L D) (hDC : D ∘L C = C ∘L A)
    (hNil : IsNilpotent (A ∘L dualPseudoCoreInverse (B ∘L C) ∘L B ∘L D ∘L
      dualPseudoCoreInverse (C ∘L B) ∘L C)) :
    IsPseudoCoreInvertible (blockOp A B C D) := by
  have hAdj_nil : IsNilpotent (C.adjoint ∘L pseudoCoreInverse (B.adjoint ∘L C.adjoint) ∘L
      D.adjoint ∘L B.adjoint ∘L pseudoCoreInverse (C.adjoint ∘L B.adjoint) ∘L A.adjoint) := by
    obtain ⟨k, hk⟩ := hNil
    let W := A ∘L dualPseudoCoreInverse (B ∘L C) ∘L B ∘L D ∘L dualPseudoCoreInverse (C ∘L B) ∘L C
    have hstar : W.adjoint ^ k = 0 := by
      have hs := congrArg ContinuousLinearMap.adjoint hk
      have hpow : (W ^ k).adjoint = W.adjoint ^ k := by
        simpa only [← star_eq_adjoint] using star_pow W k
      rwa [hpow, map_zero] at hs
    have heq : W.adjoint = C.adjoint ∘L pseudoCoreInverse (B.adjoint ∘L C.adjoint) ∘L D.adjoint ∘L
        B.adjoint ∘L pseudoCoreInverse (C.adjoint ∘L B.adjoint) ∘L A.adjoint := by
      simp only [W, adjoint_comp, ← pseudoCoreInverse_adjoint_eq_adjoint_dualPseudoCoreInverse,
        comp_assoc]
    exact ⟨k, heq ▸ hstar⟩
  have hAB' : A.adjoint ∘L C.adjoint = C.adjoint ∘L D.adjoint := by
    simpa only [adjoint_comp] using congrArg ContinuousLinearMap.adjoint hDC.symm
  have hDC' : D.adjoint ∘L B.adjoint = B.adjoint ∘L A.adjoint := by
    simpa only [adjoint_comp] using congrArg ContinuousLinearMap.adjoint hAB.symm
  have hCB' : IsPseudoCoreInvertible (C.adjoint ∘L B.adjoint) := by
    rw [← adjoint_comp]; exact isPseudoCoreInvertible_adjoint_iff.mpr hBC
  have hBC' : IsPseudoCoreInvertible (B.adjoint ∘L C.adjoint) := by
    rw [← adjoint_comp]; exact isPseudoCoreInvertible_adjoint_iff.mpr hCB
  have hM_adj : IsPseudoCoreInvertible (blockOp A.adjoint C.adjoint B.adjoint D.adjoint) :=
    isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_left
      (isPseudoCoreInvertible_adjoint_iff.mpr hA) (isPseudoCoreInvertible_adjoint_iff.mpr hD)
      hCB' hBC' hAB' hDC' hAdj_nil
  rw [← adjoint_blockOp] at hM_adj
  exact isPseudoCoreInvertible_adjoint_iff.mp hM_adj

/-- On orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces, if `A` and `D` are
pseudo-core invertible with `B ∘L C = 0`, `C ∘L B = 0`, `C ∘L A = D ∘L C`,
`A ∘L C.adjoint = C.adjoint ∘L D`, and
`∑ i ∈ Finset.Icc 1 m, (A ^ (i - 1) * drazinSpectralIdempotent A) ∘L B ∘L D ^ (m - i) = 0` for
some `m ≥ posDrazinIndex A`, then `blockOp A B C D` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : B ∘L C = 0) (hCB : C ∘L B = 0)
    (hCA : C ∘L A = D ∘L C) (hACAdj : A ∘L C.adjoint = C.adjoint ∘L D)
    (hsum : ∃ m : ℕ, posDrazinIndex A ≤ m ∧
      ∑ i ∈ Finset.Icc 1 m,
        (A ^ (i - 1) * drazinSpectralIdempotent A) ∘L B ∘L (D ^ (m - i)) = 0) :
    IsPseudoCoreInvertible (blockOp A B C D) := by
  set P := blockOp (0 : X →L[ℂ] X) 0 C (0 : Y →L[ℂ] Y)
  set Q := blockOp A B (0 : X →L[ℂ] Y) D
  have hM : blockOp A B C D = P + Q := by rw [← blockOp_add]; simp
  have hP_nil : IsNilpotent P := ⟨2, by rw [sq, blockOp_mul_blockOp]; simp⟩
  have hPQ : P * Q = Q * P := by
    change blockOp 0 0 C 0 * blockOp A B 0 D = blockOp A B 0 D * blockOp 0 0 C 0
    rw [blockOp_mul_blockOp, blockOp_mul_blockOp]; simp [hBC, hCB, hCA]
  have hsPQ : star P * Q = Q * star P := by
    change star (blockOp 0 0 C 0) * blockOp A B 0 D = blockOp A B 0 D * star (blockOp 0 0 C 0)
    rw [star_blockOp, blockOp_mul_blockOp, blockOp_mul_blockOp]; simp [hACAdj]
  let hp := isStarProjection_blockProjLeft (X := X) (Y := Y)
  have htri : (1 - blockProjLeft X Y) * Q * blockProjLeft X Y = 0 := by
    rw [one_sub_blockProjLeft, blockProjRight_def, blockProjLeft_def, blockOp_mul_blockOp,
      blockOp_mul_blockOp]; simp
  have hcomp_A : compress hp Q = (blockLeftCornerEquiv (X := X) (Y := Y)).symm A :=
    compress_blockOp_left A B 0 D
  have hcomp_D : compress hp.one_sub Q = (blockRightCornerEquiv (X := X) (Y := Y)).symm D :=
    compress_blockOp_right A B 0 D
  have hQ1_pc : IsPseudoCoreInvertible (compress hp Q) :=
    hcomp_A ▸ (isPseudoCoreInvertible_starRingEquiv_iff _).mpr hA
  have hQ4_pc : IsPseudoCoreInvertible (compress hp.one_sub Q) :=
    hcomp_D ▸ (isPseudoCoreInvertible_starRingEquiv_iff _).mpr hD
  have hidx_A : posDrazinIndex (compress hp Q) = posDrazinIndex A :=
    hcomp_A ▸ posDrazinIndex_starRingEquiv _ A
  obtain ⟨m, hm_le, hm_sum⟩ := hsum
  have hQ_sum : ∑ i ∈ Finset.Icc 1 m,
      (compress hp Q).val ^ (i - 1) * drazinSpectralIdempotent (compress hp Q).val *
        (blockProjLeft X Y * Q * (1 - blockProjLeft X Y)) *
        (compress hp.one_sub Q).val ^ (m - i) = 0 := by
    have hcomp_A_val : (compress hp Q).val = blockOp A (0 : Y →L[ℂ] X) 0 0 := by
      rw [hcomp_A, val_blockLeftCornerEquiv_symm]
    have hcomp_D_val : (compress hp.one_sub Q).val = blockOp (0 : X →L[ℂ] X) 0 0 D := by
      rw [hcomp_D, val_blockRightCornerEquiv_symm]
    have h12_val : blockProjLeft X Y * Q * (1 - blockProjLeft X Y) =
        blockOp (0 : X →L[ℂ] X) B 0 0 := by
      rw [one_sub_blockProjLeft, blockProjRight_def, blockProjLeft_def, blockOp_mul_blockOp,
        blockOp_mul_blockOp]; simp [one_def]
    have hterm : ∀ i : ℕ,
        (compress hp Q).val ^ (i - 1) * drazinSpectralIdempotent (compress hp Q).val *
          (blockProjLeft X Y * Q * (1 - blockProjLeft X Y)) *
          (compress hp.one_sub Q).val ^ (m - i) =
        blockOp (0 : X →L[ℂ] X)
          ((A ^ (i - 1) * drazinSpectralIdempotent A) ∘L B ∘L (D ^ (m - i))) 0 0 := by
      intro i
      rw [hcomp_A_val, hcomp_D_val, h12_val, drazinSpectralIdempotent_blockDiag_left]
      have hleft : (blockOp A (0 : Y →L[ℂ] X) 0 0) ^ (i - 1) *
          blockOp (drazinSpectralIdempotent A) 0 0 (1 : Y →L[ℂ] Y) *
          blockOp (0 : X →L[ℂ] X) B 0 0 =
          blockOp (0 : X →L[ℂ] X) ((A ^ (i - 1) * drazinSpectralIdempotent A) ∘L B) 0 0 := by
        rcases i - 1 with _ | r
        · rw [pow_zero, one_mul, pow_zero, one_mul, blockOp_mul_blockOp]; simp
        · rw [blockOp_diag_pow, blockOp_mul_blockOp, blockOp_mul_blockOp]; simp [← mul_def]
      rw [hleft]
      rcases m - i with _ | s
      · rw [pow_zero, mul_one, pow_zero, one_def, comp_id]
      · rw [blockOp_diag_pow, blockOp_mul_blockOp]; simp [comp_assoc]
    have hsum_blk : ∀ s : Finset ℕ, (∑ i ∈ s,
        blockOp (0 : X →L[ℂ] X)
          ((A ^ (i - 1) * drazinSpectralIdempotent A) ∘L B ∘L (D ^ (m - i)))
          (0 : X →L[ℂ] Y) (0 : Y →L[ℂ] Y)) =
        blockOp 0 (∑ i ∈ s,
          (A ^ (i - 1) * drazinSpectralIdempotent A) ∘L B ∘L (D ^ (m - i))) 0 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, ← blockOp_add]; simp
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hsum_blk, hm_sum, blockOp_zero]
  have hQ_pc : IsPseudoCoreInvertible Q :=
    ((isPseudoCoreInvertible_peirce_upper_iff hp htri).mpr
      ⟨hQ1_pc, hQ4_pc, m, hidx_A ▸ hm_le, hQ_sum⟩).1
  rw [hM]
  exact isPseudoCoreInvertible_add_of_isNilpotent hP_nil hQ_pc hPQ hsPQ

/-- On orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces, if `A` and `D` are
pseudo-core invertible with `B ∘L C = 0`, `C ∘L B = 0`, `C ∘L A = D ∘L C`,
`A ∘L C.adjoint = C.adjoint ∘L D`, and
`∑ i ∈ Finset.Icc 1 (posDrazinIndex A), (A ^ (i - 1) * drazinSpectralIdempotent A) ∘L B ∘L
  D ^ (posDrazinIndex A - i) = 0`, then `blockOp A B C D` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower_posDrazinIndex
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : B ∘L C = 0) (hCB : C ∘L B = 0)
    (hCA : C ∘L A = D ∘L C) (hACAdj : A ∘L C.adjoint = C.adjoint ∘L D)
    (hsum : ∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      (A ^ (i - 1) * drazinSpectralIdempotent A) ∘L B ∘L
        (D ^ (posDrazinIndex A - i)) = 0) :
    IsPseudoCoreInvertible (blockOp A B C D) :=
  isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower
    hA hD hBC hCB hCA hACAdj ⟨posDrazinIndex A, le_rfl, hsum⟩

/-- On orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces, if `A` and `D` are
pseudo-core invertible with `B ∘L C = 0`, `C ∘L B = 0`, `A ∘L B = B ∘L D`,
`A.adjoint ∘L B = B ∘L D.adjoint`, and
`∑ i ∈ Finset.Icc 1 (posDrazinIndex A), C ∘L (A ^ (i - 1)) ∘L drazinSpectralIdempotent A = 0`,
then `blockOp A B C D` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOp_of_mul_eq_zero_upper
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : B ∘L C = 0) (hCB : C ∘L B = 0)
    (hAB : A ∘L B = B ∘L D) (hABAdj : A.adjoint ∘L B = B ∘L D.adjoint)
    (hsum : ∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      C ∘L (A ^ (i - 1)) ∘L drazinSpectralIdempotent A = 0) :
    IsPseudoCoreInvertible (blockOp A B C D) := by
  have hCpi : C ∘L drazinSpectralIdempotent A = 0 := by
    by_cases hAu : IsUnit A
    · rw [hAu.drazinSpectralIdempotent_eq_zero, comp_zero]
    · have ha_drz : IsDrazinInvertible A := hA.isDrazinInvertible
      have hcomm_pi : Commute A (drazinSpectralIdempotent A) := commute_drazinSpectralIdempotent A
      have hpi_pow : A ^ posDrazinIndex A * drazinSpectralIdempotent A = 0 := by
        have hle : drazinIndex A ≤ posDrazinIndex A := by
          rw [ha_drz.posDrazinIndex_eq_max_drazinIndex_one]; exact le_max_left _ _
        have hpow_zero : (A * drazinSpectralIdempotent A) ^ posDrazinIndex A = 0 :=
          (ha_drz.mul_drazinSpectralIdempotent_pow_eq_zero_iff
            ha_drz.one_le_posDrazinIndex).mpr hle
        rwa [hcomm_pi.mul_pow, (isIdempotentElem_drazinSpectralIdempotent A).pow_eq
          (Nat.one_le_iff_ne_zero.mp ha_drz.one_le_posDrazinIndex)] at hpow_zero
      have hcomp_right :
          (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
            C ∘L (A ^ (i - 1)) ∘L drazinSpectralIdempotent A) ∘L (1 - A) = 0 := by
        rw [hsum, zero_comp]
      have hsum_pull :
          (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
            C ∘L (A ^ (i - 1)) ∘L drazinSpectralIdempotent A) ∘L (1 - A) =
          C ∘L (((∑ i ∈ Finset.Icc 1 (posDrazinIndex A), A ^ (i - 1)) * (1 - A)) *
            drazinSpectralIdempotent A) := by
        ext x; simp only [comp_apply, sum_apply, mul_def]; rw [← map_sum C]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := ((Commute.one_left _).sub_left hcomm_pi).eq
        congr 1; exact congrArg (fun T : X →L[ℂ] X ↦ T x) h1.symm
      rwa [hsum_pull, telescoping_sum_one_sub, sub_mul, one_mul, hpi_pow, sub_zero]
        at hcomp_right
  have hpiC_adj : drazinSpectralIdempotent A.adjoint ∘L C.adjoint = 0 := by
    rw [drazinSpectralIdempotent_adjoint, ← adjoint_comp, hCpi, map_zero]
  have hBC' : C.adjoint ∘L B.adjoint = 0 := by rw [← adjoint_comp, hBC, map_zero]
  have hCB' : B.adjoint ∘L C.adjoint = 0 := by rw [← adjoint_comp, hCB, map_zero]
  have hCA' : B.adjoint ∘L A.adjoint = D.adjoint ∘L B.adjoint := by
    simpa only [adjoint_comp] using congrArg ContinuousLinearMap.adjoint hAB
  have hAC' : A.adjoint ∘L B.adjoint.adjoint = B.adjoint.adjoint ∘L D.adjoint := by
    rw [adjoint_adjoint]; exact hABAdj
  have hsum' : ∑ i ∈ Finset.Icc 1 (posDrazinIndex A.adjoint),
      (A.adjoint ^ (i - 1) * drazinSpectralIdempotent A.adjoint) ∘L C.adjoint ∘L
        (D.adjoint ^ (posDrazinIndex A.adjoint - i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (A.adjoint ^ (i - 1)) ∘L (drazinSpectralIdempotent A.adjoint ∘L C.adjoint) ∘L
      (D.adjoint ^ (posDrazinIndex A.adjoint - i)) = 0
    rw [hpiC_adj, zero_comp, comp_zero]
  have hM_adj : IsPseudoCoreInvertible (blockOp A.adjoint C.adjoint B.adjoint D.adjoint) :=
    isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower
      (isPseudoCoreInvertible_adjoint_iff.mpr hA) (isPseudoCoreInvertible_adjoint_iff.mpr hD)
      hBC' hCB' hCA' hAC' ⟨posDrazinIndex A.adjoint, le_rfl, hsum'⟩
  rw [← adjoint_blockOp] at hM_adj
  exact isPseudoCoreInvertible_adjoint_iff.mp hM_adj

end Section4Theorems

section PeirceBlockStarRing

variable {R : Type*} [Ring R] [StarRing R]

omit [StarRing R] in
private lemma peirce_mul_pow_succ (u v : R) :
    ∀ k : ℕ, (v * u) ^ (k + 1) = v * (u * v) ^ k * u
  | 0 => by simp
  | k + 1 => by rw [pow_succ, peirce_mul_pow_succ u v k, pow_succ]; noncomm_ring

omit [StarRing R] in
private lemma isNilpotent_mul_iff_ring (u v : R) :
    IsNilpotent (u * v) ↔ IsNilpotent (v * u) :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [peirce_mul_pow_succ u v k, hk, mul_zero, zero_mul]⟩,
   fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [peirce_mul_pow_succ v u k, hk, mul_zero, zero_mul]⟩⟩

private lemma peirce_star_offDiag_left {p C : R} (hp : IsStarProjection p)
    (hCp : (1 - p) * C = C) (hCq : C * p = C) :
    p * star C = star C ∧ star C * (1 - p) = star C := by
  have hp_star : star p = p := hp.isSelfAdjoint.star_eq
  have h1p_star : star (1 - p) = 1 - p := by simp [star_sub, hp_star]
  refine ⟨?_, ?_⟩
  · calc p * star C = star (C * p) := by rw [star_mul, hp_star]
      _ = star C := by rw [hCq]
  · calc star C * (1 - p) = star ((1 - p) * C) := by rw [star_mul, h1p_star]
      _ = star C := by rw [hCp]

private lemma peirce_diag_isPseudoCoreInvertible
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D) :
    IsPseudoCoreInvertible (A.val + D.val) ∧
      pseudoCoreInverse (A.val + D.val) =
        (pseudoCoreInverse A).val + (pseudoCoreInverse D).val := by
  have hP1 : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hP2 : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  have hAD : A.val * D.val = 0 := by
    calc A.val * D.val = A.val * (p * (1 - p)) * D.val := by
          rw [← mul_assoc A.val p, A.val_mul_proj, mul_assoc, D.mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hDA : D.val * A.val = 0 := by
    calc D.val * A.val = D.val * ((1 - p) * p) * A.val := by
          rw [← mul_assoc D.val (1 - p), D.val_mul_proj, mul_assoc, A.mul_val]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hsAD : star A.val * D.val = 0 := by
    rw [← StarProjectionCorner.val_star]
    calc (star A).val * D.val = (star A).val * (p * (1 - p)) * D.val := by
          rw [← mul_assoc (star A).val p, (star A).val_mul_proj, mul_assoc, D.mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hA' : IsPseudoCoreInvertible A.val := (isPseudoCoreInvertible_corner_iff hp A).mp hA
  have hD' : IsPseudoCoreInvertible D.val :=
    (isPseudoCoreInvertible_corner_iff hp.one_sub D).mp hD
  refine ⟨isPseudoCoreInvertible_add_of_mul_eq_zero hA' hD' hAD hDA hsAD, ?_⟩
  rw [pseudoCoreInverse_add_of_mul_eq_zero hA' hD' hAD hDA hsAD,
    ← val_pseudoCoreInverse_corner hp A, ← val_pseudoCoreInverse_corner hp.one_sub D]

private lemma peirce_offDiag_sq_isPseudoCoreInvertible
    {p : R} (hp : IsStarProjection p) {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hBC : IsPseudoCoreInvertible (compress hp (B * C)))
    (hCB : IsPseudoCoreInvertible (compress hp.one_sub (C * B))) :
    IsPseudoCoreInvertible ((B + C) ^ 2) ∧
      pseudoCoreInverse ((B + C) ^ 2) =
        (pseudoCoreInverse (compress hp (B * C))).val +
          (pseudoCoreInverse (compress hp.one_sub (C * B))).val := by
  have hP1 : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hP2 : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  have hBB : B * B = 0 := by
    calc B * B = B * ((1 - p) * p) * B := by
          rw [← mul_assoc B (1 - p), hBq, mul_assoc, hBp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hCC : C * C = 0 := by
    calc C * C = C * (p * (1 - p)) * C := by
          rw [← mul_assoc C p, hCq, mul_assoc, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hQ2_eq : (B + C) ^ 2 = B * C + C * B := by
    rw [sq, add_mul, mul_add, mul_add, hBB, hCC, zero_add, add_zero]
  have hBC_val : (compress hp (B * C)).val = B * C := by
    rw [val_compress, ← mul_assoc, hBp, mul_assoc, hCq]
  have hCB_val : (compress hp.one_sub (C * B)).val = C * B := by
    rw [val_compress, ← mul_assoc, hCp, mul_assoc, hBq]
  have hBC' : IsPseudoCoreInvertible (B * C) := by
    rw [← hBC_val]; exact (isPseudoCoreInvertible_corner_iff hp _).mp hBC
  have hCB' : IsPseudoCoreInvertible (C * B) := by
    rw [← hCB_val]; exact (isPseudoCoreInvertible_corner_iff hp.one_sub _).mp hCB
  have hBC_CB : (B * C) * (C * B) = 0 := by
    calc (B * C) * (C * B) = B * (C * C) * B := by noncomm_ring
      _ = 0 := by rw [hCC, mul_zero, zero_mul]
  have hCB_BC : (C * B) * (B * C) = 0 := by
    calc (C * B) * (B * C) = C * (B * B) * C := by noncomm_ring
      _ = 0 := by rw [hBB, mul_zero, zero_mul]
  have hsBC_CB : star (B * C) * (C * B) = 0 := by
    rw [← hBC_val, ← StarProjectionCorner.val_star]
    calc (star (compress hp (B * C))).val * (C * B) =
          (star (compress hp (B * C))).val * (p * (1 - p)) * (C * B) := by
            rw [← mul_assoc _ p, (star (compress hp (B * C))).val_mul_proj,
              mul_assoc, ← mul_assoc (1 - p) C B, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [hQ2_eq]
    exact isPseudoCoreInvertible_add_of_mul_eq_zero hBC' hCB' hBC_CB hCB_BC hsBC_CB
  · rw [hQ2_eq, pseudoCoreInverse_add_of_mul_eq_zero hBC' hCB' hBC_CB hCB_BC hsBC_CB,
      val_pseudoCoreInverse_corner hp (compress hp (B * C)),
      val_pseudoCoreInverse_corner hp.one_sub (compress hp.one_sub (C * B)),
      hBC_val, hCB_val]

private lemma peirce_diag_commute_offDiag
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hAB : A.val * B = B * D.val) (hDC : D.val * C = C * A.val) :
    (A.val + D.val) * (B + C) = (B + C) * (A.val + D.val) := by
  have hP1 : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hP2 : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  have hAC : A.val * C = 0 := by
    calc A.val * C = A.val * (p * (1 - p)) * C := by
          rw [← mul_assoc A.val p, A.val_mul_proj, mul_assoc, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hDB : D.val * B = 0 := by
    calc D.val * B = D.val * ((1 - p) * p) * B := by
          rw [← mul_assoc D.val (1 - p), D.val_mul_proj, mul_assoc, hBp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hBA : B * A.val = 0 := by
    calc B * A.val = B * ((1 - p) * p) * A.val := by
          rw [← mul_assoc B (1 - p), hBq, mul_assoc, A.mul_val]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hCD : C * D.val = 0 := by
    calc C * D.val = C * (p * (1 - p)) * D.val := by
          rw [← mul_assoc C p, hCq, mul_assoc, D.mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hAC, hDB, hBA, hCD, hAB, hDC]
  simp

private lemma peirce_star_diag_commute_offDiag
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hABAdj : star A.val * B = B * star D.val)
    (hDCAdj : star D.val * C = C * star A.val) :
    star (A.val + D.val) * (B + C) = (B + C) * star (A.val + D.val) := by
  have hP1 : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hP2 : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  have hsAC : star A.val * C = 0 := by
    rw [← StarProjectionCorner.val_star]
    calc (star A).val * C = (star A).val * (p * (1 - p)) * C := by
          rw [← mul_assoc _ p, (star A).val_mul_proj, mul_assoc, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hsDB : star D.val * B = 0 := by
    rw [← StarProjectionCorner.val_star]
    calc (star D).val * B = (star D).val * ((1 - p) * p) * B := by
          rw [← mul_assoc _ (1 - p), (star D).val_mul_proj, mul_assoc, hBp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hBsA : B * star A.val = 0 := by
    rw [← StarProjectionCorner.val_star]
    calc B * (star A).val = B * ((1 - p) * p) * (star A).val := by
          rw [← mul_assoc B (1 - p), hBq, mul_assoc, (star A).mul_val]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hCsD : C * star D.val = 0 := by
    rw [← StarProjectionCorner.val_star]
    calc C * (star D).val = C * (p * (1 - p)) * (star D).val := by
          rw [← mul_assoc C p, hCq, mul_assoc, (star D).mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  rw [StarAddMonoid.star_add, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hsAC, hsDB,
    hBsA, hCsD, hABAdj, hDCAdj]
  simp

private lemma isPseudoCoreInvertible_of_peirce_sq_nilpotent
    {P Q U V : R} (hP : IsPseudoCoreInvertible P) (hQ : IsPseudoCoreInvertible Q)
    (hPQ : P * Q = Q * P) (hsPQ : star P * Q = Q * star P)
    (hinv : pseudoCoreInverse P * Q = U + V)
    (hUU : U * U = 0) (hVV : V * V = 0) (hUV : IsNilpotent (U * V)) :
    IsPseudoCoreInvertible (P + Q) := by
  have hVU : IsNilpotent (V * U) := (isNilpotent_mul_iff_ring U V).mp hUV
  have hUV_VU : Commute (U * V) (V * U) := by
    have h1 : (U * V) * (V * U) = 0 := by
      calc (U * V) * (V * U) = U * (V * V) * U := by noncomm_ring
        _ = 0 := by rw [hVV, mul_zero, zero_mul]
    have h2 : (V * U) * (U * V) = 0 := by
      calc (V * U) * (U * V) = V * (U * U) * V := by noncomm_ring
        _ = 0 := by rw [hUU, mul_zero, zero_mul]
    exact h1.trans h2.symm
  have hsq_nil : IsNilpotent ((pseudoCoreInverse P * Q) ^ 2) := by
    rw [hinv, sq, add_mul, mul_add, mul_add, hUU, hVV, zero_add, add_zero]
    exact hUV_VU.isNilpotent_add hUV hVU
  have hPQ_nil : IsNilpotent (pseudoCoreInverse P * Q) := by
    obtain ⟨k, hk⟩ := hsq_nil
    exact ⟨2 * k, by rw [pow_mul, hk]⟩
  have hw_unit : IsUnit (1 + pseudoCoreInverse P * Q) := hPQ_nil.isUnit_one_add
  have hw_pc : IsPseudoCoreInvertible (1 + pseudoCoreInverse P * Q) :=
    let ⟨x, hx⟩ := isCoreInvertible_of_isUnit hw_unit
    ⟨x, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hx⟩
  have hpi : drazinSpectralIdempotent (1 + pseudoCoreInverse P * Q) = 0 :=
    hw_unit.drazinSpectralIdempotent_eq_zero
  exact ((isPseudoCoreInvertible_add_iff_of_commute hP hQ hPQ hsPQ).mpr
    ⟨hw_pc, posDrazinIndex _, le_rfl, by simp [hpi]⟩).1

/-- Non-`C*`-collapsing Peirce-block version of Theorem 4.1 in an arbitrary unital `StarRing` `R`
with a star projection `p` (applicable to any unital Banach `*-algebra` without assuming `C*`
structure). -/
theorem isPseudoCoreInvertible_peirce_of_isNilpotent_pseudoCoreInverse_mul
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (compress hp (B * C)))
    (hCB : IsPseudoCoreInvertible (compress hp.one_sub (C * B)))
    (hAB : A.val * B = B * D.val) (hDC : D.val * C = C * A.val)
    (hABAdj : star A.val * B = B * star D.val)
    (hDCAdj : star D.val * C = C * star A.val)
    (hNil : IsNilpotent ((pseudoCoreInverse A).val * B * (pseudoCoreInverse D).val * C)) :
    IsPseudoCoreInvertible (A.val + B + C + D.val) := by
  have hP1 : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hP2 : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  obtain ⟨hP, hpP⟩ := peirce_diag_isPseudoCoreInvertible hp hA hD
  obtain ⟨hQ2_pc, -⟩ := peirce_offDiag_sq_isPseudoCoreInvertible hp hBp hBq hCp hCq hBC hCB
  have hQ : IsPseudoCoreInvertible (B + C) := isPseudoCoreInvertible_of_sq hQ2_pc
  have hPQ := peirce_diag_commute_offDiag hp hBp hBq hCp hCq hAB hDC
  have hsPQ := peirce_star_diag_commute_offDiag hp hBp hBq hCp hCq hABAdj hDCAdj
  set U := (pseudoCoreInverse A).val * B
  set V := (pseudoCoreInverse D).val * C
  have hApC : (pseudoCoreInverse A).val * C = 0 := by
    calc (pseudoCoreInverse A).val * C = (pseudoCoreInverse A).val * (p * (1 - p)) * C := by
          rw [← mul_assoc _ p, (pseudoCoreInverse A).val_mul_proj, mul_assoc, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hDpB : (pseudoCoreInverse D).val * B = 0 := by
    calc (pseudoCoreInverse D).val * B = (pseudoCoreInverse D).val * ((1 - p) * p) * B := by
          rw [← mul_assoc _ (1 - p), (pseudoCoreInverse D).val_mul_proj, mul_assoc, hBp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hUU : U * U = 0 := by
    dsimp only [U]
    have hBAp : B * (pseudoCoreInverse A).val = 0 := by
      calc B * (pseudoCoreInverse A).val = B * ((1 - p) * p) * (pseudoCoreInverse A).val := by
            rw [← mul_assoc B (1 - p), hBq, mul_assoc, (pseudoCoreInverse A).mul_val]
        _ = 0 := by rw [hP2, mul_zero, zero_mul]
    calc ((pseudoCoreInverse A).val * B) * ((pseudoCoreInverse A).val * B) =
          (pseudoCoreInverse A).val * (B * (pseudoCoreInverse A).val) * B := by noncomm_ring
      _ = 0 := by rw [hBAp, mul_zero, zero_mul]
  have hVV : V * V = 0 := by
    dsimp only [V]
    have hCDp : C * (pseudoCoreInverse D).val = 0 := by
      calc C * (pseudoCoreInverse D).val = C * (p * (1 - p)) * (pseudoCoreInverse D).val := by
            rw [← mul_assoc C p, hCq, mul_assoc, (pseudoCoreInverse D).mul_val]
        _ = 0 := by rw [hP1, mul_zero, zero_mul]
    calc ((pseudoCoreInverse D).val * C) * ((pseudoCoreInverse D).val * C) =
          (pseudoCoreInverse D).val * (C * (pseudoCoreInverse D).val) * C := by noncomm_ring
      _ = 0 := by rw [hCDp, mul_zero, zero_mul]
  have hPQ_inv_eq : pseudoCoreInverse (A.val + D.val) * (B + C) = U + V := by
    rw [hpP, add_mul, mul_add, mul_add, hApC, hDpB]; simp [U, V]
  have hUV : IsNilpotent (U * V) := by simpa only [U, V, mul_assoc] using hNil
  rw [show A.val + B + C + D.val = (A.val + D.val) + (B + C) by abel]
  exact isPseudoCoreInvertible_of_peirce_sq_nilpotent hP hQ hPQ hsPQ hPQ_inv_eq hUU hVV hUV

/-- Non-`C*`-collapsing Peirce-block version of Corollary 4.2 in an arbitrary unital `StarRing`
`R` with a star projection `p`. -/
theorem isPseudoCoreInvertible_peirce_of_isNilpotent_mul_pseudoCoreInverse
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (compress hp (B * C)))
    (hCB : IsPseudoCoreInvertible (compress hp.one_sub (C * B)))
    (hAB : A.val * B = B * D.val) (hDC : D.val * C = C * A.val)
    (hDCAdj : star D.val * C = C * star A.val)
    (hABAdj : star A.val * B = B * star D.val)
    (hNil : IsNilpotent (B * (pseudoCoreInverse D).val * C * (pseudoCoreInverse A).val)) :
    IsPseudoCoreInvertible (A.val + B + C + D.val) := by
  have hNil' : IsNilpotent ((pseudoCoreInverse A).val * B * (pseudoCoreInverse D).val * C) := by
    have h := (isNilpotent_mul_iff_ring (B * (pseudoCoreInverse D).val * C)
      (pseudoCoreInverse A).val).mp (by simpa only [mul_assoc] using hNil)
    simpa only [mul_assoc] using h
  exact isPseudoCoreInvertible_peirce_of_isNilpotent_pseudoCoreInverse_mul
    hp hBp hBq hCp hCq hA hD hBC hCB hAB hDC hABAdj hDCAdj hNil'

private lemma peirce_offDiag_annihilators
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C) :
    B * (pseudoCoreInverse (compress hp (B * C))).val = 0 ∧
      C * (pseudoCoreInverse (compress hp.one_sub (C * B))).val = 0 ∧
      (pseudoCoreInverse (compress hp.one_sub (C * B))).val * A.val = 0 ∧
      (pseudoCoreInverse (compress hp (B * C))).val * D.val = 0 ∧
      D.val * B = 0 ∧
      A.val * C = 0 := by
  have hP1 : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hP2 : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  set XBC := (pseudoCoreInverse (compress hp (B * C))).val
  set XCB := (pseudoCoreInverse (compress hp.one_sub (C * B))).val
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc B * XBC = B * ((1 - p) * p) * XBC := by
          rw [← mul_assoc B (1 - p), hBq, mul_assoc,
            (pseudoCoreInverse (compress hp (B * C))).mul_val]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  · calc C * XCB = C * (p * (1 - p)) * XCB := by
          rw [← mul_assoc C p, hCq, mul_assoc,
            (pseudoCoreInverse (compress hp.one_sub (C * B))).mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  · calc XCB * A.val = XCB * ((1 - p) * p) * A.val := by
          rw [← mul_assoc XCB (1 - p),
            (pseudoCoreInverse (compress hp.one_sub (C * B))).val_mul_proj, mul_assoc, A.mul_val]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  · calc XBC * D.val = XBC * (p * (1 - p)) * D.val := by
          rw [← mul_assoc XBC p,
            (pseudoCoreInverse (compress hp (B * C))).val_mul_proj, mul_assoc, D.mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  · calc D.val * B = D.val * ((1 - p) * p) * B := by
          rw [← mul_assoc D.val (1 - p), D.val_mul_proj, mul_assoc, hBp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  · calc A.val * C = A.val * (p * (1 - p)) * C := by
          rw [← mul_assoc A.val p, A.val_mul_proj, mul_assoc, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]

/-- Non-`C*`-collapsing Peirce-block version of Theorem 4.3 in an arbitrary unital `StarRing` `R`
with a star projection `p`, under the symmetric `Q^* P = P Q^*` hypotheses
(`star B * A = D * star B` and `star C * D = A * star C`) used in `main.tex` lines 537–543. -/
theorem isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_left
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (compress hp (B * C)))
    (hCB : IsPseudoCoreInvertible (compress hp.one_sub (C * B)))
    (hAB : A.val * B = B * D.val) (hDC : D.val * C = C * A.val)
    (hBAAdj : star B * A.val = D.val * star B)
    (hCDAdj : star C * D.val = A.val * star C)
    (hNil : IsNilpotent (B * (pseudoCoreInverse (compress hp.one_sub (C * B))).val * D.val * C *
      (pseudoCoreInverse (compress hp (B * C))).val * A.val)) :
    IsPseudoCoreInvertible (A.val + B + C + D.val) := by
  obtain ⟨hP, -⟩ := peirce_diag_isPseudoCoreInvertible hp hA hD
  obtain ⟨hQ2_pc, hpQ2⟩ := peirce_offDiag_sq_isPseudoCoreInvertible hp hBp hBq hCp hCq hBC hCB
  have hQ : IsPseudoCoreInvertible (B + C) := isPseudoCoreInvertible_of_sq hQ2_pc
  have hQP := (peirce_diag_commute_offDiag hp hBp hBq hCp hCq hAB hDC).symm
  have hABAdj : star A.val * B = B * star D.val := by
    simpa only [star_mul, star_star] using congrArg star hBAAdj
  have hDCAdj : star D.val * C = C * star A.val := by
    simpa only [star_mul, star_star] using congrArg star hCDAdj
  have hsPQ := peirce_star_diag_commute_offDiag hp hBp hBq hCp hCq hABAdj hDCAdj
  have hsQP : star (B + C) * (A.val + D.val) = (A.val + D.val) * star (B + C) := by
    simpa only [star_mul, star_star] using congrArg star hsPQ
  set XBC := (pseudoCoreInverse (compress hp (B * C))).val
  set XCB := (pseudoCoreInverse (compress hp.one_sub (C * B))).val
  set U := B * XCB * D.val
  set V := C * XBC * A.val
  obtain ⟨hBXBC, hCXCB, hXCBA, hXBCD, hDB, hAC⟩ :=
    peirce_offDiag_annihilators hp hBp hBq hCp hCq
  have hUU : U * U = 0 := by
    calc (B * XCB * D.val) * (B * XCB * D.val) =
          B * XCB * (D.val * B) * XCB * D.val := by noncomm_ring
      _ = 0 := by rw [hDB, mul_zero, zero_mul, zero_mul]
  have hVV : V * V = 0 := by
    calc (C * XBC * A.val) * (C * XBC * A.val) =
          C * XBC * (A.val * C) * XBC * A.val := by noncomm_ring
      _ = 0 := by rw [hAC, mul_zero, zero_mul, zero_mul]
  have hpQ_eq : pseudoCoreInverse (B + C) = B * XCB + C * XBC := by
    rw [pseudoCoreInverse_of_sq hQ2_pc, hpQ2, add_mul, mul_add, mul_add, hBXBC, hCXCB]
    simp [XBC, XCB]
  have hQP_inv_eq : pseudoCoreInverse (B + C) * (A.val + D.val) = U + V := by
    rw [hpQ_eq, add_mul, mul_add, mul_add, mul_assoc B XCB A.val, hXCBA,
      mul_assoc C XBC D.val, hXBCD]
    simp [U, V, mul_assoc]
  have hUV : IsNilpotent (U * V) := by simpa only [U, V, mul_assoc] using hNil
  rw [show A.val + B + C + D.val = (B + C) + (A.val + D.val) by abel]
  exact isPseudoCoreInvertible_of_peirce_sq_nilpotent hQ hP hQP hsQP hQP_inv_eq hUU hVV hUV

/-- Non-`C*`-collapsing Peirce-block version of repaired Corollary 4.4 in an arbitrary unital
`StarRing` `R` with a star projection `p`, under the symmetric `Q^* P = P Q^*` hypotheses
(`star C * D = A * star C` and `star B * A = D * star B`) without invoking `M^*` duality. -/
theorem isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_right
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : IsPseudoCoreInvertible (compress hp (B * C)))
    (hCB : IsPseudoCoreInvertible (compress hp.one_sub (C * B)))
    (hAB : A.val * B = B * D.val) (hDC : D.val * C = C * A.val)
    (hCDAdj : star C * D.val = A.val * star C)
    (hBAAdj : star B * A.val = D.val * star B)
    (hNil : IsNilpotent (A.val * (pseudoCoreInverse (compress hp (B * C))).val * B * D.val *
      (pseudoCoreInverse (compress hp.one_sub (C * B))).val * C)) :
    IsPseudoCoreInvertible (A.val + B + C + D.val) := by
  have hP1 : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hP2 : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  obtain ⟨hQ2_pc, hpQ2⟩ := peirce_offDiag_sq_isPseudoCoreInvertible hp hBp hBq hCp hCq hBC hCB
  have hPQ := peirce_diag_commute_offDiag hp hBp hBq hCp hCq hAB hDC
  have hABAdj : star A.val * B = B * star D.val := by
    simpa only [star_mul, star_star] using congrArg star hBAAdj
  have hDCAdj : star D.val * C = C * star A.val := by
    simpa only [star_mul, star_star] using congrArg star hCDAdj
  have hsPQ := peirce_star_diag_commute_offDiag hp hBp hBq hCp hCq hABAdj hDCAdj
  have hsQP : star (B + C) * (A.val + D.val) = (A.val + D.val) * star (B + C) := by
    simpa only [star_mul, star_star] using congrArg star hsPQ
  set P := A.val + D.val
  set Q := B + C
  have hQ2P : Q ^ 2 * P = P * Q ^ 2 := by
    rw [sq, mul_assoc, ← hPQ, ← mul_assoc, ← hPQ, mul_assoc]
  have hsQ2P : star (Q ^ 2) * P = P * star (Q ^ 2) := by
    rw [sq, star_mul, mul_assoc, hsQP, ← mul_assoc, hsQP, mul_assoc]
  have hXP : pseudoCoreInverse (Q ^ 2) * P = P * pseudoCoreInverse (Q ^ 2) :=
    commute_pseudoCoreInverse_of_commute hQ2_pc hQ2P hsQ2P
  set XBC := (pseudoCoreInverse (compress hp (B * C))).val
  set XCB := (pseudoCoreInverse (compress hp.one_sub (C * B))).val
  have hXBCC : XBC * C = 0 := by
    calc XBC * C = XBC * (p * (1 - p)) * C := by
          rw [← mul_assoc XBC p, (pseudoCoreInverse (compress hp (B * C))).val_mul_proj,
            mul_assoc, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hXCBB : XCB * B = 0 := by
    calc XCB * B = XCB * ((1 - p) * p) * B := by
          rw [← mul_assoc XCB (1 - p),
            (pseudoCoreInverse (compress hp.one_sub (C * B))).val_mul_proj, mul_assoc, hBp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hBA : B * A.val = 0 := by
    calc B * A.val = B * ((1 - p) * p) * A.val := by
          rw [← mul_assoc B (1 - p), hBq, mul_assoc, A.mul_val]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hCD : C * D.val = 0 := by
    calc C * D.val = C * (p * (1 - p)) * D.val := by
          rw [← mul_assoc C p, hCq, mul_assoc, D.mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hDXBC : D.val * XBC = 0 := by
    calc D.val * XBC = D.val * ((1 - p) * p) * XBC := by
          rw [← mul_assoc D.val (1 - p), D.val_mul_proj, mul_assoc,
            (pseudoCoreInverse (compress hp (B * C))).mul_val]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hAXCB : A.val * XCB = 0 := by
    calc A.val * XCB = A.val * (p * (1 - p)) * XCB := by
          rw [← mul_assoc A.val p, A.val_mul_proj, mul_assoc,
            (pseudoCoreInverse (compress hp.one_sub (C * B))).mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  set U' := XBC * B * D.val
  set V' := XCB * C * A.val
  have hXQ_eq : pseudoCoreInverse (Q ^ 2) * Q = XBC * B + XCB * C := by
    rw [hpQ2]; dsimp only [Q]; rw [add_mul, mul_add, mul_add, hXBCC, hXCBB, add_zero, zero_add]
  have hXQP_eq : pseudoCoreInverse (Q ^ 2) * (Q * P) = U' + V' := by
    rw [← mul_assoc, hXQ_eq]; dsimp only [P]
    rw [add_mul, mul_add, mul_add, mul_assoc XBC B A.val, hBA, mul_assoc XCB C D.val, hCD]
    simp [U', V', mul_assoc]
  have hU'U' : U' * U' = 0 := by
    calc (XBC * B * D.val) * (XBC * B * D.val) =
          XBC * B * (D.val * XBC) * B * D.val := by noncomm_ring
      _ = 0 := by rw [hDXBC, mul_zero, zero_mul, zero_mul]
  have hV'V' : V' * V' = 0 := by
    calc (XCB * C * A.val) * (XCB * C * A.val) =
          XCB * C * (A.val * XCB) * C * A.val := by noncomm_ring
      _ = 0 := by rw [hAXCB, mul_zero, zero_mul, zero_mul]
  have hU'V' : IsNilpotent (U' * V') := by
    have hrot := (isNilpotent_mul_iff_ring A.val (XBC * B * D.val * XCB * C)).mp
      (by simpa only [mul_assoc] using hNil)
    simpa only [U', V', mul_assoc] using hrot
  have hV'U' : IsNilpotent (V' * U') := (isNilpotent_mul_iff_ring U' V').mp hU'V'
  have hU'V'_comm : Commute (U' * V') (V' * U') := by
    have h1 : (U' * V') * (V' * U') = 0 := by
      calc (U' * V') * (V' * U') = U' * (V' * V') * U' := by noncomm_ring
        _ = 0 := by rw [hV'V', mul_zero, zero_mul]
    have h2 : (V' * U') * (U' * V') = 0 := by
      calc (V' * U') * (U' * V') = V' * (U' * U') * V' := by noncomm_ring
        _ = 0 := by rw [hU'U', mul_zero, zero_mul]
    exact h1.trans h2.symm
  have hXQP_sq_nil : IsNilpotent ((pseudoCoreInverse (Q ^ 2) * (Q * P)) ^ 2) := by
    rw [hXQP_eq, sq, add_mul, mul_add, mul_add, hU'U', hV'V', zero_add, add_zero]
    exact hU'V'_comm.isNilpotent_add hU'V' hV'U'
  have hXQP_nil : IsNilpotent (pseudoCoreInverse (Q ^ 2) * (Q * P)) := by
    obtain ⟨k, hk⟩ := hXQP_sq_nil
    exact ⟨2 * k, by rw [pow_mul, hk]⟩
  have hQPX_nil : IsNilpotent ((Q * P) * pseudoCoreInverse (Q ^ 2)) :=
    (isNilpotent_mul_iff_ring (pseudoCoreInverse (Q ^ 2)) (Q * P)).mp hXQP_nil
  have hqP_nil : IsNilpotent (pseudoCoreInverse Q * P) := by
    rwa [pseudoCoreInverse_of_sq hQ2_pc, mul_assoc, hXP, ← mul_assoc]
  obtain ⟨hBXBC, hCXCB, hXCBA, hXBCD, hDB, hAC⟩ :=
    peirce_offDiag_annihilators hp hBp hBq hCp hCq
  set U := B * XCB * D.val
  set V := C * XBC * A.val
  have hpQ_eq : pseudoCoreInverse Q = B * XCB + C * XBC := by
    rw [pseudoCoreInverse_of_sq hQ2_pc, hpQ2, add_mul, mul_add, mul_add, hBXBC, hCXCB]
    simp [XBC, XCB]
  have hqP_eq : pseudoCoreInverse Q * P = U + V := by
    dsimp only [P]
    rw [hpQ_eq, add_mul, mul_add, mul_add, mul_assoc B XCB A.val, hXCBA,
      mul_assoc C XBC D.val, hXBCD]
    simp [U, V, mul_assoc]
  have hUU : U * U = 0 := by
    calc (B * XCB * D.val) * (B * XCB * D.val) =
          B * XCB * (D.val * B) * XCB * D.val := by noncomm_ring
      _ = 0 := by rw [hDB, mul_zero, zero_mul, zero_mul]
  have hVV : V * V = 0 := by
    calc (C * XBC * A.val) * (C * XBC * A.val) =
          C * XBC * (A.val * C) * XBC * A.val := by noncomm_ring
      _ = 0 := by rw [hAC, mul_zero, zero_mul, zero_mul]
  have hUV_VU : (U * V) * (V * U) = 0 := by
    calc (U * V) * (V * U) = U * (V * V) * U := by noncomm_ring
      _ = 0 := by rw [hVV, mul_zero, zero_mul]
  have hVU_UV : (V * U) * (U * V) = 0 := by
    calc (V * U) * (U * V) = V * (U * U) * V := by noncomm_ring
      _ = 0 := by rw [hUU, mul_zero, zero_mul]
  have hUV_add_nil : IsNilpotent (U * V + V * U) := by
    obtain ⟨k, hk⟩ := hqP_nil
    refine ⟨k, ?_⟩
    have hsq_eq : U * V + V * U = (pseudoCoreInverse Q * P) ^ 2 := by
      rw [hqP_eq, sq, add_mul, mul_add, mul_add, hUU, hVV, zero_add, add_zero]
    rw [hsq_eq, ← pow_mul, mul_comm 2 k, pow_mul, hk, zero_pow (by decide)]
  obtain ⟨k0, hk0⟩ := hUV_add_nil
  set k := max k0 1
  have hk1 : 1 ≤ k := le_max_right k0 1
  have hsum_pow : (U * V) ^ k + (V * U) ^ k = 0 := by
    rw [← add_pow_eq_of_mul_eq_zero' hUV_VU hVU_UV k hk1]
    dsimp only [k]
    rw [← Nat.add_sub_of_le (le_max_left k0 1), pow_add, hk0, zero_mul]
  have hp_UV : p * (U * V) = U * V := by
    dsimp only [U, V]; simp only [← mul_assoc]; rw [hBp]
  have hp_VU : p * (V * U) = 0 := by
    have hpC : p * C = 0 := by
      calc p * C = (p * (1 - p)) * C := by rw [mul_assoc, hCp]
        _ = 0 := by rw [hP1, zero_mul]
    dsimp only [U, V]; simp only [← mul_assoc]; simp only [hpC, zero_mul]
  have hp_pow : ∀ (z : R) (hz : p * z = z), ∀ n : ℕ, 1 ≤ n → p * z ^ n = z ^ n
    | _, _, 0, hn => absurd hn (by decide)
    | z, hz, n + 1, _ => by rw [pow_succ', ← mul_assoc, hz]
  have hp_pow_zero : ∀ (z : R) (hz : p * z = 0), ∀ n : ℕ, 1 ≤ n → p * z ^ n = 0
    | _, _, 0, hn => absurd hn (by decide)
    | z, hz, n + 1, _ => by rw [pow_succ', ← mul_assoc, hz, zero_mul]
  have hUV_nil : IsNilpotent (U * V) := by
    refine ⟨k, ?_⟩
    have hmul := congrArg (fun t ↦ p * t) hsum_pow
    rw [mul_add, mul_zero, hp_pow (U * V) hp_UV k hk1,
      hp_pow_zero (V * U) hp_VU k hk1, add_zero] at hmul
    exact hmul
  exact isPseudoCoreInvertible_peirce_of_isNilpotent_offDiag_left
    hp hBp hBq hCp hCq hA hD hBC hCB hAB hDC hBAAdj hCDAdj
    (by simpa only [U, V, mul_assoc] using hUV_nil)

/-- Non-`C*`-collapsing Peirce-block version of Theorem 4.5 in an arbitrary unital `StarRing` `R`
with a star projection `p` (applicable to any unital Banach `*-algebra` without assuming `C*`
structure). -/
theorem isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : B * C = 0) (hCB : C * B = 0)
    (hCA : C * A.val = D.val * C) (hACAdj : A.val * star C = star C * D.val)
    (hsum : ∃ m : ℕ, posDrazinIndex A ≤ m ∧
      ∑ i ∈ Finset.Icc 1 m,
        (A.val ^ (i - 1) * drazinSpectralIdempotent A.val) * B * D.val ^ (m - i) = 0) :
    IsPseudoCoreInvertible (A.val + B + C + D.val) := by
  have hP1 : p * (1 - p) = 0 := hp.isIdempotentElem.mul_one_sub_self
  have hP2 : (1 - p) * p = 0 := hp.isIdempotentElem.one_sub_mul_self
  set Q := A.val + B + D.val
  have hM : A.val + B + C + D.val = C + Q := by simp [Q]; abel
  have hCC : C * C = 0 := by
    calc C * C = C * (p * (1 - p)) * C := by
          rw [← mul_assoc C p, hCq, mul_assoc, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hC_nil : IsNilpotent C := ⟨2, by rw [sq, hCC]⟩
  have hAC : A.val * C = 0 := by
    calc A.val * C = A.val * (p * (1 - p)) * C := by
          rw [← mul_assoc A.val p, A.val_mul_proj, mul_assoc, hCp]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hCD : C * D.val = 0 := by
    calc C * D.val = C * (p * (1 - p)) * D.val := by
          rw [← mul_assoc C p, hCq, mul_assoc, D.mul_val]
      _ = 0 := by rw [hP1, mul_zero, zero_mul]
  have hPQ : C * Q = Q * C := by
    simp only [Q, mul_add, add_mul, hCB, hCD, hAC, hBC, add_zero, zero_add, hCA]
  obtain ⟨hsCp, hsCq⟩ := peirce_star_offDiag_left hp hCp hCq
  have hsCA : star C * A.val = 0 := by
    calc star C * A.val = star C * ((1 - p) * p) * A.val := by
          rw [← mul_assoc (star C) (1 - p), hsCq, mul_assoc, A.mul_val]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hsCB : star C * B = 0 := by
    calc star C * B = star C * ((1 - p) * p) * B := by
          rw [← mul_assoc (star C) (1 - p), hsCq, mul_assoc, hBp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hBsC : B * star C = 0 := by
    calc B * star C = B * ((1 - p) * p) * star C := by
          rw [← mul_assoc B (1 - p), hBq, mul_assoc, hsCp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hDsC : D.val * star C = 0 := by
    calc D.val * star C = D.val * ((1 - p) * p) * star C := by
          rw [← mul_assoc D.val (1 - p), D.val_mul_proj, mul_assoc, hsCp]
      _ = 0 := by rw [hP2, mul_zero, zero_mul]
  have hsPQ : star C * Q = Q * star C := by
    simp only [Q, mul_add, add_mul, hsCA, hsCB, hBsC, hDsC, zero_add, add_zero, hACAdj]
  have htri : (1 - p) * Q * p = 0 := by
    have h1 : (1 - p) * A.val = 0 := by
      calc (1 - p) * A.val = ((1 - p) * p) * A.val := by rw [mul_assoc, A.mul_val]
        _ = 0 := by rw [hP2, zero_mul]
    have h2 : (1 - p) * B = 0 := by
      calc (1 - p) * B = ((1 - p) * p) * B := by rw [mul_assoc, hBp]
        _ = 0 := by rw [hP2, zero_mul]
    have h3 : D.val * p = 0 := by
      calc D.val * p = D.val * ((1 - p) * p) := by rw [← mul_assoc, D.val_mul_proj]
        _ = 0 := by rw [hP2, mul_zero]
    rw [show (1 - p) * Q * p = (1 - p) * A.val * p + (1 - p) * B * p + (1 - p) * (D.val * p) by
      dsimp only [Q]; noncomm_ring]
    rw [h1, h2, h3, zero_mul, mul_zero, add_zero, add_zero]
  have hcomp_A : compress hp Q = A := by
    apply StarProjectionCorner.val_injective
    rw [val_compress]
    have hBp' : B * p = 0 := by
      calc B * p = B * ((1 - p) * p) := by rw [← mul_assoc, hBq]
        _ = 0 := by rw [hP2, mul_zero]
    have hDp' : p * D.val = 0 := by
      calc p * D.val = (p * (1 - p)) * D.val := by rw [mul_assoc, D.mul_val]
        _ = 0 := by rw [hP1, zero_mul]
    rw [show p * Q * p = p * A.val * p + p * (B * p) + (p * D.val) * p by
      dsimp only [Q]; noncomm_ring]
    rw [A.mul_val, A.val_mul_proj, hBp', hDp', mul_zero, zero_mul, add_zero, add_zero]
  have hcomp_D : compress hp.one_sub Q = D := by
    apply StarProjectionCorner.val_injective
    rw [val_compress]
    have hAp' : (1 - p) * A.val = 0 := by
      calc (1 - p) * A.val = ((1 - p) * p) * A.val := by rw [mul_assoc, A.mul_val]
        _ = 0 := by rw [hP2, zero_mul]
    have hBp' : (1 - p) * B = 0 := by
      calc (1 - p) * B = ((1 - p) * p) * B := by rw [mul_assoc, hBp]
        _ = 0 := by rw [hP2, zero_mul]
    rw [show (1 - p) * Q * (1 - p) =
        ((1 - p) * A.val) * (1 - p) + ((1 - p) * B) * (1 - p) + (1 - p) * D.val * (1 - p) by
      dsimp only [Q]; noncomm_ring]
    rw [hAp', hBp', zero_mul, D.mul_val, D.val_mul_proj, zero_add, zero_add]
  have h12 : p * Q * (1 - p) = B := by
    have hAp' : A.val * (1 - p) = 0 := by
      calc A.val * (1 - p) = A.val * (p * (1 - p)) := by rw [← mul_assoc, A.val_mul_proj]
        _ = 0 := by rw [hP1, mul_zero]
    have hDp' : p * D.val = 0 := by
      calc p * D.val = (p * (1 - p)) * D.val := by rw [mul_assoc, D.mul_val]
        _ = 0 := by rw [hP1, zero_mul]
    rw [show p * Q * (1 - p) = p * (A.val * (1 - p)) + (p * B) * (1 - p) + (p * D.val) * (1 - p) by
      dsimp only [Q]; noncomm_ring]
    rw [hAp', hBp, hBq, hDp', mul_zero, zero_mul, zero_add, add_zero]
  obtain ⟨m, hm_le, hm_sum⟩ := hsum
  have hQ_pc : IsPseudoCoreInvertible Q := by
    refine ((isPseudoCoreInvertible_peirce_upper_iff hp htri).mpr
      ⟨hcomp_A ▸ hA, hcomp_D ▸ hD, m, hcomp_A ▸ hm_le, ?_⟩).1
    simpa only [hcomp_A, hcomp_D, h12, mul_assoc] using hm_sum
  rw [hM]
  exact isPseudoCoreInvertible_add_of_isNilpotent hC_nil hQ_pc hPQ hsPQ

/-- Specialization of `isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower` at
`m = posDrazinIndex A`. -/
theorem isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower_posDrazinIndex
    {p : R} (hp : IsStarProjection p)
    {A : StarProjectionCorner hp} {D : StarProjectionCorner hp.one_sub} {B C : R}
    (hBp : p * B = B) (hBq : B * (1 - p) = B) (hCp : (1 - p) * C = C) (hCq : C * p = C)
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D)
    (hBC : B * C = 0) (hCB : C * B = 0)
    (hCA : C * A.val = D.val * C) (hACAdj : A.val * star C = star C * D.val)
    (hsum : ∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      (A.val ^ (i - 1) * drazinSpectralIdempotent A.val) * B * D.val ^ (posDrazinIndex A - i) =
        0) :
    IsPseudoCoreInvertible (A.val + B + C + D.val) :=
  isPseudoCoreInvertible_peirce_of_mul_eq_zero_lower
    hp hBp hBq hCp hCq hA hD hBC hCB hCA hACAdj ⟨posDrazinIndex A, le_rfl, hsum⟩

end PeirceBlockStarRing

end Papers.arxiv_2209_10124
