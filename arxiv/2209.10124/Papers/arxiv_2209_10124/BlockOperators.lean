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

## Source correspondence

- `main.tex`:
  - Section 4, Theorem 4.1 (lines 450–494):
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_pseudoCoreInverse_mul`.
  - Section 4, Corollary 4.2 (lines 499–507):
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_mul_pseudoCoreInverse`.
  - Section 4, Theorem 4.3 (lines 511–607):
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_left`.
  - Section 4, Corollary 4.4 (lines 609–610):
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_right`,
    `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_dual`.
  - Section 4, Theorem 4.5 (lines 612–653):
    `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower`,
    `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_lower_posDrazinIndex`.
  - Section 4, Corollary 4.6 (lines 655–656):
    `isPseudoCoreInvertible_blockOp_of_mul_eq_zero_upper`.

## Formalization Notes

- Section 4 (`arXiv:2209.10124v1`, line 448) swaps the domains/codomains of `B` and `C` and states
  the section over Banach spaces, whereas `*` on `B(X ⊕ Y)` requires Hilbert-space adjoints.
- Theorem 4.3's proof (`main.tex`, lines 537–543) claims `Q* P = P Q*` without `C* D = A C*`
  (refuted in `BlockOperatorsWitnesses.lean`), though on Hilbert spaces Theorem 4.3 holds without
  `B* A = D B*` via `1 + Q^D P`.
- Corollary 4.4 (`main.tex`, line 609) swaps `(BC)` and `(CB)` inside
  `A (CB)^{\textcircled{D}} B D (BC)^{\textcircled{D}} C` and writes `C* A = D C*`, making both
  ill-typed for `X ≠ Y` and false even for `X = Y` (`BlockOperatorsWitnesses.lean`); repaired in
  `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_right` and
  `isPseudoCoreInvertible_blockOp_of_isNilpotent_offDiag_dual`.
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
    isDrazinInvertible_iff_isPseudoCoreInvertible.mp hw_unit.isDrazinInvertible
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

end Papers.arxiv_2209_10124
