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

public import Papers.arxiv_2209_10124.AdditiveNilpotent

import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2209_10124.Basic
import Papers.arxiv_2209_10124.KeyLemmas

/-!
# Commuting Additive Pseudo-Core Invertibility and `*-DMP` Elements

Lean 4 formalization under standard Lean axioms of the commuting sum characterization (Theorem 3.1),
`*-DMP` pseudo-core invertibility (`[GCK, Thm 2.10]`), and the `*-DMP` additive specialization
(Corollary 3.2) in Section 3 of Huanyin Chen and Marjan Sheibani, *Pseudo core invertibility in
Banach \*-algebras and its applications* (`arXiv:2209.10124v1`,
`main.tex`), proved across arbitrary unital `StarRing`s.

## Main declarations

- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_add_iff_of_commute`: under `a * b = b * a` and
  `star a * b = b * star a` for pseudo-core invertible `a, b`, equivalence between
  `IsPseudoCoreInvertible (a + b) ∧ drazinSpectralIdempotent a * pseudoCoreInverse (a + b) * a *
  pseudoCoreInverse a = 0` and `IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b)` together
  with vanishing of the off-diagonal sum.
- `Papers.arxiv_2209_10124.IsStarDMP.isPseudoCoreInvertible_and_eq`,
  `Papers.arxiv_2209_10124.IsStarDMP.isPseudoCoreInvertible`,
  `Papers.arxiv_2209_10124.IsStarDMP.pseudoCoreInverse_eq_drazinInverse`,
  `Papers.arxiv_2209_10124.IsStarDMP.mul_pseudoCoreInverse_eq`: direct proof on the shared
  `IsStarDMP` predicate from `Defs.lean` that every `*-DMP` element `a` is pseudo-core invertible
  with `pseudoCoreInverse a = drazinInverse a` and
  `a * pseudoCoreInverse a = pseudoCoreInverse a * a`.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_add_iff_of_isStarDMP`: for `*-DMP` `a` and
  pseudo-core invertible `b` with `a * b = b * a` and `star a * b = b * star a`,
  `IsPseudoCoreInvertible (a + b) ↔ IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b)`.

## Source correspondence

- `main.tex`:
  - Section 3, Theorem 3.1 (lines 216–221): `isPseudoCoreInvertible_add_iff_of_commute`.
  - Section 3, `*-DMP` properties and Corollary 3.2 (lines 406–414):
    `IsStarDMP.isPseudoCoreInvertible_and_eq`, `IsStarDMP.isPseudoCoreInvertible`,
    `IsStarDMP.pseudoCoreInverse_eq_drazinInverse`, `IsStarDMP.mul_pseudoCoreInverse_eq`,
    `isPseudoCoreInvertible_add_iff_of_isStarDMP`.

## Formalization Notes

None (see `AdditiveNilpotent.lean` for Step 3 notation typos in Theorem 3.1 and
`AdditiveWitnesses.lean` for Example 3.3).
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing StarProjectionCorner

section Theorem3_1

variable {A : Type*} [Ring A] [StarRing A]

private lemma pseudoCoreInverse_one_sub_mul_eq_zero {a : A} (ha : IsPseudoCoreInvertible a) :
    (1 - a * pseudoCoreInverse a) * pseudoCoreInverse a = 0 := by
  have hpc := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  rw [sub_mul, one_mul, mul_assoc, ← sq, hpc.2.2.1, sub_self]

private lemma drazinSpectralIdempotent_eq_sub_corner {p w : A} (hp : IsStarProjection p)
    (hcp : Commute w p) (hw1 : (1 - p) * w * (1 - p) = 1 - p) (hw : IsDrazinInvertible w) :
    (drazinSpectralIdempotent (compress hp w)).val = drazinSpectralIdempotent w * p := by
  have hdw := drazinInverse_corner_add_one_sub hp hcp hw1 hw
  have hwc_val :
      (compress hp w).val * (drazinInverse (compress hp w)).val =
        w * drazinInverse w * p := by
    have hp_d : (drazinInverse (compress hp w)).val * p =
        (drazinInverse (compress hp w)).val :=
      (drazinInverse (compress hp w)).val_mul_proj
    have hw_p : w * drazinInverse w * p = w * (drazinInverse (compress hp w)).val := by
      rw [hdw, mul_add, add_mul, mul_assoc w (1 - p) p, hp.isIdempotentElem.one_sub_mul_self,
        mul_zero, add_zero, mul_assoc w _ p, hp_d]
    have hcw_p : (compress hp w).val = w * p := by
      calc (compress hp w).val = p * w * p := val_compress hp w
        _ = w * p * p := by rw [← hcp.eq]
        _ = w * p := by rw [mul_assoc, hp.isIdempotentElem.eq]
    rw [hw_p, hcw_p, mul_assoc, (drazinInverse (compress hp w)).mul_val]
  rw [drazinSpectralIdempotent_def, val_sub, val_one, val_mul, hwc_val,
    drazinSpectralIdempotent_def, sub_mul, one_mul]

private lemma isPseudoCoreInvertible_one_sub_compress_add {a b : A}
    (ha : IsPseudoCoreInvertible a) (hb : IsPseudoCoreInvertible b)
    (hab : a * b = b * a) (hsab : star a * b = b * star a) :
    IsPseudoCoreInvertible
      (compress (isStarProjection_mul_pseudoCoreInverse ha).one_sub (a + b)) := by
  set p := a * pseudoCoreInverse a
  have hp : IsStarProjection p := isStarProjection_mul_pseudoCoreInverse ha
  have hxb : pseudoCoreInverse a * b = b * pseudoCoreInverse a :=
    commute_pseudoCoreInverse_of_commute ha hab hsab
  have hpb : p * b = b * p := by
    calc p * b = a * (pseudoCoreInverse a * b) := mul_assoc _ _ _
      _ = a * (b * pseudoCoreInverse a) := by rw [hxb]
      _ = (b * a) * pseudoCoreInverse a := by rw [← mul_assoc, hab]
      _ = b * p := mul_assoc _ _ _
  have ha4_nil : IsNilpotent (compress hp.one_sub a) :=
    isNilpotent_one_sub_compress_of_isPseudoCoreInvertible ha
  have hb4_pc : IsPseudoCoreInvertible (compress hp.one_sub b) := by
    have hsb_p : star b * p = p * star b := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hpb
    have hby_comm : pseudoCoreInverse b * p = p * pseudoCoreInverse b :=
      commute_pseudoCoreInverse_of_commute hb hpb.symm hsb_p
    have hb_tri : (1 - (1 - p)) * b * (1 - p) = 0 := by
      rw [sub_sub_cancel, hpb, mul_assoc b p (1 - p), hp.isIdempotentElem.mul_one_sub_self,
        mul_zero]
    have hy_tri : (1 - (1 - p)) * pseudoCoreInverse b * (1 - p) = 0 := by
      rw [sub_sub_cancel, ← hby_comm, mul_assoc (pseudoCoreInverse b) p (1 - p),
        hp.isIdempotentElem.mul_one_sub_self, mul_zero]
    exact ((isPseudoCoreInvertible_peirce_upper_iff hp.one_sub hb_tri).mp ⟨hb, hy_tri⟩).1
  have h1pb : Commute (1 - p) b := (Commute.one_left b).sub_left hpb
  have hap_tri : (1 - p) * a * p = 0 := one_sub_mul_self_mul_proj ha
  have ha4_eq := one_sub_compress_val_of_lower_zero hp hap_tri
  have hb4_eq : (compress hp.one_sub b).val = (1 - p) * b := by
    rw [val_compress, mul_assoc, ← h1pb.eq, ← mul_assoc, hp.one_sub.isIdempotentElem.eq]
  have hcomm4 : Commute (compress hp.one_sub a) (compress hp.one_sub b) := by
    apply val_injective
    rw [val_mul, val_mul, ha4_eq, hb4_eq]
    calc (1 - p) * a * ((1 - p) * b) = ((1 - p) * a * (1 - p)) * b := by noncomm_ring
      _ = ((1 - p) * a) * b := by rw [← val_compress hp.one_sub, ha4_eq]
      _ = (1 - p) * (b * a) := by rw [mul_assoc, hab]
      _ = (b * (1 - p)) * a := by rw [← mul_assoc (1 - p) b a, h1pb.eq]
      _ = b * ((1 - p) * (1 - p)) * a := by rw [hp.one_sub.isIdempotentElem.eq]
      _ = ((1 - p) * b) * ((1 - p) * a) := by
          calc b * ((1 - p) * (1 - p)) * a = (b * (1 - p)) * ((1 - p) * a) := by noncomm_ring
            _ = ((1 - p) * b) * ((1 - p) * a) := by rw [← h1pb.eq]
  have hsc4 : star (compress hp.one_sub a) * compress hp.one_sub b =
      compress hp.one_sub b * star (compress hp.one_sub a) := by
    apply val_injective
    have h1p_sa : star ((1 - p) * a) = star a * (1 - p) := by
      rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq]
    have h1p_sa_idem : (1 - p) * (star a * (1 - p)) = star a * (1 - p) := by
      have hcomp_a : ((1 - p) * a) * (1 - p) = (1 - p) * a := by
        rw [← val_compress hp.one_sub, ha4_eq]
      simpa only [star_mul, hp.one_sub.isSelfAdjoint.star_eq, mul_assoc] using
        congrArg star hcomp_a
    rw [val_mul, val_mul, val_star, ha4_eq, hb4_eq, h1p_sa]
    calc star a * (1 - p) * ((1 - p) * b) = star a * ((1 - p) * (1 - p)) * b := by noncomm_ring
      _ = star a * ((1 - p) * b) := by rw [hp.one_sub.isIdempotentElem.eq, mul_assoc]
      _ = (b * star a) * (1 - p) := by rw [h1pb.eq, ← mul_assoc, hsab]
      _ = b * ((1 - p) * (star a * (1 - p))) := by rw [mul_assoc b, h1p_sa_idem]
      _ = (1 - p) * b * (star a * (1 - p)) := by rw [← mul_assoc b, ← h1pb.eq]
  rw [compress_add]
  exact isPseudoCoreInvertible_add_of_isNilpotent ha4_nil hb4_pc hcomm4.eq hsc4

private lemma sum_corner_add_drazinSpectralIdempotent_eq {a b : A}
    (ha : IsPseudoCoreInvertible a)
    (hpb : a * pseudoCoreInverse a * b = b * (a * pseudoCoreInverse a))
    (hwp : Commute (1 + pseudoCoreInverse a * b) (a * pseudoCoreInverse a))
    (hw1 : (1 - a * pseudoCoreInverse a) * (1 + pseudoCoreInverse a * b) *
      (1 - a * pseudoCoreInverse a) = 1 - a * pseudoCoreInverse a)
    (htri : (1 - a * pseudoCoreInverse a) * (a + b) * (a * pseudoCoreInverse a) = 0)
    (hap_eq : a * (a * pseudoCoreInverse a) =
      (a * pseudoCoreInverse a) * a * (a * pseudoCoreInverse a))
    (ha1_unit : IsUnit (compress (isStarProjection_mul_pseudoCoreInverse ha) a))
    (h_comp_fac : compress (isStarProjection_mul_pseudoCoreInverse ha) (a + b) =
      compress (isStarProjection_mul_pseudoCoreInverse ha) (1 + pseudoCoreInverse a * b) *
        compress (isStarProjection_mul_pseudoCoreInverse ha) a)
    (hcomm_wa : Commute
      (compress (isStarProjection_mul_pseudoCoreInverse ha) (1 + pseudoCoreInverse a * b))
      (compress (isStarProjection_mul_pseudoCoreInverse ha) a))
    (hw_pc : IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b)) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m,
      (compress (isStarProjection_mul_pseudoCoreInverse ha) (a + b)).val ^ (i - 1) *
        drazinSpectralIdempotent
          (compress (isStarProjection_mul_pseudoCoreInverse ha) (a + b)).val *
        ((a * pseudoCoreInverse a) * (a + b) * (1 - a * pseudoCoreInverse a)) *
        (compress (isStarProjection_mul_pseudoCoreInverse ha).one_sub (a + b)).val ^ (m - i)) =
      -(∑ i ∈ Finset.Icc 1 m,
        (1 + pseudoCoreInverse a * b) ^ (i - 1) * a ^ (i - 1) *
          drazinSpectralIdempotent (1 + pseudoCoreInverse a * b) * a *
          (a * pseudoCoreInverse a - pseudoCoreInverse a * a) * (a + b) ^ (m - i)) := by
  set x := pseudoCoreInverse a
  set p := a * x
  set w := 1 + x * b
  set hp := isStarProjection_mul_pseudoCoreInverse ha
  have hw_drz : IsDrazinInvertible w := hw_pc.isDrazinInvertible
  have hpow4 : ∀ r : ℕ,
      (1 - p) * (compress hp.one_sub (a + b)).val ^ r = (1 - p) * (a + b) ^ r := by
    intro r
    rcases r with _ | r'
    · simp
    · rw [one_sub_compress_pow_of_lower_zero hp htri (Nat.succ_pos r'), ← mul_assoc,
        hp.one_sub.isIdempotentElem.eq]
  have hp_ab_1p : p * (a + b) * (1 - p) = -(a * (a * x - x * a)) := by
    have hpb1p : p * b * (1 - p) = 0 := by
      rw [hpb, mul_assoc, hp.isIdempotentElem.mul_one_sub_self, mul_zero]
    calc p * (a + b) * (1 - p) = p * a * (1 - p) + p * b * (1 - p) := by noncomm_ring
      _ = p * a - p * a * p := by rw [hpb1p, add_zero]; noncomm_ring
      _ = -(a * (a * x - x * a)) := by rw [← hap_eq]; simp only [p]; noncomm_ring
  have h_off_1p : (p * (a + b) * (1 - p)) * (1 - p) = p * (a + b) * (1 - p) := by
    rw [mul_assoc (p * (a + b)) (1 - p) (1 - p), hp.one_sub.isIdempotentElem.eq]
  have hcorner_left : ∀ k : ℕ,
      (compress hp (a + b)).val ^ k *
        drazinSpectralIdempotent (compress hp (a + b)).val * p =
        w ^ k * a ^ k * drazinSpectralIdempotent w * p := fun k ↦ by
    set A₁ := compress hp (a + b)
    set W₁ := compress hp w
    set U := compress hp a
    have hA₁_val : A₁.val ^ k * drazinSpectralIdempotent A₁.val * p =
        (A₁ ^ k * drazinSpectralIdempotent A₁).val := by
      rcases k with _ | k'
      · rw [pow_zero, pow_zero, one_mul, one_mul, drazinSpectralIdempotent_def,
          drazinSpectralIdempotent_def, sub_mul, one_mul, ← val_drazinInverse_corner,
          ← val_mul, val_sub, val_one, (A₁ * drazinInverse A₁).val_mul_proj]
      · have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
        rw [← val_pow A₁ hk1, drazinSpectralIdempotent_def, ← val_drazinInverse_corner,
          mul_assoc (A₁ ^ (k' + 1)).val _ p, sub_mul, one_mul, ← val_mul A₁ (drazinInverse A₁),
          (A₁ * drazinInverse A₁).val_mul_proj]
        conv_rhs =>
          rw [val_mul, drazinSpectralIdempotent_def, val_sub, val_one]
    have hA₁_corner : A₁ ^ k * drazinSpectralIdempotent A₁ =
        W₁ ^ k * U ^ k * drazinSpectralIdempotent W₁ := by
      rcases ha1_unit with ⟨u, hu⟩
      have hcomm_Wu : Commute W₁ (u : StarProjectionCorner hp) := hu ▸ hcomm_wa
      rw [h_comp_fac, hcomm_wa.mul_pow k, ← hu, drazinSpectralIdempotent_mul_unit u hcomm_Wu]
    have hWk_val : (W₁ ^ k).val = w ^ k * p := by
      rcases k with _ | k'
      · rw [pow_zero, pow_zero, one_mul, val_one]
      · rw [val_pow W₁ (Nat.succ_pos k'),
          compress_pow_eq_compress_of_commute hp hwp.symm (Nat.succ_pos k'),
          (hwp.pow_left (k' + 1)).symm.eq]
    have hUk_val : (U ^ k).val = a ^ k * p := by
      have hU1 : U.val = a * p := by rw [val_compress, ← hap_eq]
      have hpowU : ∀ r : ℕ, (U ^ r).val = a ^ r * p := fun r ↦ by
        induction r with
        | zero => rw [pow_zero, pow_zero, one_mul, val_one]
        | succ s ih =>
          rw [pow_succ, val_mul, ih, hU1]
          calc a ^ s * p * (a * p) = a ^ s * (p * a * p) := by noncomm_ring
            _ = a ^ s * (a * p) := by rw [← hap_eq]
            _ = a ^ (s + 1) * p := by rw [pow_succ a s, mul_assoc]
      exact hpowU k
    have hpiW_val : (drazinSpectralIdempotent W₁).val = drazinSpectralIdempotent w * p :=
      drazinSpectralIdempotent_eq_sub_corner hp hwp hw1 hw_drz
    have hpa_k : p * (a ^ k * p) = a ^ k * p := by simpa only [hUk_val] using (U ^ k).mul_val
    have hpi_comm_p : Commute (drazinSpectralIdempotent w) p :=
      commute_drazinSpectralIdempotent_of_commute hwp
    rw [hA₁_val, hA₁_corner, val_mul, val_mul, hWk_val, hUk_val, hpiW_val]
    calc (w ^ k * p) * (a ^ k * p) * (drazinSpectralIdempotent w * p)
        = w ^ k * (p * (a ^ k * p)) * (drazinSpectralIdempotent w * p) := by noncomm_ring
      _ = w ^ k * (a ^ k * p) * (drazinSpectralIdempotent w * p) := by rw [hpa_k]
      _ = w ^ k * a ^ k * (p * drazinSpectralIdempotent w) * p := by noncomm_ring
      _ = w ^ k * a ^ k * (drazinSpectralIdempotent w * p) * p := by rw [← hpi_comm_p.eq]
      _ = w ^ k * a ^ k * drazinSpectralIdempotent w * (p * p) := by noncomm_ring
      _ = w ^ k * a ^ k * drazinSpectralIdempotent w * p := by rw [hp.isIdempotentElem.eq]
  have hterm : ∀ i : ℕ,
      (compress hp (a + b)).val ^ (i - 1) *
        drazinSpectralIdempotent (compress hp (a + b)).val * (p * (a + b) * (1 - p)) *
        (compress hp.one_sub (a + b)).val ^ (m - i) =
        -(w ^ (i - 1) * a ^ (i - 1) * drazinSpectralIdempotent w * a * (a * x - x * a) *
          (a + b) ^ (m - i)) := fun i ↦ by
    calc (compress hp (a + b)).val ^ (i - 1) *
          drazinSpectralIdempotent (compress hp (a + b)).val *
          (p * (a + b) * (1 - p)) * (compress hp.one_sub (a + b)).val ^ (m - i)
        = ((compress hp (a + b)).val ^ (i - 1) *
            drazinSpectralIdempotent (compress hp (a + b)).val * p) *
            ((p * (a + b) * (1 - p)) * (1 - p) *
              (compress hp.one_sub (a + b)).val ^ (m - i)) := by
            rw [h_off_1p]
            calc _ = (compress hp (a + b)).val ^ (i - 1) *
                  drazinSpectralIdempotent (compress hp (a + b)).val *
                  ((p * p) * (a + b) * (1 - p)) *
                  (compress hp.one_sub (a + b)).val ^ (m - i) := by
                  rw [hp.isIdempotentElem.eq]
              _ = _ := by noncomm_ring
      _ = (w ^ (i - 1) * a ^ (i - 1) * drazinSpectralIdempotent w * p) *
            ((p * (a + b) * (1 - p)) * ((1 - p) * (a + b) ^ (m - i))) := by
            rw [hcorner_left (i - 1), mul_assoc (p * (a + b) * (1 - p)) (1 - p), hpow4]
      _ = w ^ (i - 1) * a ^ (i - 1) * drazinSpectralIdempotent w *
            ((p * p) * (a + b) * ((1 - p) * (1 - p))) * (a + b) ^ (m - i) := by noncomm_ring
      _ = w ^ (i - 1) * a ^ (i - 1) * drazinSpectralIdempotent w *
            (p * (a + b) * (1 - p)) * (a + b) ^ (m - i) := by
            rw [hp.isIdempotentElem.eq, hp.one_sub.isIdempotentElem.eq]
      _ = -(w ^ (i - 1) * a ^ (i - 1) * drazinSpectralIdempotent w * a * (a * x - x * a) *
            (a + b) ^ (m - i)) := by
            rw [hp_ab_1p]; noncomm_ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib]

/-- For pseudo-core invertible `a, b` in a unital `StarRing` with `a * b = b * a` and
`star a * b = b * star a`, `a + b` is pseudo-core invertible with
`drazinSpectralIdempotent a * pseudoCoreInverse (a + b) * a * pseudoCoreInverse a = 0` if and only
if `1 + pseudoCoreInverse a * b` is pseudo-core invertible and
`∑ i ∈ Finset.Icc 1 m, (1 + pseudoCoreInverse a * b) ^ (i - 1) * a ^ (i - 1) *
  drazinSpectralIdempotent (1 + pseudoCoreInverse a * b) * a *
  (a * pseudoCoreInverse a - pseudoCoreInverse a * a) * (a + b) ^ (m - i) = 0`
for some `m ≥ posDrazinIndex (1 + pseudoCoreInverse a * b)`. -/
theorem isPseudoCoreInvertible_add_iff_of_commute {a b : A}
    (ha : IsPseudoCoreInvertible a) (hb : IsPseudoCoreInvertible b)
    (hab : a * b = b * a) (hsab : star a * b = b * star a) :
    (IsPseudoCoreInvertible (a + b) ∧
        drazinSpectralIdempotent a * pseudoCoreInverse (a + b) * a * pseudoCoreInverse a = 0) ↔
      (IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b) ∧
        ∃ m : ℕ, posDrazinIndex (1 + pseudoCoreInverse a * b) ≤ m ∧
          ∑ i ∈ Finset.Icc 1 m,
            (1 + pseudoCoreInverse a * b) ^ (i - 1) * a ^ (i - 1) *
              drazinSpectralIdempotent (1 + pseudoCoreInverse a * b) *
              a * (a * pseudoCoreInverse a - pseudoCoreInverse a * a) *
              (a + b) ^ (m - i) = 0) := by
  set x := pseudoCoreInverse a
  set p := a * x
  set w := 1 + x * b
  have hp : IsStarProjection p := isStarProjection_mul_pseudoCoreInverse ha
  have hxe := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have hxb : x * b = b * x := commute_pseudoCoreInverse_of_commute ha hab hsab
  have hpb : p * b = b * p := by
    calc p * b = a * (x * b) := mul_assoc _ _ _
      _ = a * (b * x) := by rw [hxb]
      _ = (b * a) * x := by rw [← mul_assoc, hab]
      _ = b * p := mul_assoc _ _ _
  have hpx : p * x = x := by rw [mul_assoc, ← sq, hxe.2.2.1]
  have hxp : x * p = x := by
    simpa only [p, ← mul_assoc] using mul_self_eq_of_pow_mul_and_mul_sq hxe.2.1 hxe.2.2.1
  have hwp : Commute w p := by
    change (1 + x * b) * p = p * (1 + x * b)
    rw [add_mul, mul_add, one_mul, mul_one, mul_assoc x b p, ← hpb, ← mul_assoc x p b, hxp,
      ← mul_assoc p x b, hpx]
  have hw1 : (1 - p) * w * (1 - p) = 1 - p := by
    have h1px : (1 - p) * x = 0 := pseudoCoreInverse_one_sub_mul_eq_zero ha
    calc (1 - p) * (1 + x * b) * (1 - p)
        = (1 - p) * (1 - p) + ((1 - p) * x) * b * (1 - p) := by noncomm_ring
      _ = 1 - p := by rw [hp.one_sub.isIdempotentElem.eq, h1px, zero_mul, zero_mul, add_zero]
  have hap_tri : (1 - p) * a * p = 0 := one_sub_mul_self_mul_proj ha
  have htri : (1 - p) * (a + b) * p = 0 := by
    have hbp_tri : (1 - p) * b * p = 0 := by
      rw [mul_assoc (1 - p) b p, ← hpb, ← mul_assoc (1 - p) p b,
        hp.isIdempotentElem.one_sub_mul_self, zero_mul]
    rw [mul_add, add_mul, hap_tri, hbp_tri, add_zero]
  have hap_eq : a * p = p * a * p := by
    have h0 := hap_tri
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h0
    exact h0
  have habp_eq : (a + b) * p = p * (a + b) * p := by
    have h0 := htri
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h0
    exact h0
  have ha1_eq : (compress hp a).val = a * p := by rw [val_compress, ← hap_eq]
  have hw1_eq : (compress hp w).val = w * p := by
    calc (compress hp w).val = p * w * p := val_compress hp w
      _ = w * p * p := by rw [← hwp.eq]
      _ = w * p := by rw [mul_assoc, hp.isIdempotentElem.eq]
  have hpi_lhs_iff :
      drazinSpectralIdempotent a * pseudoCoreInverse (a + b) * a * x = 0 ↔
        (1 - p) * pseudoCoreInverse (a + b) * p = 0 := by
    have h1 : drazinSpectralIdempotent a * pseudoCoreInverse (a + b) * a * x =
        drazinSpectralIdempotent a * (pseudoCoreInverse (a + b) * p) := by noncomm_ring
    have h2 : (1 - p) * pseudoCoreInverse (a + b) * p =
        (1 - a * x) * (pseudoCoreInverse (a + b) * p) := by simp only [p, mul_assoc]
    rw [h1, h2]
    exact drazinSpectralIdempotent_mul_eq_zero_iff ha
  have hpeirce := isPseudoCoreInvertible_peirce_upper_iff hp htri
  rw [← hpi_lhs_iff] at hpeirce
  have ha1_unit : IsUnit (compress hp a) := isUnit_compress_mul_pseudoCoreInverse ha
  have hwp_eq : w * p = p + x * b := by
    calc (1 + x * b) * p = p + x * (b * p) := by noncomm_ring
      _ = p + (x * p) * b := by rw [← hpb]; noncomm_ring
      _ = p + x * b := by rw [hxp]
  have hwa_prod : (compress hp w).val * (compress hp a).val = a * p + b * p := by
    have hx_a_p : x * (a * p) = p := by
      simpa only [p, sq, mul_assoc] using mul_sq_mul_self_pseudoCoreInverse ha
    have hpa : p * (a * p) = a * p := ha1_eq ▸ (compress hp a).mul_val
    calc (compress hp w).val * (compress hp a).val = (p + x * b) * (a * p) := by
          rw [hw1_eq, ha1_eq, hwp_eq]
      _ = p * (a * p) + b * (x * (a * p)) := by rw [add_mul, hxb, mul_assoc b x (a * p)]
      _ = a * p + b * p := by rw [hpa, hx_a_p]
  have haw_prod : (compress hp a).val * (compress hp w).val = a * p + b * p := by
    calc (compress hp a).val * (compress hp w).val = (a * p) * (p + x * b) := by
          rw [ha1_eq, hw1_eq, hwp_eq]
      _ = a * (p * p) + a * (p * x) * b := by noncomm_ring
      _ = a * p + b * p := by rw [hp.isIdempotentElem.eq, hpx, show a * x = p from rfl, hpb]
  have h_comp_fac : compress hp (a + b) = compress hp w * compress hp a := by
    apply val_injective
    rw [val_mul, hwa_prod, val_compress, ← habp_eq, add_mul]
  have hcomm_wa : Commute (compress hp w) (compress hp a) :=
    val_injective (by rw [val_mul, val_mul, hwa_prod, haw_prod])
  have h_pc1_iff : IsPseudoCoreInvertible (compress hp (a + b)) ↔ IsPseudoCoreInvertible w := by
    rw [h_comp_fac, isPseudoCoreInvertible_mul_iff_of_commute ha1_unit hcomm_wa,
      isPseudoCoreInvertible_corner_add_one_sub_iff hp hwp hw1]
  have h_idx1 : posDrazinIndex (compress hp (a + b)) = posDrazinIndex w := by
    rcases ha1_unit with ⟨u, hu⟩
    rw [h_comp_fac, ← hu, posDrazinIndex_mul_unit u (hu ▸ hcomm_wa),
      posDrazinIndex_corner_add_one_sub hp hwp hw1]
  have h4_pc : IsPseudoCoreInvertible (compress hp.one_sub (a + b)) :=
    isPseudoCoreInvertible_one_sub_compress_add ha hb hab hsab
  rw [hpeirce, h_pc1_iff, h_idx1]
  refine ⟨fun ⟨hw_pc, _, m, hm, hsum⟩ ↦ ⟨hw_pc, m, hm, ?_⟩,
    fun ⟨hw_pc, m, hm, hsum⟩ ↦ ⟨hw_pc, h4_pc, m, hm, ?_⟩⟩
  · rw [sum_corner_add_drazinSpectralIdempotent_eq ha hpb hwp hw1 htri hap_eq ha1_unit
      h_comp_fac hcomm_wa hw_pc m, neg_eq_zero] at hsum
    exact hsum
  · rw [sum_corner_add_drazinSpectralIdempotent_eq ha hpb hwp hw1 htri hap_eq ha1_unit
      h_comp_fac hcomm_wa hw_pc m, hsum, neg_zero]

end Theorem3_1

section StarDMPCorollary3_2

private lemma isDrazinInverseOf_pow_pred_of_one_monoid {A : Type*} [Monoid A] {a d : A} {m : ℕ}
    (hm : 1 ≤ m) (hd : IsDrazinInverseOf (a ^ m) d 1) :
    IsDrazinInverseOf a (a ^ (m - 1) * d) m := by
  rcases m with _ | k
  · simp at hm
  simp only [Nat.add_sub_cancel]
  have hcy : Commute a d := (hd.commute_of_commute ((Commute.refl a).pow_left (k + 1))).symm
  refine isDrazinInverseOf_iff_pow_succ_mul.mpr
    ⟨((Commute.refl a).pow_right k).mul_right hcy, ?_, ?_⟩
  · calc (a ^ k * d) * a * (a ^ k * d)
        = a ^ k * (d * (a * a ^ k) * d) := by simp only [mul_assoc]
      _ = a ^ k * (d * a ^ (k + 1) * d) := by rw [← pow_succ' a k]
      _ = a ^ k * d := by rw [hd.mul_self]
  · calc a ^ (k + 1 + 1) * (a ^ k * d)
        = (a ^ (k + 1) * a ^ (k + 1)) * d := by
          rw [← mul_assoc, ← pow_add, ← pow_add, show k + 1 + 1 + k = k + 1 + (k + 1) by omega]
      _ = (a ^ (k + 1)) ^ (1 + 1) * d := by rw [← pow_one (a ^ (k + 1)), ← pow_add, pow_one]
      _ = a ^ (k + 1) := by simpa using hd.pow_succ_mul_eq_pow le_rfl

namespace IsStarDMP

/-- Every `*-DMP` element `a` is pseudo-core invertible, with
`pseudoCoreInverse a = drazinInverse a` and `a * pseudoCoreInverse a = pseudoCoreInverse a * a`. -/
theorem isPseudoCoreInvertible_and_eq {A : Type*} [Monoid A] [Zero A] [StarMul A]
    {a : A} (ha : IsStarDMP a) :
    IsPseudoCoreInvertible a ∧ pseudoCoreInverse a = drazinInverse a ∧
      a * pseudoCoreInverse a = pseudoCoreInverse a * a := by
  obtain ⟨n, hn, hmp, hgrp, heq⟩ := isStarDMP_iff.mp ha
  rcases n with _ | k
  · simp at hn
  obtain ⟨d, hd⟩ := hgrp
  have hdy : d = moorePenroseInverse (a ^ (k + 1)) := hd.eq_drazinInverse.trans heq.symm
  subst hdy
  set y := moorePenroseInverse (a ^ (k + 1))
  have hymp : IsMoorePenroseInverse (a ^ (k + 1)) y := hmp.isMoorePenroseInverse_moorePenroseInverse
  have hxd : IsDrazinInverseOf a (a ^ k * y) (k + 1) :=
    isDrazinInverseOf_pow_pred_of_one_monoid (Nat.succ_pos k) hd
  have hax_eq : a * (a ^ k * y) = a ^ (k + 1) * y := by rw [← mul_assoc, ← pow_succ' a k]
  have hxpc : IsPseudoCoreInverseOf a (a ^ k * y) (k + 1) := by
    refine ⟨Nat.succ_pos k, ?_, ?_, ?_⟩
    · calc (a ^ k * y) * a ^ (k + 1 + 1)
          = ((a ^ k * y) * a ^ (k + 1)) * a := by rw [pow_succ a (k + 1), ← mul_assoc]
        _ = (a ^ (k + 1) * (a ^ k * y)) * a := by rw [(hxd.commute.pow_left (k + 1)).eq]
        _ = a ^ (k + 1) := hxd.pow_mul_self
    · calc a * (a ^ k * y) ^ 2 = (a * (a ^ k * y)) * (a ^ k * y) := by rw [sq, ← mul_assoc]
        _ = ((a ^ k * y) * a) * (a ^ k * y) := by rw [hxd.commute.eq]
        _ = a ^ k * y := hxd.mul_self
    · rw [hax_eq]; exact hymp.isOneThreeInverse.isSelfAdjoint_mul
  have hx_pc : a ^ k * y = pseudoCoreInverse a := hxpc.eq_pseudoCoreInverse
  have hx_dz : a ^ k * y = drazinInverse a := hxd.eq_drazinInverse
  refine ⟨⟨a ^ k * y, k + 1, hxpc⟩, hx_pc.symm.trans hx_dz, ?_⟩
  rw [← hx_pc]
  exact hxd.commute.eq

/-- Every `*-DMP` element is pseudo-core invertible. -/
theorem isPseudoCoreInvertible {A : Type*} [Monoid A] [Zero A] [StarMul A]
    {a : A} (ha : IsStarDMP a) : IsPseudoCoreInvertible a :=
  ha.isPseudoCoreInvertible_and_eq.1

/-- For any `*-DMP` element `a`, `pseudoCoreInverse a = drazinInverse a`. -/
theorem pseudoCoreInverse_eq_drazinInverse {A : Type*} [Monoid A] [Zero A] [StarMul A]
    {a : A} (ha : IsStarDMP a) : pseudoCoreInverse a = drazinInverse a :=
  ha.isPseudoCoreInvertible_and_eq.2.1

/-- For any `*-DMP` element `a`, `a * pseudoCoreInverse a = pseudoCoreInverse a * a`. -/
theorem mul_pseudoCoreInverse_eq {A : Type*} [Monoid A] [Zero A] [StarMul A]
    {a : A} (ha : IsStarDMP a) : a * pseudoCoreInverse a = pseudoCoreInverse a * a :=
  ha.isPseudoCoreInvertible_and_eq.2.2

end IsStarDMP

/-- For a `*-DMP` element `a` and pseudo-core invertible `b` in a unital `StarRing` with
`a * b = b * a` and `star a * b = b * star a`, `a + b` is pseudo-core invertible if and only if
`1 + pseudoCoreInverse a * b` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_add_iff_of_isStarDMP {A : Type*} [Ring A] [StarRing A]
    {a b : A} (ha : IsStarDMP a) (hb : IsPseudoCoreInvertible b)
    (hab : a * b = b * a) (hsab : star a * b = b * star a) :
    IsPseudoCoreInvertible (a + b) ↔
      IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b) := by
  obtain ⟨ha_pc, _, hcomm_ax⟩ := ha.isPseudoCoreInvertible_and_eq
  have hthm := isPseudoCoreInvertible_add_iff_of_commute ha_pc hb hab hsab
  have hsub_zero : a * pseudoCoreInverse a - pseudoCoreInverse a * a = 0 :=
    sub_eq_zero.mpr hcomm_ax
  have h_sum_triv : ∃ m : ℕ, posDrazinIndex (1 + pseudoCoreInverse a * b) ≤ m ∧
      ∑ i ∈ Finset.Icc 1 m,
        (1 + pseudoCoreInverse a * b) ^ (i - 1) * a ^ (i - 1) *
          drazinSpectralIdempotent (1 + pseudoCoreInverse a * b) *
          a * (a * pseudoCoreInverse a - pseudoCoreInverse a * a) *
          (a + b) ^ (m - i) = 0 :=
    ⟨posDrazinIndex (1 + pseudoCoreInverse a * b), le_rfl, by simp [hsub_zero]⟩
  have hside : IsPseudoCoreInvertible (a + b) →
      drazinSpectralIdempotent a * pseudoCoreInverse (a + b) * a * pseudoCoreInverse a = 0 := by
    intro hab_pc
    set p := a * pseudoCoreInverse a
    have hxb : pseudoCoreInverse a * b = b * pseudoCoreInverse a :=
      commute_pseudoCoreInverse_of_commute ha_pc hab hsab
    have hpa : p * a = a * p := by rw [mul_assoc, ← hcomm_ax]
    have hpb : p * b = b * p := by
      calc p * b = a * (pseudoCoreInverse a * b) := mul_assoc _ _ _
        _ = a * (b * pseudoCoreInverse a) := by rw [hxb]
        _ = (b * a) * pseudoCoreInverse a := by rw [← mul_assoc, hab]
        _ = b * p := mul_assoc _ _ _
    have hcomm_ab_p : (a + b) * p = p * (a + b) := by rw [add_mul, mul_add, ← hpa, hpb]
    have hp_sa : star p = p :=
      (isStarProjection_mul_pseudoCoreInverse ha_pc).isSelfAdjoint.star_eq
    have hcomm_sab_p : star (a + b) * p = p * star (a + b) := by
      simpa only [star_mul, hp_sa] using (congrArg star hcomm_ab_p).symm
    have hcomm_pc : pseudoCoreInverse (a + b) * p = p * pseudoCoreInverse (a + b) :=
      commute_pseudoCoreInverse_of_commute hab_pc hcomm_ab_p hcomm_sab_p
    have h1p' : (1 - a * pseudoCoreInverse a) * (pseudoCoreInverse (a + b) * p) = 0 := by
      change (1 - p) * (pseudoCoreInverse (a + b) * p) = 0
      rw [hcomm_pc, ← mul_assoc,
        (isStarProjection_mul_pseudoCoreInverse ha_pc).isIdempotentElem.one_sub_mul_self,
        zero_mul]
    simpa only [mul_assoc] using (drazinSpectralIdempotent_mul_eq_zero_iff ha_pc).mpr h1p'
  refine ⟨fun hab_pc ↦ (hthm.mp ⟨hab_pc, hside hab_pc⟩).1, fun hw_pc ↦ ?_⟩
  exact (hthm.mpr ⟨hw_pc, h_sum_triv⟩).1

end StarDMPCorollary3_2

end Papers.arxiv_2209_10124
