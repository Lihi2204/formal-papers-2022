module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Domokos, Botond Miklósi, "Symmetric
   polynomials over finite fields", arXiv:2211.08124, https://arxiv.org/abs/2211.08124v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08124.Defs
public import Papers.arxiv_2211_08124.Minimality
public import Papers.arxiv_2211_08124.SmallFieldWitnesses
public import PaperLib.RingTheory.Invariant.SeparatingSet

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FinCases

/-!
# Separation and Irreplaceability Results over 11-Element Fields

This module formalizes the remaining `q = 11` results of Subsection 4.5 (`subsec:p=11`) of Domokos
and Miklósi, *Symmetric polynomials over finite fields* (`arXiv:2211.08124v2`):

* `subsec_p11_n10_separating`: `{s_1^{(10)}, ..., s_7^{(10)}, s_{10}^{(10)}}` is a symmetric
  separating set in `F[x_1, ..., x_{10}]^{S_{10}}` for any 11-element field `F`, proved by
  Reed–Solomon interpolation on `(ZMod 11)ˣ`, quadratic residue-difference partition
  certificates, and degree-10 orbit comparison.
* `subsec_p11_n10_minimal_separating`: `{s_1^{(10)}, ..., s_7^{(10)}, s_{10}^{(10)}}` is minimal
  symmetric separating over any 11-element field `F`.
* `subsec_p11_not_isIrreplaceable_8_all` and `subsec_p11_not_isIrreplaceable_8_range`:
  `s_8^{(n)}` is not irreplaceable over any 11-element field `F` (for all `n`, and in particular
  `n ∈ {8, 9, 10, 11, 12, 13}`), proved via coprime-support reduction and Wronskian degree
  bounds reducing to the `n = 10` separating set.
* `subsec_p11_not_isIrreplaceable_9_all`, `subsec_p11_not_isIrreplaceable_9_9`, and
  `subsec_p11_not_isIrreplaceable_10_9`: `s_9^{(9)}` and `s_9^{(10)}` are not irreplaceable over
  any 11-element field `F`.

## Source correspondence

* `main.tex` (`arXiv:2211.08124v2`), Subsection 4.5
  (`subsec:p=11`): `subsec_p11_n10_separating`, `subsec_p11_n10_minimal_separating`,
  `subsec_p11_not_isIrreplaceable_8_all`, `subsec_p11_not_isIrreplaceable_8_range`,
  `subsec_p11_not_isIrreplaceable_9_9`, `subsec_p11_not_isIrreplaceable_10_9`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08124

section PElevenPartitionCheck

open Polynomial

private def quadTriples11 : List (ZMod 11 × ZMod 11 × ZMod 11) :=
  ((List.range 6).flatMap fun v2 : ℕ ↦
    (List.range 11).map fun u0 : ℕ ↦ ((u0 : ZMod 11), (1 : ZMod 11), (v2 : ZMod 11))) ++
  ((List.range 11).map fun u0 : ℕ ↦ ((u0 : ZMod 11), (0 : ZMod 11), (1 : ZMod 11))) ++
  ([2, 3, 4, 5].map fun u0 : ℕ ↦ ((u0 : ZMod 11), (0 : ZMod 11), (0 : ZMod 11)))

private lemma check_quadTriples11 :
    quadTriples11.all (fun t ↦
      noPartition 11 10 10 (zmodEvalVals 11 fun c ↦ t.1 + t.2.1 * c + t.2.2 * c ^ 2)) = true := by
  decide

private lemma mem_quadTriples11_one (u0 v2 : ZMod 11) (hv2 : v2.val ≤ 5) :
    (u0, (1 : ZMod 11), v2) ∈ quadTriples11 := by
  simp only [quadTriples11, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  left; left
  refine ⟨v2.val, Nat.lt_succ_of_le hv2, u0.val, ZMod.val_lt u0, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private lemma mem_quadTriples11_zero_one (u0 : ZMod 11) :
    (u0, (0 : ZMod 11), (1 : ZMod 11)) ∈ quadTriples11 := by
  simp only [quadTriples11, List.mem_append, List.mem_map, List.mem_range]
  left; right
  exact ⟨u0.val, ZMod.val_lt u0, by rw [ZMod.natCast_zmod_val]⟩

private lemma mem_quadTriples11_zero_zero (u0 : ZMod 11) (hlo : 2 ≤ u0.val) (hhi : u0.val ≤ 5) :
    (u0, (0 : ZMod 11), (0 : ZMod 11)) ∈ quadTriples11 := by
  simp only [quadTriples11, List.mem_append, List.mem_map]
  right
  refine ⟨u0.val, ?_, by rw [ZMod.natCast_zmod_val]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma zmod11_sq_or_neg_sq :
    ∀ x : ZMod 11, x ≠ 0 → ∃ c : ZMod 11, c ≠ 0 ∧ (x = c ^ 2 ∨ x = -c ^ 2) := by
  decide

private lemma zmod11_neg_one : -(1 : ZMod 11) = ((10 : ℕ) : ZMod 11) := by decide
private lemma zmod11_neg_ten : -(10 : ZMod 11) = (1 : ZMod 11) := by decide
private lemma zmod11_eight_ne_zero : (8 : ZMod 11) ≠ 0 := by decide

private lemma one_add_C_mul_X_natDegree {F : Type*} [Field F] (a : Fˣ) :
    (1 + C (a : F) * X).natDegree = 1 := by
  have hle : (1 + C (a : F) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hc1 : (1 + C (a : F) * X).coeff 1 ≠ 0 := by
    simp only [coeff_add, coeff_one, one_ne_zero, ↓reduceIte, zero_add, coeff_C_mul_X]
    exact a.ne_zero
  have hge : 1 ≤ (1 + C (a : F) * X).natDegree := le_natDegree_of_ne_zero hc1
  omega

private lemma genPolyFn_coeff_zero {F : Type*} [Field F] [Finite F] (f : Fˣ → ℕ) :
    (genPolyFn f).coeff 0 = 1 := by
  let _ := Fintype.ofFinite Fˣ
  rw [coeff_zero_eq_eval_zero, genPolyFn_fintype, eval_prod]
  simp

private lemma genPolyFn_ne_zero {F : Type*} [Field F] [Finite F] (f : Fˣ → ℕ) :
    genPolyFn f ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : F[X] ↦ p.coeff 0) h0
  rw [genPolyFn_coeff_zero, coeff_zero] at hc
  exact one_ne_zero hc

private lemma genPolyFn_natDegree {F : Type*} [Field F] [Finite F] [Fintype Fˣ]
    (f : Fˣ → ℕ) : (genPolyFn f).natDegree = ∑ a : Fˣ, f a := by
  rw [genPolyFn_fintype, natDegree_prod _ _ fun a _ ↦ pow_ne_zero _ (fun h0 ↦ by
    have hc := congrArg (fun p : F[X] ↦ p.coeff 0) h0; simp at hc)]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [natDegree_pow, one_add_C_mul_X_natDegree, mul_one]

private lemma p11_n10_u0_one_absurd (h11 : Fact (Nat.Prime 11))
    (O P : OrbitWeight (ZMod 11) 10)
    (hdiff : ∀ a : (ZMod 11)ˣ, (O.count a : ZMod 11) - (P.count a : ZMod 11) = 1)
    (hesymm10 : orbitEsymm O 10 = orbitEsymm P 10) : False := by
  have hcardU : Fintype.card (ZMod 11)ˣ = 10 := ZMod.card_units 11
  have hrel : ∀ a : (ZMod 11)ˣ,
      (O.count a = 0 ∧ P.count a = 10) ∨ (1 ≤ O.count a ∧ O.count a = P.count a + 1) := by
    intro a
    have hoa : O.count a ≤ 10 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans O.sum_le'
    have hpa : P.count a ≤ 10 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans P.sum_le'
    rcases Nat.eq_zero_or_pos (O.count a) with h0 | hpos
    · left; refine ⟨h0, ?_⟩
      have ha := hdiff a
      rw [h0, Nat.cast_zero, zero_sub] at ha
      have hpeq : (P.count a : ZMod 11) = ((10 : ℕ) : ZMod 11) := by
        calc (P.count a : ZMod 11) = -(-(P.count a : ZMod 11)) := (neg_neg _).symm
          _ = -(1 : ZMod 11) := by rw [ha]
          _ = ((10 : ℕ) : ZMod 11) := zmod11_neg_one
      have hv := congrArg ZMod.val hpeq
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        ZMod.val_natCast, Nat.mod_eq_of_lt (by decide)] at hv
    · right; refine ⟨hpos, ?_⟩
      have hcast : ((O.count a - 1 : ℕ) : ZMod 11) = (P.count a : ZMod 11) := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
        calc (O.count a : ZMod 11) - 1
            = (O.count a : ZMod 11) - ((O.count a : ZMod 11) - (P.count a : ZMod 11)) := by
              rw [hdiff a]
          _ = (P.count a : ZMod 11) := by ring
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  have hgen10 : (genPoly O).coeff 10 = (genPoly P).coeff 10 := by
    rw [coeff_genPoly, coeff_genPoly]; exact hesymm10
  by_cases hex : ∃ b : (ZMod 11)ˣ, O.count b = 0
  · obtain ⟨b, hb0⟩ := hex
    have hpb : P.count b = 10 := ((hrel b).resolve_right (fun h ↦ by omega)).2
    have hpa0 : ∀ a : (ZMod 11)ˣ, a ≠ b → P.count a = 0 := fun a hab ↦ by
      have hsumP := P.sum_le'
      rw [← Finset.add_sum_erase Finset.univ P.count (Finset.mem_univ b), hpb] at hsumP
      have hsz : ∑ x ∈ Finset.univ.erase b, P.count x = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hsz) a (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
    have hoa1 : ∀ a : (ZMod 11)ˣ, a ≠ b → O.count a = 1 := fun a hab ↦ by
      rcases hrel a with ⟨_, hpa10⟩ | ⟨_, ha_eq⟩
      · have := hpa0 a hab; omega
      · rw [hpa0 a hab] at ha_eq; exact ha_eq
    have hdegO : (genPoly O).natDegree = 9 := by
      rw [genPoly_def, genPolyFn_natDegree,
        ← Finset.add_sum_erase Finset.univ O.count (Finset.mem_univ b), hb0, zero_add,
        Finset.sum_congr rfl fun a ha ↦ hoa1 a (Finset.mem_erase.mp ha).1]
      simp [Finset.card_erase_of_mem, hcardU]
    have hdegP : (genPoly P).natDegree = 10 := by
      rw [genPoly_def, genPolyFn_natDegree,
        ← Finset.add_sum_erase Finset.univ P.count (Finset.mem_univ b), hpb,
        Finset.sum_congr rfl fun a ha ↦ hpa0 a (Finset.mem_erase.mp ha).1]
      simp
    have hcO : (genPoly O).coeff 10 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hcP : (genPoly P).coeff (genPoly P).natDegree ≠ 0 := by
      rw [coeff_natDegree, leadingCoeff_ne_zero, genPoly_def]; exact genPolyFn_ne_zero P.count
    rw [hdegP] at hcP
    exact hcP (hgen10.symm.trans hcO)
  · push Not at hex
    have ho_ge1 : ∀ a : (ZMod 11)ˣ, 1 ≤ O.count a := fun a ↦ Nat.pos_of_ne_zero (hex a)
    have hoa1 : ∀ a : (ZMod 11)ˣ, O.count a = 1 := fun a ↦ by
      have hsumO_le := O.sum_le'
      have hsub : ∑ a : (ZMod 11)ˣ, (O.count a - 1) = 0 := by
        have hadd : (∑ a : (ZMod 11)ˣ, (O.count a - 1)) + ∑ _a : (ZMod 11)ˣ, 1 =
            ∑ a : (ZMod 11)ˣ, O.count a := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (ho_ge1 x)
        have h10 : ∑ _a : (ZMod 11)ˣ, (1 : ℕ) = 10 := by simp [hcardU]
        omega
      have h0 := (Finset.sum_eq_zero_iff.mp hsub) a (Finset.mem_univ a)
      have h1 := ho_ge1 a
      omega
    have hpa0 : ∀ a : (ZMod 11)ˣ, P.count a = 0 := fun a ↦ by
      rcases hrel a with ⟨ha0, _⟩ | ⟨_, ha_eq⟩
      · exact absurd ha0 (hex a)
      · have := hoa1 a; omega
    have hdegO : (genPoly O).natDegree = 10 := by
      rw [genPoly_def, genPolyFn_natDegree]; simp [hoa1, hcardU]
    have hdegP : (genPoly P).natDegree = 0 := by
      rw [genPoly_def, genPolyFn_natDegree]; simp [hpa0]
    have hcO : (genPoly O).coeff (genPoly O).natDegree ≠ 0 := by
      rw [coeff_natDegree, leadingCoeff_ne_zero, genPoly_def]; exact genPolyFn_ne_zero O.count
    rw [hdegO] at hcO
    exact hcO (hgen10.trans (coeff_eq_zero_of_natDegree_lt (by omega)))

private lemma p11_n10_orbit_eq_of_esymm (h11 : Fact (Nat.Prime 11))
    (O P : OrbitWeight (ZMod 11) 10)
    (heq : ∀ j ∈ ({1, 2, 3, 4, 5, 6, 7, 10} : Set ℕ), orbitEsymm O j = orbitEsymm P j) :
    O = P := by
  have hcoeff : ∀ j ∈ Set.Icc 1 7, (genPoly O).coeff j = (genPoly P).coeff j := fun j hj ↦ by
    rw [coeff_genPoly, coeff_genPoly]
    exact heq j (by have := hj.1; have := hj.2; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff]; omega)
  let z : (ZMod 11)ˣ → ZMod 11 := fun a ↦ (O.count a : ZMod 11) - (P.count a : ZMod 11)
  have hz_pow : ∀ k ∈ Set.Icc 1 7, ∑ a : (ZMod 11)ˣ, z a * (a : ZMod 11) ^ k = 0 := fun k hk ↦ by
    simp only [z, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact powSum_eq_of_coeff_genPoly_eq O P hcoeff k hk
  obtain ⟨u, hu⟩ := reedSolomon_eval_eq_sum_of_powSum (p := 11) (m := 7) z hz_pow
  let u0 : ZMod 11 := u ⟨0, by decide⟩
  let u1 : ZMod 11 := u ⟨1, by decide⟩
  let u2 : ZMod 11 := u ⟨2, by decide⟩
  have hu_eq : ∀ a : (ZMod 11)ˣ,
      (O.count a : ZMod 11) - (P.count a : ZMod 11) =
        u0 + u1 * (a : ZMod 11) + u2 * (a : ZMod 11) ^ 2 := fun a ↦ by
    have h11_d : (11 - 1 - 7 : ℕ) = 3 := by decide
    have ha : z a = ∑ r : Fin 3, u (finCongr h11_d.symm r) * (a : ZMod 11) ^ (r : ℕ) := by
      calc z a = ∑ r : Fin (11 - 1 - 7), u r * (a : ZMod 11) ^ (r : ℕ) := hu a
        _ = ∑ r : Fin 3, u (finCongr h11_d.symm r) * (a : ZMod 11) ^ (r : ℕ) :=
          Fintype.sum_equiv (finCongr h11_d) _ _ fun r ↦ by simp
    rw [Fin.sum_univ_three] at ha
    simpa [u0, u1, u2, add_assoc] using ha
  have hall := List.all_eq_true.mp check_quadTriples11
  have hsum_mul : ∀ (W : OrbitWeight (ZMod 11) 10) (g : (ZMod 11)ˣ),
      ∑ b : (ZMod 11)ˣ, W.count (g * b) ≤ 10 := fun W g ↦ by
    rw [Fintype.sum_equiv (Equiv.mulLeft g) (fun b ↦ W.count (g * b)) W.count fun _ ↦ rfl]
    exact W.sum_le'
  by_cases hu1 : u1 = 0
  · by_cases hu2 : u2 = 0
    · by_cases hu0 : u0 = 0
      · ext a
        have ha := hu_eq a
        rw [hu0, hu1, hu2, zero_mul, zero_mul, add_zero, add_zero, sub_eq_zero] at ha
        have hoa : O.count a < 11 :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans_lt
            (O.sum_le'.trans_lt (by decide))
        have hpa : P.count a < 11 :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans_lt
            (P.sum_le'.trans_lt (by decide))
        have hv := congrArg ZMod.val ha
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hoa, ZMod.val_natCast,
          Nat.mod_eq_of_lt hpa] at hv
      · exfalso
        have he10 : orbitEsymm O 10 = orbitEsymm P 10 := heq 10 (by simp)
        by_cases hu0_1 : u0 = 1
        · exact p11_n10_u0_one_absurd h11 O P (fun a ↦ by simpa [hu0_1, hu1, hu2] using hu_eq a)
            he10
        · by_cases hu0_10 : u0 = 10
          · refine p11_n10_u0_one_absurd h11 P O (fun a ↦ ?_) he10.symm
            have ha := hu_eq a
            rw [hu0_10, hu1, hu2, zero_mul, zero_mul, add_zero, add_zero] at ha
            calc (P.count a : ZMod 11) - (O.count a : ZMod 11)
                = -((O.count a : ZMod 11) - (P.count a : ZMod 11)) := by ring
              _ = -(10 : ZMod 11) := by rw [ha]
              _ = (1 : ZMod 11) := zmod11_neg_ten
          · have hlt11 : u0.val < 11 := ZMod.val_lt u0
            have hv0 : u0.val ≠ 0 := fun h ↦ hu0 (by rw [← ZMod.natCast_zmod_val u0, h]; rfl)
            have hv1 : u0.val ≠ 1 := fun h ↦ hu0_1 (by rw [← ZMod.natCast_zmod_val u0, h]; rfl)
            have hv10 : u0.val ≠ 10 := fun h ↦ hu0_10 (by rw [← ZMod.natCast_zmod_val u0, h]; rfl)
            by_cases hle5 : u0.val ≤ 5
            · exact noPartition_sound (p := 11) (by decide) (by decide) O.sum_le' P.sum_le'
                (fun a ↦ by simpa [hu1, hu2] using hu_eq a)
                (hall _ (mem_quadTriples11_zero_zero u0 (by omega) hle5))
            · have hneg_val : (-u0).val = 11 - u0.val := by
                rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hu0]
              refine noPartition_sound (p := 11) (by decide) (by decide) P.sum_le' O.sum_le'
                (fun a ↦ ?_) (hall _ (mem_quadTriples11_zero_zero (-u0) (by omega) (by omega)))
              have ha := hu_eq a
              rw [hu1, hu2, zero_mul, zero_mul, add_zero, add_zero] at ha
              rw [zero_mul, zero_mul, add_zero, add_zero, ← ha]; ring
    · exfalso
      obtain ⟨c, hc0, hcsq⟩ := zmod11_sq_or_neg_sq u2⁻¹ (inv_ne_zero hu2)
      let cu : (ZMod 11)ˣ := Units.mk0 c hc0
      rcases hcsq with hpos | hneg
      · refine noPartition_sound (p := 11) (by decide) (by decide) (hsum_mul O cu) (hsum_mul P cu)
          (fun b ↦ ?_) (hall _ (mem_quadTriples11_zero_one u0))
        have hb := hu_eq (cu * b)
        rw [hb, hu1, zero_mul, add_zero, zero_mul, add_zero, Units.val_mul, mul_pow, ← mul_assoc,
          show u2 * (cu : ZMod 11) ^ 2 = 1 from by change u2 * c ^ 2 = 1; rw [← hpos,
            mul_inv_cancel₀ hu2]]
      · refine noPartition_sound (p := 11) (by decide) (by decide) (hsum_mul P cu) (hsum_mul O cu)
          (fun b ↦ ?_) (hall _ (mem_quadTriples11_zero_one (-u0)))
        have hb := hu_eq (cu * b)
        rw [hu1, zero_mul, add_zero] at hb
        have huc : -u2 * (cu : ZMod 11) ^ 2 = 1 := by
          change -u2 * c ^ 2 = 1
          calc -u2 * c ^ 2 = u2 * (-c ^ 2) := by ring
            _ = u2 * u2⁻¹ := by rw [← hneg]
            _ = 1 := mul_inv_cancel₀ hu2
        calc (P.count (cu * b) : ZMod 11) - (O.count (cu * b) : ZMod 11)
            = -((O.count (cu * b) : ZMod 11) - (P.count (cu * b) : ZMod 11)) := by ring
          _ = -(u0 + u2 * ((cu * b : (ZMod 11)ˣ) : ZMod 11) ^ 2) := by rw [hb]
          _ = (-u0) + 0 * (b : ZMod 11) + (-u2 * (cu : ZMod 11) ^ 2) * (b : ZMod 11) ^ 2 := by
            rw [Units.val_mul, mul_pow]; ring
          _ = (-u0) + 0 * (b : ZMod 11) + 1 * (b : ZMod 11) ^ 2 := by rw [huc]
  · exfalso
    let c : (ZMod 11)ˣ := Units.mk0 u1 hu1
    let v2 : ZMod 11 := u2 * (c : ZMod 11)⁻¹ ^ 2
    have hshift : ∀ b : (ZMod 11)ˣ,
        (O.count (c⁻¹ * b) : ZMod 11) - (P.count (c⁻¹ * b) : ZMod 11) =
          u0 + 1 * (b : ZMod 11) + v2 * (b : ZMod 11) ^ 2 := fun b ↦ by
      have hb := hu_eq (c⁻¹ * b)
      dsimp only [v2]
      rw [hb, Units.val_mul, Units.val_inv_eq_inv_val, mul_pow,
        show u1 * ((c : ZMod 11)⁻¹ * (b : ZMod 11)) = 1 * (b : ZMod 11) from by
          rw [← mul_assoc, show u1 * (c : ZMod 11)⁻¹ = 1 from mul_inv_cancel₀ hu1]]
      ring
    by_cases hv2 : v2.val ≤ 5
    · exact noPartition_sound (p := 11) (by decide) (by decide) (hsum_mul O c⁻¹) (hsum_mul P c⁻¹)
        hshift (hall _ (mem_quadTriples11_one u0 v2 hv2))
    · have hv2_ne : v2 ≠ 0 := fun h0 ↦ hv2 (by simp [h0])
      have hv2_lt : v2.val < 11 := ZMod.val_lt v2
      have hneg_le : (-v2).val ≤ 5 := by
        rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hv2_ne]; omega
      let o'' : (ZMod 11)ˣ → ℕ := fun b ↦ P.count (c⁻¹ * (-b))
      let p'' : (ZMod 11)ˣ → ℕ := fun b ↦ O.count (c⁻¹ * (-b))
      have ho'' : ∑ b : (ZMod 11)ˣ, o'' b ≤ 10 := by
        rw [Fintype.sum_equiv (Equiv.neg (ZMod 11)ˣ) o'' (fun b ↦ P.count (c⁻¹ * b)) fun _ ↦ rfl]
        exact hsum_mul P c⁻¹
      have hp'' : ∑ b : (ZMod 11)ˣ, p'' b ≤ 10 := by
        rw [Fintype.sum_equiv (Equiv.neg (ZMod 11)ˣ) p'' (fun b ↦ O.count (c⁻¹ * b)) fun _ ↦ rfl]
        exact hsum_mul O c⁻¹
      refine noPartition_sound (p := 11) (by decide) (by decide) ho'' hp'' (fun b ↦ ?_)
        (hall _ (mem_quadTriples11_one (-u0) (-v2) hneg_le))
      have hb := hshift (-b)
      dsimp only [o'', p'']
      calc (P.count (c⁻¹ * -b) : ZMod 11) - (O.count (c⁻¹ * -b) : ZMod 11)
          = -((O.count (c⁻¹ * -b) : ZMod 11) - (P.count (c⁻¹ * -b) : ZMod 11)) := by ring
        _ = -(u0 + 1 * ((-b : (ZMod 11)ˣ) : ZMod 11) +
              v2 * ((-b : (ZMod 11)ˣ) : ZMod 11) ^ 2) := by rw [hb]
        _ = (-u0) + 1 * (b : ZMod 11) + (-v2) * (b : ZMod 11) ^ 2 := by
          rw [Units.val_neg]; ring

end PElevenPartitionCheck

section PElevenN10MinimalSeparating

/-- For any finite field `F` with `Nat.card F = 11`, the set of elementary symmetric polynomials
of degrees `{1, 2, 3, 4, 5, 6, 7, 10}` is a symmetric separating set in
`F[x_1, ..., x_{10}]^{S_{10}}`. -/
theorem subsec_p11_n10_separating (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 11) :
    MvPolynomial.IsSymmSeparating (Fin 10) F
      ((fun m ↦ MvPolynomial.esymm (Fin 10) F m) '' {1, 2, 3, 4, 5, 6, 7, 10}) := by
  have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hz : MvPolynomial.IsSymmSeparating (Fin 10) (ZMod 11)
      ((fun m ↦ MvPolynomial.esymm (Fin 10) (ZMod 11) m) '' {1, 2, 3, 4, 5, 6, 7, 10}) := by
    refine MvPolynomial.isSymmSeparating_iff.mpr ⟨?_, fun v w heq ↦ ?_⟩
    · rintro _ ⟨m, _, rfl⟩
      exact MvPolynomial.esymm_isSymmetric (Fin 10) (ZMod 11) m
    · refine (orbitWeightOfVec_eq_iff v w).mp
        (p11_n10_orbit_eq_of_esymm h11 (orbitWeightOfVec v) (orbitWeightOfVec w) fun j hj ↦ ?_)
      simpa only [orbitEsymm_orbitWeightOfVec] using heq _ ⟨j, hj, rfl⟩
  exact isSymmSeparating_esymm_of_ringEquiv (ringEquivZModOfNatCard F (by decide) hcard) hz

/-- For any finite field `F` with `Nat.card F = 11`, the separating set of elementary symmetric
polynomials of degrees `{1, 2, 3, 4, 5, 6, 7, 10}` in `F[x_1, ..., x_{10}]^{S_{10}}` is minimal
with respect to inclusion. -/
theorem subsec_p11_n10_minimal_separating (F : Type*) [Field F] [Finite F]
    (hcard : Nat.card F = 11) :
    MvPolynomial.IsSymmMinimalSeparating (Fin 10) F
      ((fun m ↦ MvPolynomial.esymm (Fin 10) F m) '' {1, 2, 3, 4, 5, 6, 7, 10}) := by
  refine MvPolynomial.isSymmMinimalSeparating_iff_sdiff_singleton.mpr
    ⟨subsec_p11_n10_separating F hcard, ?_⟩
  let I : Set ℕ := {1, 2, 3, 4, 5, 6, 7, 10}
  have hI_sub : I ⊆ Set.Icc 1 10 := fun m hm ↦ by
    simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    simp only [Set.mem_Icc]; omega
  have hirr_all : ∀ m ∈ I, IsIrreplaceable F 10 m := fun m hm ↦ by
    simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cor_overfield (K := F) (isIrreplaceable_eleven_1_1 hcard) (by decide)
    · exact cor_overfield (K := F) (isIrreplaceable_eleven_2_2 hcard) (by decide)
    · exact cor_overfield (K := F) (isIrreplaceable_eleven_3_3 hcard) (by decide)
    · exact cor_overfield (K := F) (isIrreplaceable_eleven_4_4 hcard) (by decide)
    · exact cor_overfield (K := F) (isIrreplaceable_eleven_5_5 hcard) (by decide)
    · exact cor_overfield (K := F) (isIrreplaceable_eleven_6_6 hcard) (by decide)
    · exact cor_overfield (K := F) (isIrreplaceable_eleven_8_7 hcard) (by decide)
    · exact isIrreplaceable_of_dvd_card_sub_one (F := F) (k := 10) (by rw [hcard])
  rintro _ ⟨m, hmI, rfl⟩ hsep
  have himg : ((fun t ↦ MvPolynomial.esymm (Fin 10) F t) '' (I \ {m})) =
      ((fun t ↦ MvPolynomial.esymm (Fin 10) F t) '' I) \
        {MvPolynomial.esymm (Fin 10) F m} := by
    ext p
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨htI, htm⟩, rfl⟩
      exact ⟨⟨t, htI, rfl⟩, fun heq ↦ htm (esymm_injOn_Icc (R := F) 10
        ⟨Nat.zero_le t, (hI_sub htI).2⟩ ⟨Nat.zero_le m, (hI_sub hmI).2⟩ heq)⟩
    · rintro ⟨⟨t, htI, rfl⟩, hne⟩
      exact ⟨t, ⟨htI, fun htm ↦ hne (congrArg _ htm)⟩, rfl⟩
  rw [← himg] at hsep
  have hirr := hirr_all m hmI
  rw [isIrreplaceable_def] at hirr
  exact (hirr.2.2 (I \ {m}) (Set.sdiff_subset.trans hI_sub) hsep).2 rfl

end PElevenN10MinimalSeparating

section PElevenEightAndNine

open Polynomial

private lemma isCoprime_X_of_coeff_zero_eq_one {F : Type*} [Field F] {p : F[X]}
    (hc0 : p.coeff 0 = 1) : IsCoprime X p := by
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr (by simp [hc0] : (p - 1).coeff 0 = 0)
  refine ⟨-q, 1, ?_⟩
  calc -q * X + 1 * p = p - X * q := by ring
    _ = p - (p - 1) := by rw [← hq]
    _ = 1 := by ring

private lemma isCoprime_one_add_C_mul_X {F : Type*} [Field F] {a b : Fˣ} (hab : a ≠ b) :
    IsCoprime (1 + C (a : F) * X) (1 + C (b : F) * X) := by
  have hne : (b : F) - (a : F) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (Units.ext h.symm))
  let inv : F := ((b : F) - (a : F))⁻¹
  refine ⟨C (inv * (b : F)), C (-(inv * (a : F))), ?_⟩
  calc C (inv * (b : F)) * (1 + C (a : F) * X) + C (-(inv * (a : F))) * (1 + C (b : F) * X)
      = C (inv * ((b : F) - (a : F))) := by simp only [map_mul, map_sub, map_neg]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private lemma pow_one_add_dvd_genPoly_and_deriv {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (a : Fˣ) :
    (1 + C (a : F) * X) ^ (O.count a - 1) ∣ genPoly O ∧
      (1 + C (a : F) * X) ^ (O.count a - 1) ∣ (genPoly O).derivative := by
  classical
  let _ := Fintype.ofFinite Fˣ
  let pₐ : F[X] := 1 + C (a : F) * X
  let Q : F[X] := ∏ x ∈ Finset.univ.erase a, (1 + C (x : F) * X) ^ O.count x
  have hgen : genPoly O = pₐ ^ O.count a * Q := by
    rw [genPoly_def, genPolyFn_fintype, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  refine ⟨?_, ?_⟩
  · rw [hgen]; exact dvd_mul_of_dvd_left (pow_dvd_pow pₐ (Nat.sub_le (O.count a) 1)) Q
  · rw [hgen, derivative_mul, derivative_pow]
    exact dvd_add
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) Q)
      (dvd_mul_of_dvd_left (pow_dvd_pow pₐ (Nat.sub_le (O.count a) 1)) Q.derivative)

private lemma wronskian_factor_and_deg (h11 : Fact (Nat.Prime 11))
    {F₀ G₀ : (ZMod 11)[X]} (hFc0 : F₀.coeff 0 = 1) {c : ZMod 11} (hc : c ≠ 0)
    (hdiff : F₀ - G₀ = C c * X ^ 8) :
    (F₀.derivative * G₀ - F₀ * G₀.derivative =
      X ^ 7 * (C (8 * c : ZMod 11) * F₀ - C c * X * F₀.derivative)) ∧
      (F₀.derivative * G₀ - F₀ * G₀.derivative) ≠ 0 ∧
      (F₀.derivative * G₀ - F₀ * G₀.derivative).natDegree ≤ 7 + F₀.natDegree := by
  let H : (ZMod 11)[X] := C (8 * c : ZMod 11) * F₀ - C c * X * F₀.derivative
  have hG0 : G₀ = F₀ - C c * X ^ 8 := by rw [← hdiff]; ring
  have hGd : G₀.derivative = F₀.derivative - C (8 * c : ZMod 11) * X ^ 7 := by
    rw [hG0, derivative_sub, derivative_C_mul_X_pow, show (8 - 1 : ℕ) = 7 from rfl,
      Nat.cast_ofNat, mul_comm c 8]
  have hW : F₀.derivative * G₀ - F₀ * G₀.derivative = X ^ 7 * H := by
    rw [hGd, hG0]; dsimp only [H]; ring
  have hH_coeff0 : H.coeff 0 = 8 * c := by
    dsimp only [H]
    rw [coeff_sub, coeff_C_mul, hFc0, mul_one, show C c * X * F₀.derivative =
      X * (C c * F₀.derivative) by ring, coeff_X_mul_zero, sub_zero]
  have hH_ne : H ≠ 0 := fun h0 ↦
    mul_ne_zero zmod11_eight_ne_zero hc (by rw [← hH_coeff0, h0, coeff_zero])
  have hW_ne : F₀.derivative * G₀ - F₀ * G₀.derivative ≠ 0 := by
    rw [hW]; exact mul_ne_zero (pow_ne_zero 7 X_ne_zero) hH_ne
  have hH_deg : H.natDegree ≤ F₀.natDegree := by
    dsimp only [H]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
    by_cases hFd0 : F₀.derivative = 0
    · simp [hFd0]
    · have hF0_pos : 1 ≤ F₀.natDegree := by
        by_contra h0
        have hFC : F₀ = C (F₀.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
        exact hFd0 (by rw [hFC, derivative_C])
      have hCX_deg : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      have hFd_deg := natDegree_derivative_le F₀
      calc (C c * X * F₀.derivative).natDegree
          ≤ (C c * X).natDegree + F₀.derivative.natDegree := natDegree_mul_le
        _ ≤ 1 + (F₀.natDegree - 1) := Nat.add_le_add hCX_deg hFd_deg
        _ = F₀.natDegree := by omega
  have hW_deg : (F₀.derivative * G₀ - F₀ * G₀.derivative).natDegree ≤ 7 + F₀.natDegree := by
    rw [hW]; exact natDegree_mul_le.trans (Nat.add_le_add (by simp) hH_deg)
  exact ⟨hW, hW_ne, hW_deg⟩

/-- Over any 11-element field `F`, `s_8^{(n)}` is not irreplaceable for any `n : ℕ`. -/
theorem subsec_p11_not_isIrreplaceable_8_all (F : Type*) [Field F] [Finite F]
    (hcard : Nat.card F = 11) (n : ℕ) : ¬ IsIrreplaceable F n 8 := by
  have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro hirrF
  have hirr : IsIrreplaceable (ZMod 11) n 8 :=
    (isIrreplaceable_of_ringEquiv (ringEquivZModOfNatCard F (by decide) hcard)).mpr hirrF
  obtain ⟨_, _, O, P, heq, hne⟩ := isIrreplaceable_iff_exists_genPoly.mp hirr
  let F₀ : (ZMod 11)[X] := genPoly O
  let G₀ : (ZMod 11)[X] := genPoly P
  have hcoeff_all : ∀ j : ℕ, j ≠ 8 → F₀.coeff j = G₀.coeff j := fun j hj8 ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [genPoly_coeff_zero, genPoly_coeff_zero]
    · by_cases hjn : j ≤ n
      · exact heq j ⟨hj1, hjn⟩ hj8
      · have hlt : n < j := Nat.lt_of_not_ge hjn
        rw [coeff_eq_zero_of_natDegree_lt ((natDegree_genPoly_le O).trans_lt hlt),
          coeff_eq_zero_of_natDegree_lt ((natDegree_genPoly_le P).trans_lt hlt)]
  let c : ZMod 11 := F₀.coeff 8 - G₀.coeff 8
  have hc : c ≠ 0 := sub_ne_zero.mpr hne
  have hdiff : F₀ - G₀ = C c * X ^ 8 := by
    ext i
    rw [coeff_sub, coeff_C_mul_X_pow]
    by_cases hi : i = 8
    · subst hi; simp [c]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hcoeff_all i hi, sub_self]
  let R : (ZMod 11)ˣ → ℕ := fun a ↦ min (O.count a) (P.count a)
  let D : (ZMod 11)[X] := genPolyFn R
  have hD_dvd_F0 : D ∣ F₀ := ⟨genPolyFn fun a ↦ O.count a - R a, by
    change genPoly O = genPolyFn R * genPolyFn fun a ↦ O.count a - R a
    rw [genPoly_def, genPolyFn_fintype, genPolyFn_fintype, genPolyFn_fintype,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [← pow_add, Nat.add_sub_of_le (min_le_left _ _)]⟩
  have hD_dvd_G0 : D ∣ G₀ := ⟨genPolyFn fun a ↦ P.count a - R a, by
    change genPoly P = genPolyFn R * genPolyFn fun a ↦ P.count a - R a
    rw [genPoly_def, genPolyFn_fintype, genPolyFn_fintype, genPolyFn_fintype,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [← pow_add, Nat.add_sub_of_le (min_le_right _ _)]⟩
  have hcop_XD : IsCoprime D (X ^ 8) :=
    ((isCoprime_X_of_coeff_zero_eq_one (genPolyFn_coeff_zero R)).pow_left (m := 8)).symm
  have hD_dvd_Cc : D ∣ C c := hcop_XD.dvd_of_dvd_mul_right (hdiff ▸ dvd_sub hD_dvd_F0 hD_dvd_G0)
  have hR_zero : ∀ a : (ZMod 11)ˣ, R a = 0 := fun a ↦ by
    have hle := natDegree_le_of_dvd hD_dvd_Cc (C_ne_zero.mpr hc)
    rw [natDegree_C] at hle
    change (genPolyFn R).natDegree ≤ 0 at hle
    have hsum0 : ∑ x : (ZMod 11)ˣ, R x = 0 := by
      rw [← genPolyFn_natDegree R]; omega
    exact (Finset.sum_eq_zero_iff.mp hsum0) a (Finset.mem_univ a)
  let S : Finset (ZMod 11)ˣ := Finset.univ.filter fun a ↦ O.count a ≠ 0
  let T : Finset (ZMod 11)ˣ := Finset.univ.filter fun a ↦ P.count a ≠ 0
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun a haS haT ↦ by
    rw [Finset.mem_filter] at haS haT
    have hRa := hR_zero a
    dsimp only [R] at hRa; omega
  have hcard_ST : S.card + T.card ≤ 10 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (ZMod.card_units 11)
  have hW_F := wronskian_factor_and_deg h11 (genPoly_coeff_zero O) hc hdiff
  have hW_G := wronskian_factor_and_deg h11 (genPoly_coeff_zero P) (neg_ne_zero.mpr hc)
    (show G₀ - F₀ = C (-c) * X ^ 8 by rw [map_neg, neg_mul, ← hdiff]; ring)
  let W : (ZMod 11)[X] := F₀.derivative * G₀ - F₀ * G₀.derivative
  have hW_deg_F : W.natDegree ≤ 7 + F₀.natDegree := hW_F.2.2
  have hW_deg_G : W.natDegree ≤ 7 + G₀.natDegree := by
    have hneg : G₀.derivative * F₀ - G₀ * F₀.derivative = -W := by dsimp only [W]; ring
    have hd := hW_G.2.2
    rwa [hneg, natDegree_neg] at hd
  let e : (ZMod 11)ˣ → ℕ := fun a ↦
    if a ∈ S then O.count a - 1 else if a ∈ T then P.count a - 1 else 0
  let U : Finset (ZMod 11)ˣ := S ∪ T
  have he_dvd_W : ∀ a ∈ U, (1 + C (a : ZMod 11) * X) ^ e a ∣ W := fun a haU ↦ by
    rcases Finset.mem_union.mp haU with haS | haT
    · rw [show e a = O.count a - 1 by simp [e, haS]]
      obtain ⟨hd1, hd2⟩ := pow_one_add_dvd_genPoly_and_deriv O a
      exact dvd_sub (dvd_mul_of_dvd_left hd2 G₀) (dvd_mul_of_dvd_left hd1 G₀.derivative)
    · have haS_not : a ∉ S := Finset.disjoint_right.mp hdisj haT
      rw [show e a = P.count a - 1 by simp [e, haS_not, haT]]
      obtain ⟨hd1, hd2⟩ := pow_one_add_dvd_genPoly_and_deriv P a
      exact dvd_sub (dvd_mul_of_dvd_right hd1 F₀.derivative) (dvd_mul_of_dvd_right hd2 F₀)
  have hprodU_dvd_W : (∏ a ∈ U, (1 + C (a : ZMod 11) * X) ^ e a) ∣ W :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ (isCoprime_one_add_C_mul_X hab).pow) he_dvd_W
  have hcop_XU : IsCoprime (X ^ 7) (∏ a ∈ U, (1 + C (a : ZMod 11) * X) ^ e a) :=
    IsCoprime.prod_right fun a _ ↦ (isCoprime_X_of_coeff_zero_eq_one (by simp)).pow
  have hdeg_le_W := natDegree_le_of_dvd
    (hcop_XU.mul_dvd ⟨_, hW_F.1⟩ hprodU_dvd_W) hW_F.2.1
  have hfactor_ne : ∀ a : (ZMod 11)ˣ, (1 + C (a : ZMod 11) * X) ^ e a ≠ 0 := fun a h0 ↦ by
    have hc0 := congrArg (fun p : (ZMod 11)[X] ↦ p.coeff 0) h0
    simp [coeff_zero_eq_eval_zero] at hc0
  have hprod_ne : (∏ a ∈ U, (1 + C (a : ZMod 11) * X) ^ e a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ hfactor_ne a
  have hdeg_full :
      (X ^ 7 * ∏ a ∈ U, (1 + C (a : ZMod 11) * X) ^ e a).natDegree = 7 + ∑ a ∈ U, e a := by
    rw [natDegree_mul (pow_ne_zero 7 X_ne_zero) hprod_ne, natDegree_X_pow,
      natDegree_prod U _ fun a _ ↦ hfactor_ne a]
    exact congrArg (7 + ·) (Finset.sum_congr rfl fun a _ ↦ by
      rw [natDegree_pow, one_add_C_mul_X_natDegree, mul_one])
  have hsum_F : ∑ a ∈ S, O.count a = F₀.natDegree := by
    change ∑ a ∈ S, O.count a = (genPoly O).natDegree
    rw [genPoly_def, genPolyFn_natDegree]
    exact Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ by simpa [S] using haS
  have hsum_G : ∑ a ∈ T, P.count a = G₀.natDegree := by
    change ∑ a ∈ T, P.count a = (genPoly P).natDegree
    rw [genPoly_def, genPolyFn_natDegree]
    exact Finset.sum_subset (Finset.subset_univ T) fun a _ haT ↦ by simpa [T] using haT
  have hS_le_F : S.card ≤ F₀.natDegree := by
    rw [← hsum_F, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a haS ↦ by have := (Finset.mem_filter.mp haS).2; omega
  have hT_le_G : T.card ≤ G₀.natDegree := by
    rw [← hsum_G, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a haT ↦ by have := (Finset.mem_filter.mp haT).2; omega
  have hsum_U : ∑ a ∈ U, e a = (F₀.natDegree - S.card) + (G₀.natDegree - T.card) := by
    rw [show U = S ∪ T from rfl, Finset.sum_union hdisj]
    have hs1 : ∑ a ∈ S, e a = F₀.natDegree - S.card := by
      have hadd : (∑ a ∈ S, e a) + S.card = ∑ a ∈ S, O.count a := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a haS ↦ by
          have := (Finset.mem_filter.mp haS).2; simp only [e, haS, ↓reduceIte]; omega
      omega
    have ht1 : ∑ a ∈ T, e a = G₀.natDegree - T.card := by
      have hadd : (∑ a ∈ T, e a) + T.card = ∑ a ∈ T, P.count a := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a haT ↦ by
          have haS_not : a ∉ S := Finset.disjoint_right.mp hdisj haT
          have := (Finset.mem_filter.mp haT).2; simp only [e, haS_not, ↓reduceIte, haT]; omega
      omega
    rw [hs1, ht1]
  have h_bound : 7 + (F₀.natDegree - S.card) + (G₀.natDegree - T.card) ≤ W.natDegree := by
    rw [add_assoc, ← hsum_U, ← hdeg_full]
    exact hdeg_le_W
  have hO10 : ∑ a : (ZMod 11)ˣ, O.count a ≤ 10 := by
    have h1 : F₀.natDegree ≤ S.card + T.card := by omega
    rw [← genPolyFn_natDegree O.count, ← genPoly_def]
    exact h1.trans hcard_ST
  have hP10 : ∑ a : (ZMod 11)ˣ, P.count a ≤ 10 := by
    have h1 : G₀.natDegree ≤ S.card + T.card := by omega
    rw [← genPolyFn_natDegree P.count, ← genPoly_def]
    exact h1.trans hcard_ST
  let O₁ : OrbitWeight (ZMod 11) 10 := ⟨O.count, by convert hO10⟩
  let P₁ : OrbitWeight (ZMod 11) 10 := ⟨P.count, by convert hP10⟩
  have heq₁ : ∀ j ∈ ({1, 2, 3, 4, 5, 6, 7, 10} : Set ℕ), orbitEsymm O₁ j = orbitEsymm P₁ j :=
    fun j hj ↦ by
      rw [← coeff_genPoly O₁ j, ← coeff_genPoly P₁ j]
      have hgj : j ≠ 8 := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj; omega
      change (genPolyFn O₁.count).coeff j = (genPolyFn P₁.count).coeff j
      exact hcoeff_all j hgj
  have hcount_eq : O.count = P.count := congrArg (fun W : OrbitWeight (ZMod 11) 10 ↦ W.count)
    (p11_n10_orbit_eq_of_esymm h11 O₁ P₁ heq₁)
  have hFG : F₀ = G₀ := by dsimp only [F₀, G₀]; rw [genPoly_def, genPoly_def, hcount_eq]
  exact hne (congrArg (fun p : (ZMod 11)[X] ↦ p.coeff 8) hFG)

/-- Specialization of `subsec_p11_not_isIrreplaceable_8_all` to `n ∈ {8, 9, 10, 11, 12, 13}`. -/
theorem subsec_p11_not_isIrreplaceable_8_range (F : Type*) [Field F] [Finite F]
    (hcard : Nat.card F = 11) {n : ℕ} (hn : n ∈ ({8, 9, 10, 11, 12, 13} : Set ℕ)) :
    ¬ IsIrreplaceable F n 8 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact subsec_p11_not_isIrreplaceable_8_all F hcard _

/-- Over any 11-element field `F`, `s_9^{(n)}` is not irreplaceable for `n ∈ {9, 10}`. -/
theorem subsec_p11_not_isIrreplaceable_9_all (F : Type*) [Field F] [Finite F]
    (hcard : Nat.card F = 11) {n : ℕ} (hn : n ∈ ({9, 10} : Set ℕ)) :
    ¬ IsIrreplaceable F n 9 := by
  intro hirr
  have hle : n ≤ 10 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn; omega
  have hirr10 : IsIrreplaceable F 10 9 := cor_overfield (K := F) hirr hle
  rw [isIrreplaceable_def] at hirr10
  have hmem := hirr10.2.2 {1, 2, 3, 4, 5, 6, 7, 10} (fun m hm ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    simp only [Set.mem_Icc]; omega) (subsec_p11_n10_separating F hcard)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-- Over any 11-element field `F`, `s_9^{(9)}` is not irreplaceable. -/
theorem subsec_p11_not_isIrreplaceable_9_9 (F : Type*) [Field F] [Finite F]
    (hcard : Nat.card F = 11) : ¬ IsIrreplaceable F 9 9 :=
  subsec_p11_not_isIrreplaceable_9_all F hcard (by simp)

/-- Over any 11-element field `F`, `s_9^{(10)}` is not irreplaceable. -/
theorem subsec_p11_not_isIrreplaceable_10_9 (F : Type*) [Field F] [Finite F]
    (hcard : Nat.card F = 11) : ¬ IsIrreplaceable F 10 9 :=
  subsec_p11_not_isIrreplaceable_9_all F hcard (by simp)

end PElevenEightAndNine

end Papers.arxiv_2211_08124
