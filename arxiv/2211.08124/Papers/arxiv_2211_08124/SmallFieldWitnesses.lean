module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Domokos, Botond Miklósi, "Symmetric
   polynomials over finite fields", arXiv:2211.08124, https://arxiv.org/abs/2211.08124v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08124.Defs
public import Papers.arxiv_2211_08124.Minimality
public import PaperLib.RingTheory.Invariant.SeparatingSet

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases

/-!
# Concrete Irreplaceability Witnesses, Power-Sum Reduction, and `q = 7` Separation

This module formalizes Subsection 4.1 (`subsec:some irreplaceables`), Subsection 4.4
(`subsec:p=7`), and the `q = 3, n = 9` illustration from Subsection 4.7 of Domokos and Miklósi,
*Symmetric polynomials over finite fields* (`arXiv:2211.08124v1`), together with field-isomorphism
transport and the power-sum / Reed–Solomon reduction infrastructure used for both `q = 7` and
`q = 11`:

* `isIrreplaceable_iff_forall_subset`: equivalence between `IsIrreplaceable` and membership in
  every separating subset of `Set.range (MvPolynomial.esymm (Fin n) F)`.
* `isSymmSeparating_esymm_of_ringEquiv`, `isIrreplaceable_of_ringEquiv`,
  `ringEquivZModOfNatCard`, `isIrreplaceable_of_natCard_eq`: field-isomorphism invariance of
  elementary symmetric separation and irreplaceability, and identification of prime-order finite
  fields with `ZMod p`.
* Concrete witness tables from Subsection 4.1 (`subsec:some irreplaceables`) for finite fields
  of cardinalities `3`, `5`, `7`, and `11`.
* `powSum_eq_of_coeff_genPoly_eq` and `reedSolomon_eval_eq_sum_of_powSum`: logarithmic-derivative
  passage from matching elementary symmetric polynomials to power sums and polynomial interpolation
  over `(ZMod p)ˣ`.
* `canPartitionWithin`, `zmodEvalVals`, `noPartition`, `noPartition_sound`: sound finite-field
  residue partition certificate for differences of `OrbitWeight` counts over `(ZMod p)ˣ`.
* `subsec_p7_separating`, `subsec_p7_not_isIrreplaceable`: `{s_1^{(5)}, ..., s_4^{(5)}}` is
  separating in `F[x_1, ..., x_5]^{S_5}` for any 7-element field `F`, so `s_5^{(5)}` is not
  irreplaceable over `F`.
* `sepEsymmIndices_zmod_three_nine`, `example_q3_n9`: `[9]_3 = {1, 2, 3, 6, 9}`,
  `minSeparatingCard (ZMod 3) 9 = 4`, and `(sepEsymmIndices (ZMod 3) 9).ncard = 5`.

## Source correspondence

* `main.tex` (`arXiv:2211.08124v1`):
  * Definition `def:irreplaceable`: `isIrreplaceable_iff_forall_subset`.
  * Subsection 4.1 (`subsec:some irreplaceables`): `isIrreplaceable_three_*`,
    `isIrreplaceable_five_*`, `isIrreplaceable_seven_*`, `isIrreplaceable_eleven_*`.
  * Subsection 4.4 (`subsec:p=7`): `subsec_p7_separating`, `subsec_p7_not_isIrreplaceable`.
  * Subsection 4.7 (`q = 3, n = 9`): `sepEsymmIndices_zmod_three_nine`, `example_q3_n9`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08124

section TransferAndEquivalence

/-- Equivalence between `IsIrreplaceable F n k` and membership of `MvPolynomial.esymm (Fin n) F k`
in every symmetric separating set contained in `Set.range (MvPolynomial.esymm (Fin n) F)`. -/
theorem isIrreplaceable_iff_forall_subset (F : Type*) [Field F] (n k : ℕ) :
    IsIrreplaceable F n k ↔
      1 ≤ k ∧ k ≤ n ∧
        ∀ T : Set (MvPolynomial (Fin n) F),
          T ⊆ Set.range (MvPolynomial.esymm (Fin n) F) →
          MvPolynomial.IsSymmSeparating (Fin n) F T →
          MvPolynomial.esymm (Fin n) F k ∈ T := by
  rw [isIrreplaceable_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hkn ↦ ⟨fun h T hTsub hTsep ↦ ?_,
      fun h A hA hsep ↦ ?_⟩
  · let A : Set ℕ := {m ∈ Set.Icc 1 n | MvPolynomial.esymm (Fin n) F m ∈ T}
    have hA_sep : MvPolynomial.IsSymmSeparating (Fin n) F
        ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A) := by
      refine MvPolynomial.isSymmSeparating_iff.mpr ⟨?_, fun v w heq ↦ ?_⟩
      · rintro _ ⟨m, _, rfl⟩
        exact MvPolynomial.esymm_isSymmetric (Fin n) F m
      · refine (MvPolynomial.isSymmSeparating_iff.mp hTsep).2 v w fun f hfT ↦ ?_
        obtain ⟨m, rfl⟩ := hTsub hfT
        by_cases hm : m ∈ Set.Icc 1 n
        · exact heq _ ⟨m, ⟨hm, hfT⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          · have hlt : n < m := by simp only [Set.mem_Icc] at hm; omega
            rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,
              MvPolynomial.aeval_esymm_eq_multiset_esymm,
              Multiset.esymm_of_card_lt (by simpa [Finset.card_def] using hlt),
              Multiset.esymm_of_card_lt (by simpa [Finset.card_def] using hlt)]
    have hkA : k ∈ A := h A (fun _ hm ↦ hm.1) hA_sep
    exact hkA.2
  · have hsub : ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A) ⊆
        Set.range (MvPolynomial.esymm (Fin n) F) := by
      rintro _ ⟨m, _, rfl⟩
      exact ⟨m, rfl⟩
    obtain ⟨m, hmA, hmeq⟩ := h _ hsub hsep
    have hmIcc : m ∈ Set.Icc 0 n := ⟨Nat.zero_le m, (hA hmA).2⟩
    have hkIcc : k ∈ Set.Icc 0 n := ⟨Nat.zero_le k, hkn⟩
    exact esymm_injOn_Icc (R := F) n hmIcc hkIcc hmeq ▸ hmA

private lemma aeval_esymm_ringEquiv {F K : Type*} [CommRing F] [CommRing K]
    (e : F ≃+* K) (n m : ℕ) (v : Fin n → F) :
    MvPolynomial.aeval (e ∘ v) (MvPolynomial.esymm (Fin n) K m) =
      e (MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F m)) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    ← Multiset.map_map, Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map,
    map_multiset_sum, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun s _ ↦ ?_)
  simp [Function.comp_apply, map_multiset_prod]

/-- Transport of elementary-symmetric separation along a ring isomorphism `e : F ≃+* K`. -/
theorem isSymmSeparating_esymm_of_ringEquiv {F K : Type*} [CommRing F] [CommRing K]
    (e : F ≃+* K) {n : ℕ} {A : Set ℕ}
    (hsep : MvPolynomial.IsSymmSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A)) :
    MvPolynomial.IsSymmSeparating (Fin n) K
      ((fun m ↦ MvPolynomial.esymm (Fin n) K m) '' A) := by
  refine MvPolynomial.isSymmSeparating_iff.mpr ⟨?_, fun v w heq ↦ ?_⟩
  · rintro _ ⟨m, _, rfl⟩
    exact MvPolynomial.esymm_isSymmetric (Fin n) K m
  · have heqF : ∀ f ∈ (fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A,
        MvPolynomial.aeval (e.symm ∘ v) f = MvPolynomial.aeval (e.symm ∘ w) f := by
      rintro _ ⟨m, hmA, rfl⟩
      apply e.injective
      rw [← aeval_esymm_ringEquiv e n m, ← aeval_esymm_ringEquiv e n m]
      have hev : (e ∘ e.symm ∘ v) = v := by ext i; simp
      have hew : (e ∘ e.symm ∘ w) = w := by ext i; simp
      rw [hev, hew]
      exact heq _ ⟨m, hmA, rfl⟩
    obtain ⟨π, hπ⟩ := (MvPolynomial.isSymmSeparating_iff.mp hsep).2 (e.symm ∘ v) (e.symm ∘ w) heqF
    refine ⟨π, funext fun i ↦ ?_⟩
    have hi := congrArg e (congrFun hπ i)
    simpa using hi

/-- Transport of `IsIrreplaceable` along a field isomorphism `e : F ≃+* K`. -/
theorem isIrreplaceable_of_ringEquiv {F K : Type*} [Field F] [Field K] (e : F ≃+* K)
    {n k : ℕ} : IsIrreplaceable F n k ↔ IsIrreplaceable K n k := by
  rw [isIrreplaceable_def, isIrreplaceable_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h A hA hsepK ↦ ?_,
      fun h A hA hsepF ↦ ?_⟩
  · exact h A hA (isSymmSeparating_esymm_of_ringEquiv e.symm hsepK)
  · exact h A hA (isSymmSeparating_esymm_of_ringEquiv e hsepF)

/-- Canonical ring isomorphism `ZMod p ≃+* F` for any finite field `F` of prime cardinality
`Nat.card F = p`. -/
noncomputable def ringEquivZModOfNatCard (F : Type*) [Field F] [Finite F] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card F = p) : ZMod p ≃+* F := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_char : cardPrime F = p := by
    have hdvd : cardPrime F ∣ p := hcard ▸ cardPrime_dvd_natCard F
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (one_lt_cardPrime F).ne'
  have hchar : CharP F p := hp_char ▸ charP_cardPrime F
  let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hinj : Function.Injective φ := φ.injective
  have hbij : Function.Bijective φ := by
    have _ := Fintype.ofFinite F
    have hcard_eq : Fintype.card (ZMod p) = Fintype.card F := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, hcard]
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩
  exact RingEquiv.ofBijective φ hbij

/-- Transport `IsIrreplaceable` from `ZMod p` to any finite field `F` of prime cardinality
`Nat.card F = p`. -/
theorem isIrreplaceable_of_natCard_eq {F : Type*} [Field F] [Finite F] {p n k : ℕ}
    [Fact p.Prime] (hcard : Nat.card F = p) (hirr : IsIrreplaceable (ZMod p) n k) :
    IsIrreplaceable F n k :=
  (isIrreplaceable_of_ringEquiv (ringEquivZModOfNatCard F Fact.out hcard)).mp hirr

end TransferAndEquivalence

section ConcreteTables

private def polyMulOneAdd {R : Type*} [CommRing R] (a : R) (cs : List R) : List R :=
  List.zipWith (· + ·) (cs ++ [0]) (0 :: cs.map (a * ·))

private lemma getD_polyMulOneAdd {R : Type*} [CommRing R] (a : R) (cs : List R) (j : ℕ) :
    (polyMulOneAdd a cs).getD j 0 =
      cs.getD j 0 + if j = 0 then 0 else a * cs.getD (j - 1) 0 := by
  have hlen : (polyMulOneAdd a cs).length = cs.length + 1 := by
    simp [polyMulOneAdd]
  by_cases hj : j < cs.length + 1
  · have hj_len : j < (polyMulOneAdd a cs).length := hlen ▸ hj
    rw [List.getD_eq_getElem _ _ hj_len]
    dsimp only [polyMulOneAdd] at hj_len ⊢
    rw [List.getElem_zipWith]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, ↓reduceIte, add_zero]
      cases cs <;> simp
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        List.getElem_cons_succ, List.getElem_map, Nat.add_sub_cancel]
      have hjl : j < cs.length := Nat.lt_of_succ_lt_succ hj
      by_cases hjl' : j + 1 < cs.length
      · rw [List.getElem_append_left hjl', List.getD_eq_getElem _ _ hjl',
          List.getD_eq_getElem _ _ hjl]
      · have hjeq : j + 1 = cs.length := by omega
        rw [List.getD_eq_default _ _ (le_of_eq hjeq.symm), List.getD_eq_getElem _ _ hjl]
        simp [hjeq]
  · have hle : cs.length + 1 ≤ j := Nat.le_of_not_lt hj
    rw [List.getD_eq_default _ _ (hlen ▸ hle)]
    have hj0 : j ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega), mul_zero, add_zero]

private def esymmCoeffs {R : Type*} [CommRing R] : List R → List R
  | [] => [1]
  | a :: L => polyMulOneAdd a (esymmCoeffs L)

private lemma multiset_esymm_cons' {R : Type*} [CommRing R] (a : R) (s : Multiset R) (j : ℕ) :
    (a ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + a * s.esymm j := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def]
  simp only [Multiset.prod_cons, Multiset.sum_map_mul_left]
  rfl

private lemma esymmCoeffs_getD {R : Type*} [CommRing R] (L : List R) (j : ℕ) :
    (esymmCoeffs L).getD j 0 = (L : Multiset R).esymm j := by
  induction L generalizing j with
  | nil =>
    cases j with
    | zero => simp [esymmCoeffs, Multiset.esymm_zero]
    | succ j =>
      simp only [esymmCoeffs, List.getD_cons_succ, List.getD_nil]
      exact (Multiset.esymm_of_card_lt (by simp)).symm
  | @cons a L ih =>
    rw [esymmCoeffs, getD_polyMulOneAdd, ← Multiset.cons_coe]
    cases j with
    | zero =>
      simp only [↓reduceIte, add_zero]
      rw [ih 0, Multiset.esymm_zero, Multiset.esymm_zero]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (j + 1), ih j, multiset_esymm_cons']

private def checkWitnessList (p n k : ℕ) (v w : List (ZMod p)) : Bool :=
  v.length == n && w.length == n && 1 ≤ k && k ≤ n &&
    let cv := esymmCoeffs v
    let cw := esymmCoeffs w
    (List.range' 1 n).all (fun j ↦
      if j == k then cv.getD j 0 != cw.getD j 0 else cv.getD j 0 == cw.getD j 0)

private lemma isIrreplaceable_of_checkWitnessList {p n k : ℕ} [Fact p.Prime]
    {v w : List (ZMod p)} (h : checkWitnessList p n k v w = true) :
    IsIrreplaceable (ZMod p) n k := by
  simp only [checkWitnessList, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range'] at h
  obtain ⟨⟨⟨⟨hvlen, hwlen⟩, hk1⟩, hkn⟩, hcheck⟩ := h
  let vf : Fin n → ZMod p := fun i ↦ v[i.1]'(hvlen ▸ i.2)
  let wf : Fin n → ZMod p := fun i ↦ w[i.1]'(hwlen ▸ i.2)
  have hmap_v : Finset.univ.val.map vf = (v : Multiset (ZMod p)) := by
    rw [Finset.val_univ_fin, Multiset.map_coe, Multiset.coe_eq_coe]
    refine List.Perm.of_eq (List.ext_getElem (by simp [hvlen]) fun i hi1 hi2 ↦ ?_)
    simp [vf, List.getElem_finRange]
  have hmap_w : Finset.univ.val.map wf = (w : Multiset (ZMod p)) := by
    rw [Finset.val_univ_fin, Multiset.map_coe, Multiset.coe_eq_coe]
    refine List.Perm.of_eq (List.ext_getElem (by simp [hwlen]) fun i hi1 hi2 ↦ ?_)
    simp [wf, List.getElem_finRange]
  refine (lemma_characterization hk1 hkn).mpr ⟨vf, wf, fun j hj hjk ↦ ?_, ?_⟩
  · have hchk := hcheck j ⟨j - 1, by have := hj.1; have := hj.2; omega, by
        have := hj.1; omega⟩
    simp only [beq_iff_eq, hjk, ↓reduceIte] at hchk
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      hmap_v, hmap_w, ← esymmCoeffs_getD, ← esymmCoeffs_getD]
    exact hchk
  · have hchk := hcheck k ⟨k - 1, by omega, by omega⟩
    simp only [↓reduceIte, bne_iff_ne, ne_eq] at hchk
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      hmap_v, hmap_w, ← esymmCoeffs_getD, ← esymmCoeffs_getD]
    exact hchk

private lemma isIrreplaceable_of_checkWitnessList_natCard {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hcard : Nat.card F = p) {v w : List (ZMod p)}
    (h : checkWitnessList p n k v w = true) : IsIrreplaceable F n k := by
  have : Fact p.Prime := ⟨hp⟩
  exact isIrreplaceable_of_natCard_eq hcard (isIrreplaceable_of_checkWitnessList h)

/-- `s_1^{(1)}` is irreplaceable over any finite field `F` with `Nat.card F = 3`. -/
theorem isIrreplaceable_three_1_1 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 3) :
    IsIrreplaceable F 1 1 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard (v := [1]) (w := [0]) (by decide)

/-- `s_2^{(2)}` is irreplaceable over any finite field `F` with `Nat.card F = 3`. -/
theorem isIrreplaceable_three_2_2 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 3) :
    IsIrreplaceable F 2 2 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 2]) (w := [0, 0]) (by decide)

/-- `s_1^{(1)}` is irreplaceable over any finite field `F` with `Nat.card F = 5`. -/
theorem isIrreplaceable_five_1_1 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 5) :
    IsIrreplaceable F 1 1 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard (v := [1]) (w := [0]) (by decide)

/-- `s_2^{(2)}` is irreplaceable over any finite field `F` with `Nat.card F = 5`. -/
theorem isIrreplaceable_five_2_2 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 5) :
    IsIrreplaceable F 2 2 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 4]) (w := [0, 0]) (by decide)

/-- `s_3^{(3)}` is irreplaceable over any finite field `F` with `Nat.card F = 5`. -/
theorem isIrreplaceable_five_3_3 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 5) :
    IsIrreplaceable F 3 3 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 4, 4]) (w := [2, 2, 0]) (by decide)

/-- `s_4^{(4)}` is irreplaceable over any finite field `F` with `Nat.card F = 5`. -/
theorem isIrreplaceable_five_4_4 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 5) :
    IsIrreplaceable F 4 4 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 2, 3, 4]) (w := [0, 0, 0, 0]) (by decide)

/-- `s_1^{(1)}` is irreplaceable over any finite field `F` with `Nat.card F = 7`. -/
theorem isIrreplaceable_seven_1_1 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 7) :
    IsIrreplaceable F 1 1 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard (v := [1]) (w := [0]) (by decide)

/-- `s_2^{(2)}` is irreplaceable over any finite field `F` with `Nat.card F = 7`. -/
theorem isIrreplaceable_seven_2_2 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 7) :
    IsIrreplaceable F 2 2 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 6]) (w := [0, 0]) (by decide)

/-- `s_3^{(3)}` is irreplaceable over any finite field `F` with `Nat.card F = 7`. -/
theorem isIrreplaceable_seven_3_3 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 7) :
    IsIrreplaceable F 3 3 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 2, 4]) (w := [0, 0, 0]) (by decide)

/-- `s_4^{(4)}` is irreplaceable over any finite field `F` with `Nat.card F = 7`. -/
theorem isIrreplaceable_seven_4_4 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 7) :
    IsIrreplaceable F 4 4 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 1, 6, 6]) (w := [3, 4, 0, 0]) (by decide)

/-- `s_6^{(6)}` is irreplaceable over any finite field `F` with `Nat.card F = 7`. -/
theorem isIrreplaceable_seven_6_6 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 7) :
    IsIrreplaceable F 6 6 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 2, 3, 4, 5, 6]) (w := [0, 0, 0, 0, 0, 0]) (by decide)

/-- `s_5^{(6)}` is irreplaceable over any finite field `F` with `Nat.card F = 7`. -/
theorem isIrreplaceable_seven_6_5 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 7) :
    IsIrreplaceable F 6 5 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [2, 2, 2, 3, 6, 6]) (w := [1, 1, 4, 5, 5, 5]) (by decide)

/-- `s_1^{(1)}` is irreplaceable over any finite field `F` with `Nat.card F = 11`. -/
theorem isIrreplaceable_eleven_1_1 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 11) :
    IsIrreplaceable F 1 1 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard (v := [1]) (w := [0]) (by decide)

/-- `s_2^{(2)}` is irreplaceable over any finite field `F` with `Nat.card F = 11`. -/
theorem isIrreplaceable_eleven_2_2 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 11) :
    IsIrreplaceable F 2 2 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [5, 6]) (w := [0, 0]) (by decide)

/-- `s_3^{(3)}` is irreplaceable over any finite field `F` with `Nat.card F = 11`. -/
theorem isIrreplaceable_eleven_3_3 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 11) :
    IsIrreplaceable F 3 3 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [5, 7, 9]) (w := [10, 0, 0]) (by decide)

/-- `s_4^{(4)}` is irreplaceable over any finite field `F` with `Nat.card F = 11`. -/
theorem isIrreplaceable_eleven_4_4 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 11) :
    IsIrreplaceable F 4 4 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 2, 2, 5]) (w := [10, 0, 0, 0]) (by decide)

/-- `s_5^{(5)}` is irreplaceable over any finite field `F` with `Nat.card F = 11`. -/
theorem isIrreplaceable_eleven_5_5 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 11) :
    IsIrreplaceable F 5 5 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 3, 9, 5, 4]) (w := [0, 0, 0, 0, 0]) (by decide)

/-- `s_6^{(6)}` is irreplaceable over any finite field `F` with `Nat.card F = 11`. -/
theorem isIrreplaceable_eleven_6_6 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 11) :
    IsIrreplaceable F 6 6 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 1, 3, 6, 8, 8]) (w := [9, 9, 10, 10, 0, 0]) (by decide)

/-- `s_7^{(8)}` is irreplaceable over any finite field `F` with `Nat.card F = 11`. -/
theorem isIrreplaceable_eleven_8_7 {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 11) :
    IsIrreplaceable F 8 7 :=
  isIrreplaceable_of_checkWitnessList_natCard (by decide) hcard
    (v := [1, 2, 2, 2, 2, 4, 4, 5]) (w := [6, 7, 7, 9, 9, 9, 9, 10]) (by decide)

end ConcreteTables

section PowerSumAndReedSolomon

open PowerSeries

private lemma one_add_C_mul_X_mul_geom {F : Type*} [Field F] (a : F) :
    (1 + PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k ↦ (-a) ^ k) = 1 := by
  ext k
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), pow_succ']
    ring

private lemma inv_one_add_C_mul_X_coeff {F : Type*} [Field F] (a : F) (k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.C a * PowerSeries.X)⁻¹ : F⟦X⟧) = (-a) ^ k := by
  have h1 : (1 + PowerSeries.C a * PowerSeries.X : F⟦X⟧) *
      PowerSeries.mk (fun k ↦ (-a) ^ k) = 1 := one_add_C_mul_X_mul_geom a
  have hcc : PowerSeries.constantCoeff (1 + PowerSeries.C a * PowerSeries.X : F⟦X⟧) ≠ 0 := by
    simp
  have hinv : (1 + PowerSeries.C a * PowerSeries.X : F⟦X⟧)⁻¹ =
      PowerSeries.mk (fun k ↦ (-a) ^ k) := by
    have hmul := congrArg ((1 + PowerSeries.C a * PowerSeries.X : F⟦X⟧)⁻¹ * ·) h1
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hcc, one_mul, mul_one] at hmul
    exact hmul.symm
  rw [hinv, PowerSeries.coeff_mk]

private lemma derivative_coe_prod_one_add {F : Type*} [Field F] (s : Finset Fˣ)
    (c : Fˣ → ℕ) :
    PowerSeries.derivative
        ((∏ a ∈ s, (1 + Polynomial.C (a : F) * Polynomial.X) ^ c a : Polynomial F) : F⟦X⟧) =
      ((∏ a ∈ s, (1 + Polynomial.C (a : F) * Polynomial.X) ^ c a : Polynomial F) : F⟦X⟧) *
        ∑ a ∈ s, (c a : F) • (PowerSeries.C (a : F) *
          (1 + PowerSeries.C (a : F) * PowerSeries.X)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfac : ∀ b : Fˣ,
        PowerSeries.derivative
          (((1 + Polynomial.C (b : F) * Polynomial.X : Polynomial F) ^ c b : Polynomial F) :
            F⟦X⟧) =
          (((1 + Polynomial.C (b : F) * Polynomial.X : Polynomial F) ^ c b : Polynomial F) :
            F⟦X⟧) *
            ((c b : F) • (PowerSeries.C (b : F) *
              (1 + PowerSeries.C (b : F) * PowerSeries.X)⁻¹)) := fun b ↦ by
      rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, PowerSeries.derivative_pow, map_add,
        PowerSeries.derivative_one, zero_add, Derivation.leibniz, PowerSeries.derivative_C,
        PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
      cases hcb : c b with
      | zero => simp
      | succ k =>
        have hcc : PowerSeries.constantCoeff
            (1 + PowerSeries.C (b : F) * PowerSeries.X : F⟦X⟧) ≠ 0 := by simp
        have hk_coe : (k : F⟦X⟧) + 1 = PowerSeries.C ((k : F) + 1) := by
          simp only [map_add, map_natCast, map_one]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, PowerSeries.smul_eq_C_mul]
        rw [hk_coe]
        calc
          PowerSeries.C ((k : F) + 1) * (1 + PowerSeries.C (b : F) * PowerSeries.X) ^ k *
              PowerSeries.C (b : F) =
              PowerSeries.C ((k : F) + 1) * (1 + PowerSeries.C (b : F) * PowerSeries.X) ^ k *
                (1 + PowerSeries.C (b : F) * PowerSeries.X) *
                (1 + PowerSeries.C (b : F) * PowerSeries.X)⁻¹ * PowerSeries.C (b : F) := by
            rw [mul_assoc _ (1 + PowerSeries.C (b : F) * PowerSeries.X) _,
              PowerSeries.mul_inv_cancel _ hcc, mul_one]
          _ = (1 + PowerSeries.C (b : F) * PowerSeries.X) ^ (k + 1) *
                (PowerSeries.C ((k : F) + 1) * (PowerSeries.C (b : F) *
                  (1 + PowerSeries.C (b : F) * PowerSeries.X)⁻¹)) := by
            rw [pow_succ]; ring
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coe_mul, Derivation.leibniz,
      ih, hfac a, smul_eq_mul, smul_eq_mul]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X, mul_add]
    ring

/-- **Logarithmic-derivative power-sum lemma**: if `O, P : OrbitWeight F n` have matching
`genPoly` coefficients in degrees `1, ..., m`, then their weighted power sums
`∑ a : Fˣ, (O.count a : F) * (a : F) ^ k` and `∑ a : Fˣ, (P.count a : F) * (a : F) ^ k`
coincide for all `k ∈ Set.Icc 1 m`. -/
theorem powSum_eq_of_coeff_genPoly_eq {F : Type*} [Field F] [Finite F] [Fintype Fˣ]
    {n m : ℕ} (O P : OrbitWeight F n)
    (hcoeff : ∀ j ∈ Set.Icc 1 m, (genPoly O).coeff j = (genPoly P).coeff j) :
    ∀ k ∈ Set.Icc 1 m,
      ∑ a : Fˣ, (O.count a : F) * (a : F) ^ k =
        ∑ a : Fˣ, (P.count a : F) * (a : F) ^ k := by
  let GO : F⟦X⟧ := (genPoly O : F⟦X⟧)
  let GP : F⟦X⟧ := (genPoly P : F⟦X⟧)
  have hdiff_coeff : ∀ j ≤ m, (genPoly O - genPoly P).coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_sub]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [genPoly_coeff_zero, genPoly_coeff_zero, sub_self]
    · rw [hcoeff j ⟨hj1, hj⟩, sub_self]
  have hderiv_diff : ∀ j < m,
      ((genPoly O).derivative - (genPoly P).derivative).coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      ← sub_mul]
    have hc := hdiff_coeff (j + 1) hj
    rw [Polynomial.coeff_sub] at hc
    rw [hc, zero_mul]
  have hwronsk_poly : ∀ j < m,
      ((genPoly O).derivative * genPoly P - genPoly O * (genPoly P).derivative).coeff j = 0 :=
    fun j hj ↦ by
      have hsub : (genPoly O).derivative * genPoly P - genPoly O * (genPoly P).derivative =
          ((genPoly O).derivative - (genPoly P).derivative) * genPoly P -
            (genPoly O - genPoly P) * (genPoly P).derivative := by ring
      rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have h1 : ∑ x ∈ Finset.antidiagonal j,
          ((genPoly O).derivative - (genPoly P).derivative).coeff x.1 * (genPoly P).coeff x.2 =
          0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx1 : x.1 < m := lt_of_le_of_lt
          (by rw [← Finset.mem_antidiagonal.mp hx]; exact Nat.le_add_right _ _) hj
        rw [hderiv_diff x.1 hx1, zero_mul]
      have h2 : ∑ x ∈ Finset.antidiagonal j,
          (genPoly O - genPoly P).coeff x.1 * (genPoly P).derivative.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx1 : x.1 ≤ m := le_trans
          (by rw [← Finset.mem_antidiagonal.mp hx]; exact Nat.le_add_right _ _) hj.le
        rw [hdiff_coeff x.1 hx1, zero_mul]
      rw [h1, h2, sub_zero]
  let LO : F⟦X⟧ := ∑ a : Fˣ,
    (O.count a : F) • (PowerSeries.C (a : F) * (1 + PowerSeries.C (a : F) * PowerSeries.X)⁻¹)
  let LP : F⟦X⟧ := ∑ a : Fˣ,
    (P.count a : F) • (PowerSeries.C (a : F) * (1 + PowerSeries.C (a : F) * PowerSeries.X)⁻¹)
  have hGO_deriv : PowerSeries.derivative GO = GO * LO := by
    dsimp only [GO, LO]
    rw [genPoly_def, genPolyFn_fintype]
    exact derivative_coe_prod_one_add Finset.univ O.count
  have hGP_deriv : PowerSeries.derivative GP = GP * LP := by
    dsimp only [GP, LP]
    rw [genPoly_def, genPolyFn_fintype]
    exact derivative_coe_prod_one_add Finset.univ P.count
  have hwronsk_ps : ∀ j < m,
      PowerSeries.coeff j (PowerSeries.derivative GO * GP - GO * PowerSeries.derivative GP) = 0 :=
    fun j hj ↦ by
      dsimp only [GO, GP]
      rw [PowerSeries.derivative_coe, PowerSeries.derivative_coe,
        ← Polynomial.coe_mul, ← Polynomial.coe_mul, ← Polynomial.coe_sub, Polynomial.coeff_coe]
      exact hwronsk_poly j hj
  have hprod_ps : PowerSeries.derivative GO * GP - GO * PowerSeries.derivative GP =
      (GO * GP) * (LO - LP) := by
    rw [hGO_deriv, hGP_deriv]
    ring
  have hcc_GO : PowerSeries.constantCoeff GO ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [GO, Polynomial.coeff_coe]
  have hcc_GP : PowerSeries.constantCoeff GP ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [GP, Polynomial.coeff_coe]
  have hcc_prod : PowerSeries.constantCoeff (GO * GP) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hcc_GO hcc_GP
  have hL_eq : LO - LP = (GO * GP)⁻¹ * ((GO * GP) * (LO - LP)) := by
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hcc_prod, one_mul]
  intro k hk
  have hk_lt : k - 1 < m := by
    have := hk.1
    have := hk.2
    omega
  have hc_diff : PowerSeries.coeff (k - 1) (LO - LP) = 0 := by
    rw [hL_eq, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx2 : x.2 < m := lt_of_le_of_lt
      (by rw [← Finset.mem_antidiagonal.mp hx]; exact Nat.le_add_left _ _) hk_lt
    rw [← hprod_ps, hwronsk_ps x.2 hx2, mul_zero]
  have hc_eval : ∀ c : Fˣ → ℕ,
      PowerSeries.coeff (k - 1) (∑ a : Fˣ, (c a : F) • (PowerSeries.C (a : F) *
        (1 + PowerSeries.C (a : F) * PowerSeries.X)⁻¹)) =
      (-1 : F) ^ (k - 1) * ∑ a : Fˣ, (c a : F) * (a : F) ^ k := fun c ↦ by
    rw [map_sum]
    have hterm : ∀ a : Fˣ,
        PowerSeries.coeff (k - 1) ((c a : F) • (PowerSeries.C (a : F) *
          (1 + PowerSeries.C (a : F) * PowerSeries.X)⁻¹)) =
          (-1 : F) ^ (k - 1) * ((c a : F) * (a : F) ^ k) := fun a ↦ by
      rw [map_smul, PowerSeries.coeff_C_mul, inv_one_add_C_mul_X_coeff,
        smul_eq_mul, neg_pow]
      have hpow_a : (a : F) ^ k = (a : F) * (a : F) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk.1, pow_succ']
      rw [hpow_a]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum]
  rw [map_sub, hc_eval O.count, hc_eval P.count, ← mul_sub, mul_eq_zero] at hc_diff
  exact sub_eq_zero.mp (hc_diff.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

/-- **Reed–Solomon polynomial interpolation on `(ZMod p)ˣ`**: if `z : (ZMod p)ˣ → ZMod p` has
vanishing weighted power sums `∑ a, z a * a^k = 0` for `1 ≤ k ≤ m`, then `z` is
given by a polynomial of degree `< p - 1 - m`. -/
theorem reedSolomon_eval_eq_sum_of_powSum {p m : ℕ} [Fact p.Prime]
    (z : (ZMod p)ˣ → ZMod p)
    (hpow : ∀ k ∈ Set.Icc 1 m, ∑ a : (ZMod p)ˣ, z a * (a : ZMod p) ^ k = 0) :
    ∃ u : Fin (p - 1 - m) → ZMod p,
      ∀ a : (ZMod p)ˣ, z a = ∑ r : Fin (p - 1 - m), u r * (a : ZMod p) ^ (r : ℕ) := by
  let hp : p.Prime := Fact.out
  let d : ℕ := p - 1 - m
  let uFull : Fin (p - 1) → ZMod p :=
    fun r ↦ -∑ b : (ZMod p)ˣ, z b * (b : ZMod p) ^ (p - 1 - (r : ℕ))
  have hfull : ∀ a : (ZMod p)ˣ,
      z a = ∑ r : Fin (p - 1), uFull r * (a : ZMod p) ^ (r : ℕ) := fun a ↦ by
    dsimp only [uFull]
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single a]
    · have hterm : ∀ r : Fin (p - 1),
          z a * (a : ZMod p) ^ (p - 1 - (r : ℕ)) * (a : ZMod p) ^ (r : ℕ) = z a := fun r ↦ by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt r.isLt),
          ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one, mul_one]
      have hsum_1 : ∑ _r : Fin (p - 1), (1 : ZMod p) = -1 := by
        simp [Finset.sum_const, Finset.card_univ, Nat.cast_sub hp.pos]
      have hsum_eq :
          (∑ r : Fin (p - 1), z a * (a : ZMod p) ^ (p - 1 - (r : ℕ)) * (a : ZMod p) ^ (r : ℕ)) =
            ∑ _r : Fin (p - 1), z a :=
        Finset.sum_congr rfl fun r _ ↦ hterm r
      rw [hsum_eq]
      calc
        z a = -(-1 * z a) := by ring
        _ = -((∑ _r : Fin (p - 1), (1 : ZMod p)) * z a) := by rw [hsum_1]
        _ = -(∑ _r : Fin (p - 1), (1 : ZMod p) * z a) := by rw [Finset.sum_mul]
        _ = -(∑ _r : Fin (p - 1), z a) := by simp
    · intro b _ hba
      have hsum0 :
          (∑ r : Fin (p - 1), (b : ZMod p) ^ (p - 1 - (r : ℕ)) * (a : ZMod p) ^ (r : ℕ)) = 0 := by
        let q : (ZMod p)ˣ := b⁻¹ * a
        have hq_ne : q ≠ 1 := fun h1 ↦ by
          have hba' := congrArg (b * ·) h1
          simp only [q, ← mul_assoc, mul_inv_cancel, one_mul, mul_one] at hba'
          exact hba hba'.symm
        have hq_val_ne : (q : ZMod p) ≠ 1 := fun h1 ↦ hq_ne (Units.ext h1)
        have hpow_q : ∀ r : Fin (p - 1),
            (b : ZMod p) ^ (p - 1 - (r : ℕ)) * (a : ZMod p) ^ (r : ℕ) =
              (q : ZMod p) ^ (r : ℕ) := fun r ↦ by
          have hqb : (q : ZMod p) = (b : ZMod p)⁻¹ * (a : ZMod p) := by
            rw [Units.val_mul, Units.val_inv_eq_inv_val]
          have hbpow : (b : ZMod p) ^ (p - 1) = 1 := by
            rw [← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one]
          have hba_eq : (b : ZMod p) ^ (p - 1 - (r : ℕ)) * (a : ZMod p) ^ (r : ℕ) =
              (b : ZMod p) ^ (p - 1) * ((b : ZMod p)⁻¹ * (a : ZMod p)) ^ (r : ℕ) := by
            rw [mul_pow, inv_pow, ← mul_assoc]
            congr 1
            have hle : (r : ℕ) ≤ p - 1 := Nat.le_of_lt r.isLt
            calc
              (b : ZMod p) ^ (p - 1 - (r : ℕ)) =
                  (b : ZMod p) ^ (p - 1 - (r : ℕ)) *
                    ((b : ZMod p) ^ (r : ℕ) * ((b : ZMod p) ^ (r : ℕ))⁻¹) := by
                rw [mul_inv_cancel₀ (pow_ne_zero _ b.ne_zero), mul_one]
              _ = ((b : ZMod p) ^ (p - 1 - (r : ℕ)) * (b : ZMod p) ^ (r : ℕ)) *
                    ((b : ZMod p) ^ (r : ℕ))⁻¹ := by ring
              _ = (b : ZMod p) ^ (p - 1) * ((b : ZMod p) ^ (r : ℕ))⁻¹ := by
                rw [← pow_add, Nat.sub_add_cancel hle]
          rw [hba_eq, hbpow, one_mul, hqb]
        rw [Finset.sum_congr rfl fun r _ ↦ hpow_q r, Fin.sum_univ_eq_sum_range]
        have hgeom := mul_geom_sum (q : ZMod p) (p - 1)
        have hqpow : (q : ZMod p) ^ (p - 1) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one]
        rw [hqpow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hq_val_ne)
      have hfactor :
          (∑ r : Fin (p - 1), z b * (b : ZMod p) ^ (p - 1 - (r : ℕ)) *
              (a : ZMod p) ^ (r : ℕ)) =
            z b * ∑ r : Fin (p - 1),
              (b : ZMod p) ^ (p - 1 - (r : ℕ)) * (a : ZMod p) ^ (r : ℕ) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hfactor, hsum0, mul_zero, neg_zero]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have hu_zero : ∀ r : Fin (p - 1), d ≤ (r : ℕ) → uFull r = 0 := fun r hr ↦ by
    dsimp only [uFull]
    have hk1 : 1 ≤ p - 1 - (r : ℕ) := by omega
    have hkm : p - 1 - (r : ℕ) ≤ m := by omega
    rw [hpow (p - 1 - (r : ℕ)) ⟨hk1, hkm⟩, neg_zero]
  have hd_le : d ≤ p - 1 := by omega
  refine ⟨fun r ↦ uFull (Fin.castLE hd_le r), fun a ↦ ?_⟩
  rw [hfull a]
  let term : Fin (p - 1) → ZMod p := fun r ↦ uFull r * (a : ZMod p) ^ (r : ℕ)
  change ∑ r : Fin (p - 1), term r = ∑ r : Fin d, term (Fin.castLE hd_le r)
  have himg :
      (∑ r : Fin d, term (Fin.castLE hd_le r)) =
        ∑ r ∈ (Finset.univ : Finset (Fin d)).image (Fin.castLE hd_le), term r :=
    (Finset.sum_image fun x _ y _ hxy ↦ Fin.castLE_injective hd_le hxy).symm
  rw [himg]
  refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
  have hrd : d ≤ (r : ℕ) := by
    by_contra hlt
    exact hr (Finset.mem_image.mpr ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  dsimp only [term]
  rw [hu_zero r hrd, zero_mul]

end PowerSumAndReedSolomon

section PartitionCertificate

/-- Check whether a list `zs : List ℕ` (residues mod `p`) admits a per-entry assignment picking
`z ≤ o_i` or `p - z ≤ p_i` (skipping `0`) within budgets `maxO` and `maxP`. -/
@[expose] def canPartitionWithin (p maxO maxP : ℕ) : List ℕ → Bool
  | [] => true
  | z :: zs =>
    if z = 0 then canPartitionWithin p maxO maxP zs
    else
      (decide (z ≤ maxO) && canPartitionWithin p (maxO - z) maxP zs) ||
      (decide (p - z ≤ maxP) && canPartitionWithin p maxO (maxP - (p - z)) zs)

/-- Evaluates `fun c ↦ (f c).val` at the nonzero residues `1, ..., p - 1 : ZMod p`. -/
@[expose] def zmodEvalVals (p : ℕ) (f : ZMod p → ZMod p) : List ℕ :=
  (List.range' 1 (p - 1)).map fun x : ℕ ↦ (f (x : ZMod p)).val

/-- Decidable certificate that `zs` admits no assignment into budgets `maxO, maxP`: either the
sum of `min z (p - z)` over nonzero `z ∈ zs` exceeds `maxO + maxP`, or backtracking fails. -/
@[expose] def noPartition (p maxO maxP : ℕ) (zs : List ℕ) : Bool :=
  decide (maxO + maxP < (zs.map fun z ↦ if z = 0 then 0 else min z (p - z)).sum) ||
    !canPartitionWithin p maxO maxP zs

private lemma list_map_min_le_sum {p : ℕ} (f : ZMod p → ZMod p) (oVal pVal : ZMod p → ℕ)
    (cs : List (ZMod p))
    (hcases : ∀ c ∈ cs, (f c).val = 0 ∨ (f c).val ≤ oVal c ∨ p - (f c).val ≤ pVal c) :
    ((cs.map fun c ↦ (f c).val).map fun z ↦ if z = 0 then 0 else min z (p - z)).sum ≤
      (cs.map oVal).sum + (cs.map pVal).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hrest := ih fun c' hc' ↦ hcases c' (List.mem_cons_of_mem c hc')
    rcases hcases c List.mem_cons_self with h0 | ho | hp
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]; omega
    · by_cases h0 : (f c).val = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
        have hm : min (f c).val (p - (f c).val) ≤ oVal c := (min_le_left _ _).trans ho
        omega
    · by_cases h0 : (f c).val = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
        have hm : min (f c).val (p - (f c).val) ≤ pVal c := (min_le_right _ _).trans hp
        omega

private lemma canPartitionWithin_of_list {p : ℕ} (f : ZMod p → ZMod p) (oVal pVal : ZMod p → ℕ)
    (cs : List (ZMod p)) {mO mP : ℕ}
    (ho : (cs.map oVal).sum ≤ mO) (hp : (cs.map pVal).sum ≤ mP)
    (hcases : ∀ c ∈ cs, (f c).val = 0 ∨ (f c).val ≤ oVal c ∨ p - (f c).val ≤ pVal c) :
    canPartitionWithin p mO mP (cs.map fun c ↦ (f c).val) = true := by
  induction cs generalizing mO mP with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons] at ho hp ⊢
    have hrest := fun {mO' mP' : ℕ} (ho' : (cs.map oVal).sum ≤ mO')
        (hp' : (cs.map pVal).sum ≤ mP') ↦
      ih ho' hp' fun c' hc' ↦ hcases c' (List.mem_cons_of_mem c hc')
    by_cases h0 : (f c).val = 0
    · simp only [canPartitionWithin, h0, ↓reduceIte]
      exact hrest (by omega) (by omega)
    · simp only [canPartitionWithin, h0, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      rcases hcases c List.mem_cons_self with hc0 | hco | hcp
      · exact False.elim (h0 hc0)
      · left
        have hzO : (f c).val ≤ mO := by omega
        exact ⟨hzO, hrest (by omega) (by omega)⟩
      · right
        have hzP : p - (f c).val ≤ mP := by omega
        exact ⟨hzP, hrest (by omega) (by omega)⟩

/-- Soundness of `noPartition` for weight differences `o - p' = f` over `(ZMod p)ˣ` when
`maxO < p` and `maxP < p`. -/
theorem noPartition_sound {p : ℕ} [Fact p.Prime] {maxO maxP : ℕ}
    (hmaxO : maxO < p) (hmaxP : maxP < p)
    {f : ZMod p → ZMod p} {o p' : (ZMod p)ˣ → ℕ}
    (ho : ∑ a : (ZMod p)ˣ, o a ≤ maxO) (hp' : ∑ a : (ZMod p)ˣ, p' a ≤ maxP)
    (hz : ∀ a : (ZMod p)ˣ, (o a : ZMod p) - (p' a : ZMod p) = f (a : ZMod p))
    (hnp : noPartition p maxO maxP (zmodEvalVals p f) = true) : False := by
  classical
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let cs : List (ZMod p) := (List.range' 1 (p - 1)).map (Nat.cast : ℕ → ZMod p)
  have hcs_nodup : cs.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy heq
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hy
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)] at hv
    exact hv
  have hcs_ne : ∀ c ∈ cs, c ≠ 0 := by
    intro c hc h0
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  let oVal : ZMod p → ℕ := fun c ↦ if h : c = 0 then 0 else o (Units.mk0 c h)
  let pVal : ZMod p → ℕ := fun c ↦ if h : c = 0 then 0 else p' (Units.mk0 c h)
  have hsum_le : ∀ (g : (ZMod p)ˣ → ℕ) (gVal : ZMod p → ℕ),
      (∀ c (hc : c ≠ 0), gVal c = g (Units.mk0 c hc)) →
      (cs.map gVal).sum ≤ ∑ a : (ZMod p)ˣ, g a := fun g gVal hg ↦ by
    have hlist : (cs.map gVal).sum = ∑ c ∈ cs.toFinset, gVal c :=
      (List.sum_toFinset gVal hcs_nodup).symm
    rw [hlist]
    have hattach : (∑ c ∈ cs.toFinset, gVal c) =
        ∑ c ∈ cs.toFinset.attach, g (Units.mk0 c.1 (hcs_ne c.1 (List.mem_toFinset.mp c.2))) := by
      rw [← Finset.sum_attach cs.toFinset gVal]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact hg c.1 (hcs_ne c.1 (List.mem_toFinset.mp c.2))
    rw [hattach]
    have himg : (∑ c ∈ cs.toFinset.attach,
          g (Units.mk0 c.1 (hcs_ne c.1 (List.mem_toFinset.mp c.2)))) =
        ∑ a ∈ cs.toFinset.attach.image
          (fun c ↦ Units.mk0 c.1 (hcs_ne c.1 (List.mem_toFinset.mp c.2))), g a := by
      refine (Finset.sum_image ?_).symm
      intro c₁ _ c₂ _ heq
      exact Subtype.ext (congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) heq)
    rw [himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have ho_cs : (cs.map oVal).sum ≤ maxO :=
    (hsum_le o oVal fun c hc ↦ by simp only [oVal, hc, ↓reduceDIte]).trans ho
  have hp_cs : (cs.map pVal).sum ≤ maxP :=
    (hsum_le p' pVal fun c hc ↦ by simp only [pVal, hc, ↓reduceDIte]).trans hp'
  have hcases_cs : ∀ c ∈ cs,
      (f c).val = 0 ∨ (f c).val ≤ oVal c ∨ p - (f c).val ≤ pVal c := by
    intro c hc
    have hne := hcs_ne c hc
    let a : (ZMod p)ˣ := Units.mk0 c hne
    have hoa_val : oVal c = o a := by simp only [oVal, a, hne, ↓reduceDIte]
    have hpa_val : pVal c = p' a := by simp only [pVal, a, hne, ↓reduceDIte]
    have hoa : o a ≤ maxO :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans ho
    have hpa : p' a ≤ maxP :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans hp'
    have hza : (o a : ZMod p) - (p' a : ZMod p) = f c := by simpa [a] using hz a
    by_cases hz0 : (f c).val = 0
    · exact Or.inl hz0
    · right
      have hlt : (f c).val < p := ZMod.val_lt _
      rcases le_or_gt (p' a) (o a) with hpo | hop
      · left
        have hcast : ((o a - p' a : ℕ) : ZMod p) = f c := by
          rw [Nat.cast_sub hpo]; exact hza
        have hval : (f c).val = o a - p' a := by
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      · right
        have hcast : ((p' a - o a : ℕ) : ZMod p) = -f c := by
          rw [Nat.cast_sub hop.le, ← hza]; ring
        have hval : (-f c).val = p' a - o a := by
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hneg : (-f c).val = p - (f c).val := by
          rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h0' ↦ False.elim (hz0 (by simp [h0']))]
        omega
  have hmap_eq : zmodEvalVals p f = cs.map (fun c ↦ (f c).val) := by
    simp only [zmodEvalVals, cs, List.map_map, Function.comp_def]
  rw [hmap_eq] at hnp
  simp only [noPartition, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnp
  rcases hnp with hgt | hfalse
  · have hmin := list_map_min_le_sum f oVal pVal cs hcases_cs
    omega
  · have htrue := canPartitionWithin_of_list f oVal pVal cs ho_cs hp_cs hcases_cs
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

end PartitionCertificate

section PSevenSeparating

private def linearPairs7 : List (ZMod 7 × ZMod 7) :=
  [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (1, 0), (2, 0), (3, 0)]

private lemma check_linearPairs7 :
    linearPairs7.all (fun p ↦ noPartition 7 5 5 (zmodEvalVals 7 fun c ↦ p.1 + p.2 * c)) = true := by
  decide

private lemma mem_linearPairs7_one (u0 : ZMod 7) :
    (u0, (1 : ZMod 7)) ∈ linearPairs7 := by
  fin_cases u0 <;> decide

private lemma mem_linearPairs7_zero (u0 : ZMod 7) (hne : u0 ≠ 0) (hle : u0.val ≤ 3) :
    (u0, (0 : ZMod 7)) ∈ linearPairs7 := by
  fin_cases u0
  · exact absurd rfl hne
  · decide
  · decide
  · decide
  · exfalso; revert hle; decide
  · exfalso; revert hle; decide
  · exfalso; revert hle; decide

/-- **Subsection 4.4 (`subsec:p=7`)**: for any finite field `F` with `Nat.card F = 7`, the set
`{s_1^{(5)}, s_2^{(5)}, s_3^{(5)}, s_4^{(5)}}` is a symmetric separating set in
`F[x_1, ..., x_5]^{S_5}`. -/
theorem subsec_p7_separating (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 7) :
    MvPolynomial.IsSymmSeparating (Fin 5) F
      ((fun m ↦ MvPolynomial.esymm (Fin 5) F m) '' Set.Icc 1 4) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have horbit : ∀ O P : OrbitWeight (ZMod 7) 5,
      (∀ j ∈ Set.Icc 1 4, orbitEsymm O j = orbitEsymm P j) → O = P := by
    intro O P heq
    have hcoeff : ∀ j ∈ Set.Icc 1 4, (genPoly O).coeff j = (genPoly P).coeff j := by
      intro j hj
      rw [coeff_genPoly, coeff_genPoly]
      exact heq j hj
    have hpow := powSum_eq_of_coeff_genPoly_eq O P hcoeff
    let z : (ZMod 7)ˣ → ZMod 7 := fun a ↦ (O.count a : ZMod 7) - (P.count a : ZMod 7)
    have hz_pow : ∀ k ∈ Set.Icc 1 4, ∑ a : (ZMod 7)ˣ, z a * (a : ZMod 7) ^ k = 0 := by
      intro k hk
      simp only [z, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hpow k hk
    obtain ⟨u, hu⟩ := reedSolomon_eval_eq_sum_of_powSum (p := 7) (m := 4) z hz_pow
    let u0 : ZMod 7 := u ⟨0, by decide⟩
    let u1 : ZMod 7 := u ⟨1, by decide⟩
    have hu_eq : ∀ a : (ZMod 7)ˣ,
        (O.count a : ZMod 7) - (P.count a : ZMod 7) = u0 + u1 * (a : ZMod 7) := fun a ↦ by
      have h7 : (7 - 1 - 4 : ℕ) = 2 := by decide
      have ha : z a = ∑ r : Fin 2, u (finCongr h7.symm r) * (a : ZMod 7) ^ (r : ℕ) := by
        calc
          z a = ∑ r : Fin (7 - 1 - 4), u r * (a : ZMod 7) ^ (r : ℕ) := hu a
          _ = ∑ r : Fin 2, u (finCongr h7.symm r) * (a : ZMod 7) ^ (r : ℕ) := by
            refine Fintype.sum_equiv (finCongr h7) _ _ fun r ↦ ?_
            simp
      rw [Fin.sum_univ_two] at ha
      simpa [u0, u1] using ha
    by_cases hu1 : u1 = 0
    · by_cases hu0 : u0 = 0
      · ext a
        have hsub : (O.count a : ZMod 7) = (P.count a : ZMod 7) := by
          have ha := hu_eq a
          rw [hu0, hu1, zero_mul, add_zero, sub_eq_zero] at ha
          exact ha
        have hoa : O.count a < 7 :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans_lt
            (O.sum_le'.trans_lt (by decide))
        have hpa : P.count a < 7 :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans_lt
            (P.sum_le'.trans_lt (by decide))
        have hv := congrArg ZMod.val hsub
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hoa, ZMod.val_natCast,
          Nat.mod_eq_of_lt hpa] at hv
      · exfalso
        have hall := List.all_eq_true.mp check_linearPairs7
        by_cases hle3 : u0.val ≤ 3
        · have hnp := hall _ (mem_linearPairs7_zero u0 hu0 hle3)
          exact noPartition_sound (p := 7) (by decide) (by decide) O.sum_le' P.sum_le'
            (fun a ↦ by simpa [hu1] using hu_eq a) hnp
        · have hneg : (-u0).val ≤ 3 := by
            have hlt7 : u0.val < 7 := ZMod.val_lt _
            rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h0' ↦ False.elim (hu0 h0')]
            omega
          have hnp := hall _ (mem_linearPairs7_zero (-u0) (neg_ne_zero.mpr hu0) hneg)
          have hswap : ∀ a : (ZMod 7)ˣ,
              (P.count a : ZMod 7) - (O.count a : ZMod 7) = (-u0) + 0 * (a : ZMod 7) := fun a ↦ by
            have ha := hu_eq a
            rw [hu1, zero_mul, add_zero] at ha
            rw [zero_mul, add_zero, ← ha]
            ring
          exact noPartition_sound (p := 7) (by decide) (by decide) P.sum_le' O.sum_le' hswap hnp
    · exfalso
      let c : (ZMod 7)ˣ := Units.mk0 u1 hu1
      let o' : (ZMod 7)ˣ → ℕ := fun b ↦ O.count (c⁻¹ * b)
      let p' : (ZMod 7)ˣ → ℕ := fun b ↦ P.count (c⁻¹ * b)
      have ho' : ∑ b : (ZMod 7)ˣ, o' b ≤ 5 := by
        have heq_sum : ∑ b : (ZMod 7)ˣ, o' b = ∑ b : (ZMod 7)ˣ, O.count b :=
          Fintype.sum_equiv (Equiv.mulLeft c⁻¹) o' O.count fun _ ↦ rfl
        rw [heq_sum]
        exact O.sum_le'
      have hp' : ∑ b : (ZMod 7)ˣ, p' b ≤ 5 := by
        have heq_sum : ∑ b : (ZMod 7)ˣ, p' b = ∑ b : (ZMod 7)ˣ, P.count b :=
          Fintype.sum_equiv (Equiv.mulLeft c⁻¹) p' P.count fun _ ↦ rfl
        rw [heq_sum]
        exact P.sum_le'
      have hshift : ∀ b : (ZMod 7)ˣ,
          (o' b : ZMod 7) - (p' b : ZMod 7) = u0 + 1 * (b : ZMod 7) := fun b ↦ by
        have hb := hu_eq (c⁻¹ * b)
        dsimp only [o', p']
        rw [hb, Units.val_mul, ← mul_assoc, Units.val_inv_eq_inv_val,
          show u1 * (c : ZMod 7)⁻¹ = 1 from mul_inv_cancel₀ hu1, one_mul]
      exact noPartition_sound (p := 7) (by decide) (by decide) ho' hp' hshift
        (List.all_eq_true.mp check_linearPairs7 _ (mem_linearPairs7_one u0))
  have hz : MvPolynomial.IsSymmSeparating (Fin 5) (ZMod 7)
      ((fun m ↦ MvPolynomial.esymm (Fin 5) (ZMod 7) m) '' Set.Icc 1 4) := by
    refine MvPolynomial.isSymmSeparating_iff.mpr ⟨?_, fun v w heq ↦ ?_⟩
    · rintro _ ⟨m, _, rfl⟩
      exact MvPolynomial.esymm_isSymmetric (Fin 5) (ZMod 7) m
    · refine (orbitWeightOfVec_eq_iff v w).mp
        (horbit (orbitWeightOfVec v) (orbitWeightOfVec w) fun j hj ↦ ?_)
      simpa only [orbitEsymm_orbitWeightOfVec] using heq _ ⟨j, hj, rfl⟩
  exact isSymmSeparating_esymm_of_ringEquiv (ringEquivZModOfNatCard F (by decide) hcard) hz

/-- **Subsection 4.4 (`subsec:p=7`)**: `s_5^{(5)}` is not irreplaceable over any finite field
`F` with `Nat.card F = 7`. -/
theorem subsec_p7_not_isIrreplaceable (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 7) :
    ¬ IsIrreplaceable F 5 5 := by
  intro hirr
  rw [isIrreplaceable_def] at hirr
  have hmem := hirr.2.2 (Set.Icc 1 4) (fun x hx ↦ ⟨hx.1, hx.2.trans (by decide)⟩)
    (subsec_p7_separating F hcard)
  simp only [Set.mem_Icc] at hmem
  omega

end PSevenSeparating

section ExampleQ3N9

/-- Exact set of separating indices `[9]_3 = {1, 2, 3, 6, 9}` over `ZMod 3`. -/
theorem sepEsymmIndices_zmod_three_nine :
    sepEsymmIndices (ZMod 3) 9 = {1, 2, 3, 6, 9} := by
  have hcp : cardPrime (ZMod 3) = 3 := by rw [cardPrime_def, ZMod.ringChar_zmod_n]
  have hcard : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  ext m
  simp only [mem_sepEsymmIndices_iff, hcp, hcard, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, ⟨hj1, hj2⟩, k, rfl, hle⟩
    have hj_cases : j = 1 ∨ j = 2 := by omega
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
      by_contra hnot
      have hk3 : 3 ≤ k := by omega
      have hpow : 27 ≤ 3 ^ k := (by decide : 27 = 3 ^ 3) ▸ Nat.pow_le_pow_right (by decide) hk3
      have hmul : 27 ≤ j * 3 ^ k := hpow.trans (Nat.le_mul_of_pos_left _ hj1)
      omega
    rcases hj_cases with rfl | rfl <;> rcases hk_cases with rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, ⟨by decide, by decide⟩, 0, by decide, by decide⟩
    · exact ⟨2, ⟨by decide, by decide⟩, 0, by decide, by decide⟩
    · exact ⟨1, ⟨by decide, by decide⟩, 1, by decide, by decide⟩
    · exact ⟨2, ⟨by decide, by decide⟩, 1, by decide, by decide⟩
    · exact ⟨1, ⟨by decide, by decide⟩, 2, by decide, by decide⟩

/-- **Subsection 4.7 (`q = 3, n = 9`)**: for `F = ZMod 3` and `n = 9`, the minimum cardinality
of a symmetric separating set is `Nat.clog 3 (Nat.choose 11 9) = 4`, whereas the minimal
separating set given by `thm_main` has cardinality `|[9]_3| = 5`. -/
theorem example_q3_n9 :
    minSeparatingCard (ZMod 3) 9 = 4 ∧ (sepEsymmIndices (ZMod 3) 9).ncard = 5 := by
  have hcard : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hmin : minSeparatingCard (ZMod 3) 9 = 4 := by
    rw [minSeparatingCard_eq_clog, hcard]
    have hch : (3 + 9 - 1).choose 9 = 55 := by decide
    rw [hch]
    have hlt : 3 ^ 3 < 55 := by decide
    have hle : 55 ≤ 3 ^ 4 := by decide
    have h1 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 3)).mpr hlt
    have h2 : Nat.clog 3 55 ≤ 4 := Nat.clog_le_of_le_pow hle
    omega
  have hsep : (sepEsymmIndices (ZMod 3) 9).ncard = 5 := by
    rw [sepEsymmIndices_zmod_three_nine]
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton]
  exact ⟨hmin, hsep⟩

end ExampleQ3N9

end Papers.arxiv_2211_08124
