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

public import PaperLib.RingTheory.Invariant.SeparatingSet
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Core Definitions for Symmetric Polynomials over Finite Fields

This module defines the paper-specific objects from Domokos and Miklósi,
*Symmetric polynomials over finite fields* (`arXiv:2211.08124v2`):

* Prime-power parameters `cardPrime` (`p`) and `cardExponentPred` (`e` with `q = p ^ (e + 1)`),
  and the index set `sepEsymmIndices F n` (`[n]_q`).
* Orbit multiplicity functions `OrbitWeight F n` (`Π_{q, n}`) sending nonzero elements of `F` to
  nonnegative multiplicities summing to at most `n`, together with the bijection
  `orbitWeightEquivOrbit` to `S_n`-orbits in `Fin n → F`, the orbit elementary symmetric values
  `orbitEsymm` (`s_k(O)`), and the generating polynomial `genPoly` (`G_O(x)`).
* Base-`p` digit truncation `truncDigits` (`O_{\{k\}}`), high-part remainder `remDigits`
  (`O^{[k]}`), shifted remainder `shiftRemDigits` (`O^{[k]/p^{k+1}}`), and the generating
  polynomial identities `genPoly_eq_mul_remDigits` and `genPoly_remDigits_eq_pow`.
* Irreplaceable elementary symmetric polynomials (`IsIrreplaceable`).

## Source correspondence

* `main.tex` (`arXiv:2211.08124v2`):
  * Section 1 (`sec:intro`): `sepEsymmIndices` (`[n]_q`).
  * Section 3 (`sec:a separating set`): `OrbitWeight` (`\Pi_{q,n}`), `orbitEsymm`
    (`s_k(\mathcal{O})`), `truncDigits`, `remDigits`, `shiftRemDigits`,
    `genPoly` (`\eqref{eq:G_O}`), `genPoly_eq_mul_remDigits` (`\eqref{eq:G-factorization}`),
    `genPoly_remDigits_eq_pow` (`\eqref{eq:G-p-power}`).
  * Section 4 (`def:irreplaceable`): `IsIrreplaceable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_08124

section PrimePower

/-- Characteristic prime `p` of a finite field `F` (`Nat.card F = p ^ (e + 1)`). -/
noncomputable def cardPrime (F : Type*) [Field F] : ℕ :=
  ringChar F

/-- Definitional unfolding of `cardPrime`. -/
theorem cardPrime_def (F : Type*) [Field F] :
    cardPrime F = ringChar F := rfl

/-- Exponent `k` of a finite field `F` (`Nat.card F = cardPrime F ^ k` with `0 < k`),
defined via `Nat.log`. -/
noncomputable def cardExponent (F : Type*) [Field F] : ℕ :=
  Nat.log (cardPrime F) (Nat.card F)

/-- Exponent predecessor `e` of a finite field `F` so that `Nat.card F = p ^ (e + 1)`. -/
noncomputable def cardExponentPred (F : Type*) [Field F] : ℕ :=
  cardExponent F - 1

/-- Definitional unfolding of `cardExponentPred`. -/
theorem cardExponentPred_def (F : Type*) [Field F] :
    cardExponentPred F = Nat.log (cardPrime F) (Nat.card F) - 1 := rfl

/-- `F` has characteristic `cardPrime F`. -/
theorem charP_cardPrime (F : Type*) [Field F] : CharP F (cardPrime F) :=
  ringChar.charP F

/-- `cardPrime F` is prime. -/
theorem prime_cardPrime (F : Type*) [Field F] [Finite F] : (cardPrime F).Prime := by
  let _ := Fintype.ofFinite F
  have _ : CharP F (cardPrime F) := charP_cardPrime F
  exact (FiniteField.card (K := F) (cardPrime F)).choose_spec.1

/-- `1 < cardPrime F`. -/
theorem one_lt_cardPrime (F : Type*) [Field F] [Finite F] : 1 < cardPrime F :=
  (prime_cardPrime F).one_lt

/-- `0 < cardExponent F`. -/
theorem pos_cardExponent (F : Type*) [Field F] [Finite F] : 0 < cardExponent F := by
  let _ := Fintype.ofFinite F
  have _ : CharP F (cardPrime F) := charP_cardPrime F
  obtain ⟨k, _, hk⟩ := FiniteField.card (K := F) (cardPrime F)
  have hlog : cardExponent F = (k : ℕ) := by
    rw [cardExponent, Nat.card_eq_fintype_card, hk, Nat.log_pow (one_lt_cardPrime F)]
  rw [hlog]
  exact k.pos

/-- Cardinality formula `Nat.card F = cardPrime F ^ (cardExponentPred F + 1)`. -/
theorem natCard_eq_cardPrime_pow_succ (F : Type*) [Field F] [Finite F] :
    Nat.card F = cardPrime F ^ (cardExponentPred F + 1) := by
  let _ := Fintype.ofFinite F
  have _ : CharP F (cardPrime F) := charP_cardPrime F
  obtain ⟨k, _, hk⟩ := FiniteField.card (K := F) (cardPrime F)
  have hlog : cardExponent F = (k : ℕ) := by
    rw [cardExponent, Nat.card_eq_fintype_card, hk, Nat.log_pow (one_lt_cardPrime F)]
  rw [cardExponentPred, hlog, Nat.sub_add_cancel k.pos, Nat.card_eq_fintype_card, hk]

/-- `cardPrime F` divides `Nat.card F`. -/
theorem cardPrime_dvd_natCard (F : Type*) [Field F] [Finite F] :
    cardPrime F ∣ Nat.card F := by
  rw [natCard_eq_cardPrime_pow_succ, pow_succ']
  exact dvd_mul_right _ _

/-- `1 < Nat.card F`. -/
theorem one_lt_natCard (F : Type*) [Field F] [Finite F] : 1 < Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- The separating degree index set
`[n]_q = { j * p ^ k | 1 ≤ j ≤ q - 1, k ≥ 0, j * p ^ k ≤ n }`. -/
def sepEsymmIndices (F : Type*) [Field F] (n : ℕ) : Set ℕ :=
  { m : ℕ | ∃ j ∈ Set.Icc 1 (Nat.card F - 1), ∃ k : ℕ, m = j * cardPrime F ^ k ∧ m ≤ n }

/-- Definitional unfolding of `sepEsymmIndices`. -/
theorem sepEsymmIndices_def (F : Type*) [Field F] (n : ℕ) :
    sepEsymmIndices F n =
      { m : ℕ | ∃ j ∈ Set.Icc 1 (Nat.card F - 1), ∃ k : ℕ, m = j * cardPrime F ^ k ∧ m ≤ n } :=
  rfl

@[simp]
theorem mem_sepEsymmIndices_iff (F : Type*) [Field F] {n m : ℕ} :
    m ∈ sepEsymmIndices F n ↔
      ∃ j ∈ Set.Icc 1 (Nat.card F - 1), ∃ k : ℕ, m = j * cardPrime F ^ k ∧ m ≤ n :=
  Iff.rfl

/-- `[n]_q` is contained in `{1, ..., n}`. -/
theorem sepEsymmIndices_subset_Icc (F : Type*) [Field F] [Finite F] (n : ℕ) :
    sepEsymmIndices F n ⊆ Set.Icc 1 n := by
  rintro m ⟨j, ⟨hj1, _⟩, k, rfl, hmn⟩
  have hp : 1 ≤ cardPrime F ^ k := Nat.one_le_pow k (cardPrime F) (prime_cardPrime F).pos
  exact ⟨Nat.mul_pos hj1 hp, hmn⟩

/-- `[n]_q` is finite. -/
theorem sepEsymmIndices_finite (F : Type*) [Field F] [Finite F] (n : ℕ) :
    (sepEsymmIndices F n).Finite :=
  (Set.finite_Icc 1 n).subset (sepEsymmIndices_subset_Icc F n)

end PrimePower

section OrbitWeight

open Polynomial

/-- The set `Π_{q, n}` of multiplicity functions `O : Fˣ → ℕ` satisfying `∑ a : Fˣ, O a ≤ n`. -/
@[ext]
structure OrbitWeight (F : Type*) [Field F] [Finite F] (n : ℕ) where
  /-- Multiplicity of each nonzero element `a : Fˣ`. -/
  count : Fˣ → ℕ
  /-- Total nonzero multiplicity is at most `n`. -/
  sum_le : (let _ := Fintype.ofFinite Fˣ; ∑ a : Fˣ, count a) ≤ n

theorem OrbitWeight.sum_le' {F : Type*} [Field F] [Finite F] {n : ℕ} [Fintype Fˣ]
    (O : OrbitWeight F n) : ∑ a : Fˣ, O.count a ≤ n := by
  convert O.sum_le

/-- Generating polynomial `G_O(x) = ∏_{a ∈ Fˣ} (1 + a * x) ^ O(a)` attached to any function
`O : Fˣ → ℕ`. -/
noncomputable def genPolyFn {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) : F[X] :=
  let _ := Fintype.ofFinite Fˣ
  ∏ a : Fˣ, (1 + C (a : F) * X) ^ O a

/-- Definitional unfolding of `genPolyFn`. -/
theorem genPolyFn_def {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) :
    genPolyFn O =
      let _ := Fintype.ofFinite Fˣ
      ∏ a : Fˣ, (1 + C (a : F) * X) ^ O a := rfl

theorem genPolyFn_fintype {F : Type*} [Field F] [Finite F] [Fintype Fˣ] (O : Fˣ → ℕ) :
    genPolyFn O = ∏ a : Fˣ, (1 + C (a : F) * X) ^ O a := by
  rw [genPolyFn_def]
  congr!

/-- The multiplicity function in `Π_{q, n}` associated with a vector `v : Fin n → F`. -/
noncomputable def orbitWeightOfVec {F : Type*} [Field F] [Finite F] {n : ℕ} (v : Fin n → F) :
    OrbitWeight F n :=
  let _ := Fintype.ofFinite Fˣ
  let _ := Classical.decEq F
  { count := fun a ↦ ((Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))).card
    sum_le := by
      have hdisj : ((Finset.univ : Finset Fˣ) : Set Fˣ).PairwiseDisjoint
          (fun a : Fˣ ↦ (Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))) := by
        intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hia hib
        rw [Finset.mem_filter] at hia hib
        exact hab (Units.ext (hia.2.symm.trans hib.2))
      have hcard :
          (∑ a : Fˣ, ((Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))).card) =
            ((Finset.univ : Finset Fˣ).biUnion
              fun a : Fˣ ↦ (Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))).card :=
        (Finset.card_biUnion hdisj).symm
      rw [hcard]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n) }

@[simp]
theorem orbitWeightOfVec_count {F : Type*} [Field F] [Finite F] {n : ℕ} (v : Fin n → F)
    (a : Fˣ) :
    (orbitWeightOfVec v).count a =
      let _ := Classical.decEq F
      Multiset.count (a : F) (Finset.univ.val.map v) := by
  classical
  change ((Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))).card = _
  rw [Multiset.count_map]
  have hflt : (Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F)) =
      (Finset.univ : Finset (Fin n)).filter (fun i ↦ (a : F) = v i) := by
    ext i
    simp [eq_comm]
  rw [hflt]
  rfl

/-- Representative multiset over `F` associated with `O : OrbitWeight F n`, consisting of `O a`
copies of each nonzero element `a : Fˣ` and `n - ∑ a, O a` copies of `0`. -/
noncomputable def orbitMultiset {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    Multiset F :=
  let _ := Fintype.ofFinite Fˣ
  Multiset.replicate (n - ∑ a : Fˣ, O.count a) (0 : F) +
    ∑ a : Fˣ, Multiset.replicate (O.count a) (a : F)

/-- Definitional unfolding of `orbitMultiset`. -/
theorem orbitMultiset_def {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    orbitMultiset O =
      let _ := Fintype.ofFinite Fˣ
      Multiset.replicate (n - ∑ a : Fˣ, O.count a) (0 : F) +
        ∑ a : Fˣ, Multiset.replicate (O.count a) (a : F) := rfl

theorem orbitMultiset_card {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    (orbitMultiset O).card = n := by
  let _ := Fintype.ofFinite Fˣ
  rw [orbitMultiset_def, Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  exact Nat.sub_add_cancel O.sum_le

theorem count_orbitMultiset_unit {F : Type*} [Field F] [Finite F] [DecidableEq F] {n : ℕ}
    (O : OrbitWeight F n) (a : Fˣ) :
    (orbitMultiset O).count (a : F) = O.count a := by
  classical
  let _ := Fintype.ofFinite Fˣ
  rw [orbitMultiset_def, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (a.ne_zero h.symm)), zero_add, Multiset.count_sum']
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    rw [Multiset.count_replicate,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hba (Units.ext h)))]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

theorem orbitMultiset_orbitWeightOfVec {F : Type*} [Field F] [Finite F] {n : ℕ} (v : Fin n → F) :
    orbitMultiset (orbitWeightOfVec v) = Finset.univ.val.map v := by
  classical
  let _ := Fintype.ofFinite Fˣ
  ext x
  by_cases hx : x = 0
  · subst hx
    have hsum_all : ∀ s : Multiset F,
        s.card = s.count 0 + ∑ a : Fˣ, s.count (a : F) := by
      intro s
      have heq : s = Multiset.replicate (s.count 0) 0 +
          ∑ a : Fˣ, Multiset.replicate (s.count (a : F)) (a : F) := by
        ext y
        rw [Multiset.count_add, Multiset.count_sum']
        by_cases hy : y = 0
        · subst hy
          rw [Multiset.count_replicate, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
            Finset.sum_eq_zero, add_zero]
          intro a _
          rw [Multiset.count_replicate,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (a.ne_zero h))]
        · rw [Multiset.count_replicate,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h.symm)), zero_add]
          let u : Fˣ := Units.mk0 y hy
          rw [Finset.sum_eq_single u]
          · simp [u]
          · intro b _ hbu
            rw [Multiset.count_replicate,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hbu (Units.ext (by simp [u, h]))))]
          · intro hu
            exact False.elim (hu (Finset.mem_univ u))
      have hcard := congrArg Multiset.card heq
      simpa [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate] using hcard
    have h1 := hsum_all (orbitMultiset (orbitWeightOfVec v))
    have h2 := hsum_all (Finset.univ.val.map v)
    rw [orbitMultiset_card] at h1
    simp only [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin] at h2
    simp only [count_orbitMultiset_unit, orbitWeightOfVec_count] at h1
    omega
  · let u : Fˣ := Units.mk0 x hx
    have hu : (u : F) = x := rfl
    rw [← hu, count_orbitMultiset_unit, orbitWeightOfVec_count]

/-- A vector `v : Fin n → F` representing `O : OrbitWeight F n`. -/
noncomputable def orbitWeightRep {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    Fin n → F :=
  let s : Sym F n := ⟨orbitMultiset O, orbitMultiset_card O⟩
  Classical.choose (Sym.ofFn_surjective s)

theorem orbitMultiset_eq_map_orbitWeightRep {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) :
    Finset.univ.val.map (orbitWeightRep O) = orbitMultiset O := by
  have hspec := Classical.choose_spec
    (Sym.ofFn_surjective (⟨orbitMultiset O, orbitMultiset_card O⟩ : Sym F n))
  have hcoe := congrArg (fun s : Sym F n ↦ (s : Multiset F)) hspec
  rw [Sym.coe_ofFn] at hcoe
  change ((List.ofFn (orbitWeightRep O) : List F) : Multiset F) = orbitMultiset O at hcoe
  rw [List.ofFn_eq_map] at hcoe
  simpa [Finset.val_univ_fin, Multiset.map_coe] using hcoe

theorem orbitWeightOfVec_orbitWeightRep {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) :
    orbitWeightOfVec (orbitWeightRep O) = O := by
  classical
  ext a
  rw [orbitWeightOfVec_count, orbitMultiset_eq_map_orbitWeightRep, count_orbitMultiset_unit]

/-- Two vectors lie in the same `S_n`-orbit iff their `OrbitWeight` functions agree. -/
theorem orbitWeightOfVec_eq_iff {F : Type*} [Field F] [Finite F] {n : ℕ} (v w : Fin n → F) :
    orbitWeightOfVec v = orbitWeightOfVec w ↔ ∃ π : Equiv.Perm (Fin n), v ∘ ⇑π = w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hm : Finset.univ.val.map v = Finset.univ.val.map w := by
      rw [← orbitMultiset_orbitWeightOfVec v, ← orbitMultiset_orbitWeightOfVec w, h]
    have hsv : Finset.univ.val.map v = (Sym.ofFn v : Multiset F) := by
      rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
    have hsw : Finset.univ.val.map w = (Sym.ofFn w : Multiset F) := by
      rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
    exact Sym.ofFn_eq_ofFn_iff.mp (Sym.coe_injective (hsv.symm.trans (hm.trans hsw)))
  · rintro ⟨π, rfl⟩
    ext a
    rw [orbitWeightOfVec_count, orbitWeightOfVec_count]
    have hm : Finset.univ.val.map (v ∘ ⇑π) = Finset.univ.val.map v := by
      have hsv : Finset.univ.val.map v = (Sym.ofFn v : Multiset F) := by
        rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
      have hsv' : Finset.univ.val.map (v ∘ ⇑π) = (Sym.ofFn (v ∘ ⇑π) : Multiset F) := by
        rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
      rw [hsv, hsv']
      exact congrArg (fun s : Sym F n ↦ (s : Multiset F))
        (Sym.ofFn_eq_ofFn_iff.mpr ⟨π, rfl⟩).symm
    rw [hm]

/-- Canonical bijection between `Π_{q, n}` (`OrbitWeight F n`) and the `S_n`-orbit quotient
`Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → F))`. -/
noncomputable def orbitWeightEquivOrbit (F : Type*) [Field F] [Finite F] (n : ℕ) :
    OrbitWeight F n ≃ Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → F)) where
  toFun O := Quotient.mk _ (orbitWeightRep O)
  invFun := Quotient.lift orbitWeightOfVec fun v w h ↦ by
    obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply (G := (Equiv.Perm (Fin n))ᵈᵐᵃ)).mp h
    refine (orbitWeightOfVec_eq_iff v w).mpr ⟨(DomMulAct.mk.symm g)⁻¹, funext fun i ↦ ?_⟩
    have hgi := congrFun hg ((DomMulAct.mk.symm g)⁻¹ i)
    simpa [DomMulAct.smul_apply] using hgi.symm
  left_inv O := orbitWeightOfVec_orbitWeightRep O
  right_inv q := Quotient.inductionOn q fun v ↦ by
    dsimp only
    obtain ⟨π, hπ⟩ := (orbitWeightOfVec_eq_iff (orbitWeightRep (orbitWeightOfVec v)) v).mp
      (orbitWeightOfVec_orbitWeightRep (orbitWeightOfVec v))
    refine Quotient.sound ((MulAction.orbitRel_apply (G := (Equiv.Perm (Fin n))ᵈᵐᵃ)).mpr
      ⟨DomMulAct.mk π⁻¹, funext fun i ↦ ?_⟩)
    simpa [DomMulAct.smul_apply] using (congrFun hπ (π⁻¹ i)).symm

/-- Value `s_k(O)` of the `k`-th elementary symmetric polynomial on the `S_n`-orbit `O ∈ Π_{q, n}`.
Automatically equals `1` for `k = 0` and `0` for `k > n`. -/
noncomputable def orbitEsymm {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) : F :=
  (orbitMultiset O).esymm k

/-- Definitional unfolding of `orbitEsymm`. -/
theorem orbitEsymm_def {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) :
    orbitEsymm O k = (orbitMultiset O).esymm k := rfl

@[simp]
theorem orbitEsymm_zero {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    orbitEsymm O 0 = 1 := by
  rw [orbitEsymm_def, Multiset.esymm_zero]

theorem orbitEsymm_eq_zero_of_lt {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (O : OrbitWeight F n) (hk : n < k) : orbitEsymm O k = 0 := by
  rw [orbitEsymm_def]
  exact Multiset.esymm_of_card_lt ((orbitMultiset_card O).symm ▸ hk)

@[simp]
theorem orbitEsymm_orbitWeightOfVec {F : Type*} [Field F] [Finite F] {n : ℕ}
    (v : Fin n → F) (k : ℕ) :
    orbitEsymm (orbitWeightOfVec v) k = MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F k) := by
  rw [orbitEsymm_def, orbitMultiset_orbitWeightOfVec, MvPolynomial.aeval_esymm_eq_multiset_esymm]

theorem aeval_esymm_orbitWeightRep {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) :
    MvPolynomial.aeval (orbitWeightRep O) (MvPolynomial.esymm (Fin n) F k) = orbitEsymm O k := by
  rw [← orbitEsymm_orbitWeightOfVec, orbitWeightOfVec_orbitWeightRep]

/-- Generating polynomial `G_O(x) = ∑_{j=0}^n s_j(O) x^j = ∏_{a ∈ Fˣ} (1 + a x)^{O(a)}` for
`O ∈ Π_{q, n}`. -/
noncomputable def genPoly {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) : F[X] :=
  genPolyFn O.count

/-- Definitional unfolding of `genPoly`. -/
theorem genPoly_def {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    genPoly O = genPolyFn O.count := rfl

private lemma esymm_cons {R : Type*} [CommRing R] (a : R) (s : Multiset R) (j : ℕ) :
    (a ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + a * s.esymm j := by
  have hsplit : (Multiset.map (fun r ↦ X + C r) (a ::ₘ s)).prod =
      X * (Multiset.map (fun r ↦ X + C r) s).prod +
        C a * (Multiset.map (fun r ↦ X + C r) s).prod := by
    rw [Multiset.map_cons, Multiset.prod_cons, add_mul]
  by_cases hj : j + 1 ≤ s.card + 1
  · have h1 := Multiset.prod_X_add_C_coeff (a ::ₘ s) (k := s.card - j) (by
      rw [Multiset.card_cons]; omega)
    rw [Multiset.card_cons, show s.card + 1 - (s.card - j) = j + 1 by omega] at h1
    rw [← h1, hsplit, coeff_add, coeff_C_mul]
    have h2 : s.esymm j = (Multiset.map (fun r ↦ X + C r) s).prod.coeff (s.card - j) := by
      have h := Multiset.prod_X_add_C_coeff s (k := s.card - j) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self (by omega)] at h
      exact h.symm
    rw [← h2]
    rcases Nat.eq_zero_or_pos (s.card - j) with hzero | hpos
    · have hj_eq : j = s.card := by omega
      subst hj_eq
      rw [hzero, coeff_X_mul_zero, zero_add,
        Multiset.esymm_of_card_lt (Nat.lt_succ_self _), zero_add]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, coeff_X_mul]
      have hk_le : k ≤ s.card := by omega
      have h3 := Multiset.prod_X_add_C_coeff s (k := k) hk_le
      rw [show s.card - k = j + 1 by omega] at h3
      rw [h3]
  · have hlt : (a ::ₘ s).card < j + 1 := by
      rw [Multiset.card_cons]
      omega
    have hlhs : (a ::ₘ s).esymm (j + 1) = 0 := Multiset.esymm_of_card_lt hlt
    have hrhs1 : s.esymm (j + 1) = 0 := by
      apply Multiset.esymm_of_card_lt
      rw [Multiset.card_cons] at hlt
      omega
    have hrhs2 : s.esymm j = 0 := by
      apply Multiset.esymm_of_card_lt
      rw [Multiset.card_cons] at hlt
      omega
    rw [hlhs, hrhs1, hrhs2, mul_zero, add_zero]

private lemma prod_one_add_C_mul_X_eq_sum_esymm {R : Type*} [CommRing R] (s : Multiset R) :
    (s.map fun x : R ↦ 1 + C x * X).prod =
      ∑ j ∈ Finset.range (s.card + 1), C (s.esymm j) * X ^ j := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons]
    have hsplit :
        (1 + C a * X) * ∑ j ∈ Finset.range (s.card + 1), C (s.esymm j) * X ^ j =
          (∑ j ∈ Finset.range (s.card + 1), C (s.esymm j) * X ^ j) +
            ∑ j ∈ Finset.range (s.card + 1), C (a * s.esymm j) * X ^ (j + 1) := by
      rw [add_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      ring
    rw [hsplit]
    ext k
    rw [coeff_add]
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rcases k with _ | k
    · simp [Multiset.esymm_zero]
    · simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_range]
      by_cases hk : k < s.card + 1
      · have hk1 : k + 1 < s.card + 2 := by omega
        by_cases hk0 : k + 1 < s.card + 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk0)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk1)), esymm_cons]
        · have hkeq : k = s.card := by omega
          subst hkeq
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk1)), zero_add, esymm_cons,
            Multiset.esymm_of_card_lt (Nat.lt_succ_self _), zero_add]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (by omega))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (by omega))), add_zero]

theorem genPoly_eq_sum {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    genPoly O = ∑ j ∈ Finset.range (n + 1), C (orbitEsymm O j) * X ^ j := by
  classical
  let _ := Fintype.ofFinite Fˣ
  have hprod : genPoly O = ((orbitMultiset O).map fun x : F ↦ 1 + C x * X).prod := by
    rw [genPoly_def, genPolyFn_fintype, orbitMultiset_def, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, map_zero, zero_mul, add_zero, one_pow,
      one_mul]
    have hprod_sum :
        ((∑ a : Fˣ, Multiset.replicate (O.count a) (a : F)).map
            (fun x : F ↦ 1 + C x * X)).prod =
          ∏ a : Fˣ, (1 + C (a : F) * X) ^ O.count a := by
      have hmap :
          (∑ a : Fˣ, Multiset.replicate (O.count a) (a : F)).map (fun x : F ↦ 1 + C x * X) =
            ∑ a : Fˣ, (Multiset.replicate (O.count a) (a : F)).map (fun x : F ↦ 1 + C x * X) :=
        map_sum (Multiset.mapAddMonoidHom fun x : F ↦ 1 + C x * X) _ _
      rw [hmap, Multiset.prod_sum]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Multiset.map_replicate, Multiset.prod_replicate]
    exact hprod_sum.symm
  rw [hprod, prod_one_add_C_mul_X_eq_sum_esymm, orbitMultiset_card]
  rfl

@[simp]
theorem coeff_genPoly {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) (j : ℕ) :
    (genPoly O).coeff j = orbitEsymm O j := by
  rw [genPoly_eq_sum]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hj : j ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hbj h.symm)
    · intro hnot
      exact False.elim (hnot hj)
  · rw [Finset.sum_eq_zero]
    · exact (orbitEsymm_eq_zero_of_lt O (Nat.lt_of_not_ge fun h ↦
        hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))).symm
    · intro b hb
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj (h ▸ hb))

theorem genPoly_coeff_zero {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    (genPoly O).coeff 0 = 1 := by
  simp

theorem natDegree_genPoly_le {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    (genPoly O).natDegree ≤ n := by
  rw [genPoly_eq_sum]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun j hj ↦ ?_⟩
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

end OrbitWeight

section BasePDigits

/-- Base-`p` digit truncation `O_{\{k\}}(a) = O(a) % p ^ (k + 1)` of `O : OrbitWeight F n`. -/
noncomputable def truncDigits {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) : OrbitWeight F n :=
  let _ := Fintype.ofFinite Fˣ
  { count := fun a ↦ O.count a % cardPrime F ^ (k + 1)
    sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.mod_le (O.count a) _).trans O.sum_le }

/-- Definitional unfolding of `truncDigits`. -/
theorem truncDigits_def {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) :
    truncDigits O k =
      let _ := Fintype.ofFinite Fˣ
      { count := fun a ↦ O.count a % cardPrime F ^ (k + 1)
        sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.mod_le (O.count a) _).trans O.sum_le } := rfl

@[simp]
theorem truncDigits_count {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) (a : Fˣ) :
    (truncDigits O k).count a = O.count a % cardPrime F ^ (k + 1) := rfl

/-- High-part remainder `O^{[k]}(a) = O(a) - O_{\{k\}}(a)` of `O : OrbitWeight F n`. -/
noncomputable def remDigits {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) : OrbitWeight F n :=
  let _ := Fintype.ofFinite Fˣ
  { count := fun a ↦ O.count a - (truncDigits O k).count a
    sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.sub_le (O.count a) _).trans O.sum_le }

@[simp]
theorem remDigits_count {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) (a : Fˣ) :
    (remDigits O k).count a = O.count a - O.count a % cardPrime F ^ (k + 1) := rfl

/-- Shifted remainder `O^{[k]/p^{k+1}}(a) = O^{[k]}(a) / p ^ (k + 1) = O(a) / p ^ (k + 1)`. -/
noncomputable def shiftRemDigits {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) : OrbitWeight F n :=
  let _ := Fintype.ofFinite Fˣ
  { count := fun a ↦ O.count a / cardPrime F ^ (k + 1)
    sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.div_le_self (O.count a) _).trans O.sum_le }

@[simp]
theorem shiftRemDigits_count {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) (a : Fˣ) :
    (shiftRemDigits O k).count a = O.count a / cardPrime F ^ (k + 1) := rfl

theorem count_eq_truncDigits_add_remDigits {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) (a : Fˣ) :
    O.count a = (truncDigits O k).count a + (remDigits O k).count a := by
  simp only [truncDigits_count, remDigits_count]
  exact (Nat.add_sub_of_le (Nat.mod_le (O.count a) _)).symm

theorem remDigits_count_eq_mul_shiftRemDigits {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) (a : Fˣ) :
    (remDigits O k).count a = cardPrime F ^ (k + 1) * (shiftRemDigits O k).count a := by
  simp only [remDigits_count, shiftRemDigits_count]
  have h := Nat.div_add_mod (O.count a) (cardPrime F ^ (k + 1))
  omega

/-- Equation `(3.2)`: `G_O(x) = G_{O_{\{k\}}}(x) * G_{O^{[k]}}(x)`. -/
theorem genPoly_eq_mul_remDigits {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) :
    genPoly O = genPoly (truncDigits O k) * genPoly (remDigits O k) := by
  let _ := Fintype.ofFinite Fˣ
  rw [genPoly_def, genPoly_def, genPoly_def, genPolyFn_fintype, genPolyFn_fintype,
    genPolyFn_fintype, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← pow_add, ← count_eq_truncDigits_add_remDigits]

/-- Equation `(3.3)`: `G_{O^{[k]}}(x) = G_{O^{[k]/p^{k+1}}}(x) ^ (p ^ (k + 1))`. -/
theorem genPoly_remDigits_eq_pow {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) :
    genPoly (remDigits O k) = genPoly (shiftRemDigits O k) ^ (cardPrime F ^ (k + 1)) := by
  let _ := Fintype.ofFinite Fˣ
  rw [genPoly_def, genPoly_def, genPolyFn_fintype, genPolyFn_fintype, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [remDigits_count_eq_mul_shiftRemDigits, pow_mul, pow_right_comm]

/-- Truncation `O_{\{k\}}` at `k = Nat.log p n` recovers `O`. -/
theorem truncDigits_log_eq_self {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) :
    truncDigits O (Nat.log (cardPrime F) n) = O := by
  let _ := Fintype.ofFinite Fˣ
  ext a
  rw [truncDigits_count, Nat.mod_eq_of_lt]
  have hle : O.count a ≤ n :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans O.sum_le
  exact hle.trans_lt (Nat.lt_pow_succ_log_self (one_lt_cardPrime F) n)

theorem truncDigits_succ_eq_iff {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O P : OrbitWeight F n) (k : ℕ) :
    truncDigits O (k + 1) = truncDigits P (k + 1) ↔
      truncDigits O k = truncDigits P k ∧
        ∀ a : Fˣ, (O.count a / cardPrime F ^ (k + 1)) % cardPrime F =
          (P.count a / cardPrime F ^ (k + 1)) % cardPrime F := by
  have hp_pos : 0 < cardPrime F ^ (k + 1) := pow_pos (prime_cardPrime F).pos (k + 1)
  refine ⟨fun h ↦ ⟨?_, fun a ↦ ?_⟩, fun ⟨hk, hdig⟩ ↦ ?_⟩
  · ext a
    have ha := congrArg (fun W : OrbitWeight F n ↦ W.count a) h
    simp only [truncDigits_count] at ha ⊢
    have hdvd : cardPrime F ^ (k + 1) ∣ cardPrime F ^ (k + 2) :=
      ⟨cardPrime F, by ring⟩
    calc
      O.count a % cardPrime F ^ (k + 1) =
          (O.count a % cardPrime F ^ (k + 2)) % cardPrime F ^ (k + 1) :=
        (Nat.mod_mod_of_dvd (O.count a) hdvd).symm
      _ = (P.count a % cardPrime F ^ (k + 2)) % cardPrime F ^ (k + 1) := by rw [ha]
      _ = P.count a % cardPrime F ^ (k + 1) := Nat.mod_mod_of_dvd (P.count a) hdvd
  · have ha := congrArg (fun W : OrbitWeight F n ↦ W.count a) h
    simp only [truncDigits_count] at ha
    have hsplit : ∀ m : ℕ, m % cardPrime F ^ (k + 2) =
        m % cardPrime F ^ (k + 1) +
          cardPrime F ^ (k + 1) * ((m / cardPrime F ^ (k + 1)) % cardPrime F) := fun m ↦ by
      rw [pow_succ, Nat.mod_mul, add_comm]
    have hmod := congrArg (· / cardPrime F ^ (k + 1)) (by simpa [hsplit] using ha)
    have hlt : ∀ m : ℕ, m % cardPrime F ^ (k + 1) < cardPrime F ^ (k + 1) :=
      fun m ↦ Nat.mod_lt m hp_pos
    calc
      (O.count a / cardPrime F ^ (k + 1)) % cardPrime F =
          (O.count a % cardPrime F ^ (k + 1) +
            cardPrime F ^ (k + 1) * ((O.count a / cardPrime F ^ (k + 1)) % cardPrime F)) /
            cardPrime F ^ (k + 1) := by
        rw [mul_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt (hlt _), zero_add]
      _ = (P.count a % cardPrime F ^ (k + 1) +
            cardPrime F ^ (k + 1) * ((P.count a / cardPrime F ^ (k + 1)) % cardPrime F)) /
            cardPrime F ^ (k + 1) := by
        rw [← hsplit (O.count a), ← hsplit (P.count a), ha]
      _ = (P.count a / cardPrime F ^ (k + 1)) % cardPrime F := by
        rw [mul_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt (hlt _), zero_add]
  · ext a
    have hka := congrArg (fun W : OrbitWeight F n ↦ W.count a) hk
    simp only [truncDigits_count] at hka ⊢
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul, hka, hdig a]

end BasePDigits

section Irreplaceable

/-- `s_k^{(n)}` is irreplaceable over `F` (`def:irreplaceable`) if every symmetric separating set
in `F[x_1, ..., x_n]^{S_n}` consisting of elementary symmetric polynomials (`esymm (Fin n) F m`
for `m ∈ A`) necessarily contains `k` (`k ∈ A`). -/
def IsIrreplaceable (F : Type*) [Field F] (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧
    ∀ A : Set ℕ, A ⊆ Set.Icc 1 n →
      MvPolynomial.IsSymmSeparating (Fin n) F ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A) →
      k ∈ A

/-- Definitional unfolding of `IsIrreplaceable`. -/
theorem isIrreplaceable_def (F : Type*) [Field F] (n k : ℕ) :
    IsIrreplaceable F n k =
      (1 ≤ k ∧ k ≤ n ∧
        ∀ A : Set ℕ, A ⊆ Set.Icc 1 n →
          MvPolynomial.IsSymmSeparating (Fin n) F
            ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A) →
          k ∈ A) := rfl

end Irreplaceable

end Papers.arxiv_2211_08124
