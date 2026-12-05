module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki and Alexander Moretó,
   "On the number of constituents of products of characters", arXiv:2201.08274,
   https://arxiv.org/abs/2201.08274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Holomorph.Basic
public import Papers.arxiv_2201_08274.ProductFormula
public import Papers.arxiv_2201_08274.WreathStructure
public import TauCeti.GroupTheory.Perm.WreathProduct.Regular

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Loukaki–Moretó Counterexample to Adan-Bante's Conjecture

Main theorem, conjecture refutation, and open question of Maria Loukaki and Alexander Moretó,
*"On the number of constituents of products of characters"* (`arXiv:2201.08274`), formalized over
`Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)` and transported to `FDRep` and
`TauCeti.PermutationWreathProduct`.

## Main declarations

- Irreducible classification and faithfulness on $C_p \wr C_p$:
  `TauCeti.exists_baseLinearChar_of_characterDegree_gt_one_cyclicWreath`,
  `TauCeti.isFaithfulChar_indFDRep_baseLinearChar_iff_diagHom`,
  `TauCeti.isFaithfulChar_indFDRep_baseLinearChar_iff`.
- Loukaki–Moretó tuples and exact constituent count:
  `TauCeti.tupleA`, `TauCeti.tupleA_def`, `TauCeti.tupleA_apply`,
  `TauCeti.tupleB`, `TauCeti.tupleB_def`, `TauCeti.tupleB_apply`,
  `TauCeti.tupleProd`, `TauCeti.tupleProd_def`, `TauCeti.tupleProd_apply`,
  `TauCeti.tupleA_nonconst`, `TauCeti.sum_tupleA_ne_zero`,
  `TauCeti.tupleB_nonconst`, `TauCeti.sum_tupleB_ne_zero`, `TauCeti.tupleProd_nonconst`,
  `TauCeti.character_indFDRep_tupleA_mul_tupleB`,
  `TauCeti.irreducibleConstituents_tupleA_mul_tupleB`,
  `TauCeti.character_indFDRep_tupleProd_eq_iff`,
  `TauCeti.card_irreducibleConstituents_tupleA_mul_tupleB`.
- Main theorem, corollaries, conjecture refutation, and open question:
  `TauCeti.loukakiMoreto_theorem`, `TauCeti.loukakiMoreto_theorem_fdRep`,
  `TauCeti.loukakiMoreto_theorem_permWreath`,
  `TauCeti.AdanBanteConjectureAt`, `TauCeti.adanBanteConjectureAt_def`,
  `TauCeti.adanBanteConjectureAt_iff`, `TauCeti.AdanBanteConjecture`,
  `TauCeti.adanBanteConjecture_def`, `TauCeti.adanBanteConjecture_iff`,
  `TauCeti.not_adanBanteConjectureAt`, `TauCeti.not_adanBanteConjecture`,
  `TauCeti.LoukakiMoretoQuestionAt`, `TauCeti.loukakiMoretoQuestionAt_def`,
  `TauCeti.loukakiMoretoQuestionAt_iff`, `TauCeti.LoukakiMoretoQuestion`,
  `TauCeti.loukakiMoretoQuestion_def`, `TauCeti.loukakiMoretoQuestion_iff`,
  `TauCeti.loukakiMoretoQuestionAt_two`, `TauCeti.loukakiMoretoQuestionAt_three`,
  `TauCeti.loukakiMoreto_witness_satisfies_question`.

## Source correspondence

- `arXiv:2201.08274`:
  - Main theorem (`\begin{thm}`): `TauCeti.loukakiMoreto_theorem`,
    `TauCeti.loukakiMoreto_theorem_fdRep`, `TauCeti.loukakiMoreto_theorem_permWreath`.
  - Proof classification, faithfulness criterion, and constituent enumeration:
    `TauCeti.exists_baseLinearChar_of_characterDegree_gt_one_cyclicWreath`,
    `TauCeti.isFaithfulChar_indFDRep_baseLinearChar_iff`,
    `TauCeti.character_indFDRep_tupleA_mul_tupleB`,
    `TauCeti.irreducibleConstituents_tupleA_mul_tupleB`,
    `TauCeti.character_indFDRep_tupleProd_eq_iff`,
    `TauCeti.card_irreducibleConstituents_tupleA_mul_tupleB`.
  - Refutation of Adan-Bante's conjecture and modified question (`\begin{que}`):
    `TauCeti.AdanBanteConjectureAt`, `TauCeti.AdanBanteConjecture`,
    `TauCeti.not_adanBanteConjectureAt`, `TauCeti.not_adanBanteConjecture`,
    `TauCeti.LoukakiMoretoQuestionAt`, `TauCeti.LoukakiMoretoQuestion`,
    `TauCeti.loukakiMoretoQuestionAt_two`, `TauCeti.loukakiMoretoQuestionAt_three`,
    `TauCeti.loukakiMoreto_witness_satisfies_question`.
-/

@[expose] public section

namespace Papers.arxiv_2201_08274

open TauCeti

/-! ### Section 1: Non-Linear Irreducible Characters and Faithfulness on $C_p \wr C_p$ -/

section ClassificationAndFaithfulness

/-- Every irreducible complex character `χ` of $C_p \wr C_p$ either has degree `1` or has degree
`p` and is induced from a non-constant base linear character
`RegularWreathProduct.baseLinearChar hε.pow_eq_one i`. -/
theorem exists_baseLinearChar_of_characterDegree_gt_one_cyclicWreath (p : ℕ) [Fact p.Prime]
    {ε : ℂˣ} (hε : IsPrimitiveRoot ε p)
    {χ : Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p) → ℂ}
    (hχ : χ ∈ irreducibleCharacters ℂ (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p))) :
    χ 1 = 1 ∨
      (χ 1 = (p : ℂ) ∧
        ∃ i : ZMod p → ZMod p, (∃ x y : ZMod p, i x ≠ i y) ∧
          χ = (indFDRep (FDRep.ofLinearCharacter
            (baseLinearChar hε.pow_eq_one i))).character) := by
  rcases exists_indFDRep_ofLinearCharacter_of_normal_abelian_prime_index
      (index_baseSubgroup_cyclicWreath p) hχ with
    hdeg1 | ⟨hdegp, lam, -, rfl⟩
  · exact Or.inl hdeg1
  · refine Or.inr ⟨hdegp, ?_⟩
    let i : ZMod p → ZMod p := (baseLinearCharEquiv hε).symm lam
    have hlam : baseLinearChar hε.pow_eq_one i = lam := by
      rw [← baseLinearCharEquiv_apply hε]
      exact (baseLinearCharEquiv hε).apply_symm_apply lam
    refine ⟨i, ?_, by rw [hlam]⟩
    exact (indFDRep_baseLinearChar_mem_irreducibleCharacters_iff hε i).mp
      (by rwa [hlam])

/-- A non-linear irreducible character of $C_p \wr C_p$ induced from
`RegularWreathProduct.baseLinearChar hε.pow_eq_one i` is faithful if and only if it does not agree
with its degree on the central generator
`RegularWreathProduct.diagHom _ _ (Multiplicative.ofAdd 1)`. -/
theorem isFaithfulChar_indFDRep_baseLinearChar_iff_diagHom (p : ℕ) [Fact p.Prime] {ε : ℂˣ}
    (hε : IsPrimitiveRoot ε p) {i : ZMod p → ZMod p} (hnc : ∃ x y : ZMod p, i x ≠ i y) :
    IsFaithfulChar
        (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε.pow_eq_one i))).character ↔
      (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε.pow_eq_one i))).character
          (diagHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
            (Multiplicative.ofAdd 1)) ≠
        (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε.pow_eq_one i))).character 1 := by
  let P := Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)
  let z₀ : P :=
    diagHom (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
      (Multiplicative.ofAdd 1)
  have hz₀ : z₀ ≠ 1 := by
    intro h1
    have hleft : z₀.left (Multiplicative.ofAdd 0) = 1 := congrArg (fun w : P ↦ w.left _) h1
    rw [diagHom_left] at hleft
    have h10 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd hleft
    exact one_ne_zero h10
  have hZ_le : ∀ N : Subgroup P, N.Normal → N ≠ ⊥ → Subgroup.zpowers z₀ ≤ N := fun N _ hN ↦ by
    rw [← center_cyclicWreath_eq_zpowers p]
    exact center_le_of_normal_ne_bot_cyclicWreath p hN
  have hirr : (indFDRep (FDRep.ofLinearCharacter
      (baseLinearChar hε.pow_eq_one i))).character ∈
      irreducibleCharacters ℂ P :=
    (indFDRep_baseLinearChar_mem_irreducibleCharacters_iff hε i).mpr hnc
  exact isFaithfulChar_mem_irreducibleCharacters_of_unique_min_normal_zpowers hz₀ hZ_le hirr

/-- A non-linear irreducible character of $C_p \wr C_p$ induced from
`baseLinearChar hε.pow_eq_one i` is faithful if and only if the tuple sum
`∑ x : ZMod p, i x` is nonzero modulo `p`. -/
theorem isFaithfulChar_indFDRep_baseLinearChar_iff (p : ℕ) [Fact p.Prime] {ε : ℂˣ}
    (hε : IsPrimitiveRoot ε p) {i : ZMod p → ZMod p} (hnc : ∃ x y : ZMod p, i x ≠ i y) :
    IsFaithfulChar
        (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε.pow_eq_one i))).character ↔
      ∑ x : ZMod p, i x ≠ 0 := by
  rw [isFaithfulChar_indFDRep_baseLinearChar_iff_diagHom p hε hnc,
    character_indFDRep_baseLinearChar_diagHom,
    character_indFDRep_ofLinearCharacter_apply_one,
    index_baseSubgroup_cyclicWreath]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let s : ZMod p := ∑ x : ZMod p, i x
  have hmul_ne : (p : ℂ) * (ε : ℂ) ^ s.val ≠ (p : ℂ) ↔ ε ^ s.val ≠ 1 := by
    rw [ne_eq, ne_eq, not_iff_not]
    constructor
    · intro h
      have h1 : (ε : ℂ) ^ s.val = 1 :=
        mul_left_cancel₀ hp0 (by simpa [mul_one] using h)
      exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)
    · intro h
      have h1 : (ε : ℂ) ^ s.val = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
      rw [h1, mul_one]
  rw [hmul_ne, ne_eq, ne_eq, not_iff_not, hε.pow_eq_one_iff_dvd]
  constructor
  · intro hdvd
    exact (ZMod.val_eq_zero s).mp (Nat.eq_zero_of_dvd_of_lt hdvd s.val_lt)
  · intro hs0
    have hs' : s = 0 := hs0
    rw [hs', ZMod.val_zero]
    exact dvd_zero p

end ClassificationAndFaithfulness

/-! ### Section 2: The Loukaki–Moretó Tuples and Exact Constituent Count -/

section LoukakiMoretoTuples

private lemma zmod_natCast_ne_zero_of_lt (p n : ℕ) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt hn0 hnp)

/-- The first Loukaki–Moretó exponent tuple `(1, 0, ..., 0)` in `ZMod p → ZMod p`. -/
def tupleA (p : ℕ) : ZMod p → ZMod p :=
  Pi.single 0 1

/-- Defining formula for `TauCeti.tupleA`. -/
theorem tupleA_def (p : ℕ) : tupleA p = Pi.single 0 1 := rfl

/-- Pointwise evaluation of `TauCeti.tupleA`. -/
@[simp, grind =]
theorem tupleA_apply (p : ℕ) (x : ZMod p) : tupleA p x = if x = 0 then 1 else 0 := by
  rw [tupleA_def, Pi.single_apply]

/-- The second Loukaki–Moretó exponent tuple `(1, 1, 0, ..., 0)` in `ZMod p → ZMod p`. -/
def tupleB (p : ℕ) : ZMod p → ZMod p :=
  Pi.single 0 1 + Pi.single 1 1

/-- Defining formula for `TauCeti.tupleB`. -/
theorem tupleB_def (p : ℕ) : tupleB p = Pi.single 0 1 + Pi.single 1 1 := rfl

/-- Pointwise evaluation of `TauCeti.tupleB`. -/
@[simp, grind =]
theorem tupleB_apply (p : ℕ) (x : ZMod p) :
    tupleB p x = (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) := by
  rw [tupleB_def, Pi.add_apply, Pi.single_apply, Pi.single_apply]

/-- The product summand exponent tuple `tupleB p + Pi.single r 1` in `ZMod p → ZMod p` indexed by
shift `r : ZMod p`. -/
def tupleProd (p : ℕ) (r : ZMod p) : ZMod p → ZMod p :=
  tupleB p + Pi.single r 1

/-- Defining formula for `TauCeti.tupleProd`. -/
theorem tupleProd_def (p : ℕ) (r : ZMod p) : tupleProd p r = tupleB p + Pi.single r 1 := rfl

/-- Pointwise evaluation of `TauCeti.tupleProd`. -/
@[simp, grind =]
theorem tupleProd_apply (p : ℕ) (r x : ZMod p) :
    tupleProd p r x =
      (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) + (if x = r then 1 else 0) := by
  rw [tupleProd_def, Pi.add_apply, tupleB_apply, Pi.single_apply]

/-- For every prime `p`, `TauCeti.tupleA p` is non-constant. -/
theorem tupleA_nonconst (p : ℕ) [Fact p.Prime] : ∃ x y : ZMod p, tupleA p x ≠ tupleA p y := by
  refine ⟨0, 1, ?_⟩
  simp

/-- For every prime `p`, the coordinate sum of `TauCeti.tupleA p` is `1 ≠ 0` in `ZMod p`. -/
theorem sum_tupleA_ne_zero (p : ℕ) [Fact p.Prime] : ∑ x : ZMod p, tupleA p x ≠ 0 := by
  have hsum : ∑ x : ZMod p, tupleA p x = 1 := by
    simp
  rw [hsum]
  exact one_ne_zero

/-- For every prime `p ≥ 3`, `TauCeti.tupleB p` is non-constant. -/
theorem tupleB_nonconst (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ x y : ZMod p, tupleB p x ≠ tupleB p y := by
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt p 2 (by decide) (by omega)
  have h2ne1 : (2 : ZMod p) ≠ 1 := fun h ↦
    one_ne_zero (α := ZMod p) (by linear_combination h)
  refine ⟨0, 2, ?_⟩
  simp [h2ne0, h2ne1]

/-- For every prime `p ≥ 3`, the coordinate sum of `TauCeti.tupleB p` is `2 ≠ 0` in `ZMod p`. -/
theorem sum_tupleB_ne_zero (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∑ x : ZMod p, tupleB p x ≠ 0 := by
  have hsum : ∑ x : ZMod p, tupleB p x = 2 := by
    simp [Finset.sum_add_distrib]
    norm_num
  rw [hsum]
  simpa using zmod_natCast_ne_zero_of_lt p 2 (by decide) (by omega)

/-- For every prime `p ≥ 5` and every `r : ZMod p`, `TauCeti.tupleProd p r` is non-constant. -/
theorem tupleProd_nonconst (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (r : ZMod p) :
    ∃ x y : ZMod p, tupleProd p r x ≠ tupleProd p r y := by
  have hnot : ∃ z : ZMod p, z ∉ ({0, 1, r} : Finset (ZMod p)) := by
    by_contra! hsub
    have huniv : (Finset.univ : Finset (ZMod p)) ⊆ {0, 1, r} := fun z _ ↦ hsub z
    have hcard := Finset.card_le_card huniv
    rw [Finset.card_univ, ZMod.card] at hcard
    have hle3 : ({0, 1, r} : Finset (ZMod p)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_singleton _).le)))
    omega
  obtain ⟨z, hz⟩ := hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  rcases hz with ⟨hz0, hz1, hzr⟩
  refine ⟨0, z, ?_⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt p 2 (by decide) (by omega)
  by_cases hr0 : r = 0
  · simp [hr0, hz0, hz1]
    norm_num [h2ne0]
  · simp [Ne.symm hr0, hz0, hz1, hzr]

/-- **Product decomposition for the Loukaki–Moretó characters**: the product of the characters
induced from `tupleA p` and `tupleB p` equals
`∑ r : ZMod p, Ind (baseLinearChar hε (tupleProd p r))`. -/
theorem character_indFDRep_tupleA_mul_tupleB {p : ℕ} [NeZero p] {ε : ℂˣ} (hε : ε ^ p = 1) :
    (indFDRep (FDRep.ofLinearCharacter
        (baseLinearChar hε (tupleA p)))).character *
        (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε (tupleB p)))).character =
      ∑ r : ZMod p,
        (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε (tupleProd p r)))).character := by
  classical
  let P := Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)
  let N := baseSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
  let _ : Fintype (P ⧸ N) := N.fintypeQuotientOfFiniteIndex
  rw [character_indFDRep_ofLinearCharacter_mul]
  let e : P ⧸ N ≃ ZMod p :=
    (quotientBaseMulEquiv (Multiplicative (ZMod p))
      (Multiplicative (ZMod p))).toEquiv.trans Multiplicative.toAdd
  refine Fintype.sum_equiv e _ _ fun t ↦ ?_
  have ht_right : Multiplicative.toAdd t.out.right = e t := by
    have hmk : QuotientGroup.mk t.out = t := QuotientGroup.out_eq' t
    change Multiplicative.toAdd t.out.right =
      Multiplicative.toAdd (quotientBaseMulEquiv
        (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) t)
    conv_rhs => rw [← hmk, quotientBaseMulEquiv_mk]
  have hshift : (fun y : ZMod p ↦ tupleA p (y - Multiplicative.toAdd t.out.right)) =
      Pi.single (e t) 1 := by
    funext y
    simp only [tupleA_apply, Pi.single_apply, ht_right, sub_eq_zero]
  have hlin : conjLinearChar t.out (baseLinearChar hε (tupleA p)) *
      baseLinearChar hε (tupleB p) =
      baseLinearChar hε (tupleProd p (e t)) := by
    rw [conjLinearChar_baseLinearChar, hshift,
      ← baseLinearChar_add, add_comm, ← tupleProd_def]
  rw [hlin]

/-- For every prime `p ≥ 5` and primitive `p`-th root of unity `ε`, the irreducible constituents of
the Loukaki–Moretó character product are precisely the induced characters from `tupleProd p r` for
`r : ZMod p`. -/
theorem irreducibleConstituents_tupleA_mul_tupleB (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) {ε : ℂˣ}
    (hε : IsPrimitiveRoot ε p) :
    irreducibleConstituents ℂ
        ((indFDRep (FDRep.ofLinearCharacter
            (baseLinearChar hε.pow_eq_one (tupleA p)))).character *
          (indFDRep (FDRep.ofLinearCharacter
            (baseLinearChar hε.pow_eq_one (tupleB p)))).character) =
      Set.range fun r : ZMod p ↦
        (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε.pow_eq_one (tupleProd p r)))).character := by
  classical
  let P := Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)
  let _ : Invertible (Nat.card P : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let V : ZMod p → FDRep ℂ P := fun r ↦
    indFDRep (FDRep.ofLinearCharacter
      (baseLinearChar hε.pow_eq_one (tupleProd p r)))
  rw [character_indFDRep_tupleA_mul_tupleB hε.pow_eq_one,
    irreducibleConstituents_sum_character Finset.univ V]
  ext χ
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_range]
  refine exists_congr fun r ↦ ?_
  have hirr : (V r).character ∈ irreducibleCharacters ℂ P :=
    (indFDRep_baseLinearChar_mem_irreducibleCharacters_iff hε
      (tupleProd p r)).mpr (tupleProd_nonconst p hp r)
  rw [irreducibleConstituents_eq_singleton_of_mem hirr, Set.mem_singleton_iff, eq_comm]

private lemma tupleProd_shift_neg_one {p : ℕ} (y : ZMod p) :
    tupleProd p (-1) (y - 1) = tupleProd p 2 y := by
  simp only [tupleProd_apply]
  have h1 : (y - 1 = 0) ↔ (y = 1) := sub_eq_zero
  have h2 : (y - 1 = 1) ↔ (y = 2) := by
    constructor <;> intro h <;> linear_combination h
  have h3 : (y - 1 = -1) ↔ (y = 0) := by
    constructor <;> intro h <;> linear_combination h
  simp only [h1, h2, h3]
  abel

private lemma tupleProd_eq_two_iff {p : ℕ} (hp : 5 ≤ p) (r y : ZMod p) :
    tupleProd p r y = 2 ↔ (r = 0 ∧ y = 0) ∨ (r = 1 ∧ y = 1) := by
  have h10 : (1 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt p 1 (by decide) (by omega)
  have h20 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt p 2 (by decide) (by omega)
  have h21 : (2 : ZMod p) ≠ 1 := fun h ↦ h10 (by linear_combination h)
  simp only [tupleProd_apply]
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hr0 : r = 0
    · simp [hr0, h10.symm]; ring
    · simp [Ne.symm hr0, h10.symm, h21.symm, hr0]
  · by_cases hy1 : y = 1
    · subst hy1
      by_cases hr1 : r = 1
      · simp [hr1, h10]; ring
      · simp [Ne.symm hr1, h10, h21.symm, hr1]
    · by_cases hyr : y = r
      · subst hyr
        simp [hy0, hy1, h21.symm]
      · simp [hy0, hy1, hyr, h20.symm]

private noncomputable def tupleSupport (p : ℕ) (r : ZMod p) : Finset (ZMod p) :=
  {0, 1, r}

private noncomputable def tupleAdj (p : ℕ) (r : ZMod p) : Finset (ZMod p) :=
  (tupleSupport p r).filter fun y ↦ y + 1 ∈ tupleSupport p r

private lemma mem_tupleSupport_iff_tupleProd_eq_one {p : ℕ} (hp : 5 ≤ p) {r : ZMod p}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (y : ZMod p) :
    tupleProd p r y = 1 ↔ y ∈ tupleSupport p r := by
  have h10 : (1 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt p 1 (by decide) (by omega)
  simp only [tupleProd_apply, tupleSupport, Finset.mem_insert, Finset.mem_singleton]
  by_cases hy0 : y = 0
  · subst hy0
    simp [h10.symm, Ne.symm hr0]
  · by_cases hy1 : y = 1
    · subst hy1
      simp [h10, Ne.symm hr1]
    · by_cases hyr : y = r
      · subst hyr
        simp [hr0, hr1]
      · simp [hy0, hy1, hyr, h10.symm]

private lemma tupleAdj_eq {p : ℕ} (hp : 5 ≤ p) {r : ZMod p} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    tupleAdj p r =
      if r = 2 then {0, 1} else if r = -1 then {-1, 0} else {0} := by
  have h10 : (1 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt p 1 (by decide) (by omega)
  have h20 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt p 2 (by decide) (by omega)
  have h2neg1 : (2 : ZMod p) ≠ -1 := fun h ↦ by
    have h30 : (3 : ZMod p) ≠ 0 := by
      simpa using zmod_natCast_ne_zero_of_lt p 3 (by decide) (by omega)
    exact h30 (by linear_combination h)
  have mem_iff : ∀ y : ZMod p, y ∈ tupleAdj p r ↔
      y = 0 ∨ (r = 2 ∧ y = 1) ∨ (r = -1 ∧ y = -1) := by
    intro y
    simp only [tupleAdj, tupleSupport, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hy1⟩
      rcases hy with hy0 | hy1' | hyr
      · rw [hy0]; exact Or.inl rfl
      · rw [hy1'] at hy1 ⊢
        rcases hy1 with h | h | h
        · exact absurd (by linear_combination h : (2 : ZMod p) = 0) h20
        · exact absurd (by linear_combination h : (1 : ZMod p) = 0) h10
        · exact Or.inr (Or.inl ⟨by linear_combination -h, rfl⟩)
      · rw [hyr] at hy1 ⊢
        rcases hy1 with h | h | h
        · exact Or.inr (Or.inr ⟨by linear_combination h, by linear_combination h⟩)
        · exact absurd (by linear_combination h : r = 0) hr0
        · exact absurd (by linear_combination h : (1 : ZMod p) = 0) h10
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr (Or.inl (by ring))⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (by ring))⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inl (by ring)⟩
  split_ifs with hr2 hrn1
  · ext y
    rw [mem_iff]
    simp [hr2, h2neg1]
  · ext y
    rw [mem_iff]
    simp [hrn1, h2neg1.symm, or_comm]
  · ext y
    rw [mem_iff]
    simp [hr2, hrn1]

/-- For prime `p ≥ 5` and primitive `p`-th root of unity `ε`, two induced characters from
`tupleProd p r₁` and `tupleProd p r₂` are equal if and only if `r₁ = r₂` or `{r₁, r₂} = {2, -1}`. -/
theorem character_indFDRep_tupleProd_eq_iff (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) {ε : ℂˣ}
    (hε : IsPrimitiveRoot ε p) (r₁ r₂ : ZMod p) :
    (indFDRep (FDRep.ofLinearCharacter
        (baseLinearChar hε.pow_eq_one (tupleProd p r₁)))).character =
        (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε.pow_eq_one (tupleProd p r₂)))).character ↔
      r₁ = r₂ ∨ (r₁ = 2 ∧ r₂ = -1) ∨ (r₁ = -1 ∧ r₂ = 2) := by
  rw [character_indFDRep_ofLinearCharacter_eq_iff]
  simp_rw [conjLinearChar_baseLinearChar_eq_iff hε]
  constructor
  · rintro ⟨g, hg⟩
    let s : ZMod p := Multiplicative.toAdd g.right
    have hs : ∀ y : ZMod p, tupleProd p r₁ (y - s) = tupleProd p r₂ y := hg
    have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have h20 : (2 : ZMod p) ≠ 0 := by
      simpa using zmod_natCast_ne_zero_of_lt p 2 (by decide) (by omega)
    have h21 : (2 : ZMod p) ≠ 1 := fun h ↦ h10 (by linear_combination h)
    have hneg10 : (-1 : ZMod p) ≠ 0 := fun h ↦ h10 (by linear_combination -h)
    have hneg11 : (-1 : ZMod p) ≠ 1 := fun h ↦ h20 (by linear_combination -h)
    have htwo_eq : ∀ {a : ZMod p}, (∃ y, tupleProd p a y = 2) ↔ a = 0 ∨ a = 1 := by
      intro a
      constructor
      · rintro ⟨y, hy⟩
        rcases (tupleProd_eq_two_iff hp a y).mp hy with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, (tupleProd_eq_two_iff hp 0 0).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨1, (tupleProd_eq_two_iff hp 1 1).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    have htwo12 : (∃ y, tupleProd p r₁ y = 2) ↔ (∃ y, tupleProd p r₂ y = 2) :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨y + s, by rw [← hs (y + s), add_sub_cancel_right, hy]⟩,
       fun ⟨y, hy⟩ ↦ ⟨y - s, by rw [hs y, hy]⟩⟩
    rw [htwo_eq (a := r₁), htwo_eq (a := r₂)] at htwo12
    by_cases hr₁01 : r₁ = 0 ∨ r₁ = 1
    · have hr₂01 : r₂ = 0 ∨ r₂ = 1 := htwo12.mp hr₁01
      rcases hr₁01 with rfl | rfl <;> rcases hr₂01 with rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have h2 := hs 1
        have h21' : tupleProd p 0 (1 - s) = 2 := by
          rw [h2]
          exact (tupleProd_eq_two_iff hp 1 1).mpr (Or.inr ⟨rfl, rfl⟩)
        have hs1 : s = 1 := by
          rcases (tupleProd_eq_two_iff hp 0 (1 - s)).mp h21' with ⟨_, h⟩ | ⟨h, _⟩
          · linear_combination -h
          · exact absurd h h10.symm
        have h0 := hs 0
        rw [hs1, zero_sub] at h0
        simp [tupleProd_apply, hneg10, hneg11, h10.symm] at h0
      · exfalso
        have h2 := hs 0
        have h20' : tupleProd p 1 (0 - s) = 2 := by
          rw [h2]
          exact (tupleProd_eq_two_iff hp 0 0).mpr (Or.inl ⟨rfl, rfl⟩)
        have hs1 : s = -1 := by
          rcases (tupleProd_eq_two_iff hp 1 (0 - s)).mp h20' with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h h10
          · linear_combination -h
        have h1 := hs 1
        rw [hs1, sub_neg_eq_add] at h1
        have h2eq1 : (1 + 1 : ZMod p) = 2 := by ring
        rw [h2eq1] at h1
        simp [tupleProd_apply, h20, h21, h10.symm] at h1
      · exact Or.inl rfl
    · have hr₂01 : ¬ (r₂ = 0 ∨ r₂ = 1) := mt htwo12.mpr hr₁01
      push Not at hr₁01 hr₂01
      have hsup : ∀ y : ZMod p, y - s ∈ tupleSupport p r₁ ↔ y ∈ tupleSupport p r₂ := fun y ↦ by
        rw [← mem_tupleSupport_iff_tupleProd_eq_one hp hr₁01.1 hr₁01.2,
          ← mem_tupleSupport_iff_tupleProd_eq_one hp hr₂01.1 hr₂01.2, hs y]
      have hadj : ∀ y : ZMod p, y - s ∈ tupleAdj p r₁ ↔ y ∈ tupleAdj p r₂ := fun y ↦ by
        simp only [tupleAdj, Finset.mem_filter]
        have hplus : y - s + 1 = y + 1 - s := by ring
        rw [hsup y, hplus, hsup (y + 1)]
      have hadj_card : (tupleAdj p r₁).card = (tupleAdj p r₂).card := by
        refine Finset.card_bij (fun y _ ↦ y + s) ?_ ?_ ?_
        · intro y hy
          rw [← hadj (y + s), add_sub_cancel_right]
          exact hy
        · intro a _ b _ hab
          exact add_right_cancel hab
        · intro y hy
          refine ⟨y - s, (hadj y).mpr hy, sub_add_cancel y s⟩
      have hcard_eq_two : ∀ {r : ZMod p}, r ≠ 0 → r ≠ 1 →
          ((tupleAdj p r).card = 2 ↔ r = 2 ∨ r = -1) := by
        intro r hr0 hr1
        rw [tupleAdj_eq hp hr0 hr1]
        split_ifs with hr2 hrn1
        · simp [hr2, Finset.card_pair h10.symm]
        · simp [hrn1, Finset.card_pair hneg10]
        · simp [hr2, hrn1]
      by_cases h1in : r₁ = 2 ∨ r₁ = -1
      · have hcard1 : (tupleAdj p r₁).card = 2 :=
          (hcard_eq_two hr₁01.1 hr₁01.2).mpr h1in
        have h2in : r₂ = 2 ∨ r₂ = -1 :=
          (hcard_eq_two hr₂01.1 hr₂01.2).mp (hadj_card.symm.trans hcard1)
        rcases h1in with rfl | rfl <;> rcases h2in with rfl | rfl <;> simp
      · have hcard1_ne : (tupleAdj p r₁).card ≠ 2 :=
          mt (hcard_eq_two hr₁01.1 hr₁01.2).mp h1in
        have h2in : ¬ (r₂ = 2 ∨ r₂ = -1) :=
          mt (hcard_eq_two hr₂01.1 hr₂01.2).mpr (hadj_card ▸ hcard1_ne)
        push Not at h1in h2in
        have hadj1 : tupleAdj p r₁ = {0} := by
          rw [tupleAdj_eq hp hr₁01.1 hr₁01.2]
          simp [h1in.1, h1in.2]
        have hadj2 : tupleAdj p r₂ = {0} := by
          rw [tupleAdj_eq hp hr₂01.1 hr₂01.2]
          simp [h2in.1, h2in.2]
        have h0in2 : (0 : ZMod p) ∈ tupleAdj p r₂ := hadj2 ▸ Finset.mem_singleton_self 0
        have hs0 : s = 0 := by
          have h0in1 : 0 - s ∈ tupleAdj p r₁ := (hadj 0).mpr h0in2
          rw [hadj1, Finset.mem_singleton] at h0in1
          linear_combination -h0in1
        have hmem_r1 : r₁ ∈ tupleSupport p r₂ := by
          rw [← hsup r₁, hs0, sub_zero]
          simp [tupleSupport]
        simp only [tupleSupport, Finset.mem_insert, Finset.mem_singleton] at hmem_r1
        rcases hmem_r1 with h | h | h
        · exact absurd h hr₁01.1
        · exact absurd h hr₁01.2
        · exact Or.inl h
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨1, fun y ↦ ?_⟩
      simp
    · refine ⟨RegularWreathProduct.inl (Multiplicative.ofAdd (-1 : ZMod p)), fun y ↦ ?_⟩
      simp only [RegularWreathProduct.right_inl, toAdd_ofAdd, sub_neg_eq_add]
      have h := tupleProd_shift_neg_one (p := p) (y + 1)
      rw [add_sub_cancel_right] at h
      exact h.symm
    · refine ⟨RegularWreathProduct.inl (Multiplicative.ofAdd (1 : ZMod p)), fun y ↦ ?_⟩
      simp only [RegularWreathProduct.right_inl, toAdd_ofAdd]
      exact tupleProd_shift_neg_one y

/-- For every prime `p ≥ 5` and primitive `p`-th root of unity `ε`, the Loukaki–Moretó product
character has exactly `p - 1` distinct irreducible constituents. -/
theorem card_irreducibleConstituents_tupleA_mul_tupleB (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    {ε : ℂˣ} (hε : IsPrimitiveRoot ε p) :
    Nat.card (irreducibleConstituents ℂ
      ((indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε.pow_eq_one (tupleA p)))).character *
        (indFDRep (FDRep.ofLinearCharacter
          (baseLinearChar hε.pow_eq_one (tupleB p)))).character)) =
      p - 1 := by
  rw [irreducibleConstituents_tupleA_mul_tupleB p hp hε]
  let P := Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)
  let f : ZMod p → P → ℂ := fun r ↦
    (indFDRep (FDRep.ofLinearCharacter
      (baseLinearChar hε.pow_eq_one (tupleProd p r)))).character
  let g : {r : ZMod p // r ≠ -1} → Set.range f := fun r ↦ ⟨f r.1, r.1, rfl⟩
  have h2neg1 : (2 : ZMod p) ≠ -1 := fun h ↦ by
    have h30 : (3 : ZMod p) ≠ 0 := by
      simpa using zmod_natCast_ne_zero_of_lt p 3 (by decide) (by omega)
    exact h30 (by linear_combination h)
  have hbij : Function.Bijective g := by
    refine ⟨fun a b hab ↦ Subtype.ext ?_, fun ⟨χ, r, hr⟩ ↦ ?_⟩
    · have hfeq : f a.1 = f b.1 := congrArg Subtype.val hab
      rcases (character_indFDRep_tupleProd_eq_iff p hp hε a.1 b.1).mp hfeq with
        h | ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h b.2
      · exact absurd h a.2
    · by_cases hrn1 : r = -1
      · refine ⟨⟨2, h2neg1⟩, Subtype.ext ?_⟩
        have h2 : f 2 = f (-1) :=
          (character_indFDRep_tupleProd_eq_iff p hp hε 2 (-1)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact h2.trans (by rw [← hrn1, hr])
      · exact ⟨⟨r, hrn1⟩, Subtype.ext hr⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun r : ZMod p ↦ r = -1), ZMod.card, Fintype.card_unique]

end LoukakiMoretoTuples

/-! ### Section 3: Main Theorem, Corollaries, Conjecture Refutation, and Open Question -/

section MainResults

/-- **Main theorem of Loukaki–Moretó**: for every prime `p ≥ 5`, the wreath product $C_p \wr C_p$
admits faithful complex irreducible characters `φ` and `ψ` whose product `φ * ψ` has exactly
`p - 1` distinct irreducible constituents. -/
theorem loukakiMoreto_theorem (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ φ ψ : Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p) → ℂ,
      φ ∈ irreducibleCharacters ℂ (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) ∧
      ψ ∈ irreducibleCharacters ℂ (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) ∧
      IsFaithfulChar φ ∧ IsFaithfulChar ψ ∧
      Nat.card (irreducibleConstituents ℂ (φ * ψ)) = p - 1 := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let ε₀ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / p)) (Complex.exp_ne_zero _)
  have hε₀ : IsPrimitiveRoot ε₀ p :=
    IsPrimitiveRoot.coe_units_iff.mp (by simpa [ε₀] using Complex.isPrimitiveRoot_exp p hp_ne)
  let φ := (indFDRep (FDRep.ofLinearCharacter
    (baseLinearChar hε₀.pow_eq_one (tupleA p)))).character
  let ψ := (indFDRep (FDRep.ofLinearCharacter
    (baseLinearChar hε₀.pow_eq_one (tupleB p)))).character
  have h3p : 3 ≤ p := by omega
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (indFDRep_baseLinearChar_mem_irreducibleCharacters_iff hε₀
      (tupleA p)).mpr (tupleA_nonconst p)
  · exact (indFDRep_baseLinearChar_mem_irreducibleCharacters_iff hε₀
      (tupleB p)).mpr (tupleB_nonconst p h3p)
  · exact (isFaithfulChar_indFDRep_baseLinearChar_iff p hε₀
      (tupleA_nonconst p)).mpr (sum_tupleA_ne_zero p)
  · exact (isFaithfulChar_indFDRep_baseLinearChar_iff p hε₀
      (tupleB_nonconst p h3p)).mpr (sum_tupleB_ne_zero p h3p)
  · exact card_irreducibleConstituents_tupleA_mul_tupleB p hp hε₀

/-- Bundled `FDRep` form of the Loukaki–Moretó theorem: for every prime `p ≥ 5`, there exist simple
faithful representations `Φ, Ψ : FDRep ℂ (C_p ≀ C_p)` whose character product has exactly `p - 1`
distinct irreducible constituents. -/
theorem loukakiMoreto_theorem_fdRep (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ Φ Ψ : FDRep ℂ (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)),
      CategoryTheory.Simple Φ ∧ CategoryTheory.Simple Ψ ∧
      Function.Injective Φ.ρ ∧ Function.Injective Ψ.ρ ∧
      Nat.card (irreducibleConstituents ℂ (Φ.character * Ψ.character)) = p - 1 := by
  obtain ⟨φ, ψ, hφ, hψ, hfφ, hfψ, hcard⟩ := loukakiMoreto_theorem p hp
  obtain ⟨n₁, ρ₁, hρ₁, hφ_eq⟩ := mem_irreducibleCharacters_iff.mp hφ
  obtain ⟨n₂, ρ₂, hρ₂, hψ_eq⟩ := mem_irreducibleCharacters_iff.mp hψ
  let Φ : FDRep ℂ (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) := FDRep.of ρ₁
  let Ψ : FDRep ℂ (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) := FDRep.of ρ₂
  have hΦs : CategoryTheory.Simple Φ :=
    (FDRep.simple_iff_isIrreducible Φ).mpr (by rw [FDRep.of_ρ']; exact hρ₁)
  have hΨs : CategoryTheory.Simple Ψ :=
    (FDRep.simple_iff_isIrreducible Ψ).mpr (by rw [FDRep.of_ρ']; exact hρ₂)
  have hΦc : Φ.character = φ := (FDRep.character_of ρ₁).trans hφ_eq
  have hΨc : Ψ.character = ψ := (FDRep.character_of ρ₂).trans hψ_eq
  have hΦinj : Function.Injective Φ.ρ := (isFaithfulChar_iff_injective Φ).mp (by rwa [hΦc])
  have hΨinj : Function.Injective Ψ.ρ := (isFaithfulChar_iff_injective Ψ).mp (by rwa [hΨc])
  exact ⟨Φ, Ψ, hΦs, hΨs, hΦinj, hΨinj, by rw [hΦc, hΨc, hcard]⟩

/-- Permutation-wreath-product form of the Loukaki–Moretó theorem on
`TauCeti.PermutationWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
(Multiplicative (ZMod p))`. -/
theorem loukakiMoreto_theorem_permWreath (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ φ ψ : PermutationWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
        (Multiplicative (ZMod p)) → ℂ,
      φ ∈ irreducibleCharacters ℂ
        (PermutationWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
          (Multiplicative (ZMod p))) ∧
      ψ ∈ irreducibleCharacters ℂ
        (PermutationWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
          (Multiplicative (ZMod p))) ∧
      IsFaithfulChar φ ∧ IsFaithfulChar ψ ∧
      Nat.card (irreducibleConstituents ℂ (φ * ψ)) = p - 1 := by
  obtain ⟨φ, ψ, hφ, hψ, hfφ, hfψ, hcard⟩ := loukakiMoreto_theorem p hp
  let e : PermutationWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
      (Multiplicative (ZMod p)) ≃*
      (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) :=
    permutationWreathProductEquivRegular (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
  refine ⟨φ ∘ e, ψ ∘ e,
    (irreducibleCharacters_comp_mulEquiv_iff e φ).mpr hφ,
    (irreducibleCharacters_comp_mulEquiv_iff e ψ).mpr hψ,
    (isFaithfulChar_comp_mulEquiv_iff e φ).mpr hfφ,
    (isFaithfulChar_comp_mulEquiv_iff e ψ).mpr hfψ, ?_⟩
  change Nat.card (irreducibleConstituents ℂ ((φ * ψ) ∘ e)) = p - 1
  rw [card_irreducibleConstituents_comp_mulEquiv e (φ * ψ), hcard]

/-- Adan-Bante's conjecture at prime `p`: for every finite `p`-group `P` and every pair of faithful
irreducible complex characters `φ, ψ` of `P`, if `φ * ψ` has strictly more than `(p + 1) / 2`
distinct irreducible constituents, then it has at least `p` irreducible constituents. -/
def AdanBanteConjectureAt (p : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Fintype P], IsPGroup p P →
    ∀ φ ψ : P → ℂ, φ ∈ irreducibleCharacters ℂ P → ψ ∈ irreducibleCharacters ℂ P →
      IsFaithfulChar φ → IsFaithfulChar ψ →
      ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) →
      p ≤ Nat.card (irreducibleConstituents ℂ (φ * ψ))

/-- Unfolding equation for `TauCeti.AdanBanteConjectureAt`. -/
theorem adanBanteConjectureAt_def (p : ℕ) :
    AdanBanteConjectureAt p =
      (∀ (P : Type) [Group P] [Fintype P], IsPGroup p P →
        ∀ φ ψ : P → ℂ, φ ∈ irreducibleCharacters ℂ P → ψ ∈ irreducibleCharacters ℂ P →
          IsFaithfulChar φ → IsFaithfulChar ψ →
          ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) →
          p ≤ Nat.card (irreducibleConstituents ℂ (φ * ψ))) :=
  (rfl)

/-- Pointwise characterization of `TauCeti.AdanBanteConjectureAt`. -/
theorem adanBanteConjectureAt_iff (p : ℕ) :
    AdanBanteConjectureAt p ↔
      ∀ (P : Type) [Group P] [Fintype P], IsPGroup p P →
        ∀ φ ψ : P → ℂ, φ ∈ irreducibleCharacters ℂ P → ψ ∈ irreducibleCharacters ℂ P →
          IsFaithfulChar φ → IsFaithfulChar ψ →
          ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) →
          p ≤ Nat.card (irreducibleConstituents ℂ (φ * ψ)) :=
  Iff.rfl

/-- Adan-Bante's conjecture for all primes `p ≥ 5`. -/
def AdanBanteConjecture : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → AdanBanteConjectureAt p

/-- Unfolding equation for `TauCeti.AdanBanteConjecture`. -/
theorem adanBanteConjecture_def :
    AdanBanteConjecture = ∀ p : ℕ, p.Prime → 5 ≤ p → AdanBanteConjectureAt p :=
  (rfl)

/-- Characterization of `TauCeti.AdanBanteConjecture`. -/
theorem adanBanteConjecture_iff :
    AdanBanteConjecture ↔ ∀ p : ℕ, p.Prime → 5 ≤ p → AdanBanteConjectureAt p :=
  Iff.rfl

/-- Refutation of Adan-Bante's conjecture at every prime `p ≥ 5`. -/
theorem not_adanBanteConjectureAt (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ¬ AdanBanteConjectureAt p := by
  intro hconj
  obtain ⟨φ, ψ, hφ, hψ, hfφ, hfψ, hcard⟩ := loukakiMoreto_theorem p hp
  have hgt : ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) := by
    rw [hcard, Nat.cast_sub (by omega)]
    have hq : (5 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have hle := (adanBanteConjectureAt_iff p).mp hconj
    (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p))
    (isPGroup_cyclicWreath p) φ ψ hφ hψ hfφ hfψ hgt
  omega

/-- Refutation of Adan-Bante's conjecture. -/
theorem not_adanBanteConjecture : ¬ AdanBanteConjecture := by
  intro hconj
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact not_adanBanteConjectureAt 5 le_rfl
    (adanBanteConjecture_iff.mp hconj 5 Nat.prime_five le_rfl)

/-- Modified Loukaki–Moretó constituent lower bound at prime `p`: for every finite `p`-group `P`
and faithful irreducible complex characters `φ, ψ` of `P` whose product has strictly more than
`(p + 1) / 2` distinct irreducible constituents, `φ * ψ` has at least `p - 1` irreducible
constituents. -/
def LoukakiMoretoQuestionAt (p : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Fintype P], IsPGroup p P →
    ∀ φ ψ : P → ℂ, φ ∈ irreducibleCharacters ℂ P → ψ ∈ irreducibleCharacters ℂ P →
      IsFaithfulChar φ → IsFaithfulChar ψ →
      ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) →
      p - 1 ≤ Nat.card (irreducibleConstituents ℂ (φ * ψ))

/-- Unfolding equation for `TauCeti.LoukakiMoretoQuestionAt`. -/
theorem loukakiMoretoQuestionAt_def (p : ℕ) :
    LoukakiMoretoQuestionAt p =
      (∀ (P : Type) [Group P] [Fintype P], IsPGroup p P →
        ∀ φ ψ : P → ℂ, φ ∈ irreducibleCharacters ℂ P → ψ ∈ irreducibleCharacters ℂ P →
          IsFaithfulChar φ → IsFaithfulChar ψ →
          ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) →
          p - 1 ≤ Nat.card (irreducibleConstituents ℂ (φ * ψ))) :=
  (rfl)

/-- Pointwise characterization of `TauCeti.LoukakiMoretoQuestionAt`. -/
theorem loukakiMoretoQuestionAt_iff (p : ℕ) :
    LoukakiMoretoQuestionAt p ↔
      ∀ (P : Type) [Group P] [Fintype P], IsPGroup p P →
        ∀ φ ψ : P → ℂ, φ ∈ irreducibleCharacters ℂ P → ψ ∈ irreducibleCharacters ℂ P →
          IsFaithfulChar φ → IsFaithfulChar ψ →
          ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) →
          p - 1 ≤ Nat.card (irreducibleConstituents ℂ (φ * ψ)) :=
  Iff.rfl

/-- Modified Loukaki–Moretó question across all primes `p`. -/
def LoukakiMoretoQuestion : Prop :=
  ∀ p : ℕ, p.Prime → LoukakiMoretoQuestionAt p

/-- Unfolding equation for `TauCeti.LoukakiMoretoQuestion`. -/
theorem loukakiMoretoQuestion_def :
    LoukakiMoretoQuestion = ∀ p : ℕ, p.Prime → LoukakiMoretoQuestionAt p :=
  (rfl)

/-- Characterization of `TauCeti.LoukakiMoretoQuestion`. -/
theorem loukakiMoretoQuestion_iff :
    LoukakiMoretoQuestion ↔ ∀ p : ℕ, p.Prime → LoukakiMoretoQuestionAt p :=
  Iff.rfl

/-- The modified Loukaki–Moretó question holds trivially for `p = 2`. -/
theorem loukakiMoretoQuestionAt_two : LoukakiMoretoQuestionAt 2 := by
  rw [loukakiMoretoQuestionAt_iff]
  intro P _ _ _ φ ψ _ _ _ _ hgt
  have h1 : (1 : ℚ) ≤ (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ) := by linarith
  exact_mod_cast h1

/-- The modified Loukaki–Moretó question holds trivially for `p = 3`. -/
theorem loukakiMoretoQuestionAt_three : LoukakiMoretoQuestionAt 3 := by
  rw [loukakiMoretoQuestionAt_iff]
  intro P _ _ _ φ ψ _ _ _ _ hgt
  have h2 : (2 : ℚ) ≤ (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ) := by linarith
  exact_mod_cast h2

/-- For every prime `p ≥ 5`, the faithful character pair on $C_p \wr C_p$ strictly exceeds
`(p + 1) / 2` constituents and attains exact equality `p - 1` in the modified bound. -/
theorem loukakiMoreto_witness_satisfies_question (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ φ ψ : Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p) → ℂ,
      φ ∈ irreducibleCharacters ℂ (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) ∧
      ψ ∈ irreducibleCharacters ℂ (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)) ∧
      IsFaithfulChar φ ∧ IsFaithfulChar ψ ∧
      ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) ∧
      p - 1 = Nat.card (irreducibleConstituents ℂ (φ * ψ)) := by
  obtain ⟨φ, ψ, hφ, hψ, hfφ, hfψ, hcard⟩ := loukakiMoreto_theorem p hp
  have hgt : ((p + 1 : ℚ) / 2 < (Nat.card (irreducibleConstituents ℂ (φ * ψ)) : ℚ)) := by
    rw [hcard, Nat.cast_sub (by omega)]
    have hq : (5 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  exact ⟨φ, ψ, hφ, hψ, hfφ, hfψ, hgt, hcard.symm⟩

end MainResults

end Papers.arxiv_2201_08274

end
