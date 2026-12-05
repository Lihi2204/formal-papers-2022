module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.StabilizerDiagonality
public import Papers.arxiv_2211_02756.StabilizerEncoding

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Example 4.1, Bravyi–Terhal Cleaning Lemma, Strong Cleaning, and Corollary 4.1 (1-Qubit)

Formalizes Section 4 (`\label{section:vector}`, lines 381–404, 439, 441–446) of ChunJun Cao and
Brad Lackey, *Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms:

* **Example 4.1** (lines 381–404): `vectorEnumA_encodingStabilizer_offdiag`,
  `vectorEnumB_encodingStabilizer_offdiag`, `coeff_vectorEnumA_encodingStabilizer_diag`,
  `scalarEnumA_eq_four_mul_vectorEnumA_encodingStabilizer`,
  `scalarEnumB_eq_two_mul_sum_vectorEnumA_encodingStabilizer`,
  `vectorEnumA_ketBra_encodingStabilizer_zero_zero`, `sum_vectorEnumA_ketBra_encodingStabilizer`.
* **Bravyi–Terhal Cleaning Lemma and Strong Cleaning** (line 439):
  `cleaning_lemma`, `cleaning_of_card_lt_stabilizerMinDist`,
  `card_le_half_sub_of_strong_cleaning`, `cleaning_of_strong_cleaning`.
* **Corollary 4.1** (1 logical qubit, lines 441–446):
  `strong_cleaning_encodingStabilizer_none`, `vectorEnum_encodingStabilizer_diagonal`,
  `vectorEnum_ketBra_encodingStabilizer_diagonal`.

## Source correspondence

* `enumerators_journal.tex`, Section 4 (`\label{section:vector}`),
  Example 4.1 (lines 381–404), Cleaning Lemma discussion (line 439), and Corollary 4.1
  (lines 441–446).

## Formalization notes

* Example 4.1 (lines 389–403) writes the trace-1 projector formula `(1/2^{n+1}) ∑ ...` on line 389
  for `|T_C⟩⟨T_C|` (which has trace `2`), and states both `A(C) = A^{(n+1)}(I, I; |T_C⟩⟨T_C|)`
  and `B(C) = ∑_P A^{(n+1)}(P, P; |T_C⟩⟨T_C|)`. On trace-1 `Π_T`, `A(Π_S) = 4 A^{(n+1)}(I, I; Π_T)`
  and `B(Π_S) = 2 ∑_P A^{(n+1)}(P, P; Π_T)`; on trace-2 `|T_C⟩⟨T_C|`, the first identity holds while
  the second has an extra factor of `2` (`sum_vectorEnumA_ketBra_encodingStabilizer`).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode

/-! ### Private helpers -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

/-! ### 1. Example 4.1 (`enumerators_journal.tex`, lines 381–404) -/

section Example41

private noncomputable def logicalCosetOp {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (p : Fin 2 × Fin 2) :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ :=
  if p.1 = 0 then (if p.2 = 0 then 1 else Zbar)
  else (if p.2 = 0 then Xbar else ybarUnitary Xbar Zbar)

private lemma logicalCosetOp_mem_pauliGroup {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (p : Fin 2 × Fin 2) :
    logicalCosetOp Xbar Zbar p ∈ Matrix.pauliGroup σ := by
  rcases p with ⟨a, b⟩
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [logicalCosetOp, one_mem, hXm, hZm, ybarUnitary_mem_pauliGroup hXm hZm]

private lemma logicalCosetOp_comm {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (p : Fin 2 × Fin 2) {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) :
    logicalCosetOp Xbar Zbar p * U = U * logicalCosetOp Xbar Zbar p := by
  rcases p with ⟨a, b⟩; rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · simp [logicalCosetOp]
  · simp [logicalCosetOp, hZc U hU]
  · simp [logicalCosetOp, hXc U hU]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [logicalCosetOp, h10, ↓reduceIte]
    have hcX := congrArg Subtype.val (hXc U hU); have hcZ := congrArg Subtype.val (hZc U hU)
    refine Subtype.ext ?_
    simp only [Submonoid.coe_mul] at hcX hcZ ⊢
    rw [coe_ybarUnitary, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hcZ,
      ← Matrix.mul_assoc Xbar.1 U.1, hcX, Matrix.mul_assoc]

private lemma pauliSymplecticRepr_logicalCosetOp {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (p : Fin 2 × Fin 2) :
    Matrix.pauliSymplecticRepr
        ⟨logicalCosetOp Xbar Zbar p, logicalCosetOp_mem_pauliGroup hXm hZm p⟩ =
      finTwoEquivZModTwo p.1 • Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩ +
        finTwoEquivZModTwo p.2 • Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩ := by
  rcases p with ⟨a, b⟩; rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · rw [show (⟨logicalCosetOp Xbar Zbar (0, 0), _⟩ : Matrix.pauliGroup σ) = 1 from
      Subtype.ext <| Subtype.ext <| by simp [logicalCosetOp]]
    simp [Matrix.pauliSymplecticRepr_one]
  · rw [show (⟨logicalCosetOp Xbar Zbar (0, 1), _⟩ : Matrix.pauliGroup σ) = ⟨Zbar, hZm⟩ from
      Subtype.ext <| Subtype.ext <| by simp [logicalCosetOp]]
    simp [finTwoEquivZModTwo_apply]
  · rw [show (⟨logicalCosetOp Xbar Zbar (1, 0), _⟩ : Matrix.pauliGroup σ) = ⟨Xbar, hXm⟩ from
      Subtype.ext <| Subtype.ext <| by simp [logicalCosetOp]]
    simp [finTwoEquivZModTwo_apply]
  · rw [show (⟨logicalCosetOp Xbar Zbar (1, 1), _⟩ : Matrix.pauliGroup σ) =
      ⟨ybarUnitary Xbar Zbar, ybarUnitary_mem_pauliGroup hXm hZm⟩ from
        Subtype.ext <| Subtype.ext <| by simp [logicalCosetOp],
      pauliSymplecticRepr_ybarUnitary hXm hZm]
    simp [finTwoEquivZModTwo_apply]

private lemma symplecticPairing_logicalCosetOp_rXZ {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) :
    symplecticPairing (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).1
      (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).2 (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).1
      (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).2 = 1 := by
  refine (zmod2_cases _).resolve_left fun h0 ↦ ?_
  have hcm := congrArg (fun g : Matrix.pauliGroup σ ↦ g.1.1)
    ((Matrix.mem_pauliGroup_comm_iff ⟨Xbar, hXm⟩ ⟨Zbar, hZm⟩).mpr h0).eq
  have hX2 : Xbar.1 * Xbar.1 = 1 := by
    simpa [hXh.eq, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Xbar.2
  have hZ2 : Zbar.1 * Zbar.1 = 1 := by
    simpa [hZh.eq, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Zbar.2
  have hmul : (Zbar.1 * Xbar.1) * (Xbar.1 * Zbar.1) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xbar.1, hX2, Matrix.one_mul, hZ2]
  have h00 := congr_fun₂ (show (1 : Matrix (σ → ZMod 2) (σ → ZMod 2) ℂ) = -1 from by
    simp only [Subgroup.coe_mul, Submonoid.coe_mul] at hcm
    conv_lhs => rw [← hmul, hcm.symm.trans hXZ, Matrix.neg_mul, hmul]) 0 0
  simp at h00; norm_num at h00

private lemma isSignedPauliMem_encodingStabilizer_none_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) (p : Fin 2 × Fin 2)
    (a' b' : σ → ZMod 2) :
    isSignedPauliMem (encodingStabilizer S Xbar Zbar)
        (fun o ↦ Option.elim o (finTwoEquivZModTwo p.1) a')
        (fun o ↦ Option.elim o (finTwoEquivZModTwo p.2) b') ↔
      ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
        Matrix.pauliSymplecticRepr
          (⟨logicalCosetOp Xbar Zbar p, logicalCosetOp_mem_pauliGroup hXm hZm p⟩ *
            ⟨U, hS.1 hU⟩) = (a', b') := by
  have hT := isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ
  rw [isSignedPauliMem_iff_hasSympReprIn hT, hasSympReprIn_def]
  constructor
  · rintro ⟨W, hW, hr⟩
    rw [mem_encodingStabilizer_iff hS hXh hZh hXc hZc hXZ] at hW
    rcases hW with ⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩
    · have hmem : optionKronUnitary U (pauliHermSingleUnitary 0 0) ∈
          Matrix.pauliGroup (Option σ) := optionKronUnitary_mem_pauliGroup (hS.1 hU) 0 0
      have hrepr : Matrix.pauliSymplecticRepr ⟨optionKronUnitary U 1,
          hT.1 ((mem_encodingStabilizer_iff hS hXh hZh hXc hZc hXZ _).mpr (.inl ⟨U, hU, rfl⟩))⟩ =
          (fun o ↦ Option.elim o 0 (Matrix.pauliSymplecticRepr ⟨U, hS.1 hU⟩).1,
            fun o ↦ Option.elim o 0 (Matrix.pauliSymplecticRepr ⟨U, hS.1 hU⟩).2) := by
        rw [show (⟨optionKronUnitary U 1, _⟩ : Matrix.pauliGroup (Option σ)) =
          ⟨optionKronUnitary U (pauliHermSingleUnitary 0 0), hmem⟩ from
            Subtype.ext (congrArg (optionKronUnitary U) pauliHermSingleUnitary_zero_zero.symm)]
        exact pauliSymplecticRepr_optionKronUnitary (hS.1 hU) 0 0
      have hn1 := congrFun (congrArg Prod.fst (hrepr.symm.trans hr)) none
      have hn2 := congrFun (congrArg Prod.snd (hrepr.symm.trans hr)) none
      have hp0 : p = (0, 0) := Prod.ext (finTwoEquivZModTwo.injective hn1.symm)
        (finTwoEquivZModTwo.injective hn2.symm)
      subst hp0; refine ⟨U, hU, Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)⟩
      · have hs := congrFun (congrArg Prod.fst (hrepr.symm.trans hr)) (some s)
        simpa [logicalCosetOp, Matrix.pauliSymplecticRepr_mul, Matrix.pauliSymplecticRepr_one]
          using hs
      · have hs := congrFun (congrArg Prod.snd (hrepr.symm.trans hr)) (some s)
        simpa [logicalCosetOp, Matrix.pauliSymplecticRepr_mul, Matrix.pauliSymplecticRepr_one]
          using hs
    · have hrepr := pauliSymplecticRepr_optionKronUnitary_of_mem
        (mul_mem hXm (hS.1 hU)) 1 0 (hT.1 ((mem_encodingStabilizer_iff hS hXh hZh hXc hZc hXZ
          _).mpr (.inr (.inl ⟨U, hU, rfl⟩))))
      have hn1 := congrFun (congrArg Prod.fst (hrepr.symm.trans hr)) none
      have hn2 := congrFun (congrArg Prod.snd (hrepr.symm.trans hr)) none
      have hp1 : p = (1, 0) := Prod.ext (finTwoEquivZModTwo.injective hn1.symm)
        (finTwoEquivZModTwo.injective hn2.symm)
      subst hp1; refine ⟨U, hU, Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)⟩
      · have hs := congrFun (congrArg Prod.fst (hrepr.symm.trans hr)) (some s)
        simpa [logicalCosetOp, Matrix.pauliSymplecticRepr_mul] using hs
      · have hs := congrFun (congrArg Prod.snd (hrepr.symm.trans hr)) (some s)
        simpa [logicalCosetOp, Matrix.pauliSymplecticRepr_mul] using hs
    · have hrepr := pauliSymplecticRepr_optionKronUnitary_of_mem
        (mul_mem (mul_mem (negOneUnitary_mem_pauliGroup σ)
          (ybarUnitary_mem_pauliGroup hXm hZm)) (hS.1 hU)) 1 1 (hT.1 ((mem_encodingStabilizer_iff
            hS hXh hZh hXc hZc hXZ _).mpr (.inr (.inr (.inl ⟨U, hU, rfl⟩)))))
      have hn1 := congrFun (congrArg Prod.fst (hrepr.symm.trans hr)) none
      have hn2 := congrFun (congrArg Prod.snd (hrepr.symm.trans hr)) none
      have hp1 : p = (1, 1) := Prod.ext (finTwoEquivZModTwo.injective hn1.symm)
        (finTwoEquivZModTwo.injective hn2.symm)
      have hmul : (⟨negOneUnitary σ * ybarUnitary Xbar Zbar * U, mul_mem (mul_mem
          (negOneUnitary_mem_pauliGroup σ) (ybarUnitary_mem_pauliGroup hXm hZm)) (hS.1 hU)⟩ :
            Matrix.pauliGroup σ) =
          ⟨negOneUnitary σ, negOneUnitary_mem_pauliGroup σ⟩ *
            (⟨ybarUnitary Xbar Zbar, ybarUnitary_mem_pauliGroup hXm hZm⟩ * ⟨U, hS.1 hU⟩) := by
        ext1; ext1; simp [Submonoid.coe_mul, mul_assoc]
      subst hp1; refine ⟨U, hU, Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)⟩
      · have hs1 := congrFun (congrArg Prod.fst (hrepr.symm.trans hr)) (some s)
        rw [hmul, Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_negOneUnitary] at hs1
        simpa [logicalCosetOp, Matrix.pauliSymplecticRepr_mul] using hs1
      · have hs2 := congrFun (congrArg Prod.snd (hrepr.symm.trans hr)) (some s)
        rw [hmul, Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_negOneUnitary] at hs2
        simpa [logicalCosetOp, Matrix.pauliSymplecticRepr_mul] using hs2
    · have hrepr := pauliSymplecticRepr_optionKronUnitary_of_mem
        (mul_mem hZm (hS.1 hU)) 0 1 (hT.1 ((mem_encodingStabilizer_iff hS hXh hZh hXc hZc hXZ
          _).mpr (.inr (.inr (.inr ⟨U, hU, rfl⟩)))))
      have hn1 := congrFun (congrArg Prod.fst (hrepr.symm.trans hr)) none
      have hn2 := congrFun (congrArg Prod.snd (hrepr.symm.trans hr)) none
      have hp0 : p = (0, 1) := Prod.ext (finTwoEquivZModTwo.injective hn1.symm)
        (finTwoEquivZModTwo.injective hn2.symm)
      subst hp0; refine ⟨U, hU, Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)⟩
      · have hs := congrFun (congrArg Prod.fst (hrepr.symm.trans hr)) (some s)
        simpa [logicalCosetOp, Matrix.pauliSymplecticRepr_mul] using hs
      · have hs := congrFun (congrArg Prod.snd (hrepr.symm.trans hr)) (some s)
        simpa [logicalCosetOp, Matrix.pauliSymplecticRepr_mul] using hs
  · rintro ⟨U, hU, hr⟩
    rcases p with ⟨u, v⟩; rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
    · have hW : optionKronUnitary U 1 ∈ encodingStabilizer S Xbar Zbar :=
        (mem_encodingStabilizer_iff hS hXh hZh hXc hZc hXZ _).mpr (.inl ⟨U, hU, rfl⟩)
      refine ⟨optionKronUnitary U 1, hW, ?_⟩
      have hrepr : Matrix.pauliSymplecticRepr ⟨optionKronUnitary U 1, hT.1 hW⟩ =
          (fun o ↦ Option.elim o 0 (Matrix.pauliSymplecticRepr ⟨U, hS.1 hU⟩).1,
            fun o ↦ Option.elim o 0 (Matrix.pauliSymplecticRepr ⟨U, hS.1 hU⟩).2) := by
        rw [show (⟨optionKronUnitary U 1, hT.1 hW⟩ : Matrix.pauliGroup (Option σ)) =
          ⟨optionKronUnitary U (pauliHermSingleUnitary 0 0),
            optionKronUnitary_mem_pauliGroup (hS.1 hU) 0 0⟩ from
            Subtype.ext (congrArg (optionKronUnitary U) pauliHermSingleUnitary_zero_zero.symm)]
        exact pauliSymplecticRepr_optionKronUnitary (hS.1 hU) 0 0
      have hlog : (⟨logicalCosetOp Xbar Zbar (0, 0),
          logicalCosetOp_mem_pauliGroup hXm hZm (0, 0)⟩ : Matrix.pauliGroup σ) = 1 :=
        Subtype.ext <| Subtype.ext <| by simp [logicalCosetOp]
      rw [hlog, one_mul] at hr
      rw [hrepr, hr]
      exact Prod.ext (funext fun o ↦ by cases o <;> rfl) (funext fun o ↦ by cases o <;> rfl)
    · have hW : optionKronUnitary (Zbar * U) (pauliHermSingleUnitary 0 1) ∈
          encodingStabilizer S Xbar Zbar :=
        (mem_encodingStabilizer_iff hS hXh hZh hXc hZc hXZ _).mpr (.inr (.inr (.inr ⟨U, hU, rfl⟩)))
      refine ⟨optionKronUnitary (Zbar * U) (pauliHermSingleUnitary 0 1), hW, ?_⟩
      rw [pauliSymplecticRepr_optionKronUnitary_of_mem (mul_mem hZm (hS.1 hU)) 0 1 (hT.1 hW)]
      have hlog : (⟨logicalCosetOp Xbar Zbar (0, 1),
          logicalCosetOp_mem_pauliGroup hXm hZm (0, 1)⟩ : Matrix.pauliGroup σ) = ⟨Zbar, hZm⟩ :=
        Subtype.ext <| Subtype.ext <| by simp [logicalCosetOp]
      rw [hlog] at hr
      rw [show (⟨Zbar * U, mul_mem hZm (hS.1 hU)⟩ : Matrix.pauliGroup σ) =
        ⟨Zbar, hZm⟩ * ⟨U, hS.1 hU⟩ from rfl, hr]
      exact Prod.ext (funext fun o ↦ by cases o <;> rfl) (funext fun o ↦ by cases o <;> rfl)
    · have hW : optionKronUnitary (Xbar * U) (pauliHermSingleUnitary 1 0) ∈
          encodingStabilizer S Xbar Zbar :=
        (mem_encodingStabilizer_iff hS hXh hZh hXc hZc hXZ _).mpr (.inr (.inl ⟨U, hU, rfl⟩))
      refine ⟨optionKronUnitary (Xbar * U) (pauliHermSingleUnitary 1 0), hW, ?_⟩
      rw [pauliSymplecticRepr_optionKronUnitary_of_mem (mul_mem hXm (hS.1 hU)) 1 0 (hT.1 hW)]
      have hlog : (⟨logicalCosetOp Xbar Zbar (1, 0),
          logicalCosetOp_mem_pauliGroup hXm hZm (1, 0)⟩ : Matrix.pauliGroup σ) = ⟨Xbar, hXm⟩ :=
        Subtype.ext <| Subtype.ext <| by simp [logicalCosetOp]
      rw [hlog] at hr
      rw [show (⟨Xbar * U, mul_mem hXm (hS.1 hU)⟩ : Matrix.pauliGroup σ) =
        ⟨Xbar, hXm⟩ * ⟨U, hS.1 hU⟩ from rfl, hr]
      exact Prod.ext (funext fun o ↦ by cases o <;> rfl) (funext fun o ↦ by cases o <;> rfl)
    · have hW : optionKronUnitary (negOneUnitary σ * ybarUnitary Xbar Zbar * U)
          (pauliHermSingleUnitary 1 1) ∈ encodingStabilizer S Xbar Zbar :=
        (mem_encodingStabilizer_iff hS hXh hZh hXc hZc hXZ _).mpr (.inr (.inr (.inl ⟨U, hU, rfl⟩)))
      refine ⟨optionKronUnitary (negOneUnitary σ * ybarUnitary Xbar Zbar * U)
        (pauliHermSingleUnitary 1 1), hW, ?_⟩
      rw [pauliSymplecticRepr_optionKronUnitary_of_mem (mul_mem (mul_mem
        (negOneUnitary_mem_pauliGroup σ) (ybarUnitary_mem_pauliGroup hXm hZm)) (hS.1 hU)) 1 1
        (hT.1 hW)]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [logicalCosetOp, h10, ↓reduceIte] at hr
      have hmul : (⟨negOneUnitary σ * ybarUnitary Xbar Zbar * U, mul_mem (mul_mem
          (negOneUnitary_mem_pauliGroup σ) (ybarUnitary_mem_pauliGroup hXm hZm)) (hS.1 hU)⟩ :
            Matrix.pauliGroup σ) =
          ⟨negOneUnitary σ, negOneUnitary_mem_pauliGroup σ⟩ *
            (⟨ybarUnitary Xbar Zbar, ybarUnitary_mem_pauliGroup hXm hZm⟩ * ⟨U, hS.1 hU⟩) := by
        ext1; ext1; simp [Submonoid.coe_mul, mul_assoc]
      have hz : ((0 : σ → ZMod 2), (0 : σ → ZMod 2)) + Matrix.pauliSymplecticRepr
          (⟨ybarUnitary Xbar Zbar, ybarUnitary_mem_pauliGroup hXm hZm⟩ * ⟨U, hS.1 hU⟩) =
          (a', b') := (zero_add _).trans hr
      rw [hmul, Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_negOneUnitary, hz]
      exact Prod.ext (funext fun o ↦ by cases o <;> rfl) (funext fun o ↦ by cases o <;> rfl)

private lemma no_single_site_encodingStabilizer_none {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) (p : Fin 2 × Fin 2) (hp : p ≠ (0, 0)) :
    ¬isSignedPauliMem (encodingStabilizer S Xbar Zbar)
        (Pi.single none (finTwoEquivZModTwo p.1)) (Pi.single none (finTwoEquivZModTwo p.2)) := by
  intro hmem
  have hfun (x : ZMod 2) :
      (Pi.single none x : Option σ → ZMod 2) = fun o ↦ Option.elim o x 0 :=
    funext fun o ↦ by cases o <;> simp
  rw [hfun, hfun] at hmem
  obtain ⟨U, hU, hr⟩ := (isSignedPauliMem_encodingStabilizer_none_iff hS hXm hZm hXh hZh hXc hZc
    hXZ p 0 0).mp hmem
  have hsp := symplecticPairing_logicalCosetOp_rXZ hXm hZm hXh hZh hXZ
  have hpair_Z := congrArg (fun x : (σ → ZMod 2) × (σ → ZMod 2) ↦
    symplecticPairing x.1 x.2 (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).1
      (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).2) hr
  rw [Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_logicalCosetOp hXm hZm] at hpair_Z
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    symplecticPairing_add_left, symplecticPairing_smul_left, hsp, symplecticPairing_self,
    (Matrix.mem_pauliGroup_comm_iff ⟨U, hS.1 hU⟩ ⟨Zbar, hZm⟩).mp (Subtype.ext (hZc U hU).symm),
    symplecticPairing_zero_left] at hpair_Z
  have hpair_X := congrArg (fun x : (σ → ZMod 2) × (σ → ZMod 2) ↦
    symplecticPairing x.1 x.2 (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).1
      (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).2) hr
  rw [Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_logicalCosetOp hXm hZm] at hpair_X
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    symplecticPairing_add_left, symplecticPairing_smul_left,
    (symplecticPairing_comm _ _ _ _).trans hsp, symplecticPairing_self,
    (Matrix.mem_pauliGroup_comm_iff ⟨U, hS.1 hU⟩ ⟨Xbar, hXm⟩).mp (Subtype.ext (hXc U hU).symm),
    symplecticPairing_zero_left] at hpair_X
  simp only [mul_zero, zero_add, add_zero, mul_one] at hpair_Z hpair_X
  exact hp (Prod.ext (finTwoEquivZModTwo.injective hpair_Z)
    (finTwoEquivZModTwo.injective hpair_X))

/-- **Example 4.1 (off-diagonal `A` vanishes)**: on the logical leg `none` of a `[[n, 1]]`
encoding stabilizer, `vectorEnumA` has zero off-diagonal entries. -/
theorem vectorEnumA_encodingStabilizer_offdiag {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) {p p' : Fin 2 × Fin 2} (hp : p ≠ p') :
    vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) p p' = 0 := by
  have hT := isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ
  by_contra hne
  obtain ⟨hp0, hmem⟩ := (vectorEnumA_stabilizerProjFin2_ne_zero_iff hT none hp).mp hne
  rcases hp0 with rfl | rfl
  · exact no_single_site_encodingStabilizer_none hS hXm hZm hXh hZh hXc hZc hXZ p' hp.symm
      (by simpa using hmem)
  · exact no_single_site_encodingStabilizer_none hS hXm hZm hXh hZh hXc hZc hXZ p hp
      (by simpa using hmem)

/-- **Example 4.1 (off-diagonal `B` vanishes)**: on the logical leg `none` of a `[[n, 1]]`
encoding stabilizer, `vectorEnumB` has zero off-diagonal entries. -/
theorem vectorEnumB_encodingStabilizer_offdiag {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) {p p' : Fin 2 × Fin 2} (hp : p ≠ p') :
    vectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) p p' = 0 := by
  have hT := isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ
  by_contra hne
  exact absurd (vectorEnumA_encodingStabilizer_offdiag hS hXm hZm hXh hZh hXc hZc hXZ hp)
    ((vectorEnumB_stabilizerProjFin2_ne_zero_iff_vectorEnumA hT none hp).mp hne)

private noncomputable def logicalCosetMem {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ))
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hS : IsStabilizerSubgroup S) (p : Fin 2 × Fin 2)
    (ab : (σ → ZMod 2) × (σ → ZMod 2)) : Prop :=
  ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
    Matrix.pauliSymplecticRepr
      (⟨logicalCosetOp Xbar Zbar p, logicalCosetOp_mem_pauliGroup hXm hZm p⟩ *
        ⟨U, hS.1 hU⟩) = ab

private lemma logicalCosetMem_def {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ))
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hS : IsStabilizerSubgroup S) (p : Fin 2 × Fin 2)
    (ab : (σ → ZMod 2) × (σ → ZMod 2)) :
    logicalCosetMem S hXm hZm hS p ab ↔
      ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
        Matrix.pauliSymplecticRepr
          (⟨logicalCosetOp Xbar Zbar p, logicalCosetOp_mem_pauliGroup hXm hZm p⟩ *
            ⟨U, hS.1 hU⟩) = ab := Iff.rfl

/-- Coset finset `P̄ S` in symplectic coordinates on `σ`, indexed by `p : Fin 2 × Fin 2`. -/
def logicalCosetSympFinset {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (p : Fin 2 × Fin 2) : Finset ((σ → ZMod 2) × (σ → ZMod 2)) := by
  classical exact Finset.univ.filter fun ab ↦ logicalCosetMem S hXm hZm hS p ab

private lemma mem_logicalCosetSympFinset {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (p : Fin 2 × Fin 2)
    {ab : (σ → ZMod 2) × (σ → ZMod 2)} :
    ab ∈ logicalCosetSympFinset S hS hXm hZm p ↔
      ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
        Matrix.pauliSymplecticRepr
          (⟨logicalCosetOp Xbar Zbar p, logicalCosetOp_mem_pauliGroup hXm hZm p⟩ *
            ⟨U, hS.1 hU⟩) = ab := by
  classical simp [logicalCosetSympFinset, logicalCosetMem_def]

private lemma logicalCosetSympFinset_zero_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) :
    logicalCosetSympFinset S hS hXm hZm (0, 0) = signedPauliFinset S := by
  ext ab
  simp only [mem_logicalCosetSympFinset, mem_signedPauliFinset,
    isSignedPauliMem_iff_hasSympReprIn hS, hasSympReprIn_def]
  exact exists₂_congr fun U hU ↦ by
    rw [show (⟨logicalCosetOp Xbar Zbar (0, 0), _⟩ : Matrix.pauliGroup σ) * ⟨U, hS.1 hU⟩ =
      ⟨U, hS.1 hU⟩ from Subtype.ext <| Subtype.ext <| by simp [logicalCosetOp]]

private lemma logicalCosetSympFinset_disjoint {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) {p₁ p₂ : Fin 2 × Fin 2} (hne : p₁ ≠ p₂) :
    Disjoint (logicalCosetSympFinset S hS hXm hZm p₁)
      (logicalCosetSympFinset S hS hXm hZm p₂) := by
  have hsp := symplecticPairing_logicalCosetOp_rXZ hXm hZm hXh hZh hXZ
  have hpair (p : Fin 2 × Fin 2) {ab}
      (hab : ab ∈ logicalCosetSympFinset S hS hXm hZm p) :
      symplecticPairing ab.1 ab.2 (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).1
          (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).2 = finTwoEquivZModTwo p.1 ∧
        symplecticPairing ab.1 ab.2 (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).1
          (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).2 = finTwoEquivZModTwo p.2 := by
    obtain ⟨U, hU, rfl⟩ := (mem_logicalCosetSympFinset hS hXm hZm p).mp hab
    rw [Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_logicalCosetOp hXm hZm]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      symplecticPairing_add_left, symplecticPairing_smul_left, hsp,
      (symplecticPairing_comm _ _ _ _).trans hsp, symplecticPairing_self,
      (Matrix.mem_pauliGroup_comm_iff ⟨U, hS.1 hU⟩ ⟨Zbar, hZm⟩).mp (Subtype.ext (hZc U hU).symm),
      (Matrix.mem_pauliGroup_comm_iff ⟨U, hS.1 hU⟩ ⟨Xbar, hXm⟩).mp (Subtype.ext (hXc U hU).symm)]
    constructor <;> ring
  exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne <| Prod.ext
    (finTwoEquivZModTwo.injective ((hpair p₁ h1).1.symm.trans (hpair p₂ h2).1))
    (finTwoEquivZModTwo.injective ((hpair p₁ h1).2.symm.trans (hpair p₂ h2).2))

private lemma biUnion_logicalCosetSympFinset {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) :
    (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion (logicalCosetSympFinset S hS hXm hZm) =
      normalizerSympFinset S := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun _ hab ↦ ?_) ?_
  · obtain ⟨p, _, hab'⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨U, hU, rfl⟩ := (mem_logicalCosetSympFinset hS hXm hZm p).mp hab'
    refine mem_normalizerSympFinset.mpr
      ((normalizerSympMem_iff_symplecticPairing hS _ _).mpr fun V hV ↦
        (Matrix.mem_pauliGroup_comm_iff _ ⟨V, hS.1 hV⟩).mp (Subtype.ext <| by
          simp only [Subgroup.coe_mul, mul_assoc]
          rw [hS.2.1 U hU V hV, ← mul_assoc, logicalCosetOp_comm hXc hZc p hV, mul_assoc]))
  · rw [Finset.card_biUnion
      (fun _ _ _ _ hne ↦ logicalCosetSympFinset_disjoint hS hXm hZm hXh hZh hXc hZc hXZ hne),
      card_normalizerSympFinset hS, hk]
    have hcard (p : Fin 2 × Fin 2) :
        (logicalCosetSympFinset S hS hXm hZm p).card = Nat.card S := by
      have hf := stabilizer_set_finite hS; rw [← card_stabilizer_toFinset hS]; symm
      exact Finset.card_bij (fun U hU ↦ Matrix.pauliSymplecticRepr
        (⟨logicalCosetOp Xbar Zbar p, logicalCosetOp_mem_pauliGroup hXm hZm p⟩ *
          ⟨U, hS.1 (hf.mem_toFinset.mp hU)⟩))
        (fun U hU ↦ (mem_logicalCosetSympFinset hS hXm hZm p).mpr ⟨U, hf.mem_toFinset.mp hU, rfl⟩)
        (fun _ h1 _ h2 hr ↦ pauliSymplecticRepr_stabilizer_inj hS (hf.mem_toFinset.mp h1)
          (hf.mem_toFinset.mp h2) (by
            rw [Matrix.pauliSymplecticRepr_mul, Matrix.pauliSymplecticRepr_mul] at hr
            exact add_left_cancel hr))
        fun _ hab ↦ let ⟨U, hU, hr⟩ := (mem_logicalCosetSympFinset hS hXm hZm p).mp hab
          ⟨U, hf.mem_toFinset.mpr hU, hr⟩
    simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul]
    have hnat := natCard_mul_finrank_stabilizerCodespace hS; rw [hk] at hnat; nlinarith

/-- **Example 4.1 (diagonal formula)**: for a `[[n, 1]]` code, the diagonal entry `(p, p)` of
`vectorEnumA` on leg `none` of the trace-1 encoding projector equals `∑ d, |P̄ S ∩ E_d^n| z^d`
(lines 395–398). -/
theorem coeff_vectorEnumA_encodingStabilizer_diag {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) (p : Fin 2 × Fin 2) (d : ℕ) :
    (vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) p p).coeff d =
      (((logicalCosetSympFinset S hS hXm hZm p).filter fun ab ↦
        pauliSymplecticWeight ab.1 ab.2 = d).card : ℂ) := by
  classical
  have hT := isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ
  have hkT := finrank_stabilizerCodespace_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ
  rw [← reducedVectorEnumA_apply, reducedVectorEnumA_stabilizerProjFin2_apply hT none p d, hkT]
  simp only [Nat.cast_one, one_pow, one_mul, Nat.cast_inj]
  refine Finset.card_bij (fun ab _ ↦ (fun s ↦ ab.1 (some s), fun s ↦ ab.2 (some s)))
    (fun ab hab ↦ ?_) (fun ab₁ hab₁ ab₂ hab₂ h ↦ ?_) (fun ab hab ↦ ?_)
  · simp only [Finset.mem_filter, mem_signedPauliFinset] at hab ⊢
    rcases hab with ⟨habT, ha0, hb0, hwt⟩
    have hab' : isSignedPauliMem (encodingStabilizer S Xbar Zbar)
        (fun o ↦ Option.elim o (finTwoEquivZModTwo p.1) (fun s ↦ ab.1 (some s)))
        (fun o ↦ Option.elim o (finTwoEquivZModTwo p.2) (fun s ↦ ab.2 (some s))) := by
      convert habT using 1 <;> ext o <;> cases o <;> simp [ha0, hb0]
    refine ⟨(mem_logicalCosetSympFinset hS hXm hZm p).mpr
      ((isSignedPauliMem_encodingStabilizer_none_iff hS hXm hZm hXh hZh hXc hZc hXZ p _ _).mp
        hab'), ?_⟩
    rw [pauliSymplecticWeight_def, ← hwt]
    refine Finset.card_bij (fun s _ ↦ ⟨some s, Option.some_ne_none s⟩)
      (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs)
      (fun _ _ _ _ h ↦ Option.some_injective _ (congrArg Subtype.val h))
      fun s hs ↦ ?_
    rcases s with ⟨_ | s, hs0⟩
    · exact absurd rfl hs0
    · exact ⟨s, by simpa using hs, rfl⟩
  · simp only [Finset.mem_filter] at hab₁ hab₂
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    exact Prod.ext (funext fun | none => hab₁.2.1.trans hab₂.2.1.symm | some _ => congrFun h1 _)
      (funext fun | none => hab₁.2.2.1.trans hab₂.2.2.1.symm | some _ => congrFun h2 _)
  · simp only [Finset.mem_filter, mem_logicalCosetSympFinset] at hab
    rcases hab with ⟨hcos, hwt⟩
    let ab' : (Option σ → ZMod 2) × (Option σ → ZMod 2) :=
      (fun o ↦ Option.elim o (finTwoEquivZModTwo p.1) ab.1,
        fun o ↦ Option.elim o (finTwoEquivZModTwo p.2) ab.2)
    refine ⟨ab', Finset.mem_filter.mpr ⟨mem_signedPauliFinset.mpr
      ((isSignedPauliMem_encodingStabilizer_none_iff hS hXm hZm hXh hZh hXc hZc hXZ p ab.1 ab.2).mpr
        hcos), rfl, rfl, ?_⟩, rfl⟩
    rw [← hwt, pauliSymplecticWeight_def]
    symm
    refine Finset.card_bij (fun s _ ↦ ⟨some s, Option.some_ne_none s⟩)
      (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs)
      (fun _ _ _ _ h ↦ Option.some_injective _ (congrArg Subtype.val h))
      fun s hs ↦ ?_
    rcases s with ⟨_ | s, hs0⟩
    · exact absurd rfl hs0
    · refine ⟨s, ?_, rfl⟩
      simpa only [ab', Finset.mem_filter, Finset.mem_univ, true_and, Option.elim_some] using hs

/-- **Example 4.1 (`A`-identity on trace-1 projector)**: for a `[[n, 1]]` code,
`A(Π_S) = 4 • A^{(none)}(I, I; Π_T)`. -/
theorem scalarEnumA_eq_four_mul_vectorEnumA_encodingStabilizer {σ : Type*} [Fintype σ]
    [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) :
    scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
      (4 : ℂ) • vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) (0, 0) (0, 0) := by
  have hA := scalarEnumA_stabilizerProjFin2 hS
  rw [hk] at hA
  have h4 := congrArg ((4 : ℂ) • ·) hA
  rw [smul_smul, show (4 : ℂ) * (((2 : ℕ) : ℂ) ^ 2)⁻¹ = 1 by norm_num, one_smul] at h4
  rw [h4]; congr 1
  ext d
  rw [coeff_vectorEnumA_encodingStabilizer_diag hS hk hXm hZm hXh hZh hXc hZc hXZ (0, 0) d,
    logicalCosetSympFinset_zero_zero, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hd : d ≤ Fintype.card σ
  · rw [Finset.sum_eq_single d (fun b _ hb ↦ by simp [hb.symm])
      (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd⟩) hn)]
    simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      simp [show d ≠ b from fun hdb ↦ hd (hdb ▸ (Finset.mem_Icc.mp hb).2)]]
    symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun ab _ hwt ↦ hd (hwt ▸ pauliSymplecticWeight_le_card _ _)

/-- **Example 4.1 (`B`-identity on trace-1 projector)**: for a `[[n, 1]]` code,
`B(Π_S) = 2 • ∑_P A^{(none)}(P, P; Π_T)`. -/
theorem scalarEnumB_eq_two_mul_sum_vectorEnumA_encodingStabilizer {σ : Type*} [Fintype σ]
    [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) :
    scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
      (2 : ℂ) • ∑ p : Fin 2 × Fin 2, vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) p p := by
  have hB := scalarEnumB_stabilizerProjFin2 hS
  rw [hk] at hB
  have h2 := congrArg ((2 : ℂ) • ·) hB
  rw [smul_smul, show (2 : ℂ) * ((2 : ℕ) : ℂ)⁻¹ = 1 by norm_num, one_smul] at h2
  rw [h2]; congr 1
  ext d
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [coeff_vectorEnumA_encodingStabilizer_diag hS hk hXm hZm hXh hZh hXc hZc hXZ _ d]
  rw [← Nat.cast_sum, ← Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_of_subset_left
    (Finset.filter_subset _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
      (logicalCosetSympFinset_disjoint hS hXm hZm hXh hZh hXc hZc hXZ hne))),
    ← Finset.filter_biUnion,
    biUnion_logicalCosetSympFinset hS hk hXm hZm hXh hZh hXc hZc hXZ]
  by_cases hd : d ≤ Fintype.card σ
  · rw [Finset.sum_eq_single d (fun b _ hb ↦ by simp [hb.symm])
      (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd⟩) hn)]
    simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      simp [show d ≠ b from fun hdb ↦ hd (hdb ▸ (Finset.mem_Icc.mp hb).2)]]
    symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun ab _ hwt ↦ hd (hwt ▸ pauliSymplecticWeight_le_card _ _)

private lemma vectorEnumA_smul_left_right {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ) (c : ℂ)
    (M : Matrix (σ → α) (σ → α) ℂ) (p p' : ι) :
    vectorEnumA op idIdx j (c • M) (c • M) p p' =
      (c * c) • vectorEnumA op idIdx j M M p p' := by
  rw [vectorEnumA_apply, vectorEnumA_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul]
  ring

private lemma vectorEnumB_smul_left_right {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ) (c : ℂ)
    (M : Matrix (σ → α) (σ → α) ℂ) (p p' : ι) :
    vectorEnumB op idIdx j (c • M) (c • M) p p' =
      (c * c) • vectorEnumB op idIdx j M M p p' := by
  rw [vectorEnumB_apply, vectorEnumB_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, map_mul,
    Polynomial.smul_eq_C_mul]
  ring

/-- **Example 4.1 on unnormalized `|T_C⟩⟨T_C|` (first identity)**:
`A^{(none)}(I, I; |T_C⟩⟨T_C|) = A(Π_S)` (line 401). -/
theorem vectorEnumA_ketBra_encodingStabilizer_zero_zero {σ σ_A : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype σ_A] [DecidableEq σ_A] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1))
    {U : Matrix (σ → ZMod 2) (Unit ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ * U = 1)
    (hcode : ∀ b : ZMod 2,
      (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ b : ZMod 2,
      Xbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) =
        U *ᵥ Pi.single (Sum.elim (fun _ ↦ b + 1) (fun _ ↦ 0)) (1 : ℂ))
    (hZ_act : ∀ b : ZMod 2,
      Zbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) =
        ((-1 : ℂ) ^ b.val) •
          (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ))) :
    let M := (ketBra (choiEncodingStateOption U)).submatrix
      (sitePiEquiv (Option σ)) (sitePiEquiv (Option σ))
    vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none M M (0, 0) (0, 0) =
      scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) := by
  intro M
  have hsub : M = (2 : ℂ) • stabilizerProjFin2 (encodingStabilizer S Xbar Zbar) := by
    ext; simp [M, stabilizerProjFin2_apply, stabilizerProjector_encodingStabilizer_eq_ketBra hS hk
      hXm hZm hXh hZh hXc hZc hXZ hU hcode hX_act hZ_act]
  rw [hsub, vectorEnumA_smul_left_right, show (2 : ℂ) * 2 = 4 by norm_num,
    ← scalarEnumA_eq_four_mul_vectorEnumA_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ]

/-- **Example 4.1 on unnormalized `|T_C⟩⟨T_C|` (second identity, factor `2` relative to line
402)**: `∑_P A^{(none)}(P, P; |T_C⟩⟨T_C|) = 2 • B(Π_S)`. -/
theorem sum_vectorEnumA_ketBra_encodingStabilizer {σ σ_A : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype σ_A] [DecidableEq σ_A] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1))
    {U : Matrix (σ → ZMod 2) (Unit ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ * U = 1)
    (hcode : ∀ b : ZMod 2,
      (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ b : ZMod 2,
      Xbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) =
        U *ᵥ Pi.single (Sum.elim (fun _ ↦ b + 1) (fun _ ↦ 0)) (1 : ℂ))
    (hZ_act : ∀ b : ZMod 2,
      Zbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) =
        ((-1 : ℂ) ^ b.val) •
          (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ))) :
    let M := (ketBra (choiEncodingStateOption U)).submatrix
      (sitePiEquiv (Option σ)) (sitePiEquiv (Option σ))
    ∑ p : Fin 2 × Fin 2, vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none M M p p =
      (2 : ℂ) • scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) := by
  intro M
  have hsub : M = (2 : ℂ) • stabilizerProjFin2 (encodingStabilizer S Xbar Zbar) := by
    ext; simp [M, stabilizerProjFin2_apply, stabilizerProjector_encodingStabilizer_eq_ketBra hS hk
      hXm hZm hXh hZh hXc hZc hXZ hU hcode hX_act hZ_act]
  have h4 (p : Fin 2 × Fin 2) :
      vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none M M p p =
        (4 : ℂ) • vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
          (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
          (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) p p := by
    rw [hsub, vectorEnumA_smul_left_right, show (2 : ℂ) * 2 = 4 by norm_num]
  simp_rw [h4]
  rw [← Finset.smul_sum,
    scalarEnumB_eq_two_mul_sum_vectorEnumA_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ,
    smul_smul, show (2 : ℂ) * 2 = 4 by norm_num]

end Example41

/-! ### 2. Bravyi–Terhal Cleaning Lemma and Strong Cleaning (`enumerators_journal.tex`, line 439) -/

section CleaningLemma

private noncomputable def sympSubmodule {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (hS : IsStabilizerSubgroup S) :
    Submodule (ZMod 2) ((σ → ZMod 2) × (σ → ZMod 2)) where
  carrier := {ab | isSignedPauliMem S ab.1 ab.2}
  zero_mem' :=
    (isSignedPauliMem_def S 0 0).mpr ⟨true, 1, S.one_mem, by simp [Matrix.pauliHermOp_def]⟩
  add_mem' {x y} hx hy := by
    obtain ⟨U, hU, hrU⟩ := (hasSympReprIn_def S hS _ _).mp
      ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hx)
    obtain ⟨V, hV, hrV⟩ := (hasSympReprIn_def S hS _ _).mp
      ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hy)
    exact (isSignedPauliMem_iff_hasSympReprIn hS _ _).mpr ((hasSympReprIn_def S hS _ _).mpr
      ⟨U * V, mul_mem hU hV, by rw [show (⟨U * V, hS.1 (mul_mem hU hV)⟩ : Matrix.pauliGroup σ) =
        ⟨U, hS.1 hU⟩ * ⟨V, hS.1 hV⟩ from rfl, Matrix.pauliSymplecticRepr_mul, hrU, hrV]⟩)
  smul_mem' c x hx := by
    rcases zmod2_cases c with rfl | rfl
    · simpa using (isSignedPauliMem_def S 0 0).mpr
        ⟨true, 1, S.one_mem, by simp [Matrix.pauliHermOp_def]⟩
    · simpa using hx

private noncomputable def normSubmodule {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (hS : IsStabilizerSubgroup S) :
    Submodule (ZMod 2) ((σ → ZMod 2) × (σ → ZMod 2)) where
  carrier := {ab | normalizerSympMem S ab.1 ab.2}
  zero_mem' := (normalizerSympMem_def S 0 0).mpr fun U _ ↦ by simp [Matrix.pauliHermOp_def]
  add_mem' {x y} hx hy := by
    change normalizerSympMem S x.1 x.2 at hx
    change normalizerSympMem S y.1 y.2 at hy
    change normalizerSympMem S (x + y).1 (x + y).2
    rw [normalizerSympMem_iff_symplecticPairing hS] at hx hy ⊢
    intro U hU
    simp only [Prod.fst_add, Prod.snd_add, symplecticPairing_add_left, hx U hU, hy U hU, add_zero]
  smul_mem' c x hx := by
    rcases zmod2_cases c with rfl | rfl
    · simpa using (normalizerSympMem_def S 0 0).mpr fun U _ ↦ by simp [Matrix.pauliHermOp_def]
    · simpa using hx

private lemma sympSubmodule_le_normSubmodule {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) :
    sympSubmodule S hS ≤ normSubmodule S hS :=
  fun _ hx ↦ isSignedPauliMem.normalizerSympMem hS hx

private lemma finrank_sympSubmodule_add_normSubmodule {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) :
    Module.finrank (ZMod 2) (sympSubmodule S hS) +
      Module.finrank (ZMod 2) (normSubmodule S hS) = 2 * Fintype.card σ := by
  classical
  have hcard_S : Nat.card (sympSubmodule S hS) = Nat.card S := by
    rw [← card_signedPauliFinset hS, ← Fintype.card_coe (signedPauliFinset S),
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.1, mem_signedPauliFinset.mpr x.2⟩,
      fun x ↦ ⟨x.1, mem_signedPauliFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard_N : Nat.card (normSubmodule S hS) =
      Module.finrank ℂ (stabilizerCodespace S) * 2 ^ Fintype.card σ := by
    rw [← card_normalizerSympFinset hS, ← Fintype.card_coe (normalizerSympFinset S),
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.1, mem_normalizerSympFinset.mpr x.2⟩,
      fun x ↦ ⟨x.1, mem_normalizerSympFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h2S : 2 ^ Module.finrank (ZMod 2) (sympSubmodule S hS) = Nat.card S := by
    rw [← hcard_S, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := sympSubmodule S hS), ZMod.card]
  have h2N : 2 ^ Module.finrank (ZMod 2) (normSubmodule S hS) =
      Module.finrank ℂ (stabilizerCodespace S) * 2 ^ Fintype.card σ := by
    rw [← hcard_N, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := normSubmodule S hS), ZMod.card]
  have hmul : 2 ^ (Module.finrank (ZMod 2) (sympSubmodule S hS) +
      Module.finrank (ZMod 2) (normSubmodule S hS)) = 2 ^ (2 * Fintype.card σ) := by
    rw [pow_add, h2S, h2N, ← mul_assoc, natCard_mul_finrank_stabilizerCodespace hS, ← pow_add,
      two_mul]
  exact Nat.pow_right_injective (by decide : 1 < 2) hmul

private def resJLin {σ : Type*} (J : Finset σ) :
    ((σ → ZMod 2) × (σ → ZMod 2)) →ₗ[ZMod 2] ((J → ZMod 2) × (J → ZMod 2)) where
  toFun ab := (fun s ↦ ab.1 s.1, fun s ↦ ab.2 s.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extJLin {σ : Type*} [DecidableEq σ] (J : Finset σ) :
    ((J → ZMod 2) × (J → ZMod 2)) →ₗ[ZMod 2] ((σ → ZMod 2) × (σ → ZMod 2)) where
  toFun ab := (fun s ↦ if h : s ∈ J then ab.1 ⟨s, h⟩ else 0,
    fun s ↦ if h : s ∈ J then ab.2 ⟨s, h⟩ else 0)
  map_add' x y := Prod.ext (funext fun s ↦ by by_cases h : s ∈ J <;> simp [h])
    (funext fun s ↦ by by_cases h : s ∈ J <;> simp [h])
  map_smul' c x := Prod.ext (funext fun s ↦ by by_cases h : s ∈ J <;> simp [h])
    (funext fun s ↦ by by_cases h : s ∈ J <;> simp [h])

private lemma extJLin_of_notMem {σ : Type*} [DecidableEq σ] (J : Finset σ)
    (x : (J → ZMod 2) × (J → ZMod 2)) {s : σ} (hs : s ∉ J) :
    (extJLin J x).1 s = 0 ∧ (extJLin J x).2 s = 0 := ⟨by simp [extJLin, hs], by simp [extJLin, hs]⟩

private lemma symplecticPairing_extJLin {σ : Type*} [Fintype σ] [DecidableEq σ] (J : Finset σ)
    (x : (J → ZMod 2) × (J → ZMod 2)) (y : (σ → ZMod 2) × (σ → ZMod 2)) :
    symplecticPairing (extJLin J x).1 (extJLin J x).2 y.1 y.2 =
      symplecticPairing x.1 x.2 (resJLin J y).1 (resJLin J y).2 := by
  simp only [symplecticPairing_def, dotProduct, extJLin, resJLin, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hd (f : J → ZMod 2) (g : σ → ZMod 2) :
      (∑ s : σ, (if h : s ∈ J then f ⟨s, h⟩ else 0) * g s) = ∑ s : J, f s * g s.1 := by
    let F : σ → ZMod 2 := fun s ↦ if h : s ∈ J then f ⟨s, h⟩ * g s else 0
    have hF : ∀ s : σ, (if h : s ∈ J then f ⟨s, h⟩ else 0) * g s = F s := fun s ↦ by
      dsimp only [F]; split_ifs <;> simp
    simp_rw [hF]
    rw [← Finset.sum_add_sum_compl J F,
      Finset.sum_eq_zero (s := Jᶜ) (fun s hs ↦ by simp [F, Finset.mem_compl.mp hs]),
      add_zero, ← Finset.sum_coe_sort J F]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [F, s.2]
  rw [hd x.2 y.1, hd x.1 y.2]

private noncomputable def sympJForm {σ : Type*} (J : Finset σ) :
    ((J → ZMod 2) × (J → ZMod 2)) →ₗ[ZMod 2]
      (((J → ZMod 2) × (J → ZMod 2)) →ₗ[ZMod 2] ZMod 2) where
  toFun x :=
    { toFun := fun y ↦ symplecticPairing x.1 x.2 y.1 y.2
      map_add' := fun y₁ y₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, symplecticPairing_comm x.1 x.2,
          symplecticPairing_add_left]
      map_smul' := fun c y ↦ by
        rcases zmod2_cases c with rfl | rfl <;> simp [symplecticPairing_zero_right] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ symplecticPairing_add_left x₁.1 x₂.1 x₁.2 x₂.2 y.1 y.2
  map_smul' c x := LinearMap.ext fun y ↦ by
    rcases zmod2_cases c with rfl | rfl <;> simp [symplecticPairing_zero_left]

private lemma sympJForm_bijective {σ : Type*} (J : Finset σ) :
    Function.Bijective (sympJForm J) := by
  classical
  have hinj : Function.Injective (sympJForm J) := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
    · simpa [sympJForm, symplecticPairing_def] using
        congrArg (fun f ↦ f (0, Pi.single s 1)) hx
    · simpa [sympJForm, symplecticPairing_def] using
        congrArg (fun f ↦ f (Pi.single s 1, 0)) hx
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).mp hinj

private lemma finrank_sub_add_finrank_orth {σ : Type*} (J : Finset σ)
    (R : Submodule (ZMod 2) ((J → ZMod 2) × (J → ZMod 2))) :
    Module.finrank (ZMod 2) R +
      Module.finrank (ZMod 2) (LinearMap.ker (R.subtype.dualMap.comp (sympJForm J))) =
      Module.finrank (ZMod 2) ((J → ZMod 2) × (J → ZMod 2)) := by
  let ψ := R.subtype.dualMap.comp (sympJForm J)
  have hsurj : Function.Surjective ψ :=
    (LinearMap.dualMap_surjective_of_injective R.injective_subtype).comp
      (sympJForm_bijective J).2
  have h := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq] at h
  exact h

private lemma extJLin_mem_normSubmodule_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (J : Finset σ) (x : (J → ZMod 2) × (J → ZMod 2)) :
    extJLin J x ∈ normSubmodule S hS ↔
      x ∈ LinearMap.ker (((sympSubmodule S hS).map (resJLin J)).subtype.dualMap.comp
        (sympJForm J)) := by
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.dualMap_apply, Submodule.coe_subtype, LinearMap.ext_iff, Subtype.forall,
    Submodule.mem_map, LinearMap.zero_apply]
  change (normalizerSympMem S (extJLin J x).1 (extJLin J x).2) ↔ _
  rw [normalizerSympMem_iff_symplecticPairing hS]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    obtain ⟨U, hU, hr⟩ := (hasSympReprIn_def S hS _ _).mp
      ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hy)
    have hxU := h U hU; rw [hr] at hxU
    dsimp only [sympJForm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← symplecticPairing_extJLin]; exact hxU
  · intro h U hU
    rw [symplecticPairing_extJLin]
    exact h _ ⟨_, (isSignedPauliMem_iff_hasSympReprIn hS _ _).mpr
      ((hasSympReprIn_def S hS _ _).mpr ⟨U, hU, rfl⟩), rfl⟩

/-- **Bravyi–Terhal Cleaning Lemma (`enumerators_journal.tex`, line 439)**:
For any stabilizer subgroup `S` and qubit subset `J`, either there exists a nontrivial logical
Pauli operator supported on `J`, or every logical Pauli operator can be cleaned from `J` by
multiplying by a stabilizer `U ∈ S`. -/
theorem cleaning_lemma {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (J : Finset σ) :
    (∃ P : Matrix.pauliGroup σ,
      P ∈ Subgroup.normalizer (S.subgroupOf (Matrix.pauliGroup σ) : Set (Matrix.pauliGroup σ)) ∧
      P ∉ Subgroup.center (Matrix.pauliGroup σ) ⊔ S.subgroupOf (Matrix.pauliGroup σ) ∧
      ∀ s : σ, s ∉ J → (Matrix.pauliSymplecticRepr P).1 s = 0 ∧
        (Matrix.pauliSymplecticRepr P).2 s = 0) ∨
    (∀ L ∈ Subgroup.normalizer (S.subgroupOf (Matrix.pauliGroup σ) : Set (Matrix.pauliGroup σ)),
      ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
        ∀ s ∈ J, (Matrix.pauliSymplecticRepr (L * ⟨U, hS.1 hU⟩)).1 s = 0 ∧
          (Matrix.pauliSymplecticRepr (L * ⟨U, hS.1 hU⟩)).2 s = 0) := by
  let R_S := (sympSubmodule S hS).map (resJLin J)
  let R_N := (normSubmodule S hS).map (resJLin J)
  let K_S := LinearMap.ker (R_S.subtype.dualMap.comp (sympJForm J))
  let K_N := LinearMap.ker (R_N.subtype.dualMap.comp (sympJForm J))
  by_cases hclean : ∃ x ∈ K_S, extJLin J x ∉ sympSubmodule S hS
  · left
    obtain ⟨x, hxK, hnotS⟩ := hclean
    have hxN : extJLin J x ∈ normSubmodule S hS := (extJLin_mem_normSubmodule_iff hS J x).mpr hxK
    let ab := extJLin J x
    refine ⟨pauliHermOpPauli ab.1 ab.2, (normalizerSympMem_iff_mem_normalizer hS ab.1 ab.2).mp hxN,
      fun hm ↦ hnotS ((isSignedPauliMem_iff_mem_center_sup hS ab.1 ab.2).mpr hm), fun s hs ↦ ?_⟩
    simpa [pauliSymplecticRepr_pauliHermOpPauli] using extJLin_of_notMem J x hs
  · right
    push Not at hclean
    have hK : K_S ≤ K_N := fun x hx ↦ by
      have hxs := hclean x hx
      simp only [K_N, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.dualMap_apply, Submodule.coe_subtype, LinearMap.ext_iff, Subtype.forall,
        LinearMap.zero_apply]
      rintro _ ⟨y, hy, rfl⟩
      dsimp only [sympJForm, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← symplecticPairing_extJLin]
      obtain ⟨U, hU, hr⟩ := (hasSympReprIn_def S hS _ _).mp
        ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hxs)
      have hyU := (normalizerSympMem_iff_symplecticPairing hS y.1 y.2).mp hy U hU
      rw [hr] at hyU
      exact (symplecticPairing_comm _ _ _ _).trans hyU
    have hRle : R_S ≤ R_N := Submodule.map_mono (sympSubmodule_le_normSubmodule hS)
    have hdimS := finrank_sub_add_finrank_orth J R_S
    have hdimN := finrank_sub_add_finrank_orth J R_N
    have hfinK : Module.finrank (ZMod 2) K_S ≤ Module.finrank (ZMod 2) K_N :=
      Submodule.finrank_mono hK
    dsimp only [K_S, K_N] at hfinK
    have hfinR : Module.finrank (ZMod 2) R_N ≤ Module.finrank (ZMod 2) R_S := by omega
    have hReq : R_S = R_N := Submodule.eq_of_le_of_finrank_le hRle hfinR
    intro L hL
    have hLN : Matrix.pauliSymplecticRepr L ∈ normSubmodule S hS :=
      (normalizerSympMem_iff_symplecticPairing hS _ _).mpr fun V hV ↦ by
        simpa using (Matrix.mem_pauliGroup_comm_iff L ⟨V, hS.1 hV⟩).mp
          (Subtype.ext (hS.mem_normalizer_iff_commute.mp hL V hV))
    have hmem : resJLin J (Matrix.pauliSymplecticRepr L) ∈ R_S :=
      hReq ▸ Submodule.mem_map_of_mem hLN
    obtain ⟨ab, habS, hab_eq⟩ := Submodule.mem_map.mp hmem
    obtain ⟨U, hU, hrU⟩ := (hasSympReprIn_def S hS _ _).mp
      ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp habS)
    refine ⟨U, hU, fun s hs ↦ ?_⟩
    have h1 : ab.1 s = (Matrix.pauliSymplecticRepr L).1 s :=
      congrArg (fun p : (J → ZMod 2) × (J → ZMod 2) ↦ p.1 ⟨s, hs⟩) hab_eq
    have h2 : ab.2 s = (Matrix.pauliSymplecticRepr L).2 s :=
      congrArg (fun p : (J → ZMod 2) × (J → ZMod 2) ↦ p.2 ⟨s, hs⟩) hab_eq
    rw [Matrix.pauliSymplecticRepr_mul, hrU]
    simp [h1, h2, CharTwo.add_self_eq_zero]

/-- Any qubit subset `J` with `|J| < stabilizerMinDist S` can be cleaned (line 439). -/
theorem cleaning_of_card_lt_stabilizerMinDist {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {J : Finset σ} (hJ : J.card < stabilizerMinDist S)
    (L : Matrix.pauliGroup σ)
    (hL :
      L ∈ Subgroup.normalizer (S.subgroupOf (Matrix.pauliGroup σ) : Set (Matrix.pauliGroup σ))) :
    ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
      ∀ s ∈ J, (Matrix.pauliSymplecticRepr (L * ⟨U, hS.1 hU⟩)).1 s = 0 ∧
        (Matrix.pauliSymplecticRepr (L * ⟨U, hS.1 hU⟩)).2 s = 0 := by
  rcases cleaning_lemma hS J with ⟨P, hPn, hPnot, hsupp⟩ | hclean
  · exfalso
    have hwt : pauliWeight P ≤ J.card := by
      rw [pauliWeight_def, pauliSymplecticWeight_def]
      refine Finset.card_le_card fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      by_contra hsJ
      rcases hs with h1 | h1 <;> simp [(hsupp s hsJ).1, (hsupp s hsJ).2] at h1
    exact absurd (lt_of_le_of_lt hwt hJ) (not_lt.mpr (stabilizerMinDist_le hPn hPnot))
  · exact hclean L hL

/-- **Strong cleaning cardinality bound (`enumerators_journal.tex`, line 439)**: if every Pauli
operator on `J` extends to a stabilizer of `S`, then `4 ^ |J| ≤ |S|` (and `2 |J| ≤ n - k`). -/
theorem card_le_half_sub_of_strong_cleaning {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (J : Finset σ)
    (hstrong : ∀ abJ : (J → ZMod 2) × (J → ZMod 2), ∃ ab : (σ → ZMod 2) × (σ → ZMod 2),
      isSignedPauliMem S ab.1 ab.2 ∧
      ∀ s : J, ab.1 s.1 = abJ.1 s ∧ ab.2 s.1 = abJ.2 s) :
    4 ^ J.card ≤ Nat.card S ∧
      ∀ k : ℕ, Module.finrank ℂ (stabilizerCodespace S) = 2 ^ k →
        2 * J.card ≤ Fintype.card σ - k := by
  classical
  choose extFn hext_mem hext_eq using hstrong
  have hinj : Function.Injective extFn := fun x y hxy ↦ Prod.ext
    (funext fun s ↦ (hext_eq x s).1.symm.trans ((congrArg (fun p ↦ p.1 s.1) hxy).trans
      (hext_eq y s).1))
    (funext fun s ↦ (hext_eq x s).2.symm.trans ((congrArg (fun p ↦ p.2 s.1) hxy).trans
      (hext_eq y s).2))
  have hle : 4 ^ J.card ≤ Nat.card S := by
    rw [← card_signedPauliFinset hS]
    calc 4 ^ J.card
        = Fintype.card ((J → ZMod 2) × (J → ZMod 2)) := by
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card, ← pow_add,
            ← two_mul, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
      _ = (Finset.univ.image extFn).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (signedPauliFinset S).card := Finset.card_le_card fun ab hab ↦ by
          obtain ⟨abJ, _, rfl⟩ := Finset.mem_image.mp hab
          exact mem_signedPauliFinset.mpr (hext_mem abJ)
  refine ⟨hle, fun k hk ↦ ?_⟩
  have hnat := natCard_mul_finrank_stabilizerCodespace hS
  rw [hk] at hnat
  have hpow : 2 ^ (2 * J.card + k) ≤ 2 ^ Fintype.card σ := by
    rw [pow_add, pow_mul, show (2 ^ 2 : ℕ) = 4 by norm_num, ← hnat]
    exact Nat.mul_le_mul_right _ hle
  have hle2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- **Strong cleaning construction (`enumerators_journal.tex`, line 439)**: if every Pauli on `J`
extends to `S`, every logical operator `L` can be cleaned from `J` by multiplying by the
stabilizer extending `L|_J`. -/
theorem cleaning_of_strong_cleaning {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (J : Finset σ)
    (hstrong : ∀ abJ : (J → ZMod 2) × (J → ZMod 2), ∃ ab : (σ → ZMod 2) × (σ → ZMod 2),
      isSignedPauliMem S ab.1 ab.2 ∧
      ∀ s : J, ab.1 s.1 = abJ.1 s ∧ ab.2 s.1 = abJ.2 s)
    (L : Matrix.pauliGroup σ) :
    ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
      ∀ s ∈ J, (Matrix.pauliSymplecticRepr (L * ⟨U, hS.1 hU⟩)).1 s = 0 ∧
        (Matrix.pauliSymplecticRepr (L * ⟨U, hS.1 hU⟩)).2 s = 0 := by
  let abL := Matrix.pauliSymplecticRepr L
  obtain ⟨ab, habS, hab_eq⟩ := hstrong (fun s ↦ abL.1 s.1, fun s ↦ abL.2 s.1)
  obtain ⟨U, hU, hr⟩ := (hasSympReprIn_def S hS _ _).mp
    ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp habS)
  refine ⟨U, hU, fun s hs ↦ ?_⟩
  rw [Matrix.pauliSymplecticRepr_mul, hr]
  have h1 := (hab_eq ⟨s, hs⟩).1
  have h2 := (hab_eq ⟨s, hs⟩).2
  dsimp only [abL] at h1 h2
  simp [h1, h2, CharTwo.add_self_eq_zero]

end CleaningLemma

/-! ### 3. Corollary 4.1 (1 logical qubit, `enumerators_journal.tex`, lines 441–446) -/

section Corollary47Single

/-- Strong cleaning and absence of single-site stabilizers on the logical leg `none` of a
`[[n, 1]]` encoding stabilizer (`Corollary 4.1`, lines 441–446). -/
theorem strong_cleaning_encodingStabilizer_none {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) :
    (∀ p : Fin 2 × Fin 2, ∃ ab : (Option σ → ZMod 2) × (Option σ → ZMod 2),
      isSignedPauliMem (encodingStabilizer S Xbar Zbar) ab.1 ab.2 ∧
      ab.1 none = finTwoEquivZModTwo p.1 ∧ ab.2 none = finTwoEquivZModTwo p.2) ∧
    (∀ p : Fin 2 × Fin 2, p ≠ (0, 0) →
      ¬isSignedPauliMem (encodingStabilizer S Xbar Zbar)
        (Pi.single none (finTwoEquivZModTwo p.1)) (Pi.single none (finTwoEquivZModTwo p.2))) := by
  refine ⟨fun p ↦ ?_, fun p hp ↦ no_single_site_encodingStabilizer_none hS hXm hZm hXh hZh hXc hZc
    hXZ p hp⟩
  let ab := Matrix.pauliSymplecticRepr
    ⟨logicalCosetOp Xbar Zbar p, logicalCosetOp_mem_pauliGroup hXm hZm p⟩
  refine ⟨(fun o ↦ Option.elim o (finTwoEquivZModTwo p.1) ab.1,
    fun o ↦ Option.elim o (finTwoEquivZModTwo p.2) ab.2),
    (isSignedPauliMem_encodingStabilizer_none_iff hS hXm hZm hXh hZh hXc hZc hXZ p ab.1 ab.2).mpr
      ⟨1, S.one_mem, by simp [ab]⟩, rfl, rfl⟩

/-- **Corollary 4.1 (1 logical qubit, lines 441–446)**: on the logical qubit `none` of the
encoding stabilizer `encodingStabilizer S Xbar Zbar`, `vectorEnumA` and `vectorEnumB` are diagonal
(and equal their reduced vector enumerators). -/
theorem vectorEnum_encodingStabilizer_diagonal {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) :
    vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) =
      Matrix.diagonal (reducedVectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))) ∧
    vectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) =
      Matrix.diagonal (reducedVectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar))) :=
  vectorEnum_stabilizerProjFin2_eq_diagonal_of_no_single_site
    (isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ) none
    (no_single_site_encodingStabilizer_none hS hXm hZm hXh hZh hXc hZc hXZ)

/-- **Corollary 4.1 on unnormalized `|T_C⟩⟨T_C|` (1 logical qubit, lines 441–446)**: `vectorEnumA`
and `vectorEnumB` of `(ketBra (choiEncodingStateOption U))` on the logical leg `none` are
diagonal. -/
theorem vectorEnum_ketBra_encodingStabilizer_diagonal {σ σ_A : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype σ_A] [DecidableEq σ_A] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1))
    {U : Matrix (σ → ZMod 2) (Unit ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ * U = 1)
    (hcode : ∀ b : ZMod 2,
      (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ b : ZMod 2,
      Xbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) =
        U *ᵥ Pi.single (Sum.elim (fun _ ↦ b + 1) (fun _ ↦ 0)) (1 : ℂ))
    (hZ_act : ∀ b : ZMod 2,
      Zbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) =
        ((-1 : ℂ) ^ b.val) •
          (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ))) :
    let M := (ketBra (choiEncodingStateOption U)).submatrix
      (sitePiEquiv (Option σ)) (sitePiEquiv (Option σ))
    vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none M M =
      Matrix.diagonal (reducedVectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none M M) ∧
    vectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none M M =
      Matrix.diagonal (reducedVectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none M M) := by
  intro M
  have hsub : M = (2 : ℂ) • stabilizerProjFin2 (encodingStabilizer S Xbar Zbar) := by
    ext; simp [M, stabilizerProjFin2_apply, stabilizerProjector_encodingStabilizer_eq_ketBra hS hk
      hXm hZm hXh hZh hXc hZc hXZ hU hcode hX_act hZ_act]
  have ⟨hA, hB⟩ := vectorEnum_encodingStabilizer_diagonal hS hXm hZm hXh hZh hXc hZc hXZ
  refine ⟨vectorEnumA_eq_diagonal_reduced _ _ _ _ _ fun p p' hp ↦ ?_,
    vectorEnumB_eq_diagonal_reduced _ _ _ _ _ fun p p' hp ↦ ?_⟩
  · have hA0 := congr_fun₂ hA p p'
    rw [Matrix.diagonal_apply_ne _ hp] at hA0
    rw [hsub, vectorEnumA_smul_left_right, hA0, smul_zero]
  · have hB0 := congr_fun₂ hB p p'
    rw [Matrix.diagonal_apply_ne _ hp] at hB0
    rw [hsub, vectorEnumB_smul_left_right, hB0, smul_zero]

end Corollary47Single

end Papers.arxiv_2211_02756
