module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri, "Some
   results on pseudo MV-algebras with square roots", arXiv:2210.09350v1,
   https://arxiv.org/abs/2210.09350v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09350.StrictAndAtomless
public import Papers.arxiv_2210_09350.Representation

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime

/-!
# Strong Atomlessness Equivalence for Strict Representable Pseudo MV-Algebras (`arxiv-2210.09350`)

Formalizes the end of Section 5 (`main.tex:1397–1485`) of Anatolij Dvurečenskij and Omid Zahiri,
*"Some results on pseudo MV-algebras with square roots"* (`arXiv:2210.09350`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `lem_3_17_1_i_iff_ii`, `lem_3_17_1_i_iff_iii`, `lem_3_17_1_tfae`, `lem_3_17_1`: characterization
  of strong atomlessness in representable pseudo MV-algebras (Lemma 5.9).
- `thm_8_1_of_isStrictSquareRoot`, `thm_8_1`: every strict representable pseudo MV-algebra is
  strongly atomless (Theorem 5.10).
- `strict_iff_stronglyAtomless_of_representable`, `mv_strict_iff_stronglyAtomless`: equivalence
  between having a strict square root and strong atomlessness on representable pseudo MV-algebras
  and on arbitrary MV-algebras.
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra

attribute [local simp] SquareRootImage.apply_zero_le
attribute [local simp] IteratedSquareRootImage.iterate_apply_zero_le
attribute [local instance] UnitalLGroupCat.addGroup UnitalLGroupCat.lattice
public section

section StrongAtomlessCharacterization

universe u

/-- **Lemma 5.9 `(i) ↔ (ii)`**: A representable pseudo MV-algebra `M` is strongly atomless
if and only if for every `x ≠ 0` there exists `0 < y < x` with `y ⊓ (x ⊙ y^-) ≠ 0`. -/
theorem lem_3_17_1_i_iff_ii {M : Type u} [PseudoMVAlgebra M]
    (hrep : IsRepresentablePseudoMV M) :
    IsStronglyAtomless M ↔
      ∀ x : M, x ≠ 0 → ∃ y : M, 0 < y ∧ y < x ∧ y ⊓ pMul x (pNegL y) ≠ 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ (isStronglyAtomless_iff M).mpr fun x hx ↦ ?_⟩
  · obtain ⟨P, hxP, hnotAtom⟩ := (isStronglyAtomless_iff M).mp h x hx
    have hqx0 : P.1.quotientMk x ≠ 0 := mt P.1.quotientMk_eq_zero_iff.mp hxP
    have hq_exists : ∃ q : P.1.Quotient, q < P.1.quotientMk x ∧ q ≠ 0 := by
      by_contra hnone
      push Not at hnone
      refine hnotAtom ⟨by simpa only [PseudoMVAlgebra.bot_eq_zero] using hqx0, fun q hq ↦ ?_⟩
      simpa only [PseudoMVAlgebra.bot_eq_zero] using hnone q hq
    obtain ⟨q, hqx, hq0⟩ := hq_exists
    induction q using PseudoMVIdeal.quotient_induction_on with | _ z =>
    let y := x ⊓ z
    have hqy : P.1.quotientMk y = P.1.quotientMk z := by
      rw [P.1.quotientMk_inf, inf_eq_right.mpr hqx.le]
    have hy0 : 0 < y := lt_of_le_of_ne (zero_le y) fun h0 ↦ hq0 <| by
      rw [← hqy, ← h0, P.1.quotientMk_zero]
    have hyx : y < x := lt_of_le_of_ne inf_le_left fun heq ↦ hqx.ne <| by
      rw [← hqy, heq]
    refine ⟨y, hy0, hyx, fun hinf ↦ ?_⟩
    rcases ((PseudoMVIdeal.isPrime_iff_of_inf_eq_zero P.1).mp P.2.1).2 hinf with hyP | hsubP
    · exact hq0 (hqy ▸ P.1.quotientMk_eq_zero_iff.mpr hyP)
    · have hle : P.1.quotientMk x ≤ P.1.quotientMk z := by
        rw [← hqy]
        exact P.1.quotientMk_le_iff_pSubL_mem.mpr (by simpa only [pSubL_def] using hsubP)
      exact hqx.not_ge hle
  · obtain ⟨y, hy0, hyx, hinf⟩ := h x hx
    have hP_exists :
        ∃ P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}, y ⊓ pMul x (pNegL y) ∉ P.1 := by
      by_contra hforall
      push Not at hforall
      have hbot : y ⊓ pMul x (pNegL y) ∈ (⊥ : PseudoMVIdeal M) := by
        rw [← (isRepresentablePseudoMV_iff M).mp hrep, PseudoMVIdeal.mem_sInf]
        intro P hP
        exact hforall ⟨P, hP⟩
      exact hinf (PseudoMVIdeal.mem_bot.mp hbot)
    obtain ⟨P, hnotMem⟩ := hP_exists
    have hy_not : y ∉ P.1 := fun hyP ↦ hnotMem (P.1.mem_of_le inf_le_left hyP)
    have hsub_not : pMul x (pNegL y) ∉ P.1 := fun hsubP ↦ hnotMem (P.1.mem_of_le inf_le_right hsubP)
    have hx_not : x ∉ P.1 := fun hxP ↦ hy_not (P.1.mem_of_le hyx.le hxP)
    refine ⟨P, hx_not, fun hatom ↦ ?_⟩
    have hqy0 : (⊥ : P.1.Quotient) < P.1.quotientMk y := by
      rw [PseudoMVAlgebra.bot_eq_zero]
      exact lt_of_le_of_ne (zero_le _) (Ne.symm (mt P.1.quotientMk_eq_zero_iff.mp hy_not))
    have hqyx : P.1.quotientMk y ≤ P.1.quotientMk x := OrderHomClass.mono P.1.quotientMkHom hyx.le
    have hq_eq : P.1.quotientMk y = P.1.quotientMk x :=
      (lt_or_eq_of_le hqyx).resolve_left fun hlt ↦ hqy0.ne' (hatom.lt_iff.mp hlt)
    have h0 : P.1.quotientMk (pMul x (pNegL y)) = 0 := by
      rw [P.1.quotientMk_pMul, P.1.quotientMk_pNegL, ← hq_eq, ← pSubL_def, pSubL_self]
    exact hsub_not (P.1.quotientMk_eq_zero_iff.mp h0)

/-- **Lemma 5.9 `(i) ↔ (iii)`**: A representable pseudo MV-algebra `M` is strongly atomless
if and only if for every `x ≠ 0` there exists `0 < y < x` with `y ⊓ (y^~ ⊙ x) ≠ 0`. -/
theorem lem_3_17_1_i_iff_iii {M : Type u} [PseudoMVAlgebra M]
    (hrep : IsRepresentablePseudoMV M) :
    IsStronglyAtomless M ↔
      ∀ x : M, x ≠ 0 → ∃ y : M, 0 < y ∧ y < x ∧ y ⊓ pMul (pNegR y) x ≠ 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ (isStronglyAtomless_iff M).mpr fun x hx ↦ ?_⟩
  · obtain ⟨P, hxP, hnotAtom⟩ := (isStronglyAtomless_iff M).mp h x hx
    have hqx0 : P.1.quotientMk x ≠ 0 := mt P.1.quotientMk_eq_zero_iff.mp hxP
    have hq_exists : ∃ q : P.1.Quotient, q < P.1.quotientMk x ∧ q ≠ 0 := by
      by_contra hnone
      push Not at hnone
      refine hnotAtom ⟨by simpa only [PseudoMVAlgebra.bot_eq_zero] using hqx0, fun q hq ↦ ?_⟩
      simpa only [PseudoMVAlgebra.bot_eq_zero] using hnone q hq
    obtain ⟨q, hqx, hq0⟩ := hq_exists
    induction q using PseudoMVIdeal.quotient_induction_on with | _ z =>
    let y := x ⊓ z
    have hqy : P.1.quotientMk y = P.1.quotientMk z := by
      rw [P.1.quotientMk_inf, inf_eq_right.mpr hqx.le]
    have hy0 : 0 < y := lt_of_le_of_ne (zero_le y) fun h0 ↦ hq0 <| by
      rw [← hqy, ← h0, P.1.quotientMk_zero]
    have hyx : y < x := lt_of_le_of_ne inf_le_left fun heq ↦ hqx.ne <| by
      rw [← hqy, heq]
    refine ⟨y, hy0, hyx, fun hinf ↦ ?_⟩
    rcases ((PseudoMVIdeal.isPrime_iff_of_inf_eq_zero P.1).mp P.2.1).2 hinf with hyP | hsubP
    · exact hq0 (hqy ▸ P.1.quotientMk_eq_zero_iff.mpr hyP)
    · have hle : P.1.quotientMk x ≤ P.1.quotientMk z := by
        rw [← hqy]
        exact P.1.quotientMk_le_iff_pSubR_mem.mpr (by simpa only [pSubR_def] using hsubP)
      exact hqx.not_ge hle
  · obtain ⟨y, hy0, hyx, hinf⟩ := h x hx
    have hP_exists :
        ∃ P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}, y ⊓ pMul (pNegR y) x ∉ P.1 := by
      by_contra hforall
      push Not at hforall
      have hbot : y ⊓ pMul (pNegR y) x ∈ (⊥ : PseudoMVIdeal M) := by
        rw [← (isRepresentablePseudoMV_iff M).mp hrep, PseudoMVIdeal.mem_sInf]
        intro P hP
        exact hforall ⟨P, hP⟩
      exact hinf (PseudoMVIdeal.mem_bot.mp hbot)
    obtain ⟨P, hnotMem⟩ := hP_exists
    have hy_not : y ∉ P.1 := fun hyP ↦ hnotMem (P.1.mem_of_le inf_le_left hyP)
    have hsub_not : pMul (pNegR y) x ∉ P.1 := fun hsubP ↦ hnotMem (P.1.mem_of_le inf_le_right hsubP)
    have hx_not : x ∉ P.1 := fun hxP ↦ hy_not (P.1.mem_of_le hyx.le hxP)
    refine ⟨P, hx_not, fun hatom ↦ ?_⟩
    have hqy0 : (⊥ : P.1.Quotient) < P.1.quotientMk y := by
      rw [PseudoMVAlgebra.bot_eq_zero]
      exact lt_of_le_of_ne (zero_le _) (Ne.symm (mt P.1.quotientMk_eq_zero_iff.mp hy_not))
    have hqyx : P.1.quotientMk y ≤ P.1.quotientMk x := OrderHomClass.mono P.1.quotientMkHom hyx.le
    have hq_eq : P.1.quotientMk y = P.1.quotientMk x :=
      (lt_or_eq_of_le hqyx).resolve_left fun hlt ↦ hqy0.ne' (hatom.lt_iff.mp hlt)
    have h0 : P.1.quotientMk (pMul (pNegR y) x) = 0 := by
      rw [P.1.quotientMk_pMul, P.1.quotientMk_pNegR, hq_eq, ← pSubR_def, pSubR_self]
    exact hsub_not (P.1.quotientMk_eq_zero_iff.mp h0)

/-- **Lemma 5.9** (`List.TFAE` form): Equivalence of strong atomlessness and both positive-meet
splitting conditions in a representable pseudo MV-algebra. -/
theorem lem_3_17_1_tfae {M : Type u} [PseudoMVAlgebra M] (hrep : IsRepresentablePseudoMV M) :
    List.TFAE
      [IsStronglyAtomless M,
       ∀ x : M, x ≠ 0 → ∃ y : M, 0 < y ∧ y < x ∧ y ⊓ pMul x (pNegL y) ≠ 0,
       ∀ x : M, x ≠ 0 → ∃ y : M, 0 < y ∧ y < x ∧ y ⊓ pMul (pNegR y) x ≠ 0] := by
  tfae_have 1 ↔ 2 := lem_3_17_1_i_iff_ii hrep
  tfae_have 1 ↔ 3 := lem_3_17_1_i_iff_iii hrep
  tfae_finish

/-- **Lemma 5.9** (combined): Equivalence of `(i)` `IsStronglyAtomless M`, `(ii)`, and `(iii)`
for a representable pseudo MV-algebra `M`. -/
theorem lem_3_17_1 {M : Type u} [PseudoMVAlgebra M] (hrep : IsRepresentablePseudoMV M) :
    (IsStronglyAtomless M ↔
      ∀ x : M, x ≠ 0 → ∃ y : M, 0 < y ∧ y < x ∧ y ⊓ pMul x (pNegL y) ≠ 0) ∧
    (IsStronglyAtomless M ↔
      ∀ x : M, x ≠ 0 → ∃ y : M, 0 < y ∧ y < x ∧ y ⊓ pMul (pNegR y) x ≠ 0) :=
  ⟨lem_3_17_1_i_iff_ii hrep, lem_3_17_1_i_iff_iii hrep⟩

/-- **Theorem 5.10 (witnessed by a strict square root `r`)**: Every representable pseudo
MV-algebra with a strict square root `r` is strongly atomless (`y = (r (x^-))^\sim` satisfies
`2 • y = x` in `UniversalGroup M`, yielding `0 < y < x` and `y ⊓ (x ⊙ y^-) = y ≠ 0` for all
`x ≠ 0`). -/
theorem thm_8_1_of_isStrictSquareRoot {M : Type u} [PseudoMVAlgebra M]
    (hrep : IsRepresentablePseudoMV M) {r : M → M} (hr : IsStrictSquareRoot r) :
    IsStronglyAtomless M := by
  refine (lem_3_17_1_i_iff_ii hrep).mpr fun x hx ↦ ?_
  let e := universalUnitIntervalEquiv M
  let u := universalUnit M
  have hu : Order.IsStrongOrderUnit u := isStrongOrderUnit_universalUnit M
  have hrep' : IsRepresentablePseudoMV (UnitIntervalPseudoMV (UniversalGroup M) u) :=
    e.isRepresentablePseudoMV_iff.mp hrep
  let r' : UnitIntervalPseudoMV (UniversalGroup M) u →
      UnitIntervalPseudoMV (UniversalGroup M) u := e ∘ r ∘ e.symm
  have hr' : IsStrictSquareRoot r' := ⟨thm_corHome_two hr.isSquareRoot e, by
    change e (r (e.symm 0)) = pNegL (e (r (e.symm 0)))
    rw [map_zero, ← map_pNegL e, ← hr.apply_zero_eq_pNegL]⟩
  have hsym' := thm_th_sym hu hrep' hr'
  have hu_cent : u ∈ AddSubgroup.center (UniversalGroup M) :=
    UnitIntervalPseudoMV.unit_mem_center_of_isStrongOrderUnit_of_isStrictSquareRoot hu hr'
  have hcu (g : UniversalGroup M) : g + u = u + g := AddSubgroup.mem_center_iff.mp hu_cent g
  let y : M := pNegR (r (pNegL x))
  let x' := e x
  let y' := e y
  have hy'_eq : y' = pNegR (r' (pNegL x')) := by
    change e (pNegR (r (pNegL x))) = pNegR (e (r (e.symm (pNegL (e x)))))
    rw [map_pNegR, ← map_pNegL e, e.symm_apply_apply]
  have hy'_val : y'.val = -(r' (pNegL x')).val + u := by
    rw [hy'_eq, UnitIntervalPseudoMV.val_pNegR]
  have h2r : (r' (pNegL x')).val + (r' (pNegL x')).val = (u - x'.val) + u := by
    rw [← two_nsmul, (thm_7_2 hu hrep' hsym'.1 hr' (pNegL x')).2.2, UnitIntervalPseudoMV.val_pNegL]
  have hy2 : y'.val + y'.val = x'.val := by
    have hcomm : u + -(r' (pNegL x')).val = -(r' (pNegL x')).val + u :=
      (hcu (-(r' (pNegL x')).val)).symm
    calc
      y'.val + y'.val
        = (-(r' (pNegL x')).val + u) + (-(r' (pNegL x')).val + u) := by rw [hy'_val]
      _ = -(r' (pNegL x')).val + (u + -(r' (pNegL x')).val) + u := by simp only [add_assoc]
      _ = (-(r' (pNegL x')).val + -(r' (pNegL x')).val) + (u + u) := by
          rw [hcomm]; simp only [add_assoc]
      _ = -((r' (pNegL x')).val + (r' (pNegL x')).val) + (u + u) := by rw [neg_add_rev]
      _ = -((u - x'.val) + u) + (u + u) := by rw [h2r]
      _ = -u + x'.val + u := by
          simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, neg_add_cancel_left]
      _ = x'.val := by rw [add_assoc, hcu x'.val, ← add_assoc, neg_add_cancel, zero_add]
  have hx'0 : x'.val ≠ 0 := fun h0 ↦ hx <| e.injective <|
    (UnitIntervalPseudoMV.ext (h0.trans UnitIntervalPseudoMV.val_zero.symm)).trans (map_zero e).symm
  have hy'0 : y'.val ≠ 0 := fun h0 ↦ hx'0 (by rw [← hy2, h0, add_zero])
  have hy0 : 0 < y := lt_of_le_of_ne (zero_le y) fun h0 ↦ hy'0 <| by
    rw [show y' = e y from rfl, ← h0, map_zero, UnitIntervalPseudoMV.val_zero]
  have hyx' : y' < x' := lt_of_le_of_ne
    (UnitIntervalPseudoMV.le_def.mpr (hy2 ▸ le_add_of_nonneg_right y'.val_nonneg))
    fun h ↦ hy'0 <| by
      have hv := congrArg UnitIntervalPseudoMV.val h
      rw [← hy2] at hv
      exact left_eq_add.mp hv
  have hyx : y < x := lt_of_le_of_ne (e.map_le_map_iff.mp hyx'.le) fun h ↦
    hyx'.ne (congrArg e h)
  have hmul' : pMul x' (pNegL y') = y' := UnitIntervalPseudoMV.ext <| by
    rw [UnitIntervalPseudoMV.val_pMul, UnitIntervalPseudoMV.val_pNegL, ← hy2,
      sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_assoc, neg_add_cancel_left,
      add_neg_cancel, add_zero, sup_eq_left.mpr y'.val_nonneg]
  have hmul : pMul x (pNegL y) = y := EquivLike.injective e <| by
    rw [map_pMul, map_pNegL]; exact hmul'
  refine ⟨y, hy0, hyx, ?_⟩
  rw [hmul, inf_idem]
  exact hy0.ne'

/-- **Theorem 5.10**: Every representable pseudo MV-algebra with a strict square root is strongly
atomless. -/
theorem thm_8_1 {M : Type u} [PseudoMVAlgebra M] (hrep : IsRepresentablePseudoMV M)
    (hstrict : HasStrictSquareRoot M) : IsStronglyAtomless M :=
  let ⟨_, hr⟩ := hstrict
  thm_8_1_of_isStrictSquareRoot hrep hr

/-- On a representable pseudo MV-algebra `M` equipped with a square root `r`, `r` is strict if
and only if `M` is strongly atomless (combining Theorems 4.9 and 5.10). -/
theorem isStrictSquareRoot_iff_isStronglyAtomless_of_representable {M : Type u} [PseudoMVAlgebra M]
    (hrep : IsRepresentablePseudoMV M) {r : M → M} (hr : IsSquareRoot r) :
    IsStrictSquareRoot r ↔ IsStronglyAtomless M :=
  ⟨fun hs ↦ thm_8_1_of_isStrictSquareRoot hrep hs, fun h ↦ thm_3_17 h hr⟩

/-- On a representable pseudo MV-algebra `M` admitting a square root, `M` admits a strict square
root if and only if `M` is strongly atomless. -/
theorem hasStrictSquareRoot_iff_isStronglyAtomless_of_hasSquareRoot {M : Type u} [PseudoMVAlgebra M]
    (hrep : IsRepresentablePseudoMV M) (hsq : HasSquareRoot M) :
    HasStrictSquareRoot M ↔ IsStronglyAtomless M :=
  ⟨thm_8_1 hrep, fun h ↦ let ⟨r, hr⟩ := hsq; ⟨r, thm_3_17 h hr⟩⟩

/-- Every strict MV-algebra (`HasStrictSquareRoot`) is strongly atomless (Theorem 5.10). -/
theorem mv_thm_8_1 (A : Type u) [MVAlgebra A]
    (hstrict : @HasStrictSquareRoot A (MVAlgebra.toPseudoMVAlgebra A)) :
    @IsStronglyAtomless A (MVAlgebra.toPseudoMVAlgebra A) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  thm_8_1 (MVAlgebra.isRepresentablePseudoMV A) hstrict

/-- Every MV-algebra with a square root is strict if and only if it is strongly atomless. -/
theorem mv_strict_iff_stronglyAtomless (A : Type u) [MVAlgebra A]
    (hsq : @HasSquareRoot A (MVAlgebra.toPseudoMVAlgebra A)) :
    @HasStrictSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) ↔
      @IsStronglyAtomless A (MVAlgebra.toPseudoMVAlgebra A) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  hasStrictSquareRoot_iff_isStronglyAtomless_of_hasSquareRoot
    (MVAlgebra.isRepresentablePseudoMV A) hsq

end StrongAtomlessCharacterization

end

end Papers.arxiv_2210_09350
