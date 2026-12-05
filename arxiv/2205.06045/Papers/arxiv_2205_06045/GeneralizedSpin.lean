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
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.FullCover

import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Action
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.CliffordGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Generators
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Kernel
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Norm
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Five
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Four
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Equivalent Characterizations, Bridges, and Generalized Spin Groups

This module formalizes the equivalent characterizations of the Clifford group `Γ = Γ^1`, the
Lipschitz group `Γ^±`, and its even subgroup `Γ^+` (including their Cartan–Dieudonné vector-product
descriptions), all subgroup inclusions and Clifford-conjugation (`star`) norm equivalences for the
standard and generalized spin groups, canonical identifications with `Mathlib` and `TauCeti` spin
and pin carriers together with the two-sheeted covering of `O(p, q)` by `Pin(p, q)` under twisted
conjugation, the coincidence of standard and generalized spin groups in dimensions `1 ≤ n ≤ 5`, and
their strict separation in dimensions `n ≥ 6`. All results are verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06045.lipschitzGroup_eq_gammaCheck_gradeSubmodule_one`,
  `mem_lipschitzGroup_iff_mem_pPlusMinus_and_ad_gradeOne`,
  `mem_lipschitzEven_iff_mem_pPlus_and_ad_gradeOne`,
  `gammaAdj_gradeSubmodule_one_eq_centerUnits_sup_lipschitzGroup`,
  `mem_gammaAdj_gradeSubmodule_one_iff_mem_pGroup_and_ad`.
* `Papers.arxiv_2205_06045.mem_lipschitzGroup_iff_exists_vector_prod_le_finrank`,
  `mem_lipschitzEven_iff_exists_even_vector_prod_le_finrank`,
  `mem_lipschitzGroup_iff_exists_vector_prod_le_max_two`,
  `mem_lipschitzEven_iff_exists_even_vector_prod_le_max_two`,
  `mem_gammaAdj_gradeOne_iff_exists_center_mul_vector_prod_le_finrank`.
* Subgroup inclusions and `star`-norm equivalences for `aPlus`, `bPlus`, `qPlusMinusPosA`,
  `qPlusMinusPosB`, `qPlusPlusMinus`, `qPlusPos`, `pinA`, `pinB`, `pinAPos`, `pinBPos`, `pinStd`,
  `pinStdPosA`, `pinStdPosB`, `spinStd`, `spinStdPos`, `pinQ`, `pinQPosA`, `pinQPosB`, `spinQ`,
  and `spinQPos`.
* `Papers.arxiv_2205_06045.spinQPos_eq_evenUnitaryGroup`,
  `spinStdPos_eq_range_spinGroup_toUnits`, `mem_pinGroup_iff_mem_pinStdPosB`,
  `pinStd_comap_lipschitzGroup_eq_cliffordFullCover`,
  `exists_pinStd_realCliffordForm_twistedAd_eq`.
* `Papers.arxiv_2205_06045.lipschitzGroup_eq_qPlusMinus_of_finrank_le_five`,
  `pinStd_eq_pinQ_of_finrank_le_five`, `pinStdPosA_eq_pinQPosA_of_finrank_le_five`,
  `pinStdPosB_eq_pinQPosB_of_finrank_le_five`, `spinStd_eq_spinQ_of_finrank_le_five`,
  `spinStdPos_eq_spinQPos_of_finrank_le_five`, `lipschitzGroup_lt_qPlusMinus_of_six_le`, and
  strict inclusions `<` for `n ≥ 6` on `realCliffordForm` and `complexCliffordForm`.

## Source correspondence

Corresponds to `arXiv:2205.06045` (`wileyNJD-Doc.tex`),
Section 1 (`L157–160` and `L207–223`, Equations `(\ref{Cl2})`–`(\ref{Lip3})`) and Section 8
(`\label{sectGS}`, `L1313–1382`, Equations `(\ref{Lip11})`–`(\ref{SpinQ+})`).

## Formalization Notes

In `arXiv:2205.06045` (`L222`, `L1319`, `L1324`), the vector-product descriptions of `Γ^±` and
`Γ^+` write `m ≤ n` and `2m ≤ n`. For `n ≥ 2` these bounds hold verbatim; at `n = 1`, representing
non-square scalar units in `Γ^+ = C^{0×}` as products of vectors requires `2 = max n 2` vectors
(while `Γ^1` satisfies `m ≤ n` for all `n ≥ 1` since scalars already lie in `Z^×`). See
`Papers/arxiv_2205_06045/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2205_06045/Errata.lean`.
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module TauCeti

/-! ### Parity, norm inclusions, and `star`-norm equivalences -/

section CommRingLipschitz

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)]
  {Q : QuadraticForm R M}

private lemma zmod2_eq_zero_or_one : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide

/-- Every element of `lipschitzGroup Q` is homogeneous of even or odd parity (`Γ^± ≤ P^±`). -/
theorem lipschitzGroup_le_pPlusMinus : lipschitzGroup Q ≤ pPlusMinus Q := by
  intro T hT
  obtain ⟨p, hp⟩ := lipschitzGroup.exists_mem_evenOdd hT
  rcases zmod2_eq_zero_or_one p with rfl | rfl
  · exact mem_pPlusMinus_iff.mpr (Or.inl hp)
  · exact mem_pPlusMinus_iff.mpr (Or.inr hp)

end CommRingLipschitz

section FieldGeneral

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- A Clifford unit `T` has underlying element in `CliffordAlgebra.pinGroup Q` if and only if
`T ∈ pinStdPosB Q`. -/
theorem mem_pinGroup_iff_mem_pinStdPosB [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    (T : CliffordAlgebra Q) ∈ pinGroup Q ↔ T ∈ pinStdPosB Q := by
  rw [mem_pinStdPosB_iff, mem_pinBPos_iff]
  refine ⟨fun hT ↦ ?_, fun ⟨hL, hstar⟩ ↦ ?_⟩
  · have hL : T ∈ lipschitzGroup Q := (pinGroup.units_mem_iff.mp hT).1
    have h1 := (mem_pinGroup_iff_lipschitzNorm_eq_one Q ⟨T, hL⟩).mp hT
    exact ⟨hL, by simpa [h1] using star_mul_self_eq_algebraMap_lipschitzNorm Q ⟨T, hL⟩⟩
  · refine (mem_pinGroup_iff_lipschitzNorm_eq_one Q ⟨T, hL⟩).mpr (Units.ext ?_)
    apply algebraMap_injective Q
    rw [← star_mul_self_eq_algebraMap_lipschitzNorm Q ⟨T, hL⟩, hstar, Units.val_one, map_one]

private lemma exists_vector_prod_of_scalar_mul (hQ : Q.Nondegenerate) (hn : 1 ≤ finrank K V)
    (c : Kˣ) (l₀ : List V) (haniso₀ : ∀ v ∈ l₀, Q v ≠ 0) :
    ∃ l : List V, l.length ≤ max l₀.length 2 ∧ (∀ v ∈ l, Q v ≠ 0) ∧
      algebraMap K (CliffordAlgebra Q) (c : K) * (l₀.map (ι Q)).prod = (l.map (ι Q)).prod := by
  cases l₀ with
  | nil =>
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hn
    obtain ⟨v₀, hv₀_unit⟩ := hQ.exists_isUnit
    have hv₀ : Q v₀ ≠ 0 := hv₀_unit.ne_zero
    refine ⟨[((c : K) * (Q v₀)⁻¹) • v₀, v₀], by simp, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [QuadraticMap.map_smul, smul_eq_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero c.ne_zero (inv_ne_zero hv₀))
          (mul_ne_zero c.ne_zero (inv_ne_zero hv₀))) hv₀
      · exact hv₀
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_smul,
        Algebra.smul_mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul]
      rw [mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
  | cons v₁ tl =>
    refine ⟨(c : K) • v₁ :: tl, le_max_left _ _, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [QuadraticMap.map_smul, smul_eq_mul]
        exact mul_ne_zero (mul_ne_zero c.ne_zero c.ne_zero) (haniso₀ v₁ List.mem_cons_self)
      · exact haniso₀ w (List.mem_cons_of_mem v₁ hw')
    · simp [Algebra.algebraMap_eq_smul_one]

/-- Inclusion `Pin^A ≤ A_±`. -/
theorem pinA_le_aPlusMinus : pinA Q ≤ aPlusMinus Q := fun _ hT ↦
  (mem_pinA_iff.mp hT).elim
    (fun h ↦ mem_aPlusMinus_iff.mpr (Submodule.mem_one.mpr ⟨1, by simp [h]⟩))
    (fun h ↦ mem_aPlusMinus_iff.mpr (Submodule.mem_one.mpr ⟨-1, by simp [h]⟩))

/-- Inclusion `Pin^B ≤ B_±`. -/
theorem pinB_le_bPlusMinus : pinB Q ≤ bPlusMinus Q := fun _ hT ↦
  (mem_pinB_iff.mp hT).elim
    (fun h ↦ mem_bPlusMinus_iff.mpr (Submodule.mem_one.mpr ⟨1, by simp [h]⟩))
    (fun h ↦ mem_bPlusMinus_iff.mpr (Submodule.mem_one.mpr ⟨-1, by simp [h]⟩))

section PositivityNoInvTwo

variable [Algebra ℝ K]

/-- Inclusion `A_+ ≤ A_±`. -/
theorem aPlus_le_aPlusMinus : aPlus Q ≤ aPlusMinus Q := fun _ hT ↦ by
  obtain ⟨r, _, hr⟩ := mem_aPlus_iff.mp hT
  exact mem_aPlusMinus_iff.mpr (Submodule.mem_one.mpr ⟨algebraMap ℝ K r, hr.symm⟩)

/-- Inclusion `B_+ ≤ B_±`. -/
theorem bPlus_le_bPlusMinus : bPlus Q ≤ bPlusMinus Q := fun _ hT ↦ by
  obtain ⟨r, _, hr⟩ := mem_bPlus_iff.mp hT
  exact mem_bPlusMinus_iff.mpr (Submodule.mem_one.mpr ⟨algebraMap ℝ K r, hr.symm⟩)

/-- Inclusion `Pin^A_+ ≤ A_+`. -/
theorem pinAPos_le_aPlus : pinAPos Q ≤ aPlus Q := fun _ hT ↦
  mem_aPlus_iff.mpr ⟨1, one_pos, by simp [mem_pinAPos_iff.mp hT]⟩

/-- Inclusion `Pin^B_+ ≤ B_+`. -/
theorem pinBPos_le_bPlus : pinBPos Q ≤ bPlus Q := fun _ hT ↦
  mem_bPlus_iff.mpr ⟨1, one_pos, by simp [mem_pinBPos_iff.mp hT]⟩

end PositivityNoInvTwo

section FieldWithInvTwo

variable [Invertible (2 : K)]

/-- For a nondegenerate form in positive dimension, `pPlus Q` is a strict subgroup of
`pPlusMinus Q`. -/
theorem pPlus_lt_pPlusMinus (hQ : Q.Nondegenerate) (hn : 0 < finrank K V) :
    pPlus Q < pPlusMinus Q := by
  refine lt_of_le_not_ge (pPlus_le_pPlusMinus Q) fun hge ↦ ?_
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hn
  have : Nontrivial (CliffordAlgebra Q) := (algebraMap_injective Q).nontrivial
  obtain ⟨v, hv⟩ := hQ.exists_isUnit
  let _ : Invertible (Q v) := hv.invertible
  have h1 : (unitι Q v : CliffordAlgebra Q) ∈ evenOdd Q 1 :=
    coe_unitι (Q := Q) v ▸ ι_mem_evenOdd_one Q v
  have hbot : (unitι Q v : CliffordAlgebra Q) ∈ evenOdd Q 0 ⊓ evenOdd Q 1 :=
    ⟨mem_pPlus_iff.mp (hge (mem_pPlusMinus_iff.mpr (Or.inr h1))), h1⟩
  rw [(evenOdd_isCompl Q).inf_eq_bot, Submodule.mem_bot] at hbot
  exact (unitι Q v).ne_zero hbot

/-- Inclusion `Q^+_± ≤ P^+`. -/
theorem qPlusPlusMinus_le_pPlus : qPlusPlusMinus Q ≤ pPlus Q := fun _ hT ↦
  (mem_qPlusPlusMinus_iff.mp hT).1

/-- Inclusion `Pin^Q ≤ Q^±`. -/
theorem pinQ_le_qPlusMinus : pinQ Q ≤ qPlusMinus Q := fun _ hT ↦
  mem_qPlusMinus_iff.mpr ⟨(mem_pinQ_iff.mp hT).1, pinA_le_aPlusMinus (mem_pinQ_iff.mp hT).2⟩

/-- Inclusion `Spin^Q ≤ Q^+_±`. -/
theorem spinQ_le_qPlusPlusMinus : spinQ Q ≤ qPlusPlusMinus Q := fun _ hT ↦
  mem_qPlusPlusMinus_iff.mpr ⟨(mem_spinQ_iff.mp hT).1, pinA_le_aPlusMinus (mem_spinQ_iff.mp hT).2⟩

/-- Inclusion `Pin ≤ Pin^Q`. -/
theorem pinStd_le_pinQ : pinStd Q ≤ pinQ Q := fun _ hT ↦
  mem_pinQ_iff.mpr ⟨lipschitzGroup_le_pPlusMinus (mem_pinStd_iff.mp hT).1, (mem_pinStd_iff.mp hT).2⟩

/-- Inclusion `Pin_{+A} ≤ Pin^Q_{+A}`. -/
theorem pinStdPosA_le_pinQPosA : pinStdPosA Q ≤ pinQPosA Q := fun _ hT ↦
  mem_pinQPosA_iff.mpr ⟨lipschitzGroup_le_pPlusMinus (mem_pinStdPosA_iff.mp hT).1,
    (mem_pinStdPosA_iff.mp hT).2⟩

/-- Inclusion `Pin_{+B} ≤ Pin^Q_{+B}`. -/
theorem pinStdPosB_le_pinQPosB : pinStdPosB Q ≤ pinQPosB Q := fun _ hT ↦
  mem_pinQPosB_iff.mpr ⟨lipschitzGroup_le_pPlusMinus (mem_pinStdPosB_iff.mp hT).1,
    (mem_pinStdPosB_iff.mp hT).2⟩

/-- Inclusion `Spin ≤ Spin^Q`. -/
theorem spinStd_le_spinQ : spinStd Q ≤ spinQ Q := fun _ hT ↦
  mem_spinQ_iff.mpr ⟨(mem_lipschitzEven_iff.mp (mem_spinStd_iff.mp hT).1).2,
    (mem_spinStd_iff.mp hT).2⟩

/-- Inclusion `Spin_+ ≤ Spin^Q_+`. -/
theorem spinStdPos_le_spinQPos : spinStdPos Q ≤ spinQPos Q := fun _ hT ↦
  mem_spinQPos_iff.mpr ⟨(mem_lipschitzEven_iff.mp (mem_spinStdPos_iff.mp hT).1).2,
    (mem_spinStdPos_iff.mp hT).2⟩

/-- Every element of `lipschitzGroup Q` has scalar reverse norm, so `Γ^± ≤ Q^±`. -/
theorem lipschitzGroup_le_qPlusMinus : lipschitzGroup Q ≤ qPlusMinus Q := fun T hT ↦
  mem_qPlusMinus_iff.mpr ⟨lipschitzGroup_le_pPlusMinus hT, mem_aPlusMinus_iff.mpr
    (Submodule.mem_one.mpr ⟨(cliffordNorm Q ⟨T, hT⟩ : K),
      (reverse_mul_self_eq_algebraMap_cliffordNorm ⟨T, hT⟩).symm⟩)⟩

private lemma star_eq_reverse_of_mem_pPlus {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ pPlus Q) :
    star (T : CliffordAlgebra Q) = reverse (T : CliffordAlgebra Q) := by
  rw [star_def, involute_eq_of_mem_even (mem_pPlus_iff.mp hT)]

private lemma star_eq_reverse_or_neg_of_mem_pPlusMinus {T : (CliffordAlgebra Q)ˣ}
    (hT : T ∈ pPlusMinus Q) :
    star (T : CliffordAlgebra Q) = reverse (T : CliffordAlgebra Q) ∨
      star (T : CliffordAlgebra Q) = -reverse (T : CliffordAlgebra Q) :=
  (mem_pPlusMinus_iff.mp hT).imp
    (fun h0 ↦ by rw [star_def, involute_eq_of_mem_even h0])
    (fun h1 ↦ by rw [star_def, involute_eq_of_mem_odd h1, map_neg])

private lemma mem_pinA_iff_mem_pinB_of_mem_pPlusMinus {T : (CliffordAlgebra Q)ˣ}
    (hT : T ∈ pPlusMinus Q) :
    T ∈ pinA Q ↔ T ∈ pinB Q := by
  rw [mem_pinA_iff, mem_pinB_iff]
  rcases star_eq_reverse_or_neg_of_mem_pPlusMinus hT with h | h
  · rw [h]
  · rw [h, neg_mul]
    exact ⟨fun hr ↦ hr.elim (fun h1 ↦ Or.inr (by rw [h1]))
        (fun hm1 ↦ Or.inl (by rw [hm1, neg_neg])),
      fun hs ↦ hs.elim (fun h1 ↦ Or.inr (neg_eq_iff_eq_neg.mp h1))
        (fun hm1 ↦ Or.inl (neg_inj.mp hm1))⟩

/-- Equivalent Clifford-conjugation (`star`) characterization of `qPlusPlusMinus Q`. -/
theorem mem_qPlusPlusMinus_iff_mem_pPlus_and_bPlusMinus {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPlusPlusMinus Q ↔ T ∈ pPlus Q ∧ T ∈ bPlusMinus Q := by
  rw [mem_qPlusPlusMinus_iff]
  exact and_congr_right fun hp ↦ by
    rw [mem_aPlusMinus_iff, mem_bPlusMinus_iff, star_eq_reverse_of_mem_pPlus hp]

/-- Equivalent Clifford-conjugation (`star`) characterization of `pinStd Q`. -/
theorem mem_pinStd_iff_mem_lipschitzGroup_and_pinB {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinStd Q ↔ T ∈ lipschitzGroup Q ∧ T ∈ pinB Q := by
  rw [mem_pinStd_iff]
  exact and_congr_right fun hL ↦
    mem_pinA_iff_mem_pinB_of_mem_pPlusMinus (lipschitzGroup_le_pPlusMinus hL)

/-- Equivalent Clifford-conjugation (`star`) characterization of `spinStd Q`. -/
theorem mem_spinStd_iff_mem_lipschitzEven_and_pinB {T : (CliffordAlgebra Q)ˣ} :
    T ∈ spinStd Q ↔ T ∈ lipschitzEven Q ∧ T ∈ pinB Q := by
  rw [mem_spinStd_iff]
  exact and_congr_right fun hE ↦ mem_pinA_iff_mem_pinB_of_mem_pPlusMinus
    (pPlus_le_pPlusMinus Q (mem_lipschitzEven_iff.mp hE).2)

/-- Equivalent Clifford-conjugation (`star`) characterization of `spinStdPos Q`. -/
theorem mem_spinStdPos_iff_mem_lipschitzEven_and_pinBPos {T : (CliffordAlgebra Q)ˣ} :
    T ∈ spinStdPos Q ↔ T ∈ lipschitzEven Q ∧ T ∈ pinBPos Q := by
  rw [mem_spinStdPos_iff]
  exact and_congr_right fun hE ↦ by
    rw [mem_pinAPos_iff, mem_pinBPos_iff,
      star_eq_reverse_of_mem_pPlus (mem_lipschitzEven_iff.mp hE).2]

/-- Equivalent Clifford-conjugation (`star`) characterization of `pinQ Q`. -/
theorem mem_pinQ_iff_mem_pPlusMinus_and_pinB {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinQ Q ↔ T ∈ pPlusMinus Q ∧ T ∈ pinB Q := by
  rw [mem_pinQ_iff]
  exact and_congr_right mem_pinA_iff_mem_pinB_of_mem_pPlusMinus

/-- Equivalent Clifford-conjugation (`star`) characterization of `spinQ Q`. -/
theorem mem_spinQ_iff_mem_pPlus_and_pinB {T : (CliffordAlgebra Q)ˣ} :
    T ∈ spinQ Q ↔ T ∈ pPlus Q ∧ T ∈ pinB Q := by
  rw [mem_spinQ_iff]
  exact and_congr_right fun hp ↦ mem_pinA_iff_mem_pinB_of_mem_pPlusMinus (pPlus_le_pPlusMinus Q hp)

/-- Equivalent Clifford-conjugation (`star`) characterization of `spinQPos Q`. -/
theorem mem_spinQPos_iff_mem_pPlus_and_pinBPos {T : (CliffordAlgebra Q)ˣ} :
    T ∈ spinQPos Q ↔ T ∈ pPlus Q ∧ T ∈ pinBPos Q := by
  rw [mem_spinQPos_iff]
  exact and_congr_right fun hp ↦ by
    rw [mem_pinAPos_iff, mem_pinBPos_iff, star_eq_reverse_of_mem_pPlus hp]

section PositivityWithInvTwo

variable [Algebra ℝ K]

/-- Inclusion `Q^±_{+A} ≤ A_+`. -/
theorem qPlusMinusPosA_le_aPlus : qPlusMinusPosA Q ≤ aPlus Q := fun _ hT ↦
  (mem_qPlusMinusPosA_iff.mp hT).2

/-- Inclusion `Q^±_{+B} ≤ B_+`. -/
theorem qPlusMinusPosB_le_bPlus : qPlusMinusPosB Q ≤ bPlus Q := fun _ hT ↦
  (mem_qPlusMinusPosB_iff.mp hT).2

/-- Inclusion `Q^±_{+A} ≤ Q^±`. -/
theorem qPlusMinusPosA_le_qPlusMinus : qPlusMinusPosA Q ≤ qPlusMinus Q := fun _ hT ↦
  mem_qPlusMinus_iff.mpr ⟨(mem_qPlusMinusPosA_iff.mp hT).1,
    aPlus_le_aPlusMinus (mem_qPlusMinusPosA_iff.mp hT).2⟩

/-- Inclusion `Q^±_{+B} ≤ Q^±`. -/
theorem qPlusMinusPosB_le_qPlusMinus : qPlusMinusPosB Q ≤ qPlusMinus Q := by
  intro T hT
  obtain ⟨hp, hb⟩ := mem_qPlusMinusPosB_iff.mp hT
  obtain ⟨r, _, hr⟩ := mem_bPlus_iff.mp hb
  refine mem_qPlusMinus_iff.mpr ⟨hp, mem_aPlusMinus_iff.mpr ?_⟩
  rcases star_eq_reverse_or_neg_of_mem_pPlusMinus hp with h | h
  · rw [h] at hr; exact Submodule.mem_one.mpr ⟨algebraMap ℝ K r, hr.symm⟩
  · rw [h, neg_mul] at hr
    exact Submodule.mem_one.mpr ⟨-algebraMap ℝ K r, by rw [map_neg, ← neg_eq_iff_eq_neg.mp hr]⟩

/-- Inclusion `Q^+_+ ≤ P^+`. -/
theorem qPlusPos_le_pPlus : qPlusPos Q ≤ pPlus Q := fun _ hT ↦ (mem_qPlusPos_iff.mp hT).1

/-- Inclusion `Pin^Q_{+A} ≤ Q^±_{+A}`. -/
theorem pinQPosA_le_qPlusMinusPosA : pinQPosA Q ≤ qPlusMinusPosA Q := fun _ hT ↦
  mem_qPlusMinusPosA_iff.mpr ⟨(mem_pinQPosA_iff.mp hT).1,
    pinAPos_le_aPlus (mem_pinQPosA_iff.mp hT).2⟩

/-- Inclusion `Pin^Q_{+B} ≤ Q^±_{+B}`. -/
theorem pinQPosB_le_qPlusMinusPosB : pinQPosB Q ≤ qPlusMinusPosB Q := fun _ hT ↦
  mem_qPlusMinusPosB_iff.mpr ⟨(mem_pinQPosB_iff.mp hT).1,
    pinBPos_le_bPlus (mem_pinQPosB_iff.mp hT).2⟩

/-- Inclusion `Spin^Q_+ ≤ Q^+_+`. -/
theorem spinQPos_le_qPlusPos : spinQPos Q ≤ qPlusPos Q := fun _ hT ↦
  mem_qPlusPos_iff.mpr ⟨(mem_spinQPos_iff.mp hT).1, pinAPos_le_aPlus (mem_spinQPos_iff.mp hT).2⟩

/-- Equivalent Clifford-conjugation (`star`) characterization of `qPlusPos Q`. -/
theorem mem_qPlusPos_iff_mem_pPlus_and_bPlus {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPlusPos Q ↔ T ∈ pPlus Q ∧ T ∈ bPlus Q := by
  rw [mem_qPlusPos_iff]
  exact and_congr_right fun hp ↦ by
    rw [mem_aPlus_iff, mem_bPlus_iff, star_eq_reverse_of_mem_pPlus hp]

end PositivityWithInvTwo

/-! ### Canonical bridges to `Mathlib` and `TauCeti` -/

/-- The generalized spin group `Spin^Q_+` coincides with `CliffordAlgebra.evenUnitaryGroup Q`. -/
theorem spinQPos_eq_evenUnitaryGroup : spinQPos Q = CliffordAlgebra.evenUnitaryGroup Q := by
  ext T
  rw [mem_spinQPos_iff, mem_pPlus_iff, mem_pinAPos_iff,
    evenUnitaryGroup.mem_iff_reverse_mul_self_eq_one, ← Subalgebra.mem_toSubmodule,
    even_toSubmodule]

/-- The standard group `Spin_+` coincides with the unit image of `CliffordAlgebra.spinGroup Q`. -/
theorem spinStdPos_eq_range_spinGroup_toUnits :
    spinStdPos Q = (spinGroup.toUnits : spinGroup Q →* (CliffordAlgebra Q)ˣ).range := by
  ext T
  rw [range_spinGroup_toUnits, Subgroup.mem_inf, ← spinQPos_eq_evenUnitaryGroup,
    mem_spinStdPos_iff, mem_lipschitzEven_iff, mem_spinQPos_iff, and_assoc]

/-- Pulling `pinStd Q` back along `(lipschitzGroup Q).subtype` yields
`CliffordAlgebra.cliffordFullCover Q`. -/
theorem pinStd_comap_lipschitzGroup_eq_cliffordFullCover :
    (pinStd Q).comap (lipschitzGroup Q).subtype = cliffordFullCover Q := by
  ext x
  rw [Subgroup.mem_comap, Subgroup.coe_subtype, mem_pinStd_iff, and_iff_right x.2, mem_pinA_iff,
    mem_cliffordFullCover_iff, reverse_mul_self_eq_algebraMap_cliffordNorm]
  have h1 : algebraMap K (CliffordAlgebra Q) (cliffordNorm Q x : K) = 1 ↔ cliffordNorm Q x = 1 := by
    rw [← map_one (algebraMap K (CliffordAlgebra Q)), (algebraMap_injective Q).eq_iff,
      ← Units.val_one, Units.val_inj]
  have hm1 : algebraMap K (CliffordAlgebra Q) (cliffordNorm Q x : K) = -1 ↔
      cliffordNorm Q x = -1 := by
    rw [← map_one (algebraMap K (CliffordAlgebra Q)), ← map_neg, (algebraMap_injective Q).eq_iff,
      ← Units.val_one, ← Units.val_neg, Units.val_inj]
  rw [h1, hm1]

private lemma exists_vector_list_of_reflections (lr : List (QuadraticMap.orthogonalGroup Q))
    (hlr : ∀ r ∈ lr, ∃ (v : V) (_ : Invertible (Q v)), QuadraticMap.reflectionOrthogonal Q v = r) :
    ∃ (l : List V) (P : lipschitzGroup Q), l.length = lr.length ∧ (∀ v ∈ l, Q v ≠ 0) ∧
      ((P : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod ∧
      lipschitzToOrthogonal Q P = lr.prod := by
  induction lr with
  | nil => exact ⟨[], 1, rfl, by simp, by simp, by simp⟩
  | cons r tl ih =>
    obtain ⟨v, hv_inv, hrv⟩ := hlr r List.mem_cons_self
    let _ : Invertible (Q v) := hv_inv
    obtain ⟨l_tl, P_tl, hlen_tl, haniso_tl, hcoe_tl, horth_tl⟩ :=
      ih (fun s hs ↦ hlr s (List.mem_cons_of_mem r hs))
    refine ⟨v :: l_tl, ⟨unitι Q v, unitι_mem_lipschitzGroup v⟩ * P_tl, by simp [hlen_tl], ?_,
      by simp [coe_unitι, hcoe_tl], ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Invertible.ne_zero (Q w)
      · exact haniso_tl w hw'
    · rw [map_mul, lipschitzToOrthogonal_unitι, hrv, horth_tl, List.prod_cons]

private lemma even_length_of_mem_pPlus_eq_prod {T : (CliffordAlgebra Q)ˣ} (hTp : T ∈ pPlus Q)
    {l : List V} (hprod : (T : CliffordAlgebra Q) = (l.map (ι Q)).prod) :
    Even l.length := by
  have : Nontrivial (CliffordAlgebra Q) := (algebraMap_injective Q).nontrivial
  by_contra hnot
  have h1 : (T : CliffordAlgebra Q) ∈ evenOdd Q 1 :=
    hprod ▸ prod_map_ι_mem_evenOdd_one_of_odd_length (Nat.not_even_iff_odd.mp hnot)
  have hbot : (T : CliffordAlgebra Q) ∈ evenOdd Q 0 ⊓ evenOdd Q 1 := ⟨mem_pPlus_iff.mp hTp, h1⟩
  rw [(evenOdd_isCompl Q).inf_eq_bot, Submodule.mem_bot] at hbot
  exact T.ne_zero hbot

omit [Invertible (2 : K)] in
private lemma smul_bivector_fourVector_mul {E₁ E₂ : CliffordAlgebra Q} {s₁ s₂ : K}
    (hcomm : E₂ * E₁ = E₁ * E₂) (hE₁ : E₁ * E₁ = algebraMap K _ s₁)
    (hE₂ : E₂ * E₂ = algebraMap K _ s₂) (c₁ c₂ d₁ d₂ : K) :
    (c₁ • E₁ + c₂ • E₂) * (d₁ • E₁ + d₂ • E₂) =
      algebraMap K _ (c₁ * d₁ * s₁ + c₂ * d₂ * s₂) + (c₁ * d₂ + c₂ * d₁) • (E₁ * E₂) := by
  calc (c₁ • E₁ + c₂ • E₂) * (d₁ • E₁ + d₂ • E₂)
      = (c₁ * d₁) • (E₁ * E₁) + (c₁ * d₂) • (E₁ * E₂) +
          ((c₂ * d₁) • (E₂ * E₁) + (c₂ * d₂) • (E₂ * E₂)) := by
        simp only [add_mul, mul_add, smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
        module
    _ = algebraMap K _ (c₁ * d₁ * s₁ + c₂ * d₂ * s₂) + (c₁ * d₂ + c₂ * d₁) • (E₁ * E₂) := by
        rw [hcomm, hE₁, hE₂]; simp only [Algebra.algebraMap_eq_smul_one, smul_smul]; module

private lemma exists_bivector_add_fourVector_unit_notMem_lipschitzGroup (v : Fin 6 → V)
    (hortho : ∀ i j, i ≠ j → Q.IsOrtho (v i) (v j)) (haniso : ∀ i, Q (v i) ≠ 0) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hN : a ^ 2 * (Q (v 0) * Q (v 1)) + b ^ 2 * (Q (v 2) * Q (v 3) * Q (v 4) * Q (v 5)) ≠ 0) :
    ∃ T : (CliffordAlgebra Q)ˣ,
      (T : CliffordAlgebra Q) = a • (ι Q (v 0) * ι Q (v 1)) +
          b • (ι Q (v 2) * (ι Q (v 3) * (ι Q (v 4) * ι Q (v 5)))) ∧
        T ∈ pPlus Q ∧
        reverse (T : CliffordAlgebra Q) * T = algebraMap K (CliffordAlgebra Q)
          (a ^ 2 * (Q (v 0) * Q (v 1)) + b ^ 2 * (Q (v 2) * Q (v 3) * Q (v 4) * Q (v 5))) ∧
        T ∉ lipschitzGroup Q := by
  let l₁ : List V := [v 0, v 1]
  let l₂ : List V := [v 2, v 3, v 4, v 5]
  let l : List V := List.ofFn v
  have hl : l.Pairwise Q.IsOrtho := List.pairwise_ofFn.mpr fun i j hij ↦ hortho i j (ne_of_lt hij)
  have hl₁ : l₁.Pairwise Q.IsOrtho := by simp [l₁, hortho 0 1 (by decide)]
  have hl₂ : l₂.Pairwise Q.IsOrtho := by
    simp [l₂, hortho 2 3 (by decide), hortho 2 4 (by decide), hortho 2 5 (by decide),
      hortho 3 4 (by decide), hortho 3 5 (by decide), hortho 4 5 (by decide)]
  let E₁ : CliffordAlgebra Q := (l₁.map (ι Q)).prod
  let E₂ : CliffordAlgebra Q := (l₂.map (ι Q)).prod
  have hE₁_val : E₁ = ι Q (v 0) * ι Q (v 1) := by simp [E₁, l₁]
  have hE₂_val : E₂ = ι Q (v 2) * (ι Q (v 3) * (ι Q (v 4) * ι Q (v 5))) := by simp [E₂, l₂]
  have hE₂_comm (k : Fin 6) (hk : k = 0 ∨ k = 1) : E₂ * ι Q (v k) = ι Q (v k) * E₂ := by
    have ho : ∀ x ∈ l₂, Q.IsOrtho x (v k) := by
      rcases hk with rfl | rfl <;> simp [l₂, hortho 2 0 (by decide), hortho 3 0 (by decide),
        hortho 4 0 (by decide), hortho 5 0 (by decide), hortho 2 1 (by decide),
        hortho 3 1 (by decide), hortho 4 1 (by decide), hortho 5 1 (by decide)]
    have hc := prod_map_ι_mul_ι_of_forall_isOrtho (Q := Q) ho
    rwa [show l₂.length = 4 from rfl, Even.neg_one_pow (by decide), one_smul] at hc
  have hcomm : E₂ * E₁ = E₁ * E₂ := by
    rw [hE₁_val, ← mul_assoc, hE₂_comm 0 (Or.inl rfl), mul_assoc, hE₂_comm 1 (Or.inr rfl),
      ← mul_assoc]
  have hE₁_sq : E₁ * E₁ = algebraMap K (CliffordAlgebra Q) (-(Q (v 0) * Q (v 1))) := by
    simpa [E₁, l₁] using prod_map_ι_sq_scalar (Q := Q) hl₁
  have hE₂_sq : E₂ * E₂ =
      algebraMap K (CliffordAlgebra Q) (Q (v 2) * Q (v 3) * Q (v 4) * Q (v 5)) := by
    have hs := prod_map_ι_sq_scalar (Q := Q) hl₂
    rw [show l₂.length = 4 from rfl, show (4 : ℕ).choose 2 = 6 from rfl,
      Even.neg_one_pow (by decide), one_mul] at hs
    simpa [E₂, l₂, mul_assoc] using hs
  have hE₁_rev : reverse E₁ = -E₁ := by
    simpa [E₁, l₁] using reverse_prod_map_ι_of_pairwise_isOrtho (Q := Q) hl₁
  have hE₂_rev : reverse E₂ = E₂ := by
    have hr := reverse_prod_map_ι_of_pairwise_isOrtho (Q := Q) hl₂
    rwa [show l₂.length = 4 from rfl, show (4 : ℕ).choose 2 = 6 from rfl,
      Even.neg_one_pow (by decide), one_smul] at hr
  let q₀₁ : K := Q (v 0) * Q (v 1)
  let q₂₃₄₅ : K := Q (v 2) * Q (v 3) * Q (v 4) * Q (v 5)
  let N : K := a ^ 2 * q₀₁ + b ^ 2 * q₂₃₄₅
  let X : CliffordAlgebra Q := a • E₁ + b • E₂
  let Y : CliffordAlgebra Q := (-a) • E₁ + b • E₂
  have hYX : Y * X = algebraMap K (CliffordAlgebra Q) N := by
    rw [smul_bivector_fourVector_mul hcomm hE₁_sq hE₂_sq (-a) b a b,
      show -a * b + b * a = 0 by ring, zero_smul, add_zero]
    congr 1; ring
  have hXY : X * Y = algebraMap K (CliffordAlgebra Q) N := by
    rw [smul_bivector_fourVector_mul hcomm hE₁_sq hE₂_sq a b (-a) b,
      show a * b + b * -a = 0 by ring, zero_smul, add_zero]
    congr 1; ring
  let T : (CliffordAlgebra Q)ˣ := ⟨X, N⁻¹ • Y,
    by rw [Algebra.mul_smul_comm, hXY, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hN, one_smul],
    by rw [Algebra.smul_mul_assoc, hYX, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hN, one_smul]⟩
  have hX_even : X ∈ evenOdd Q 0 := Submodule.add_mem _
    (Submodule.smul_mem _ a (prod_map_ι_mem_evenOdd_zero_of_even_length
      (by rw [show l₁.length = 2 from rfl]; decide)))
    (Submodule.smul_mem _ b (prod_map_ι_mem_evenOdd_zero_of_even_length
      (by rw [show l₂.length = 4 from rfl]; decide)))
  have hrevX : reverse X = Y := by simp [X, Y, map_add, map_smul, hE₁_rev, hE₂_rev, neg_smul]
  refine ⟨T, by rw [← hE₁_val, ← hE₂_val], mem_pPlus_iff.mpr hX_even,
    by change reverse X * X = _; rw [hrevX, hYX], fun hTL ↦ ?_⟩
  have hmem := lipschitzGroup.involute_act_ι_mem_range_ι hTL (v 0)
  have hv10 : ι Q (v 1) * ι Q (v 0) = -(ι Q (v 0) * ι Q (v 1)) := by
    simpa using prod_map_ι_mul_ι_of_forall_isOrtho (Q := Q) (l := [v 1]) (m := v 0)
      (by simp [hortho 1 0 (by decide)])
  have hv0Y : ι Q (v 0) * Y = X * ι Q (v 0) := by
    have hv0E₁ : ι Q (v 0) * E₁ = -(E₁ * ι Q (v 0)) := by
      rw [hE₁_val, mul_assoc, hv10, mul_neg, ← mul_assoc, neg_neg]
    dsimp only [X, Y]
    rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, neg_smul, hv0E₁, smul_neg, neg_neg,
      hE₂_comm 0 (Or.inl rfl)]
  let M : K := -(a ^ 2 * q₀₁) + b ^ 2 * q₂₃₄₅
  have hXX : X * X = algebraMap K (CliffordAlgebra Q) M + (2 * a * b) • (l.map (ι Q)).prod := by
    have hprod_l : E₁ * E₂ = (l.map (ι Q)).prod := by
      rw [show l = l₁ ++ l₂ from rfl, List.map_append, List.prod_append]
    rw [smul_bivector_fourVector_mul hcomm hE₁_sq hE₂_sq a b a b, hprod_l,
      show a * b + b * a = 2 * a * b by ring]
    congr 2; ring
  have hact_eq : involute (T : CliffordAlgebra Q) * ι Q (v 0) * T⁻¹.val =
      (N⁻¹ * M) • ι Q (v 0) + (N⁻¹ * (2 * a * b)) • ((l.map (ι Q)).prod * ι Q (v 0)) := by
    change involute X * ι Q (v 0) * (N⁻¹ • Y) = _
    rw [involute_eq_of_mem_even hX_even, Algebra.mul_smul_comm, mul_assoc, hv0Y, ← mul_assoc, hXX,
      add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, smul_add,
      smul_smul, smul_smul]
  rw [hact_eq] at hmem
  have hsub : (N⁻¹ * (2 * a * b)) • ((l.map (ι Q)).prod * ι Q (v 0)) ∈ LinearMap.range (ι Q) := by
    have h := (LinearMap.range (ι Q)).sub_mem hmem
      (Submodule.smul_mem _ (N⁻¹ * M) (LinearMap.mem_range_self (ι Q) (v 0)))
    rwa [add_sub_cancel_left] at h
  have hcoeff : N⁻¹ * (2 * a * b) ≠ 0 := mul_ne_zero (inv_ne_zero hN)
    (mul_ne_zero (mul_ne_zero (Invertible.ne_zero (2 : K)) ha) hb)
  exact prod_map_ι_mul_ι_notMem_range_ι hl (by rw [List.length_ofFn]; decide)
    (by rw [List.length_ofFn]; decide)
    (fun u hu ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu; exact haniso i)
    (List.mem_ofFn.mpr ⟨0, rfl⟩) ((Submodule.smul_mem_iff _ hcoeff).mp hsub)

private lemma strict_spin_inclusions_of_exists_spinQPos_notMem
    (h : ∃ T ∈ spinQPos Q, T ∉ lipschitzGroup Q) :
    pinStd Q < pinQ Q ∧ pinStdPosA Q < pinQPosA Q ∧ pinStdPosB Q < pinQPosB Q ∧
      spinStd Q < spinQ Q ∧ spinStdPos Q < spinQPos Q := by
  obtain ⟨T, hTs, hTnot⟩ := h
  obtain ⟨hTp, hTApos⟩ := mem_spinQPos_iff.mp hTs
  have hTA : T ∈ pinA Q := mem_pinA_iff.mpr (Or.inl (mem_pinAPos_iff.mp hTApos))
  have hTBpos : T ∈ pinBPos Q := (mem_spinQPos_iff_mem_pPlus_and_pinBPos.mp hTs).2
  have hTpm : T ∈ pPlusMinus Q := pPlus_le_pPlusMinus Q hTp
  refine ⟨lt_of_le_not_ge pinStd_le_pinQ fun hg ↦ hTnot (mem_pinStd_iff.mp
      (hg (mem_pinQ_iff.mpr ⟨hTpm, hTA⟩))).1,
    lt_of_le_not_ge pinStdPosA_le_pinQPosA fun hg ↦ hTnot (mem_pinStdPosA_iff.mp
      (hg (mem_pinQPosA_iff.mpr ⟨hTpm, hTApos⟩))).1,
    lt_of_le_not_ge pinStdPosB_le_pinQPosB fun hg ↦ hTnot (mem_pinStdPosB_iff.mp
      (hg (mem_pinQPosB_iff.mpr ⟨hTpm, hTBpos⟩))).1,
    lt_of_le_not_ge spinStd_le_spinQ fun hg ↦ hTnot (mem_lipschitzEven_iff.mp
      (mem_spinStd_iff.mp (hg (mem_spinQ_iff.mpr ⟨hTp, hTA⟩))).1).1,
    lt_of_le_not_ge spinStdPos_le_spinQPos fun hg ↦ hTnot (mem_lipschitzEven_iff.mp
      (mem_spinStdPos_iff.mp (hg hTs)).1).1⟩

/-! ### Stabilizer characterizations, Cartan–Dieudonné bounds, and coincidence for `n ≤ 5` -/

section FiniteDim

variable [FiniteDimensional K V]

/-- For a nondegenerate quadratic form in positive dimension, `lipschitzGroup Q` coincides with
the twisted-adjoint stabilizer `Γ̌(C^1)` of the vector subspace. -/
theorem lipschitzGroup_eq_gammaCheck_gradeSubmodule_one (hQ : Q.Nondegenerate)
    (hn : 0 < finrank K V) :
    lipschitzGroup Q = gammaCheck Q (gradeSubmodule Q 1) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hn
  ext T
  rw [mem_lipschitzGroup_iff_involute_act_ι_mem_range_ι Q hQ hQ.exists_isUnit,
    mem_gammaCheck_iff, gradeSubmodule_one]
  refine ⟨fun h ↦ ?_, fun h v ↦ by simpa [twistedAd_apply] using h (ι Q v) ⟨v, rfl⟩⟩
  rintro _ ⟨v, rfl⟩
  simpa [twistedAd_apply] using h v

/-- For a nondegenerate form in positive dimension, `T ∈ lipschitzGroup Q` if and only if
`T ∈ pPlusMinus Q` and conjugation `ad Q T` preserves `gradeSubmodule Q 1`. -/
theorem mem_lipschitzGroup_iff_mem_pPlusMinus_and_ad_gradeOne (hQ : Q.Nondegenerate)
    (hn : 0 < finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzGroup Q ↔
      T ∈ pPlusMinus Q ∧ ∀ u ∈ gradeSubmodule Q 1, ad Q T u ∈ gradeSubmodule Q 1 := by
  refine ⟨fun hT ↦ ?_, fun ⟨hp, had⟩ ↦ ?_⟩
  · have hp : T ∈ pPlusMinus Q := lipschitzGroup_le_pPlusMinus hT
    have htw : T ∈ gammaCheck Q (gradeSubmodule Q 1) :=
      lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ hn ▸ hT
    refine ⟨hp, fun u hu ↦ ?_⟩
    rcases twistedAd_eq_ad_or_neg_of_mem_pPlusMinus hp with h | h
    · simpa [h u] using mem_gammaCheck_iff.mp htw u hu
    · have ht := mem_gammaCheck_iff.mp htw u hu
      rw [h u] at ht
      simpa using Submodule.neg_mem _ ht
  · rw [lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ hn, mem_gammaCheck_iff]
    intro u hu
    rcases twistedAd_eq_ad_or_neg_of_mem_pPlusMinus hp with h | h
    · rw [h u]; exact had u hu
    · rw [h u]; exact Submodule.neg_mem _ (had u hu)

/-- For a nondegenerate form in positive dimension, `T ∈ lipschitzEven Q` if and only if
`T ∈ pPlus Q` and conjugation `ad Q T` preserves `gradeSubmodule Q 1`. -/
theorem mem_lipschitzEven_iff_mem_pPlus_and_ad_gradeOne (hQ : Q.Nondegenerate)
    (hn : 0 < finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzEven Q ↔
      T ∈ pPlus Q ∧ ∀ u ∈ gradeSubmodule Q 1, ad Q T u ∈ gradeSubmodule Q 1 := by
  rw [mem_lipschitzEven_iff, mem_lipschitzGroup_iff_mem_pPlusMinus_and_ad_gradeOne hQ hn]
  exact ⟨fun ⟨⟨_, had⟩, hp⟩ ↦ ⟨hp, had⟩, fun ⟨hp, had⟩ ↦ ⟨⟨pPlus_le_pPlusMinus Q hp, had⟩, hp⟩⟩

private lemma gammaAdj_gradeSubmodule_one_le_pGroup (hQ : Q.Nondegenerate) :
    gammaAdj Q (gradeSubmodule Q 1) ≤ pGroup Q := by
  intro T hT
  suffices hinv : T⁻¹ ∈ pGroup Q by simpa using (pGroup Q).inv_mem hinv
  rw [← gammaCheck_gradePair_zero_top hQ, mem_gammaCheck_gradePair_zero_top_iff hQ, inv_inv]
  have hcent_mem : involute T⁻¹.val * T.val ∈ Subalgebra.center K (CliffordAlgebra Q) := by
    rw [Subalgebra.mem_center_iff]
    intro U
    induction U using CliffordAlgebra.induction with
    | algebraMap r => exact Algebra.commutes r _
    | ι v =>
      have hv1 : ι Q v ∈ gradeSubmodule Q 1 := (gradeSubmodule_one Q).symm ▸ ⟨v, rfl⟩
      have hinv_eq := involute_eq_of_mem_odd
        (gradeSubmodule_le_evenOdd Q 1 (mem_gammaAdj_iff.mp hT (ι Q v) hv1))
      rw [ad_apply, map_mul, map_mul, involute_ι, mul_neg, neg_mul, neg_inj] at hinv_eq
      calc ι Q v * (involute T⁻¹.val * T.val)
          = (involute T⁻¹.val * involute T.val) * ι Q v * (involute T⁻¹.val * T.val) := by
            rw [← map_mul, Units.inv_mul, map_one, one_mul]
        _ = involute T⁻¹.val * (involute T.val * ι Q v * involute T⁻¹.val) * T.val := by
            simp only [mul_assoc]
        _ = (involute T⁻¹.val * T.val) * ι Q v := by rw [hinv_eq]; simp [mul_assoc]
    | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  rcases Nat.even_or_odd (finrank K V) with heven | hodd
  · obtain ⟨r, hr⟩ := Algebra.mem_bot.mp ((isCentral_of_even_finrank hQ heven).out hcent_mem)
    rw [← hr]
    exact mem_gradePair_iff.mpr (Submodule.mem_sup_left
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨r, rfl⟩))
  · exact (gradePair_zero_top_eq_center Q hQ hodd).symm ▸ hcent_mem

/-- For a nondegenerate form, `T ∈ Γ(C^1)` if and only if `T ∈ pGroup Q` and `ad Q T` preserves
`gradeSubmodule Q 1`. -/
theorem mem_gammaAdj_gradeSubmodule_one_iff_mem_pGroup_and_ad (hQ : Q.Nondegenerate)
    {T : (CliffordAlgebra Q)ˣ} :
    T ∈ gammaAdj Q (gradeSubmodule Q 1) ↔
      T ∈ pGroup Q ∧ ∀ u ∈ gradeSubmodule Q 1, ad Q T u ∈ gradeSubmodule Q 1 :=
  ⟨fun hT ↦ ⟨gammaAdj_gradeSubmodule_one_le_pGroup hQ hT, mem_gammaAdj_iff.mp hT⟩,
    fun ⟨_, had⟩ ↦ mem_gammaAdj_iff.mpr had⟩

/-- For a nondegenerate form in positive dimension, the Clifford group `Γ(C^1)` is generated by
central units and the Lipschitz group: `Γ(C^1) = Z^× ⊔ Γ^±`. -/
theorem gammaAdj_gradeSubmodule_one_eq_centerUnits_sup_lipschitzGroup (hQ : Q.Nondegenerate)
    (hn : 0 < finrank K V) :
    gammaAdj Q (gradeSubmodule Q 1) = centerUnits Q ⊔ lipschitzGroup Q := by
  have hcent_le : centerUnits Q ≤ gammaAdj Q (gradeSubmodule Q 1) := fun W hW ↦ by
    have hW' : W ∈ (centerUnits Q : Set (CliffordAlgebra Q)ˣ) := hW
    rw [← ker_ad_eq_centerUnits Q] at hW'
    exact mem_gammaAdj_iff.mpr fun u hu ↦ (hW' u).symm ▸ hu
  have hlip_le : lipschitzGroup Q ≤ gammaAdj Q (gradeSubmodule Q 1) := fun U hU ↦
    mem_gammaAdj_iff.mpr ((mem_lipschitzGroup_iff_mem_pPlusMinus_and_ad_gradeOne hQ hn).mp hU).2
  refine le_antisymm (fun T hT ↦ ?_) (sup_le hcent_le hlip_le)
  obtain ⟨W, hW, U, hU, rfl⟩ := mem_pGroup_iff.mp (gammaAdj_gradeSubmodule_one_le_pGroup hQ hT)
  have hU_adj : U ∈ gammaAdj Q (gradeSubmodule Q 1) := by
    simpa using (gammaAdj Q (gradeSubmodule Q 1)).mul_mem
      ((gammaAdj Q (gradeSubmodule Q 1)).inv_mem (hcent_le hW)) hT
  exact Subgroup.mul_mem_sup hW
    ((mem_lipschitzGroup_iff_mem_pPlusMinus_and_ad_gradeOne hQ hn).mpr
      ⟨hU, mem_gammaAdj_iff.mp hU_adj⟩)

private lemma exists_scalar_mul_vector_prod_of_mem_lipschitzGroup (hQ : Q.Nondegenerate)
    {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ lipschitzGroup Q) :
    ∃ (c : Kˣ) (l : List V), l.length ≤ finrank K V ∧ (∀ v ∈ l, Q v ≠ 0) ∧
      (T : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) (c : K) * (l.map (ι Q)).prod := by
  have : NeZero (2 : K) := ⟨Invertible.ne_zero (2 : K)⟩
  obtain ⟨lr, hlr, hlen, hprod⟩ := TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq
    Q hQ (lipschitzToOrthogonal Q ⟨T, hT⟩)
  obtain ⟨l, P, hl_len, haniso, hP_coe, hP_orth⟩ := exists_vector_list_of_reflections lr hlr
  have hker : (⟨T, hT⟩ : lipschitzGroup Q) * P⁻¹ ∈ (lipschitzToOrthogonal Q).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hP_orth, hprod, mul_inv_cancel]
  obtain ⟨c, hc⟩ := (mem_ker_lipschitzToOrthogonal_iff hQ).mp hker
  refine ⟨c, l, hl_len ▸ hlen, haniso, ?_⟩
  calc (T : CliffordAlgebra Q)
      = (((⟨T, hT⟩ * P⁻¹ : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((P : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by simp [mul_assoc]
    _ = algebraMap K (CliffordAlgebra Q) (c : K) * (l.map (ι Q)).prod := by rw [hc, hP_coe]

/-- For a nondegenerate form of dimension `n ≥ 1`, `T ∈ lipschitzGroup Q` if and only if `T` is a
product of at most `max (finrank K V) 2` anisotropic vectors. -/
theorem mem_lipschitzGroup_iff_exists_vector_prod_le_max_two (hQ : Q.Nondegenerate)
    (hn : 1 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzGroup Q ↔
      ∃ l : List V, l.length ≤ max (finrank K V) 2 ∧ (∀ v ∈ l, Q v ≠ 0) ∧
        (T : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  refine ⟨fun hT ↦ ?_, fun ⟨l, _, haniso, hprod⟩ ↦
    mem_lipschitzGroup_of_coe_eq_prod_map_ι l (fun v hv ↦ (haniso v hv).isUnit) hprod⟩
  obtain ⟨c, l₀, hlen₀, haniso₀, hT_eq⟩ := exists_scalar_mul_vector_prod_of_mem_lipschitzGroup hQ hT
  obtain ⟨l, hlen, haniso, hl_eq⟩ := exists_vector_prod_of_scalar_mul hQ hn c l₀ haniso₀
  exact ⟨l, hlen.trans (max_le_max_right 2 hlen₀), haniso, hT_eq.trans hl_eq⟩

/-- For a nondegenerate form of dimension `n ≥ 2`, `T ∈ lipschitzGroup Q` if and only if `T` is a
product of at most `finrank K V` anisotropic vectors. -/
theorem mem_lipschitzGroup_iff_exists_vector_prod_le_finrank (hQ : Q.Nondegenerate)
    (hn : 2 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzGroup Q ↔
      ∃ l : List V, l.length ≤ finrank K V ∧ (∀ v ∈ l, Q v ≠ 0) ∧
        (T : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  rw [mem_lipschitzGroup_iff_exists_vector_prod_le_max_two hQ (by omega), max_eq_left hn]

/-- For a nondegenerate form of dimension `n ≥ 1`, `T ∈ lipschitzEven Q` if and only if `T` is a
product of an even number `≤ max (finrank K V) 2` of anisotropic vectors. -/
theorem mem_lipschitzEven_iff_exists_even_vector_prod_le_max_two (hQ : Q.Nondegenerate)
    (hn : 1 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzEven Q ↔
      ∃ l : List V, Even l.length ∧ l.length ≤ max (finrank K V) 2 ∧ (∀ v ∈ l, Q v ≠ 0) ∧
        (T : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  rw [mem_lipschitzEven_iff, mem_lipschitzGroup_iff_exists_vector_prod_le_max_two hQ hn]
  refine ⟨fun ⟨⟨l, hlen, haniso, hprod⟩, hp⟩ ↦
    ⟨l, even_length_of_mem_pPlus_eq_prod hp hprod, hlen, haniso, hprod⟩, ?_⟩
  rintro ⟨l, heven, hlen, haniso, hprod⟩
  exact ⟨⟨l, hlen, haniso, hprod⟩,
    mem_pPlus_iff.mpr (hprod ▸ prod_map_ι_mem_evenOdd_zero_of_even_length heven)⟩

/-- For a nondegenerate form of dimension `n ≥ 2`, `T ∈ lipschitzEven Q` if and only if `T` is a
product of an even number `≤ finrank K V` of anisotropic vectors. -/
theorem mem_lipschitzEven_iff_exists_even_vector_prod_le_finrank (hQ : Q.Nondegenerate)
    (hn : 2 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzEven Q ↔
      ∃ l : List V, Even l.length ∧ l.length ≤ finrank K V ∧ (∀ v ∈ l, Q v ≠ 0) ∧
        (T : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  rw [mem_lipschitzEven_iff_exists_even_vector_prod_le_max_two hQ (by omega), max_eq_left hn]

/-- For a nondegenerate form of dimension `n ≥ 1`, `T ∈ Γ(C^1)` if and only if `T` is the product
of a central unit `W ∈ centerUnits Q` and at most `finrank K V` anisotropic vectors. -/
theorem mem_gammaAdj_gradeOne_iff_exists_center_mul_vector_prod_le_finrank (hQ : Q.Nondegenerate)
    (hn : 1 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ gammaAdj Q (gradeSubmodule Q 1) ↔
      ∃ W ∈ centerUnits Q, ∃ l : List V, l.length ≤ finrank K V ∧ (∀ v ∈ l, Q v ≠ 0) ∧
        (T : CliffordAlgebra Q) = W * (l.map (ι Q)).prod := by
  refine ⟨fun hT ↦ ?_, fun ⟨W, hW, l, _, haniso, hprod⟩ ↦ ?_⟩
  · obtain ⟨W, hW, U, hU, rfl⟩ := mem_pGroup_iff.mp (gammaAdj_gradeSubmodule_one_le_pGroup hQ hT)
    have hW_adj : W ∈ gammaAdj Q (gradeSubmodule Q 1) := by
      have hW' : W ∈ (centerUnits Q : Set (CliffordAlgebra Q)ˣ) := hW
      rw [← ker_ad_eq_centerUnits Q] at hW'
      exact mem_gammaAdj_iff.mpr fun u hu ↦ (hW' u).symm ▸ hu
    have hU_adj : U ∈ gammaAdj Q (gradeSubmodule Q 1) := by
      simpa using (gammaAdj Q (gradeSubmodule Q 1)).mul_mem
        ((gammaAdj Q (gradeSubmodule Q 1)).inv_mem hW_adj) hT
    have hU_lip : U ∈ lipschitzGroup Q :=
      (mem_lipschitzGroup_iff_mem_pPlusMinus_and_ad_gradeOne hQ hn).mpr
        ⟨hU, mem_gammaAdj_iff.mp hU_adj⟩
    obtain ⟨c, l, hlen, haniso, hU_eq⟩ :=
      exists_scalar_mul_vector_prod_of_mem_lipschitzGroup hQ hU_lip
    let cU : (CliffordAlgebra Q)ˣ := Units.map (algebraMap K (CliffordAlgebra Q)).toMonoidHom c
    refine ⟨W * cU, (centerUnits Q).mul_mem hW
      (mem_centerUnits_iff.mpr (Subalgebra.algebraMap_mem _ (c : K))), l, hlen, haniso, ?_⟩
    simp [cU, Units.val_mul, hU_eq, mul_assoc]
  · rw [gammaAdj_gradeSubmodule_one_eq_centerUnits_sup_lipschitzGroup hQ hn]
    let U : (CliffordAlgebra Q)ˣ := W⁻¹ * T
    have hU : U ∈ lipschitzGroup Q := mem_lipschitzGroup_of_coe_eq_prod_map_ι l
      (fun v hv ↦ (haniso v hv).isUnit) (by simp [U, Units.val_mul, hprod, ← mul_assoc])
    rw [show T = W * U by simp [U]]
    exact Subgroup.mul_mem_sup hW hU

/-- For a nondegenerate quadratic form in dimensions `1 ≤ n ≤ 5`, `lipschitzGroup Q` coincides with
`qPlusMinus Q`. -/
theorem lipschitzGroup_eq_qPlusMinus_of_finrank_le_five (hQ : Q.Nondegenerate)
    (hpos : 0 < finrank K V) (hn : finrank K V ≤ 5) :
    lipschitzGroup Q = qPlusMinus Q := by
  refine le_antisymm lipschitzGroup_le_qPlusMinus fun T hT ↦ ?_
  rw [lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ hpos, mem_gammaCheck_iff,
    gradeSubmodule_one]
  rintro _ ⟨v, rfl⟩
  obtain ⟨hTp, hTa⟩ := mem_qPlusMinus_iff.mp hT
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_aPlusMinus_iff.mp hTa)
  have hTrev : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) =
      algebraMap K (CliffordAlgebra Q) r := by
    calc (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q)
        = (T : CliffordAlgebra Q) * (reverse (T : CliffordAlgebra Q) * T) * T⁻¹.val := by
          simp [mul_assoc]
      _ = algebraMap K (CliffordAlgebra Q) r := by
          rw [← hr, ← Algebra.commutes r (T : CliffordAlgebra Q), mul_assoc, Units.mul_inv, mul_one]
  have hr_ne : r ≠ 0 := by
    rintro rfl
    have : Nontrivial (CliffordAlgebra Q) := (algebraMap_injective Q).nontrivial
    have hrev0 : reverse (T : CliffordAlgebra Q) = 0 := by
      simpa [← mul_assoc] using congrArg (T⁻¹.val * ·) hTrev
    have h10 : (1 : CliffordAlgebra Q) = 0 := by
      calc (1 : CliffordAlgebra Q) = reverse (T.val * T⁻¹.val) := by
            rw [Units.mul_inv, reverse.map_one]
        _ = 0 := by rw [reverse.map_mul, hrev0, mul_zero]
    exact one_ne_zero h10
  have hTinv : T⁻¹.val = r⁻¹ • reverse (T : CliffordAlgebra Q) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [Algebra.mul_smul_comm, hTrev, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ hr_ne, one_smul])
  let y : CliffordAlgebra Q := twistedAd Q T (ι Q v)
  have hy_odd : y ∈ evenOdd Q 1 := by
    have hcheck : T ∈ gammaCheck Q (evenOdd Q 1) := (gammaCheck_evenOdd_one hQ).symm ▸ hTp
    exact mem_gammaCheck_iff.mp hcheck (ι Q v) (ι_mem_evenOdd_one Q v)
  have hy_rev : reverse y = y := by
    have hbase : reverse (r⁻¹ • ((T : CliffordAlgebra Q) * ι Q v * reverse (T : CliffordAlgebra Q)))
        = r⁻¹ • ((T : CliffordAlgebra Q) * ι Q v * reverse (T : CliffordAlgebra Q)) := by
      rw [map_smul, reverse.map_mul, reverse.map_mul, reverse_reverse, reverse_ι, mul_assoc]
    rcases mem_pPlusMinus_iff_involute.mp hTp with he | ho
    · simpa [y, twistedAd_apply, he, hTinv, Algebra.mul_smul_comm] using hbase
    · have hy_eq : y = -(r⁻¹ • ((T : CliffordAlgebra Q) * ι Q v *
          reverse (T : CliffordAlgebra Q))) := by
        simp [y, twistedAd_apply, ho, hTinv, Algebra.mul_smul_comm]
      rw [hy_eq, map_neg, hbase]
  rcases Nat.lt_or_eq_of_le hn with hlt | h5
  · exact mem_range_ι_of_mem_evenOdd_one_of_reverse_eq_of_finrank_le_four Q
      (Nat.le_of_lt_succ hlt) hy_odd hy_rev
  · obtain ⟨l, hl, hlen, hspan, haniso⟩ := hQ.exists_list_pairwise_isOrtho
    have hlen5 : l.length = 5 := hlen.trans h5
    set ω : CliffordAlgebra Q := (l.map (ι Q)).prod
    have hcenter : ∀ z, Commute ω z := fun z ↦
      (Subalgebra.mem_center_iff.mp
        (prod_map_ι_mem_center_of_odd_length hl (by rw [hlen5]; decide) hspan) z).symm
    have hsq : ω * ω = algebraMap K _ ((-1 : K) ^ l.length.choose 2 * (l.map Q).prod) :=
      prod_map_ι_sq_scalar hl
    have hs : (-1 : K) ^ l.length.choose 2 * (l.map Q).prod ≠ 0 :=
      neg_one_pow_choose_two_mul_prod_map_ne_zero haniso
    have h0 : 0 < l.length := by omega
    have h1 : 1 < l.length := by omega
    have hcentral : ∀ {u : V} (t : K), ι Q u = t • ω → u = 0 := fun t ht ↦
      eq_zero_of_commute_ι_of_isOrtho (haniso _ (List.getElem_mem h0))
        (haniso _ (List.getElem_mem h1)) (List.pairwise_iff_getElem.mp hl 0 1 h0 h1 zero_lt_one)
        (by rw [ht]; exact (hcenter _).symm.smul_right t)
        (by rw [ht]; exact (hcenter _).symm.smul_right t)
    obtain ⟨y₁, ⟨w, rfl⟩, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp
      (mem_range_ι_sup_span_of_mem_evenOdd_one_of_reverse_eq_of_length_eq_five hl hspan hlen5
        hy_odd hy_rev)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    have hysq : (ι Q w + c • ω) * (ι Q w + c • ω) = algebraMap K _ (Q v) := by
      rw [hy]
      have had_sq : ad Q T (ι Q v) * ad Q T (ι Q v) = algebraMap K _ (Q v) := by
        rw [← map_mul, ι_sq_scalar, AlgEquiv.commutes]
      rcases twistedAd_eq_ad_or_neg_of_mem_pPlusMinus hTp with had | hnad
      · simpa [y, had (ι Q v)] using had_sq
      · simpa [y, hnad (ι Q v)] using had_sq
    rcases eq_zero_or_exists_ι_eq_smul_of_mul_self_eq_algebraMap (hcenter (ι Q w)) hsq hs hysq with
      hc | ⟨t, ht⟩
    · change y ∈ LinearMap.range (ι Q)
      rw [← hy, hc, zero_smul, add_zero]
      exact LinearMap.mem_range_self _ w
    · rw [hcentral t ht, map_zero, zero_add] at hy
      have hv_ω : ∃ d : K, ι Q v = d • ω := by
        rcases twistedAd_eq_ad_or_neg_of_mem_pPlusMinus hTp with had | hnad
        · refine ⟨c, ?_⟩
          have hconj : T.val * ι Q v * T⁻¹.val = c • ω := by
            simpa [y, had (ι Q v), ad_apply] using hy.symm
          calc ι Q v = T⁻¹.val * (T.val * ι Q v * T⁻¹.val) * T.val := by simp [mul_assoc]
            _ = T⁻¹.val * (c • ω) * T.val := by rw [hconj]
            _ = c • ω := by
                rw [Algebra.mul_smul_comm, smul_mul_assoc, (hcenter T⁻¹.val).symm.eq, mul_assoc,
                  Units.inv_mul, mul_one]
        · refine ⟨-c, ?_⟩
          have hconj : T.val * ι Q v * T⁻¹.val = (-c) • ω := by
            rw [neg_smul]; apply neg_inj.mp
            simpa [y, hnad (ι Q v), ad_apply] using hy.symm
          calc ι Q v = T⁻¹.val * (T.val * ι Q v * T⁻¹.val) * T.val := by simp [mul_assoc]
            _ = T⁻¹.val * ((-c) • ω) * T.val := by rw [hconj]
            _ = (-c) • ω := by
                rw [Algebra.mul_smul_comm, smul_mul_assoc, (hcenter T⁻¹.val).symm.eq, mul_assoc,
                  Units.inv_mul, mul_one]
      obtain ⟨d, hd⟩ := hv_ω
      rw [hcentral d hd, map_zero, map_zero]
      exact Submodule.zero_mem _

/-- In dimensions `1 ≤ n ≤ 5` for a nondegenerate form, `lipschitzEven Q = qPlusPlusMinus Q`. -/
theorem lipschitzEven_eq_qPlusPlusMinus_of_finrank_le_five (hQ : Q.Nondegenerate)
    (hpos : 0 < finrank K V) (hn : finrank K V ≤ 5) :
    lipschitzEven Q = qPlusPlusMinus Q := by
  ext T
  rw [mem_lipschitzEven_iff, lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ hpos hn,
    mem_qPlusMinus_iff, mem_qPlusPlusMinus_iff]
  exact ⟨fun ⟨⟨_, ha⟩, hp⟩ ↦ ⟨hp, ha⟩, fun ⟨hp, ha⟩ ↦ ⟨⟨pPlus_le_pPlusMinus Q hp, ha⟩, hp⟩⟩

/-- In dimensions `1 ≤ n ≤ 5` for a nondegenerate form, `pinStd Q = pinQ Q`. -/
theorem pinStd_eq_pinQ_of_finrank_le_five (hQ : Q.Nondegenerate) (hpos : 0 < finrank K V)
    (hn : finrank K V ≤ 5) : pinStd Q = pinQ Q := by
  ext T
  rw [mem_pinStd_iff, lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ hpos hn,
    mem_qPlusMinus_iff, mem_pinQ_iff]
  exact ⟨fun ⟨⟨hp, _⟩, hA⟩ ↦ ⟨hp, hA⟩, fun ⟨hp, hA⟩ ↦ ⟨⟨hp, pinA_le_aPlusMinus hA⟩, hA⟩⟩

/-- In dimensions `1 ≤ n ≤ 5` for a nondegenerate form, `pinStdPosA Q = pinQPosA Q`. -/
theorem pinStdPosA_eq_pinQPosA_of_finrank_le_five (hQ : Q.Nondegenerate) (hpos : 0 < finrank K V)
    (hn : finrank K V ≤ 5) : pinStdPosA Q = pinQPosA Q := by
  ext T
  rw [mem_pinStdPosA_iff, lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ hpos hn,
    mem_qPlusMinus_iff, mem_pinQPosA_iff]
  exact ⟨fun ⟨⟨hp, _⟩, hA⟩ ↦ ⟨hp, hA⟩, fun ⟨hp, hA⟩ ↦
    ⟨⟨hp, pinA_le_aPlusMinus (mem_pinA_iff.mpr (Or.inl (mem_pinAPos_iff.mp hA)))⟩, hA⟩⟩

/-- In dimensions `1 ≤ n ≤ 5` for a nondegenerate form, `pinStdPosB Q = pinQPosB Q`. -/
theorem pinStdPosB_eq_pinQPosB_of_finrank_le_five (hQ : Q.Nondegenerate) (hpos : 0 < finrank K V)
    (hn : finrank K V ≤ 5) : pinStdPosB Q = pinQPosB Q := by
  ext T
  rw [mem_pinStdPosB_iff, lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ hpos hn,
    mem_pinQPosB_iff]
  refine ⟨fun ⟨hq, hB⟩ ↦ ⟨(mem_qPlusMinus_iff.mp hq).1, hB⟩, fun ⟨hp, hB⟩ ↦ ⟨?_, hB⟩⟩
  exact pinQ_le_qPlusMinus (mem_pinQ_iff_mem_pPlusMinus_and_pinB.mpr
    ⟨hp, mem_pinB_iff.mpr (Or.inl (mem_pinBPos_iff.mp hB))⟩)

/-- In dimensions `1 ≤ n ≤ 5` for a nondegenerate form, `spinStd Q = spinQ Q`. -/
theorem spinStd_eq_spinQ_of_finrank_le_five (hQ : Q.Nondegenerate) (hpos : 0 < finrank K V)
    (hn : finrank K V ≤ 5) : spinStd Q = spinQ Q := by
  ext T
  rw [mem_spinStd_iff, lipschitzEven_eq_qPlusPlusMinus_of_finrank_le_five hQ hpos hn,
    mem_qPlusPlusMinus_iff, mem_spinQ_iff]
  exact ⟨fun ⟨⟨hp, _⟩, hA⟩ ↦ ⟨hp, hA⟩, fun ⟨hp, hA⟩ ↦ ⟨⟨hp, pinA_le_aPlusMinus hA⟩, hA⟩⟩

/-- In dimensions `1 ≤ n ≤ 5` for a nondegenerate form, `spinStdPos Q = spinQPos Q`. -/
theorem spinStdPos_eq_spinQPos_of_finrank_le_five (hQ : Q.Nondegenerate) (hpos : 0 < finrank K V)
    (hn : finrank K V ≤ 5) : spinStdPos Q = spinQPos Q := by
  ext T
  rw [mem_spinStdPos_iff, lipschitzEven_eq_qPlusPlusMinus_of_finrank_le_five hQ hpos hn,
    mem_qPlusPlusMinus_iff, mem_spinQPos_iff]
  exact ⟨fun ⟨⟨hp, _⟩, hA⟩ ↦ ⟨hp, hA⟩, fun ⟨hp, hA⟩ ↦
    ⟨⟨hp, pinA_le_aPlusMinus (mem_pinA_iff.mpr (Or.inl (mem_pinAPos_iff.mp hA)))⟩, hA⟩⟩

end FiniteDim

end FieldWithInvTwo

end FieldGeneral

/-! ### Double covering of `O(p, q)` and strict inclusions for `n ≥ 6` -/

section RealDoubleCoverAndStrictSixLe

private lemma isSquare_or_isSquare_neg_real (a : ℝ) : IsSquare a ∨ IsSquare (-a) :=
  (le_total 0 a).imp (fun ha ↦ ⟨Real.sqrt a, (Real.mul_self_sqrt ha).symm⟩)
    (fun ha ↦ ⟨Real.sqrt (-a), (Real.mul_self_sqrt (neg_nonneg.mpr ha)).symm⟩)

private lemma not_isSquare_neg_one_real : ¬ IsSquare (-1 : ℝ) := by
  rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]

/-- Two-sheeted covering of `O(p, q)` by `Pin(p, q)` (`0 < p + q`) via `twistedAd`: every
orthogonal transformation `g` is induced by a pair of distinct opposite elements `±T` in
`pinStd (realCliffordForm p q)`, and only by `±T`. -/
theorem exists_pinStd_realCliffordForm_twistedAd_eq {p q : ℕ} (hpq : 0 < p + q)
    (g : QuadraticMap.orthogonalGroup (realCliffordForm p q)) :
    ∃ T ∈ pinStd (realCliffordForm p q), -T ∈ pinStd (realCliffordForm p q) ∧ T ≠ -T ∧
      (∀ v, twistedAd (realCliffordForm p q) T (ι (realCliffordForm p q) v) =
        ι (realCliffordForm p q) ((g : (Fin (p + q) → ℝ) ≃ₗ[ℝ] (Fin (p + q) → ℝ)) v)) ∧
      ∀ S, (S ∈ pinStd (realCliffordForm p q) ∧
        ∀ v, twistedAd (realCliffordForm p q) S (ι (realCliffordForm p q) v) =
          ι (realCliffordForm p q) ((g : (Fin (p + q) → ℝ) ≃ₗ[ℝ] (Fin (p + q) → ℝ)) v)) ↔
        S = T ∨ S = -T := by
  let Q := realCliffordForm p q
  have hQ : Q.Nondegenerate := nondegenerate_realCliffordForm p q
  have : Nontrivial (Fin (p + q) → ℝ) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hpq)
  have : Nontrivial (CliffordAlgebra Q) := (algebraMap_injective Q).nontrivial
  obtain ⟨x, hx⟩ := cliffordFullCoverToOrthogonal_surjective hQ isSquare_or_isSquare_neg_real g
  let T : (CliffordAlgebra Q)ˣ := (x : lipschitzGroup Q)
  have hT_pin : T ∈ pinStd Q := by
    have hx_mem : (x : lipschitzGroup Q) ∈ (pinStd Q).comap (lipschitzGroup Q).subtype := by
      rw [pinStd_comap_lipschitzGroup_eq_cliffordFullCover]; exact x.2
    exact hx_mem
  let negOne : cliffordFullCover Q := spinToCliffordFullCover Q (spinGroup.negOne Q hQ.ne_zero)
  have hnegOne_coe : (((negOne : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      -1 := by
    rw [coe_spinToCliffordFullCover_apply, spinToLipschitz_apply, coe_pinToLipschitz_apply,
      coe_spinToPin_apply, spinGroup.coe_negOne]
  have hnegOne_unit : ((negOne : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) = -1 :=
    Units.ext (by simpa using hnegOne_coe)
  have hnegOne_pin : (-1 : (CliffordAlgebra Q)ˣ) ∈ pinStd Q := by
    have hmem : ((negOne : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) ∈ pinStd Q := by
      have : (negOne : lipschitzGroup Q) ∈ (pinStd Q).comap (lipschitzGroup Q).subtype := by
        rw [pinStd_comap_lipschitzGroup_eq_cliffordFullCover]; exact negOne.2
      exact this
    rwa [hnegOne_unit] at hmem
  have hnegT_pin : -T ∈ pinStd Q := by
    rw [← neg_one_mul T]
    exact (pinStd Q).mul_mem hnegOne_pin hT_pin
  have hT_ne : T ≠ -T := fun heq ↦ T.ne_zero ((smul_eq_zero.mp (show (2 : ℝ) • T.val = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (congrArg Units.val heq))).resolve_left
    two_ne_zero)
  have hact (y : cliffordFullCover Q) (v : Fin (p + q) → ℝ) :
      twistedAd Q ((y : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) (ι Q v) =
        ι Q (((cliffordFullCoverToOrthogonal Q y : QuadraticMap.orthogonalGroup Q) :
          (Fin (p + q) → ℝ) ≃ₗ[ℝ] (Fin (p + q) → ℝ)) v) := by
    rw [twistedAd_apply, ← ι_lipschitzVectorAction_apply, ← coe_lipschitzToOrthogonal_apply,
      ← cliffordFullCoverToOrthogonal_apply]
  have hT_act (v : Fin (p + q) → ℝ) :
      twistedAd Q T (ι Q v) =
        ι Q ((g : (Fin (p + q) → ℝ) ≃ₗ[ℝ] (Fin (p + q) → ℝ)) v) := by
    simpa [hx] using hact x v
  refine ⟨T, hT_pin, hnegT_pin, hT_ne, hT_act, fun S ↦ ?_⟩
  refine ⟨fun ⟨hS, hSv⟩ ↦ ?_, fun hor ↦ ?_⟩
  · let yL : lipschitzGroup Q := ⟨S, (mem_pinStd_iff.mp hS).1⟩
    let y : cliffordFullCover Q :=
      ⟨yL, by rw [← pinStd_comap_lipschitzGroup_eq_cliffordFullCover]; exact hS⟩
    have hy_eq_g : cliffordFullCoverToOrthogonal Q y = g :=
      Subtype.ext (LinearEquiv.ext fun v ↦ ι_injective Q ((hact y v).symm.trans (hSv v)))
    have hker : y * x⁻¹ ∈ (cliffordFullCoverToOrthogonal Q).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hy_eq_g, hx, mul_inv_cancel]
    rcases (mem_ker_cliffordFullCoverToOrthogonal_iff hQ not_isSquare_neg_one_real (y * x⁻¹)).mp
      hker with h1 | hm1
    · exact Or.inl (congrArg
        (fun z : cliffordFullCover Q ↦ ((z : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ))
        (mul_inv_eq_one.mp h1))
    · right
      apply Units.ext
      have hval := congrArg (fun z : cliffordFullCover Q ↦
        (((z : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
        (mul_inv_eq_iff_eq_mul.mp hm1)
      simpa [T, y, yL, negOne, Units.val_mul, hnegOne_coe] using hval
  · rcases hor with rfl | rfl
    · exact ⟨hT_pin, hT_act⟩
    · refine ⟨hnegT_pin, fun v ↦ ?_⟩
      have hneg : twistedAd (realCliffordForm p q) (-T) (ι (realCliffordForm p q) v) =
          twistedAd (realCliffordForm p q) T (ι (realCliffordForm p q) v) := by
        simp only [twistedAd_apply, Units.val_neg, map_neg, inv_neg, neg_mul, mul_neg, neg_neg]
      rw [hneg]
      exact hT_act v

/-- Over any field of characteristic zero, for a nondegenerate quadratic form of dimension
`6 ≤ finrank K V`, `lipschitzGroup Q` is a strict subgroup of `qPlusMinus Q` (witnessed by
`e_{01} + t • e_{2345}` with `t ∈ {1, 2}`). -/
theorem lipschitzGroup_lt_qPlusMinus_of_six_le {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate)
    (hn : 6 ≤ finrank K V) :
    lipschitzGroup Q < qPlusMinus Q := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  refine lt_of_le_not_ge lipschitzGroup_le_qPlusMinus fun hge ↦ ?_
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  let v : Fin 6 → V := fun i ↦ b ⟨i.1, by omega⟩
  have hv_ortho : ∀ i j, i ≠ j → Q.IsOrtho (v i) (v j) := fun i j hij ↦
    hortho _ _ fun heq ↦ hij (Fin.ext (Fin.mk.inj heq))
  have hv_aniso : ∀ i, Q (v i) ≠ 0 := fun _ ↦ haniso _
  let q₀₁ : K := Q (v 0) * Q (v 1)
  let q₂₃₄₅ : K := Q (v 2) * Q (v 3) * Q (v 4) * Q (v 5)
  have hq₂₃₄₅ : q₂₃₄₅ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_aniso 2) (hv_aniso 3))
    (hv_aniso 4)) (hv_aniso 5)
  obtain ⟨t, ht, hN⟩ : ∃ t : K, t ≠ 0 ∧ (1 : K) ^ 2 * q₀₁ + t ^ 2 * q₂₃₄₅ ≠ 0 := by
    by_cases h1 : (1 : K) ^ 2 * q₀₁ + (1 : K) ^ 2 * q₂₃₄₅ ≠ 0
    · exact ⟨1, one_ne_zero, h1⟩
    · push Not at h1
      refine ⟨2, two_ne_zero, ?_⟩
      rw [show (1 : K) ^ 2 * q₀₁ + (2 : K) ^ 2 * q₂₃₄₅ = 3 * q₂₃₄₅ by linear_combination h1]
      exact mul_ne_zero (by norm_num) hq₂₃₄₅
  obtain ⟨T, _, hTp, hTrev, hTnot⟩ :=
    exists_bivector_add_fourVector_unit_notMem_lipschitzGroup v hv_ortho hv_aniso one_ne_zero ht hN
  exact hTnot (hge (mem_qPlusMinus_iff.mpr
    ⟨pPlus_le_pPlusMinus Q hTp, mem_aPlusMinus_iff.mpr (Submodule.mem_one.mpr ⟨_, hTrev.symm⟩)⟩))

private lemma exists_spinQPos_notMem_of_orthonormal_six {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] {Q : QuadraticForm K V} (v : Fin 6 → V)
    (hortho : ∀ i j, i ≠ j → Q.IsOrtho (v i) (v j)) (hone : ∀ i, Q (v i) = 1) {a : K}
    (ha : a ≠ 0) (ha_sq : a ^ 2 + a ^ 2 = 1) :
    ∃ T ∈ spinQPos Q,
      (T : CliffordAlgebra Q) = a • (ι Q (v 0) * ι Q (v 1) +
        ι Q (v 2) * (ι Q (v 3) * (ι Q (v 4) * ι Q (v 5)))) ∧
      T ∉ lipschitzGroup Q := by
  have hnorm1 : a ^ 2 * (Q (v 0) * Q (v 1)) + a ^ 2 * (Q (v 2) * Q (v 3) * Q (v 4) * Q (v 5)) = 1 :=
    by simp [hone, ha_sq]
  obtain ⟨T, hT_coe, hTp, hTrev, hTnot⟩ :=
    exists_bivector_add_fourVector_unit_notMem_lipschitzGroup v hortho
      (fun i ↦ by rw [hone i]; exact one_ne_zero) ha ha (hnorm1.symm ▸ one_ne_zero)
  rw [hnorm1, map_one] at hTrev
  exact ⟨T, mem_spinQPos_iff.mpr ⟨hTp, mem_pinAPos_iff.mpr hTrev⟩, by rw [smul_add, ← hT_coe],
    hTnot⟩

private lemma exists_spinQPos_notMem_realCliffordForm_zero {n : ℕ} (hn : 6 ≤ n) :
    ∃ T ∈ spinQPos (realCliffordForm n 0), T ∉ lipschitzGroup (realCliffordForm n 0) := by
  obtain ⟨T, hTs, _, hTnot⟩ := exists_spinQPos_notMem_of_orthonormal_six
    (Q := realCliffordForm n 0) (fun i ↦ Pi.single ⟨i.1, by omega⟩ 1)
    (fun _ _ hij ↦ isOrtho_realCliffordForm_single
      (fun heq ↦ hij (Fin.ext (Fin.mk.inj heq))) 1 1)
    (fun i ↦ realCliffordForm_zero_single_one n ⟨i.1, by omega⟩)
    (a := (Real.sqrt 2)⁻¹) (inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
    (by rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)
  exact ⟨T, hTs, hTnot⟩

private lemma exists_spinQPos_notMem_complexCliffordForm {n : ℕ} (hn : 6 ≤ n) :
    ∃ T ∈ spinQPos (complexCliffordForm n), T ∉ lipschitzGroup (complexCliffordForm n) := by
  have hr : ((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  obtain ⟨T, hTs, _, hTnot⟩ := exists_spinQPos_notMem_of_orthonormal_six
    (Q := complexCliffordForm n) (fun i ↦ Pi.single ⟨i.1, by omega⟩ 1)
    (fun _ _ hij ↦ isOrtho_complexCliffordForm_single
      (fun heq ↦ hij (Fin.ext (Fin.mk.inj heq))) 1 1)
    (fun i ↦ by simp)
    (a := algebraMap ℝ ℂ (Real.sqrt 2)⁻¹)
    (fun h0 ↦ inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) (Complex.ofReal_eq_zero.mp h0))
    (by rw [← map_pow, ← map_add, hr, map_one])
  exact ⟨T, hTs, hTnot⟩

/-- For `6 ≤ n`, `pinStd` is a strict subgroup of `pinQ` on `realCliffordForm n 0`. -/
theorem pinStd_realCliffordForm_zero_lt_pinQ {n : ℕ} (hn : 6 ≤ n) :
    pinStd (realCliffordForm n 0) < pinQ (realCliffordForm n 0) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_realCliffordForm_zero hn)).1

/-- For `6 ≤ n`, `pinStdPosA` is a strict subgroup of `pinQPosA` on `realCliffordForm n 0`. -/
theorem pinStdPosA_realCliffordForm_zero_lt_pinQPosA {n : ℕ} (hn : 6 ≤ n) :
    pinStdPosA (realCliffordForm n 0) < pinQPosA (realCliffordForm n 0) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_realCliffordForm_zero hn)).2.1

/-- For `6 ≤ n`, `pinStdPosB` is a strict subgroup of `pinQPosB` on `realCliffordForm n 0`. -/
theorem pinStdPosB_realCliffordForm_zero_lt_pinQPosB {n : ℕ} (hn : 6 ≤ n) :
    pinStdPosB (realCliffordForm n 0) < pinQPosB (realCliffordForm n 0) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_realCliffordForm_zero hn)).2.2.1

/-- For `6 ≤ n`, `spinStd` is a strict subgroup of `spinQ` on `realCliffordForm n 0`. -/
theorem spinStd_realCliffordForm_zero_lt_spinQ {n : ℕ} (hn : 6 ≤ n) :
    spinStd (realCliffordForm n 0) < spinQ (realCliffordForm n 0) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_realCliffordForm_zero hn)).2.2.2.1

/-- For `6 ≤ n`, `spinStdPos` is a strict subgroup of `spinQPos` on `realCliffordForm n 0`. -/
theorem spinStdPos_realCliffordForm_zero_lt_spinQPos {n : ℕ} (hn : 6 ≤ n) :
    spinStdPos (realCliffordForm n 0) < spinQPos (realCliffordForm n 0) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_realCliffordForm_zero hn)).2.2.2.2

/-- For `6 ≤ n`, `pinStd` is a strict subgroup of `pinQ` on `complexCliffordForm n`. -/
theorem pinStd_complexCliffordForm_lt_pinQ {n : ℕ} (hn : 6 ≤ n) :
    pinStd (complexCliffordForm n) < pinQ (complexCliffordForm n) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_complexCliffordForm hn)).1

/-- For `6 ≤ n`, `pinStdPosA` is a strict subgroup of `pinQPosA` on `complexCliffordForm n`. -/
theorem pinStdPosA_complexCliffordForm_lt_pinQPosA {n : ℕ} (hn : 6 ≤ n) :
    pinStdPosA (complexCliffordForm n) < pinQPosA (complexCliffordForm n) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_complexCliffordForm hn)).2.1

/-- For `6 ≤ n`, `pinStdPosB` is a strict subgroup of `pinQPosB` on `complexCliffordForm n`. -/
theorem pinStdPosB_complexCliffordForm_lt_pinQPosB {n : ℕ} (hn : 6 ≤ n) :
    pinStdPosB (complexCliffordForm n) < pinQPosB (complexCliffordForm n) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_complexCliffordForm hn)).2.2.1

/-- For `6 ≤ n`, `spinStd` is a strict subgroup of `spinQ` on `complexCliffordForm n`. -/
theorem spinStd_complexCliffordForm_lt_spinQ {n : ℕ} (hn : 6 ≤ n) :
    spinStd (complexCliffordForm n) < spinQ (complexCliffordForm n) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_complexCliffordForm hn)).2.2.2.1

/-- For `6 ≤ n`, `spinStdPos` is a strict subgroup of `spinQPos` on `complexCliffordForm n`. -/
theorem spinStdPos_complexCliffordForm_lt_spinQPos {n : ℕ} (hn : 6 ≤ n) :
    spinStdPos (complexCliffordForm n) < spinQPos (complexCliffordForm n) :=
  (strict_spin_inclusions_of_exists_spinQPos_notMem
    (exists_spinQPos_notMem_complexCliffordForm hn)).2.2.2.2

end RealDoubleCoverAndStrictSixLe

end Papers.arxiv_2205_06045
