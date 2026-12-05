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

public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Papers.arxiv_2205_06045.Defs
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.EvenUnitary

import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Prime Sets, Positivity Subgroups, and Generalized Spin Groups

This module defines the sets `aPrimeSet` (`A'`) and `bPrimeSet` (`B'`), the subgroup
`qPrime` (`Q'`), the positivity subgroups (`aPlus`, `bPlus`, `qPlusMinusPosA`, `qPlusMinusPosB`,
`qPlusPlusMinus`, `qPlusPos`), the even Lipschitz group `lipschitzEven` (`Γ^+`), the standard
spin subgroups (`pinStd`, `pinStdPosA`, `pinStdPosB`, `spinStd`, `spinStdPos`), and the
generalized spin subgroups (`pinA`, `pinAPos`, `pinB`, `pinBPos`, `pinQ`, `pinQPosA`,
`pinQPosB`, `spinQ`, `spinQPos`).

## Main declarations

* `Papers.arxiv_2205_06045.aPrimeSet`, `bPrimeSet`, `qPrime`.
* `Papers.arxiv_2205_06045.aPlus`, `bPlus`, `qPlusMinusPosA`, `qPlusMinusPosB`,
  `qPlusPlusMinus`, `qPlusPos`, `lipschitzEven`.
* `Papers.arxiv_2205_06045.pinStd`, `pinStdPosA`, `pinStdPosB`, `spinStd`, `spinStdPos`.
* `Papers.arxiv_2205_06045.pinA`, `pinAPos`, `pinB`, `pinBPos`, `pinQ`, `pinQPosA`,
  `pinQPosB`, `spinQ`, `spinQPos`.

## Source correspondence

Corresponds to Equations `(\ref{aa*})`–`(\ref{Q'})` and `(\ref{Lip1+})`–`(\ref{SpinQ+})` in
`wileyNJD-Doc.tex` (Sections 5 and 8).

## Formalization Notes

See `Papers/arxiv_2205_06045/Errata.lean` and `Papers/arxiv_2205_06045/README.md`
(`## Formalization Notes`). `aPrimeSet` and `bPrimeSet` are defined as
`Set (CliffordAlgebra Q)ˣ` rather than `Subgroup` because multiplication is not closed in general
when `n ≡ 0 (mod 4)` and `n ≥ 4`.
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module

/-! ### Prime sets `A'`, `B'` and the subgroup `Q'` -/

section PrimeGroups

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) [Invertible (2 : K)]

/-- The subset `A' = {T ∈ C^× | reverse T * T ∈ (C^0 ⊕ C^n)^×}`. -/
def aPrimeSet [FiniteDimensional K V] : Set (CliffordAlgebra Q)ˣ :=
  {T | reverse (T : CliffordAlgebra Q) * T ∈
    gradePair Q 0 (Fintype.card (Module.Free.ChooseBasisIndex K V))}

variable {Q} in
@[simp]
theorem mem_aPrimeSet_iff [FiniteDimensional K V] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ aPrimeSet Q ↔ reverse (T : CliffordAlgebra Q) * T ∈ gradePair Q 0 (finrank K V) := by
  simp only [aPrimeSet, Set.mem_ofPred_eq, Module.finrank_eq_card_chooseBasisIndex]

/-- The subset `B' = {T ∈ C^× | star T * T ∈ (C^0 ⊕ C^n)^×}`. -/
def bPrimeSet [FiniteDimensional K V] : Set (CliffordAlgebra Q)ˣ :=
  {T | star (T : CliffordAlgebra Q) * T ∈
    gradePair Q 0 (Fintype.card (Module.Free.ChooseBasisIndex K V))}

variable {Q} in
@[simp]
theorem mem_bPrimeSet_iff [FiniteDimensional K V] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ bPrimeSet Q ↔ star (T : CliffordAlgebra Q) * T ∈ gradePair Q 0 (finrank K V) := by
  simp only [bPrimeSet, Set.mem_ofPred_eq, Module.finrank_eq_card_chooseBasisIndex]

variable [FiniteDimensional K V]

private lemma even_volume_comm_or_neg (hQ : Q.Nondegenerate) (heven : Even (finrank K V))
    (hpos : 0 < finrank K V) :
    ∃ ω ∈ gradeSubmodule Q (finrank K V),
      gradeSubmodule Q (finrank K V) = K ∙ ω ∧
      (∃ s : K, ω * ω = algebraMap K (CliffordAlgebra Q) s) ∧
      (∀ y ∈ evenOdd Q 0, ω * y = y * ω) ∧
      (∀ y ∈ evenOdd Q 1, ω * y = -(y * ω)) := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb_ortho : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hω_mem : ω ∈ gradeSubmodule Q (finrank K V) := by
    simpa [ω] using basis_mem_gradeSubmodule Q b Finset.univ
  have hspan : gradeSubmodule Q (finrank K V) = K ∙ ω := by
    rw [gradeSubmodule_eq_span_basis Q b (finrank K V)]
    have hset : (Set.range fun s : Set.powersetCard (Fin (finrank K V)) (finrank K V) ↦
        basis Q b s.1) = {ω} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨⟨Finset.univ, by simp⟩, h.symm⟩⟩
      rintro ⟨⟨s, hs⟩, rfl⟩
      exact congrArg (basis Q b) (Finset.eq_univ_of_card s (by simpa using hs))
    rw [hset]
  have hω_sq : ∃ s : K, ω * ω = algebraMap K (CliffordAlgebra Q) s := by
    rw [basis_mul_basis hb_ortho Finset.univ Finset.univ, symmDiff_self, Finset.bot_eq_empty,
      basis_empty, ← Algebra.algebraMap_eq_smul_one]
    exact ⟨_, rfl⟩
  have hω_ι (v : V) : ω * ι Q v = -(ι Q v * ω) := by
    have hv : v = ∑ i : Fin (finrank K V), b.repr v i • b i := (b.sum_repr v).symm
    rw [hv, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_neg]
    congr 1
    have hcard_odd : Odd ((Finset.univ : Finset (Fin (finrank K V))).card - 1) := by
      rw [Finset.card_fin]
      obtain ⟨k, hk⟩ := heven
      cases k with
      | zero => omega
      | succ k => exact ⟨k, by omega⟩
    rw [basis_mul_ι_of_mem hb_ortho (Finset.mem_univ i), hcard_odd.neg_one_pow, neg_one_smul]
  have hω_even : ∀ y ∈ evenOdd Q 0, ω * y = y * ω := by
    intro y hy
    induction y, hy using CliffordAlgebra.even_induction with
    | algebraMap r => exact (Algebra.commutes r ω).symm
    | add x z _ _ hx hz => rw [mul_add, add_mul, hx, hz]
    | ι_mul_ι_mul v₁ v₂ z _ hz =>
      calc ω * (ι Q v₁ * ι Q v₂ * z)
          = ((ω * ι Q v₁) * ι Q v₂) * z := by simp only [mul_assoc]
        _ = (-(ι Q v₁ * (ω * ι Q v₂))) * z := by
            rw [hω_ι v₁]; simp only [neg_mul, mul_assoc]
        _ = (ι Q v₁ * ι Q v₂) * (ω * z) := by
            rw [hω_ι v₂]; simp only [mul_neg, neg_neg, mul_assoc]
        _ = (ι Q v₁ * ι Q v₂ * z) * ω := by rw [hz]; simp only [mul_assoc]
  have hω_odd : ∀ y ∈ evenOdd Q 1, ω * y = -(y * ω) := by
    intro y hy
    induction y, hy using CliffordAlgebra.odd_induction with
    | ι v => exact hω_ι v
    | add x z _ _ hx hz => rw [mul_add, add_mul, hx, hz, neg_add]
    | ι_mul_ι_mul v₁ v₂ z _ hz =>
      calc ω * (ι Q v₁ * ι Q v₂ * z)
          = ((ω * ι Q v₁) * ι Q v₂) * z := by simp only [mul_assoc]
        _ = (-(ι Q v₁ * (ω * ι Q v₂))) * z := by
            rw [hω_ι v₁]; simp only [neg_mul, mul_assoc]
        _ = (ι Q v₁ * ι Q v₂) * (ω * z) := by
            rw [hω_ι v₂]; simp only [mul_neg, neg_neg, mul_assoc]
        _ = -(ι Q v₁ * ι Q v₂ * z * ω) := by rw [hz, mul_neg]; simp only [mul_assoc]
  exact ⟨ω, hω_mem, hspan, hω_sq, hω_even, hω_odd⟩

private lemma pPlusMinus_of_pGroup_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V))
    {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ pGroup Q) : T ∈ pPlusMinus Q := by
  have hcent : Algebra.IsCentral K (CliffordAlgebra Q) := isCentral_of_even_finrank hQ heven
  have hce : centerUnits Q ≤ pPlusMinus Q := by
    intro W hW
    rw [mem_centerUnits_iff] at hW
    have hmem : (W : CliffordAlgebra Q) ∈ (⊥ : Subalgebra K (CliffordAlgebra Q)) := hcent.out hW
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hmem
    rw [mem_pPlusMinus_iff]
    left
    rw [← hr]
    exact one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨r, rfl⟩)
  obtain ⟨W, hW, U, hU, rfl⟩ := (mem_pGroup_iff).mp hT
  exact (pPlusMinus Q).mul_mem (hce hW) hU

/-- The group `Q' = {T ∈ P | reverse T * T ∈ (C^0 ⊕ C^n)^×}` (`hQ : Q.Nondegenerate`). -/
def qPrime (hQ : Q.Nondegenerate) : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | T ∈ pGroup Q ∧
    reverse (T : CliffordAlgebra Q) * T ∈ gradePair Q 0 (finrank K V)}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    refine ⟨(pGroup Q).mul_mem h₁.1 h₂.1, ?_⟩
    rcases Nat.even_or_odd (finrank K V) with heven | hodd
    · rcases Nat.eq_zero_or_pos (finrank K V) with h0 | hpos
      · have hgp : gradePair Q 0 (finrank K V) = (1 : Submodule K (CliffordAlgebra Q)) := by
          rw [h0, gradePair_def, gradeSubmodule_zero, sup_idem]
        have ha₁ : T₁ ∈ aPlusMinus Q := by rw [mem_aPlusMinus_iff, ← hgp]; exact h₁.2
        have ha₂ : T₂ ∈ aPlusMinus Q := by rw [mem_aPlusMinus_iff, ← hgp]; exact h₂.2
        have hmul := (aPlusMinus Q).mul_mem ha₁ ha₂
        rwa [mem_aPlusMinus_iff, ← hgp] at hmul
      · obtain ⟨ω, hω_mem, hspan, ⟨s, hω_sq⟩, hω_even, hω_odd⟩ :=
          even_volume_comm_or_neg Q hQ heven hpos
        have hT₂ : T₂ ∈ pPlusMinus Q := pPlusMinus_of_pGroup_even Q hQ heven h₂.1
        have mem_iff {x : CliffordAlgebra Q} :
            x ∈ gradePair Q 0 (finrank K V) ↔ ∃ a c : K, x = algebraMap K _ a + c • ω := by
          rw [mem_gradePair_iff, gradeSubmodule_zero, Submodule.mem_sup, hspan]
          simp only [Submodule.mem_one]
          refine ⟨?_, ?_⟩
          · rintro ⟨_, ⟨a, rfl⟩, _, hz, rfl⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
            exact ⟨a, c, rfl⟩
          · rintro ⟨a, c, rfl⟩
            exact ⟨algebraMap K _ a, ⟨a, rfl⟩, c • ω, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
              rfl⟩
        obtain ⟨a₁, c₁, ha₁⟩ := mem_iff.mp h₁.2
        obtain ⟨a₂, c₂, ha₂⟩ := mem_iff.mp h₂.2
        have hswap : ∃ c₁' : K, (reverse (T₁ : CliffordAlgebra Q) * T₁) * T₂ =
            (T₂ : CliffordAlgebra Q) * (algebraMap K _ a₁ + c₁' • ω) := by
          rcases mem_pPlusMinus_iff.mp hT₂ with hT₂e | hT₂o
          · refine ⟨c₁, ?_⟩
            rw [ha₁, add_mul, mul_add, Algebra.commutes, smul_mul_assoc, hω_even T₂ hT₂e,
              mul_smul_comm]
          · refine ⟨-c₁, ?_⟩
            rw [ha₁, add_mul, mul_add, Algebra.commutes, smul_mul_assoc, hω_odd T₂ hT₂o]
            simp only [smul_neg, neg_smul, mul_neg, mul_smul_comm]
        obtain ⟨c₁', hswap'⟩ := hswap
        change reverse ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ gradePair Q 0 (finrank K V)
        rw [Units.val_mul, reverse.map_mul, mul_assoc, ← mul_assoc _ (T₁ : CliffordAlgebra Q),
          hswap', ← mul_assoc, ha₂]
        refine mem_iff.mpr ⟨a₂ * a₁ + c₂ * c₁' * s, a₂ * c₁' + c₂ * a₁, ?_⟩
        simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one, smul_smul, hω_sq]
        module
    · have ha₁ : T₁ ∈ aGroup Q := by
        rw [mem_aGroup_iff, ← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ hodd]
        exact h₁.2
      have ha₂ : T₂ ∈ aGroup Q := by
        rw [mem_aGroup_iff, ← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ hodd]
        exact h₂.2
      have hmul := (aGroup Q).mul_mem ha₁ ha₂
      rwa [mem_aGroup_iff, ← Subalgebra.mem_toSubmodule,
        ← gradePair_zero_top_eq_center Q hQ hodd] at hmul
  one_mem' := ⟨(pGroup Q).one_mem, by
    rw [Units.val_one, reverse.map_one, mul_one, mem_gradePair_iff, gradeSubmodule_zero]
    exact Submodule.mem_sup_left (Submodule.mem_one.mpr ⟨1, map_one _⟩)⟩
  inv_mem' {T} hT := by
    refine ⟨(pGroup Q).inv_mem hT.1, ?_⟩
    rcases Nat.even_or_odd (finrank K V) with heven | hodd
    · rcases Nat.eq_zero_or_pos (finrank K V) with h0 | hpos
      · have hgp : gradePair Q 0 (finrank K V) = (1 : Submodule K (CliffordAlgebra Q)) := by
          rw [h0, gradePair_def, gradeSubmodule_zero, sup_idem]
        have ha : T ∈ aPlusMinus Q := by rw [mem_aPlusMinus_iff, ← hgp]; exact hT.2
        have hinv := (aPlusMinus Q).inv_mem ha
        rwa [mem_aPlusMinus_iff, ← hgp] at hinv
      · obtain ⟨ω, hω_mem, hspan, ⟨s, hω_sq⟩, hω_even, hω_odd⟩ :=
          even_volume_comm_or_neg Q hQ heven hpos
        have hTp : T ∈ pPlusMinus Q := pPlusMinus_of_pGroup_even Q hQ heven hT.1
        have mem_iff {x : CliffordAlgebra Q} :
            x ∈ gradePair Q 0 (finrank K V) ↔ ∃ a c : K, x = algebraMap K _ a + c • ω := by
          rw [mem_gradePair_iff, gradeSubmodule_zero, Submodule.mem_sup, hspan]
          simp only [Submodule.mem_one]
          refine ⟨?_, ?_⟩
          · rintro ⟨_, ⟨a, rfl⟩, _, hz, rfl⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
            exact ⟨a, c, rfl⟩
          · rintro ⟨a, c, rfl⟩
            exact ⟨algebraMap K _ a, ⟨a, rfl⟩, c • ω, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
              rfl⟩
        obtain ⟨a, c, hrev⟩ := mem_iff.mp hT.2
        have hTrev : ∃ c' : K, (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) =
            algebraMap K _ a + c' • ω := by
          have hmul : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) =
              (T : CliffordAlgebra Q) * (reverse (T : CliffordAlgebra Q) * T) *
                ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp [mul_assoc, ← Units.val_mul]
          rw [hmul, hrev]
          rcases mem_pPlusMinus_iff.mp hTp with hTe | hTo
          · refine ⟨c, ?_⟩
            rw [mul_add, ← Algebra.commutes, mul_smul_comm, ← hω_even T hTe, ← smul_mul_assoc,
              ← add_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          · refine ⟨-c, ?_⟩
            have hTω : (T : CliffordAlgebra Q) * ω = -(ω * T) := by rw [hω_odd T hTo, neg_neg]
            rw [mul_add, ← Algebra.commutes, mul_smul_comm, hTω, smul_neg, ← smul_mul_assoc,
              ← neg_mul, ← neg_smul, ← add_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel,
              Units.val_one, mul_one]
        obtain ⟨c', hTrev_eq⟩ := hTrev
        let u := (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q)
        let v := algebraMap K (CliffordAlgebra Q) a - c' • ω
        have hv_ne : v ≠ 0 := by
          intro hv0
          have heq : algebraMap K (CliffordAlgebra Q) a = c' • ω := sub_eq_zero.mp hv0
          have ha0 : algebraMap K (CliffordAlgebra Q) a = 0 := by
            have h0 : gradeProj Q 0 (algebraMap K (CliffordAlgebra Q) a) =
                gradeProj Q 0 (c' • ω) := congrArg (gradeProj Q 0) heq
            have h0_left : gradeProj Q 0 (algebraMap K (CliffordAlgebra Q) a) =
                algebraMap K (CliffordAlgebra Q) a :=
              gradeProj_eq_self_of_mem (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨a, rfl⟩)
            have h0_right : gradeProj Q 0 (c' • ω) = 0 :=
              gradeProj_eq_zero_of_mem hpos.ne (Submodule.smul_mem _ c' hω_mem)
            rw [h0_left, h0_right] at h0
            exact h0
          have hc0 : c' • ω = 0 := heq.symm.trans ha0
          have hu0 : u = 0 := by
            change (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) = 0
            rw [hTrev_eq, ha0, hc0, add_zero]
          have hunit_rev : IsUnit (reverse (T : CliffordAlgebra Q)) :=
            ⟨⟨reverse T, reverse (T⁻¹ : (CliffordAlgebra Q)ˣ),
              by rw [← reverse.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
                reverse.map_one],
              by rw [← reverse.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
                reverse.map_one]⟩,
              rfl⟩
          exact (T.isUnit.mul hunit_rev).ne_zero hu0
        have huv : u * v = algebraMap K (CliffordAlgebra Q) (a ^ 2 - c' ^ 2 * s) := by
          change (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) * v = _
          rw [hTrev_eq]
          simp only [v, Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, smul_mul_assoc,
            mul_smul_comm, one_mul, mul_one, smul_smul, hω_sq]
          module
        have hunit_u : IsUnit u :=
          T.isUnit.mul ⟨⟨reverse T, reverse (T⁻¹ : (CliffordAlgebra Q)ˣ),
            by rw [← reverse.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              reverse.map_one],
            by rw [← reverse.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              reverse.map_one]⟩,
            rfl⟩
        have hdet0 : a ^ 2 - c' ^ 2 * s ≠ 0 := by
          intro hd
          rw [hd, map_zero] at huv
          obtain ⟨u_unit, hu_eq⟩ := hunit_u
          have hv' : (u_unit : CliffordAlgebra Q) * v = 0 := hu_eq.symm ▸ huv
          have hv'' := congrArg
            (fun z ↦ ((u_unit⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * z) hv'
          simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
            mul_zero] at hv''
          exact hv_ne hv''
        have hmul_id : u * (reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1 := by
          change (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) *
              (reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
                ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1
          rw [mul_assoc, ← mul_assoc (reverse (T : CliffordAlgebra Q)), ← reverse.map_mul,
            ← Units.val_mul, inv_mul_cancel, Units.val_one, reverse.map_one, one_mul,
            ← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hinv_eq : reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
            (a ^ 2 - c' ^ 2 * s)⁻¹ • v := by
          obtain ⟨u_unit, hu_eq⟩ := hunit_u
          apply (show Function.Injective (u * ·) from fun x y hxy ↦ by
            have h := congrArg
              (fun z ↦ ((u_unit⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * z) hxy
            simpa only [← hu_eq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              one_mul] using h)
          dsimp only
          rw [hmul_id, mul_smul_comm, huv, Algebra.algebraMap_eq_smul_one, smul_smul,
            inv_mul_cancel₀ hdet0, one_smul]
        change reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ gradePair Q 0 (finrank K V)
        rw [hinv_eq]
        refine mem_iff.mpr ⟨(a ^ 2 - c' ^ 2 * s)⁻¹ * a, -((a ^ 2 - c' ^ 2 * s)⁻¹ * c'), ?_⟩
        simp only [v, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
        module
    · have ha : T ∈ aGroup Q := by
        rw [mem_aGroup_iff, ← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ hodd]
        exact hT.2
      have hinv := (aGroup Q).inv_mem ha
      rwa [mem_aGroup_iff, ← Subalgebra.mem_toSubmodule,
        ← gradePair_zero_top_eq_center Q hQ hodd] at hinv

variable {Q} in
@[simp]
theorem mem_qPrime_iff (hQ : Q.Nondegenerate) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPrime Q hQ ↔ T ∈ pGroup Q ∧
      reverse (T : CliffordAlgebra Q) * T ∈ gradePair Q 0 (finrank K V) := by
  rfl

end PrimeGroups

/-! ### Positivity subgroups and generalized spin groups -/

section PositivityAndSpin

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

section Positivity

variable [Algebra ℝ K]

/-- The positive-norm subgroup `A_+ = {T ∈ C^× | ∃ r : ℝ, 0 < r ∧ reverse T * T = r • 1}`. -/
def aPlus : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | ∃ r : ℝ, 0 < r ∧
    reverse (T : CliffordAlgebra Q) * T = algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r)}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    obtain ⟨r₁, hr₁, h₁'⟩ := h₁
    obtain ⟨r₂, hr₂, h₂'⟩ := h₂
    refine ⟨r₁ * r₂, mul_pos hr₁ hr₂, ?_⟩
    change reverse ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = _
    rw [Units.val_mul, reverse.map_mul, mul_assoc, ← mul_assoc _ (T₁ : CliffordAlgebra Q), h₁',
      ← mul_assoc, ← Algebra.commutes, mul_assoc, h₂', ← map_mul, ← map_mul]
  one_mem' := ⟨1, one_pos, by simp⟩
  inv_mem' {T} hT := by
    obtain ⟨r, hr, hTr⟩ := hT
    have hcomm : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) =
        algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r) := by
      calc (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q)
          = (T : CliffordAlgebra Q) * (reverse (T : CliffordAlgebra Q) * T) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp [mul_assoc, ← Units.val_mul]
        _ = algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r) := by
            rw [hTr, ← Algebra.commutes, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              mul_one]
    have hmul : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) *
        (reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1 := by
      rw [mul_assoc, ← mul_assoc (reverse (T : CliffordAlgebra Q)), ← reverse.map_mul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, reverse.map_one, one_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    rw [hcomm] at hmul
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    calc reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
        = (algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r⁻¹) *
            algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r)) *
            (reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ hr.ne', map_one, map_one, one_mul]
      _ = algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r⁻¹) := by
          rw [mul_assoc, hmul, mul_one]

variable {Q} in
@[simp]
theorem mem_aPlus_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ aPlus Q ↔ ∃ r : ℝ, 0 < r ∧
      reverse (T : CliffordAlgebra Q) * T =
        algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r) := by
  rfl

/-- The positive-norm subgroup `B_+ = {T ∈ C^× | ∃ r : ℝ, 0 < r ∧ star T * T = r • 1}`. -/
def bPlus : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | ∃ r : ℝ, 0 < r ∧
    star (T : CliffordAlgebra Q) * T = algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r)}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    obtain ⟨r₁, hr₁, h₁'⟩ := h₁
    obtain ⟨r₂, hr₂, h₂'⟩ := h₂
    refine ⟨r₁ * r₂, mul_pos hr₁ hr₂, ?_⟩
    change star ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = _
    rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc _ (T₁ : CliffordAlgebra Q), h₁',
      ← mul_assoc, ← Algebra.commutes, mul_assoc, h₂', ← map_mul, ← map_mul]
  one_mem' := ⟨1, one_pos, by simp⟩
  inv_mem' {T} hT := by
    obtain ⟨r, hr, hTr⟩ := hT
    have hcomm : (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q) =
        algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r) := by
      calc (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q)
          = (T : CliffordAlgebra Q) * (star (T : CliffordAlgebra Q) * T) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp [mul_assoc, ← Units.val_mul]
        _ = algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r) := by
            rw [hTr, ← Algebra.commutes, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              mul_one]
    have hmul : (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q) *
        (star ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1 := by
      rw [mul_assoc, ← mul_assoc (star (T : CliffordAlgebra Q)), ← star_mul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, star_one, one_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    rw [hcomm] at hmul
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    calc star ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
        = (algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r⁻¹) *
            algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r)) *
            (star ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ hr.ne', map_one, map_one, one_mul]
      _ = algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r⁻¹) := by
          rw [mul_assoc, hmul, mul_one]

variable {Q} in
@[simp]
theorem mem_bPlus_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ bPlus Q ↔ ∃ r : ℝ, 0 < r ∧
      star (T : CliffordAlgebra Q) * T =
        algebraMap K (CliffordAlgebra Q) (algebraMap ℝ K r) := by
  rfl

/-- The subgroup `Q^±_{+A} = P^± ∩ A_+`. -/
def qPlusMinusPosA [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlusMinus Q ⊓ aPlus Q

variable {Q} in
@[simp]
theorem mem_qPlusMinusPosA_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPlusMinusPosA Q ↔ T ∈ pPlusMinus Q ∧ T ∈ aPlus Q := by
  rfl

/-- The subgroup `Q^±_{+B} = P^± ∩ B_+`. -/
def qPlusMinusPosB [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlusMinus Q ⊓ bPlus Q

variable {Q} in
@[simp]
theorem mem_qPlusMinusPosB_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPlusMinusPosB Q ↔ T ∈ pPlusMinus Q ∧ T ∈ bPlus Q := by
  rfl

/-- The subgroup `Q^+_+ = P^+ ∩ A_+`. -/
def qPlusPos [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlus Q ⊓ aPlus Q

variable {Q} in
@[simp]
theorem mem_qPlusPos_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPlusPos Q ↔ T ∈ pPlus Q ∧ T ∈ aPlus Q := by
  rfl

end Positivity

/-- The subgroup `Q^+_± = P^+ ∩ A_±`. -/
def qPlusPlusMinus [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlus Q ⊓ aPlusMinus Q

variable {Q} in
@[simp]
theorem mem_qPlusPlusMinus_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPlusPlusMinus Q ↔ T ∈ pPlus Q ∧ T ∈ aPlusMinus Q := by
  rfl

/-- The even Lipschitz group `Γ^+ = Γ^± ∩ P^+`. -/
def lipschitzEven [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  lipschitzGroup Q ⊓ pPlus Q

variable {Q} in
@[simp]
theorem mem_lipschitzEven_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzEven Q ↔ T ∈ lipschitzGroup Q ∧ T ∈ pPlus Q := by
  rfl

/-- The group `Pin^A = {T ∈ C^× | reverse T * T = ± 1}`. -/
def pinA : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | reverse (T : CliffordAlgebra Q) * T = 1 ∨
    reverse (T : CliffordAlgebra Q) * T = -1}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    change reverse ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 ∨
      reverse ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = -1
    rw [Units.val_mul, reverse.map_mul, mul_assoc,
      ← mul_assoc _ (T₁ : CliffordAlgebra Q)]
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · left; rw [h₁, one_mul, h₂]
    · right; rw [h₁, one_mul, h₂]
    · right; rw [h₁, neg_one_mul, mul_neg, h₂]
    · left; rw [h₁, neg_one_mul, mul_neg, h₂, neg_neg]
  one_mem' := Or.inl (by simp)
  inv_mem' {T} hT := by
    have hmul : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) *
        (reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1 := by
      rw [mul_assoc, ← mul_assoc (reverse (T : CliffordAlgebra Q)), ← reverse.map_mul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, reverse.map_one, one_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    rcases hT with h | h
    · left
      have hcomm : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) = 1 := by
        calc (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q)
            = (T : CliffordAlgebra Q) * (reverse (T : CliffordAlgebra Q) * T) *
                ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
              simp [mul_assoc, ← Units.val_mul]
          _ = 1 := by rw [h, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rwa [hcomm, one_mul] at hmul
    · right
      have hcomm : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) = -1 := by
        calc (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q)
            = (T : CliffordAlgebra Q) * (reverse (T : CliffordAlgebra Q) * T) *
                ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
              simp [mul_assoc, ← Units.val_mul]
          _ = -1 := by
              rw [h, mul_neg_one, neg_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hcomm, neg_one_mul] at hmul
      exact neg_eq_iff_eq_neg.mp hmul

variable {Q} in
@[simp]
theorem mem_pinA_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinA Q ↔ reverse (T : CliffordAlgebra Q) * T = 1 ∨
      reverse (T : CliffordAlgebra Q) * T = -1 := by
  rfl

/-- The group `Pin^A_+ = {T ∈ C^× | reverse T * T = 1}`. -/
def pinAPos : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | reverse (T : CliffordAlgebra Q) * T = 1}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    change reverse ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1
    rw [Units.val_mul, reverse.map_mul, mul_assoc,
      ← mul_assoc _ (T₁ : CliffordAlgebra Q), h₁, one_mul, h₂]
  one_mem' := by simp
  inv_mem' {T} hT := by
    have hcomm : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) = 1 := by
      calc (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q)
          = (T : CliffordAlgebra Q) * (reverse (T : CliffordAlgebra Q) * T) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp [mul_assoc, ← Units.val_mul]
        _ = 1 := by rw [hT, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul : (T : CliffordAlgebra Q) * reverse (T : CliffordAlgebra Q) *
        (reverse ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1 := by
      rw [mul_assoc, ← mul_assoc (reverse (T : CliffordAlgebra Q)), ← reverse.map_mul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, reverse.map_one, one_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    rwa [hcomm, one_mul] at hmul

variable {Q} in
@[simp]
theorem mem_pinAPos_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinAPos Q ↔ reverse (T : CliffordAlgebra Q) * T = 1 := by
  rfl

/-- The group `Pin^B = {T ∈ C^× | star T * T = ± 1}`. -/
def pinB : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | star (T : CliffordAlgebra Q) * T = 1 ∨ star (T : CliffordAlgebra Q) * T = -1}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    change star ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 ∨
      star ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = -1
    rw [Units.val_mul, star_mul, mul_assoc,
      ← mul_assoc _ (T₁ : CliffordAlgebra Q)]
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · left; rw [h₁, one_mul, h₂]
    · right; rw [h₁, one_mul, h₂]
    · right; rw [h₁, neg_one_mul, mul_neg, h₂]
    · left; rw [h₁, neg_one_mul, mul_neg, h₂, neg_neg]
  one_mem' := Or.inl (by simp)
  inv_mem' {T} hT := by
    have hmul : (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q) *
        (star ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1 := by
      rw [mul_assoc, ← mul_assoc (star (T : CliffordAlgebra Q)), ← star_mul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, star_one, one_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    rcases hT with h | h
    · left
      have hcomm : (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q) = 1 := by
        calc (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q)
            = (T : CliffordAlgebra Q) * (star (T : CliffordAlgebra Q) * T) *
                ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
              simp [mul_assoc, ← Units.val_mul]
          _ = 1 := by rw [h, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rwa [hcomm, one_mul] at hmul
    · right
      have hcomm : (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q) = -1 := by
        calc (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q)
            = (T : CliffordAlgebra Q) * (star (T : CliffordAlgebra Q) * T) *
                ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
              simp [mul_assoc, ← Units.val_mul]
          _ = -1 := by
              rw [h, mul_neg_one, neg_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hcomm, neg_one_mul] at hmul
      exact neg_eq_iff_eq_neg.mp hmul

variable {Q} in
@[simp]
theorem mem_pinB_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinB Q ↔ star (T : CliffordAlgebra Q) * T = 1 ∨ star (T : CliffordAlgebra Q) * T = -1 := by
  rfl

/-- The group `Pin^B_+ = {T ∈ C^× | star T * T = 1}`. -/
def pinBPos : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | star (T : CliffordAlgebra Q) * T = 1}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    change star ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1
    rw [Units.val_mul, star_mul, mul_assoc,
      ← mul_assoc _ (T₁ : CliffordAlgebra Q), h₁, one_mul, h₂]
  one_mem' := by simp
  inv_mem' {T} hT := by
    have hcomm : (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q) = 1 := by
      calc (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q)
          = (T : CliffordAlgebra Q) * (star (T : CliffordAlgebra Q) * T) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp [mul_assoc, ← Units.val_mul]
        _ = 1 := by rw [hT, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul : (T : CliffordAlgebra Q) * star (T : CliffordAlgebra Q) *
        (star ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1 := by
      rw [mul_assoc, ← mul_assoc (star (T : CliffordAlgebra Q)), ← star_mul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, star_one, one_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    rwa [hcomm, one_mul] at hmul

variable {Q} in
@[simp]
theorem mem_pinBPos_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinBPos Q ↔ star (T : CliffordAlgebra Q) * T = 1 := by
  rfl

/-- The standard Pin group `Pin = Γ^± ∩ Pin^A`. -/
def pinStd : Subgroup (CliffordAlgebra Q)ˣ :=
  lipschitzGroup Q ⊓ pinA Q

variable {Q} in
@[simp]
theorem mem_pinStd_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinStd Q ↔ T ∈ lipschitzGroup Q ∧ T ∈ pinA Q := by
  rfl

/-- The standard group `Pin_{+A} = Γ^± ∩ Pin^A_+`. -/
def pinStdPosA : Subgroup (CliffordAlgebra Q)ˣ :=
  lipschitzGroup Q ⊓ pinAPos Q

variable {Q} in
@[simp]
theorem mem_pinStdPosA_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinStdPosA Q ↔ T ∈ lipschitzGroup Q ∧ T ∈ pinAPos Q := by
  rfl

/-- The standard group `Pin_{+B} = Γ^± ∩ Pin^B_+`. -/
def pinStdPosB : Subgroup (CliffordAlgebra Q)ˣ :=
  lipschitzGroup Q ⊓ pinBPos Q

variable {Q} in
@[simp]
theorem mem_pinStdPosB_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinStdPosB Q ↔ T ∈ lipschitzGroup Q ∧ T ∈ pinBPos Q := by
  rfl

/-- The standard Spin group `Spin = Γ^+ ∩ Pin^A`. -/
def spinStd [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  lipschitzEven Q ⊓ pinA Q

variable {Q} in
@[simp]
theorem mem_spinStd_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ spinStd Q ↔ T ∈ lipschitzEven Q ∧ T ∈ pinA Q := by
  rfl

/-- The standard Spin+ group `Spin_+ = Γ^+ ∩ Pin^A_+`. -/
def spinStdPos [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  lipschitzEven Q ⊓ pinAPos Q

variable {Q} in
@[simp]
theorem mem_spinStdPos_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ spinStdPos Q ↔ T ∈ lipschitzEven Q ∧ T ∈ pinAPos Q := by
  rfl

/-- The generalized spin group `Pin^Q = P^± ∩ Pin^A`. -/
def pinQ [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlusMinus Q ⊓ pinA Q

variable {Q} in
@[simp]
theorem mem_pinQ_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinQ Q ↔ T ∈ pPlusMinus Q ∧ T ∈ pinA Q := by
  rfl

/-- The generalized spin group `Pin^Q_{+A} = P^± ∩ Pin^A_+`. -/
def pinQPosA [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlusMinus Q ⊓ pinAPos Q

variable {Q} in
@[simp]
theorem mem_pinQPosA_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinQPosA Q ↔ T ∈ pPlusMinus Q ∧ T ∈ pinAPos Q := by
  rfl

/-- The generalized spin group `Pin^Q_{+B} = P^± ∩ Pin^B_+`. -/
def pinQPosB [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlusMinus Q ⊓ pinBPos Q

variable {Q} in
@[simp]
theorem mem_pinQPosB_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pinQPosB Q ↔ T ∈ pPlusMinus Q ∧ T ∈ pinBPos Q := by
  rfl

/-- The generalized spin group `Spin^Q = P^+ ∩ Pin^A`. -/
def spinQ [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlus Q ⊓ pinA Q

variable {Q} in
@[simp]
theorem mem_spinQ_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ spinQ Q ↔ T ∈ pPlus Q ∧ T ∈ pinA Q := by
  rfl

/-- The generalized spin group `Spin^Q_+ = P^+ ∩ Pin^A_+`. -/
def spinQPos [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlus Q ⊓ pinAPos Q

variable {Q} in
@[simp]
theorem mem_spinQPos_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ spinQPos Q ↔ T ∈ pPlus Q ∧ T ∈ pinAPos Q := by
  rfl

end PositivityAndSpin

end Papers.arxiv_2205_06045
