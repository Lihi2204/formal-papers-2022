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

public import Papers.arxiv_2205_06045.SmallDimensions

import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Full Stabilizer Classifications for n = 5, 6 and Real/Complex Instantiations

This module completes the formalization of Section 7 (`\label{sectSmall}`, `L1279–1311`) of
`arXiv:2205.06045`, establishing the complete stabilizer group classifications and pairwise
distinctness in dimensions `n = 5` (8 distinct groups) and `n = 6` (6 distinct groups), together
with concrete instantiations on `realCliffordForm p q` (`p + q = 1, ..., 6`) and
`complexCliffordForm n` (`n = 1, ..., 6`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06045.stabilizer_classification_of_finrank_eq_five`,
  `stabilizer_eight_groups_injective_of_finrank_eq_five`: full 8-class classification and
  pairwise distinctness in dimension `5`.
* `Papers.arxiv_2205_06045.stabilizer_classification_of_finrank_eq_six`,
  `stabilizer_six_groups_pairwise_ne_of_finrank_eq_six`,
  `stabilizer_six_groups_injective_of_finrank_eq_six`: full 6-class classification and pairwise
  distinctness in dimension `6`.
* Concrete real (`realCliffordForm p q`, `p + q = 1..6`) and complex (`complexCliffordForm n`,
  `n = 1..6`) instantiations of the full small-dimension classifications and injectivity theorems.

## Source correspondence

Corresponds to Section 7 (`\label{sectSmall}`, `L1279–1311`) in
`wileyNJD-Doc.tex`.

## Formalization Notes

At `L1287` (`n = 5`), the source prints `\Gamma^{\overline{2}}` inside the `\Q^{\pm}` equality
row, whereas `\Gamma^{\overline{2}} = \Q \ne \Q^{\pm}` already appears in the `\Q` row at `L1289`;
the intended entry in the `\Q^{\pm}` row is `\check{\Gamma}^{\overline{2}}`. This module proves
the corrected equality `gammaCheck Q (quatSubspace Q 2) = qPlusMinus Q`, and the discrepancy is
explicitly formalized in `Papers/arxiv_2205_06045/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module TauCeti

section Helpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma exists_scalar_quad_ne_zero₅ [CharZero K] {a b : K} (ha : a ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ a - t ^ 2 * b ≠ 0 := by
  by_cases h1 : a - 1 ^ 2 * b ≠ 0
  · exact ⟨1, one_ne_zero, h1⟩
  · push Not at h1
    refine ⟨2, two_ne_zero, fun h2 ↦ ha ?_⟩
    have hb0 : b = 0 := (mul_eq_zero.mp (show (3 : K) * b = 0 by
      linear_combination h1 - h2)).resolve_left (by norm_num)
    linear_combination h1 + hb0

private def commQuadUnit₅ {Q : QuadraticForm K V} {u w : CliffordAlgebra Q} {s₁ s₂ : K}
    (hu : u * u = algebraMap K _ s₁) (hw : w * w = algebraMap K _ s₂) (hcomm : u * w = w * u)
    (t : K) (hd : s₁ - t ^ 2 * s₂ ≠ 0) : (CliffordAlgebra Q)ˣ :=
  have hmul₁ : (u + t • w) * (u - t • w) = (s₁ - t ^ 2 * s₂) • (1 : CliffordAlgebra Q) := by
    rw [add_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hcomm, hu, hw,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    module
  have hmul₂ : (u - t • w) * (u + t • w) = (s₁ - t ^ 2 * s₂) • (1 : CliffordAlgebra Q) := by
    rw [sub_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hcomm, hu, hw,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    module
  ⟨u + t • w, (s₁ - t ^ 2 * s₂)⁻¹ • (u - t • w),
    by rw [Algebra.mul_smul_comm, hmul₁, smul_smul, inv_mul_cancel₀ hd, one_smul],
    by rw [Algebra.smul_mul_assoc, hmul₂, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩

private lemma not_mem_pPlusMinus_of_even_add_odd₅ [Invertible (2 : K)] [CharZero K]
    {Q : QuadraticForm K V} {e o : CliffordAlgebra Q} (he : e ∈ evenOdd Q 0)
    (ho : o ∈ evenOdd Q 1) (he0 : e ≠ 0) (ho0 : o ≠ 0) {T : (CliffordAlgebra Q)ˣ}
    (hT : T.val = e + o) : T ∉ pPlusMinus Q := fun hp ↦ by
  have hinv : involute T.val = e - o := by
    rw [hT, map_add, involute_eq_of_mem_even he, involute_eq_of_mem_odd ho, sub_eq_add_neg]
  rcases mem_pPlusMinus_iff_involute.mp hp with hpos | hneg
  · rw [hinv, hT] at hpos
    exact ho0 ((smul_eq_zero.mp (show (2 : K) • o = 0 by
      rw [two_smul]; linear_combination (norm := abel) hpos.symm)).resolve_left two_ne_zero)
  · rw [hinv, hT, neg_add] at hneg
    exact he0 ((smul_eq_zero.mp (show (2 : K) • e = 0 by
      rw [two_smul]; linear_combination (norm := abel) hneg)).resolve_left two_ne_zero)

private lemma gradeProj_eq_zero_of_mem_gradePair_zero_top [Invertible (2 : K)]
    {Q : QuadraticForm K V} {k : ℕ} (hk0 : k ≠ 0) (hkn : k ≠ finrank K V)
    {x : CliffordAlgebra Q} (hx : x ∈ gradePair Q 0 (finrank K V)) :
    gradeProj Q k x = 0 := by
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hx)
  rw [map_add, gradeProj_eq_zero_of_mem hk0 ha, gradeProj_eq_zero_of_mem hkn hc, add_zero]

private lemma fin6_injective_of_ne {α : Type*} {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := by
  have hlt : ∀ i j : ℕ, ∀ (hi : i < 6) (hj : j < 6), i < j →
      (![a, b, c, d, e, f] : Fin 6 → α) ⟨i, hi⟩ ≠ ![a, b, c, d, e, f] ⟨j, hj⟩ := by
    intro i j hi hj hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl
    · exact hab
    · exact hac
    · exact had
    · exact hae
    · exact haf
    · omega
    · exact hbc
    · exact hbd
    · exact hbe
    · exact hbf
    · omega
    · omega
    · exact hcd
    · exact hce
    · exact hcf
    · omega
    · omega
    · omega
    · exact hde
    · exact hdf
    · omega
    · omega
    · omega
    · omega
    · exact hef
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd hij (hlt i j hi hj h)
  · rfl
  · exact absurd hij.symm (hlt j i hj hi h)

end Helpers

/-! ### Full classification and 8-group distinctness in dimension `5` -/

section ClassificationFive

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Full stabilizer group classification in dimension `5`: all stabilizers split into the eight
equality classes `⊤`, `pPlusMinus Q`, `pGroup Q = centerUnits Q ⊔ pPlus Q`, `qPlusMinus Q`,
`qGroup Q`, `aPlusMinus Q`, `aGroup Q`, and `bPlusMinus Q = bGroup Q`. -/
theorem stabilizer_classification_of_finrank_eq_five (hQ : Q.Nondegenerate)
    (hn : finrank K V = 5) :
    (gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 5) = ⊤ ∧
      gammaAdj Q (gradePair Q 0 5) = ⊤) ∧
    (gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 5) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 1) = pPlusMinus Q) ∧
    (gammaCheck Q (gradePair Q 0 5) = pGroup Q ∧
      gammaAdj Q (evenOdd Q 0) = pGroup Q ∧
      gammaAdj Q (evenOdd Q 1) = pGroup Q ∧
      centerUnits Q ⊔ pPlus Q = pGroup Q) ∧
    (gammaCheck Q (quatSubspace Q 0) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 2) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 2) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 3) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 4) = qPlusMinus Q ∧
      lipschitzGroup Q = qPlusMinus Q) ∧
    (gammaAdj Q (quatSubspace Q 0) = qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 4) = qGroup Q ∧
      gammaAdj Q (quatSubspace Q 1) = qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = qGroup Q ∧
      gammaAdj Q (quatSubspace Q 2) = qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = qGroup Q ∧
      gammaAdj Q (quatSubspace Q 3) = qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 3) = qGroup Q ∧
      qPrime Q hQ = qGroup Q) ∧
    (gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = aPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = aPlusMinus Q) ∧
    (gammaAdj Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = aGroup Q ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = aGroup Q) ∧
    (gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = bPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = bPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = bPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = bPlusMinus Q ∧
      bGroup Q = bPlusMinus Q) := by
  obtain ⟨hc1, hc2, hc3, hc4, ha1, ha2, ha3, ha4, hqpr, hc0, hc5, ha0, ha5, _, _, _, _, _⟩ :=
    gradeStabilizer_chain_of_finrank_eq_five hQ hn
  obtain ⟨hcq, _, haq, _, _⟩ := quatStabilizer_chain_of_four_le_and_mod_four_odd hQ (by omega)
    (Or.inl (by rw [hn]; decide))
  have hodd : Odd (finrank K V) := hn ▸ by decide
  have hb_eq : bGroup Q = bPlusMinus Q :=
    (bPlusMinus_eq_bGroup_of_mod_four hQ (by rw [hn]; decide)).symm
  refine ⟨⟨ha0, ha5, by simpa [hn] using gammaAdj_gradePair_zero_top_of_odd hQ hodd⟩,
    ⟨hc0, hc5, gammaCheck_evenOdd_zero hQ, gammaCheck_evenOdd_one hQ⟩,
    ⟨by simpa [hn] using gammaCheck_gradePair_zero_top hQ,
      gammaAdj_evenOdd_zero hQ, gammaAdj_evenOdd_one hQ,
      (pGroup_eq_centerUnits_sup_pPlus_of_odd_finrank hQ hodd).symm⟩,
    ⟨hcq 0, hcq 1, hc1, hcq 2, hc2, hcq 3, hc3, hc4,
      lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega)⟩,
    ⟨haq 0, ha4, haq 1, ha1, haq 2, ha2, haq 3, ha3, hqpr⟩,
    ⟨gammaCheck_quatSubspace_zero_sup_three hQ, gammaCheck_quatSubspace_one_sup_two hQ⟩,
    ⟨gammaAdj_quatSubspace_two_sup_three hQ, gammaAdj_quatSubspace_zero_sup_one Q⟩,
    ⟨gammaCheck_quatSubspace_zero_sup_one hQ, gammaCheck_quatSubspace_two_sup_three hQ,
      (gammaAdj_quatSubspace_zero_sup_three hQ).trans hb_eq,
      (gammaAdj_quatSubspace_one_sup_two Q).trans hb_eq, hb_eq⟩⟩

/-- In dimension `5`, the eight classification groups `⊤`, `P^±`, `P`, `Q^±`, `Q`, `A_±`, `A`,
and `B_±` are pairwise distinct (`Function.Injective`), separated by four explicit witness units.
-/
theorem stabilizer_eight_groups_injective_of_finrank_eq_five (hQ : Q.Nondegenerate)
    (hn : finrank K V = 5) :
    Function.Injective (![⊤, pPlusMinus Q, pGroup Q, qPlusMinus Q, qGroup Q, aPlusMinus Q,
      aGroup Q, bPlusMinus Q] : Fin 8 → Subgroup (CliffordAlgebra Q)ˣ) := by
  classical
  have hodd : Odd (finrank K V) := hn ▸ by decide
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  have h1_even : (1 : CliffordAlgebra Q) ∈ evenOdd Q 0 :=
    one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩)
  have h1_ne : (1 : CliffordAlgebra Q) ≠ 0 := one_ne_zero' _
  -- Witness 0: w₀ = 1 + t₀ • ω ∈ (P ∩ Q ∩ A ∩ B_±) \ (P^± ∪ Q^± ∪ A_±)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hω_mem : ω ∈ gradeSubmodule Q 5 := by
    simpa [ω, hn] using basis_mem_gradeSubmodule Q b Finset.univ
  have hω_unit : IsUnit ω := isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit
  have hω_cent : ω ∈ Subalgebra.center K (CliffordAlgebra Q) :=
    basis_univ_mem_center_of_odd_card hb (by simpa using hodd)
  have hω_inv : involute ω = -ω := by
    rw [involute_eq_of_mem_gradeSubmodule hω_mem, Odd.neg_one_pow (by decide : Odd 5),
      neg_one_smul]
  have hω_rev : reverse ω = ω := by
    rw [reverse_eq_of_mem_gradeSubmodule hω_mem, show Nat.choose 5 2 = 10 from rfl,
      Even.neg_one_pow (by decide : Even 10), one_smul]
  have hω_star : star ω = -ω := by rw [star_def, hω_inv, map_neg, hω_rev]
  obtain ⟨s₀, hω_sq⟩ : ∃ s₀ : K, ω * ω = algebraMap K _ s₀ := ⟨_, by
    rw [show ω = basis Q b Finset.univ from rfl, basis_mul_basis hb, symmDiff_self,
      Finset.bot_eq_empty, basis_empty, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨t₀, ht₀, hd₀⟩ := exists_scalar_quad_ne_zero₅ (K := K) (b := s₀) one_ne_zero
  let w₀ : (CliffordAlgebra Q)ˣ := commQuadUnit₅ (u := 1) (w := ω) (s₁ := 1) (by simp) hω_sq
    ((one_mul _).trans (mul_one _).symm) t₀ (by simpa using hd₀)
  have hw₀_cent : w₀ ∈ centerUnits Q := mem_centerUnits_iff.mpr
    (Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.smul_mem _ hω_cent t₀))
  have hw₀_p : w₀ ∈ pGroup Q := pGroup_def Q ▸ Subgroup.mem_sup_left hw₀_cent
  have hw₀_q : w₀ ∈ qGroup Q :=
    qGroup_eq_centerUnits_sup_qPlusMinus hQ ▸ Subgroup.mem_sup_left hw₀_cent
  have hw₀_a : w₀ ∈ aGroup Q := (mem_qGroup_iff.mp hw₀_q).2
  have hw₀_b : w₀ ∈ bPlusMinus Q := mem_bPlusMinus_iff.mpr (Submodule.mem_one.mpr
    ⟨1 - t₀ ^ 2 * s₀, by
      change algebraMap K _ _ = star (1 + t₀ • ω) * (1 + t₀ • ω)
      rw [star_add, star_one, CliffordAlgebra.star_smul, hω_star, smul_neg, ← sub_eq_add_neg]
      simp only [sub_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, hω_sq, Algebra.algebraMap_eq_smul_one]; module⟩)
  have hw₀_not_pm : w₀ ∉ pPlusMinus Q := not_mem_pPlusMinus_of_even_add_odd₅ h1_even
    (Submodule.smul_mem _ t₀ (involute_eq_neg_iff.mp hω_inv)) h1_ne
    (smul_ne_zero ht₀ hω_unit.ne_zero) rfl
  have hw₀_not_qm : w₀ ∉ qPlusMinus Q := fun h ↦ hw₀_not_pm (qPlusMinus_le_pPlusMinus Q h)
  have hw₀_not_am : w₀ ∉ aPlusMinus Q := fun h ↦ by
    have hproj : gradeProj Q 5 (reverse w₀.val * w₀.val) = 0 :=
      gradeProj_eq_zero_of_mem (by decide : 5 ≠ 0)
        (gradeSubmodule_zero Q ▸ mem_aPlusMinus_iff.mp h)
    have hcalc : reverse w₀.val * w₀.val =
        algebraMap K _ (1 + t₀ ^ 2 * s₀) + (2 * t₀) • ω := by
      change reverse (1 + t₀ • ω) * (1 + t₀ • ω) = _
      rw [map_add, reverse.map_one, map_smul, hω_rev]
      simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, hω_sq, Algebra.algebraMap_eq_smul_one]; module
    rw [hcalc, map_add, gradeProj_eq_zero_of_mem (by decide : 5 ≠ 0)
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
      gradeProj_eq_self_of_mem hω_mem] at hproj
    exact hω_unit.ne_zero ((smul_eq_zero.mp hproj).resolve_left (mul_ne_zero two_ne_zero ht₀))
  -- Witness 1: w₁ = e₀ + t₁ • (e₁ * e₂) ∈ (A_± ∩ A) \ (P ∪ P^± ∪ Q ∪ Q^± ∪ B_±)
  let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
  let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
  let i₂ : Fin (finrank K V) := ⟨2, by omega⟩
  let i₃ : Fin (finrank K V) := ⟨3, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
  let e₀ := ι Q (b i₀)
  let B₁₂ := ι Q (b i₁) * ι Q (b i₂)
  have ha12 := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₂ i₁ h12.symm)
  have he₀_sq : e₀ * e₀ = algebraMap K _ (Q (b i₀)) := ι_sq_scalar Q (b i₀)
  have he₀_rev : reverse e₀ = e₀ := reverse_ι (b i₀)
  have he₀_inv : involute e₀ = -e₀ := involute_ι (b i₀)
  have he₀_star : star e₀ = -e₀ := star_ι (b i₀)
  have hB₁₂_sq : B₁₂ * B₁₂ = algebraMap K _ (-(Q (b i₁) * Q (b i₂))) := by
    calc (ι Q (b i₁) * ι Q (b i₂)) * (ι Q (b i₁) * ι Q (b i₂))
        = ι Q (b i₁) * (ι Q (b i₂) * ι Q (b i₁)) * ι Q (b i₂) := by simp only [mul_assoc]
      _ = -(ι Q (b i₁) * ι Q (b i₁) * (ι Q (b i₂) * ι Q (b i₂))) := by
          rw [ha12]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = algebraMap K _ (-(Q (b i₁) * Q (b i₂))) := by
          rw [ι_sq_scalar, ι_sq_scalar, ← map_mul, map_neg]
  have heB_comm : e₀ * B₁₂ = B₁₂ * e₀ := by
    calc ι Q (b i₀) * (ι Q (b i₁) * ι Q (b i₂))
        = -(ι Q (b i₁) * (ι Q (b i₀) * ι Q (b i₂))) := by
          rw [← mul_assoc, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₀ i₁ h01),
            neg_mul, mul_assoc]
      _ = (ι Q (b i₁) * ι Q (b i₂)) * ι Q (b i₀) := by
          rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₀ i₂ h02),
            mul_neg, neg_neg, mul_assoc]
  have hs012_eq : basis Q b {i₀, i₁, i₂} = e₀ * B₁₂ := by
    have hlt0 : ∀ x ∈ ({i₁, i₂} : Finset (Fin (finrank K V))), i₀ < x := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl) <;> exact Fin.mk_lt_mk.mpr (by omega)
    have hlt1 : ∀ x ∈ ({i₂} : Finset (Fin (finrank K V))), i₁ < x := by
      simp only [Finset.mem_singleton]; rintro x rfl; exact Fin.mk_lt_mk.mpr (by omega)
    rw [basis_insert_of_forall_lt hb hlt0, basis_insert_of_forall_lt hb hlt1,
      show ({i₂} : Finset _) = insert i₂ ∅ from rfl,
      basis_insert_of_forall_lt hb (by simp), basis_empty, mul_one]
  have heB_mem3 : e₀ * B₁₂ ∈ gradeSubmodule Q 3 := by
    have hcard : ({i₀, i₁, i₂} : Finset (Fin (finrank K V))).card = 3 :=
      Finset.card_eq_three.mpr ⟨i₀, i₁, i₂, h01, h02, h12, rfl⟩
    rw [← hs012_eq]
    exact hcard ▸ basis_mem_gradeSubmodule Q b {i₀, i₁, i₂}
  have heB_ne : e₀ * B₁₂ ≠ 0 := hs012_eq ▸ (basis Q b).ne_zero {i₀, i₁, i₂}
  obtain ⟨t₁, ht₁, hd₁⟩ := exists_scalar_quad_ne_zero₅ (K := K)
    (b := -(Q (b i₁) * Q (b i₂))) (haniso i₀)
  let w₁ : (CliffordAlgebra Q)ˣ := commQuadUnit₅ he₀_sq hB₁₂_sq heB_comm t₁ hd₁
  have hrev_B₁₂ : reverse B₁₂ = -B₁₂ := by
    dsimp only [B₁₂]; rw [reverse.map_mul, reverse_ι, reverse_ι, ha12]
  have hw₁_am : w₁ ∈ aPlusMinus Q := mem_aPlusMinus_iff.mpr (Submodule.mem_one.mpr
    ⟨Q (b i₀) - t₁ ^ 2 * (-(Q (b i₁) * Q (b i₂))), by
      change algebraMap K _ _ = reverse (e₀ + t₁ • B₁₂) * (e₀ + t₁ • B₁₂)
      rw [map_add, he₀_rev, map_smul, hrev_B₁₂, smul_neg, ← sub_eq_add_neg]
      simp only [sub_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, heB_comm,
        he₀_sq, hB₁₂_sq, Algebra.algebraMap_eq_smul_one, smul_smul]; module⟩)
  have hw₁_a : w₁ ∈ aGroup Q := aPlusMinus_le_aGroup Q hw₁_am
  have hw₁_not_p : w₁ ∉ pGroup Q := fun h ↦ by
    rw [← gammaCheck_gradePair_zero_top hQ, mem_gammaCheck_gradePair_zero_top_iff hQ] at h
    have hproj := gradeProj_eq_zero_of_mem_gradePair_zero_top (k := 3) (by decide) (by omega) h
    have hinv_w₁ : involute w₁.val = -e₀ + t₁ • B₁₂ := by
      change involute (e₀ + t₁ • (ι Q (b i₁) * ι Q (b i₂))) = _
      rw [map_add, involute_ι, map_smul, map_mul, involute_ι, involute_ι, neg_mul_neg]
    let d₁ : K := Q (b i₀) - t₁ ^ 2 * -(Q (b i₁) * Q (b i₂))
    have hcalc : involute w₁.val * w₁⁻¹.val =
        algebraMap K _ (-(d₁⁻¹ * (Q (b i₀) + t₁ ^ 2 * -(Q (b i₁) * Q (b i₂))))) +
          (d₁⁻¹ * (2 * t₁)) • (e₀ * B₁₂) := by
      rw [hinv_w₁]
      change (-e₀ + t₁ • B₁₂) * (d₁⁻¹ • (e₀ - t₁ • B₁₂)) = _
      rw [Algebra.mul_smul_comm]
      simp only [add_mul, mul_sub, neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        heB_comm, he₀_sq, hB₁₂_sq, smul_add, smul_sub, smul_neg, smul_smul,
        Algebra.algebraMap_eq_smul_one]
      module
    rw [hcalc, map_add, gradeProj_eq_zero_of_mem (by decide : 3 ≠ 0)
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
      gradeProj_eq_self_of_mem heB_mem3] at hproj
    exact heB_ne ((smul_eq_zero.mp hproj).resolve_left
      (mul_ne_zero (inv_ne_zero hd₁) (mul_ne_zero two_ne_zero ht₁)))
  have hw₁_not_pm : w₁ ∉ pPlusMinus Q := fun h ↦ hw₁_not_p (pPlusMinus_le_pGroup Q h)
  have hw₁_not_q : w₁ ∉ qGroup Q := fun h ↦ hw₁_not_p (mem_qGroup_iff.mp h).1
  have hw₁_not_qm : w₁ ∉ qPlusMinus Q := fun h ↦ hw₁_not_pm (qPlusMinus_le_pPlusMinus Q h)
  have hw₁_not_b : w₁ ∉ bPlusMinus Q := fun h ↦ by
    have hproj : gradeProj Q 3 (star w₁.val * w₁.val) = 0 :=
      gradeProj_eq_zero_of_mem (by decide : 3 ≠ 0)
        (gradeSubmodule_zero Q ▸ mem_bPlusMinus_iff.mp h)
    have hstar_w₁ : star w₁.val = -(e₀ + t₁ • B₁₂) := by
      change star (e₀ + t₁ • (ι Q (b i₁) * ι Q (b i₂))) = _
      rw [star_add, star_ι, CliffordAlgebra.star_smul, star_mul, star_ι, star_ι, neg_mul_neg,
        ha12, smul_neg, neg_add]
    have hcalc : star w₁.val * w₁.val =
        algebraMap K _ (-(Q (b i₀) + t₁ ^ 2 * -(Q (b i₁) * Q (b i₂)))) +
          (-(2 * t₁)) • (e₀ * B₁₂) := by
      rw [hstar_w₁]
      change -(e₀ + t₁ • B₁₂) * (e₀ + t₁ • B₁₂) = _
      simp only [neg_mul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        heB_comm, he₀_sq, hB₁₂_sq, smul_smul, Algebra.algebraMap_eq_smul_one]
      module
    rw [hcalc, map_add, gradeProj_eq_zero_of_mem (by decide : 3 ≠ 0)
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
      gradeProj_eq_self_of_mem heB_mem3] at hproj
    exact heB_ne ((smul_eq_zero.mp hproj).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero two_ne_zero ht₁)))
  -- Witness 2: w₂ = 1 + t₂ • e₀ ∈ B_± \ (P ∪ P^± ∪ Q ∪ Q^± ∪ A ∪ A_±)
  obtain ⟨t₂, ht₂, hd₂⟩ := exists_scalar_quad_ne_zero₅ (K := K) (b := Q (b i₀)) one_ne_zero
  let w₂ : (CliffordAlgebra Q)ˣ := commQuadUnit₅ (u := 1) (w := e₀) (s₁ := 1) (by simp) he₀_sq
    ((one_mul _).trans (mul_one _).symm) t₂ (by simpa using hd₂)
  have he₀_mem1 : e₀ ∈ gradeSubmodule Q 1 := gradeSubmodule_one Q ▸ ⟨b i₀, rfl⟩
  have he₀_ne : e₀ ≠ 0 := by
    have h1 : basis Q b {i₀} = e₀ := by
      rw [show ({i₀} : Finset _) = insert i₀ ∅ from rfl,
        basis_insert_of_forall_lt hb (by simp), basis_empty, mul_one]
    exact h1 ▸ (basis Q b).ne_zero {i₀}
  have hw₂_b : w₂ ∈ bPlusMinus Q := mem_bPlusMinus_iff.mpr (Submodule.mem_one.mpr
    ⟨1 - t₂ ^ 2 * Q (b i₀), by
      change algebraMap K _ _ = star (1 + t₂ • e₀) * (1 + t₂ • e₀)
      rw [star_add, star_one, CliffordAlgebra.star_smul, he₀_star, smul_neg, ← sub_eq_add_neg]
      simp only [sub_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, he₀_sq, Algebra.algebraMap_eq_smul_one]; module⟩)
  have hw₂_not_p : w₂ ∉ pGroup Q := fun h ↦ by
    rw [← gammaCheck_gradePair_zero_top hQ, mem_gammaCheck_gradePair_zero_top_iff hQ] at h
    have hproj := gradeProj_eq_zero_of_mem_gradePair_zero_top (k := 1) (by decide) (by omega) h
    let d₂ : K := 1 - t₂ ^ 2 * Q (b i₀)
    have hcalc : involute w₂.val * w₂⁻¹.val =
        algebraMap K _ (d₂⁻¹ * (1 + t₂ ^ 2 * Q (b i₀))) + (-(d₂⁻¹ * (2 * t₂))) • e₀ := by
      change involute (1 + t₂ • e₀) * (d₂⁻¹ • (1 - t₂ • e₀)) = _
      rw [map_add, map_one, map_smul, he₀_inv, smul_neg, ← sub_eq_add_neg,
        Algebra.mul_smul_comm]
      simp only [sub_mul, mul_sub, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_sub, smul_smul, he₀_sq, Algebra.algebraMap_eq_smul_one]
      module
    rw [hcalc, map_add, gradeProj_eq_zero_of_mem (by decide : 1 ≠ 0)
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
      gradeProj_eq_self_of_mem he₀_mem1] at hproj
    exact he₀_ne ((smul_eq_zero.mp hproj).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (by simpa using hd₂))
        (mul_ne_zero two_ne_zero ht₂))))
  have hw₂_not_pm : w₂ ∉ pPlusMinus Q := fun h ↦ hw₂_not_p (pPlusMinus_le_pGroup Q h)
  have hw₂_not_q : w₂ ∉ qGroup Q := fun h ↦ hw₂_not_p (mem_qGroup_iff.mp h).1
  have hw₂_not_qm : w₂ ∉ qPlusMinus Q := fun h ↦ hw₂_not_pm (qPlusMinus_le_pPlusMinus Q h)
  have hw₂_not_a : w₂ ∉ aGroup Q := fun h ↦ by
    have hmem : reverse w₂.val * w₂.val ∈ gradePair Q 0 (finrank K V) := by
      rw [gradePair_zero_top_eq_center Q hQ hodd, Subalgebra.mem_toSubmodule]
      exact mem_aGroup_iff.mp h
    have hproj := gradeProj_eq_zero_of_mem_gradePair_zero_top (k := 1) (by decide) (by omega) hmem
    have hcalc : reverse w₂.val * w₂.val =
        algebraMap K _ (1 + t₂ ^ 2 * Q (b i₀)) + (2 * t₂) • e₀ := by
      change reverse (1 + t₂ • e₀) * (1 + t₂ • e₀) = _
      rw [map_add, reverse.map_one, map_smul, he₀_rev]
      simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, he₀_sq, Algebra.algebraMap_eq_smul_one]; module
    rw [hcalc, map_add, gradeProj_eq_zero_of_mem (by decide : 1 ≠ 0)
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
      gradeProj_eq_self_of_mem he₀_mem1] at hproj
    exact he₀_ne ((smul_eq_zero.mp hproj).resolve_left (mul_ne_zero two_ne_zero ht₂))
  have hw₂_not_am : w₂ ∉ aPlusMinus Q := fun h ↦ hw₂_not_a (aPlusMinus_le_aGroup Q h)
  -- Witness 3: w₃ = 1 + t₃ • e₀₁₂₃ ∈ (P^± ∩ P) \ (Q ∪ Q^± ∪ A ∪ A_± ∪ B_±)
  let s₄ : Finset (Fin (finrank K V)) := {i₀, i₁, i₂, i₃}
  have hs₄_card : s₄.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [i₀, i₁, i₂, i₃, Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [i₁, i₂, i₃, Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [i₂, i₃, Fin.ext_iff]), Finset.card_singleton]
  let w₄ : CliffordAlgebra Q := basis Q b s₄
  have hw₄_mem : w₄ ∈ gradeSubmodule Q 4 := hs₄_card ▸ basis_mem_gradeSubmodule Q b s₄
  have hw₄_ne : w₄ ≠ 0 := (basis Q b).ne_zero s₄
  obtain ⟨s₄_sq, hw₄_sq⟩ : ∃ c : K, w₄ * w₄ = algebraMap K _ c := ⟨_, by
    rw [show w₄ = basis Q b s₄ from rfl, basis_mul_basis hb, symmDiff_self,
      Finset.bot_eq_empty, basis_empty, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨t₃, ht₃, hd₃⟩ := exists_scalar_quad_ne_zero₅ (K := K) (b := s₄_sq) one_ne_zero
  let w₃ : (CliffordAlgebra Q)ˣ := commQuadUnit₅ (u := 1) (w := w₄) (s₁ := 1) (by simp) hw₄_sq
    ((one_mul _).trans (mul_one _).symm) t₃ (by simpa using hd₃)
  have hw₃_pm : w₃ ∈ pPlusMinus Q := mem_pPlusMinus_iff.mpr (Or.inl (Submodule.add_mem _ h1_even
    (Submodule.smul_mem _ t₃ (gradeSubmodule_le_evenOdd Q 4 hw₄_mem))))
  have hw₃_p : w₃ ∈ pGroup Q := pPlusMinus_le_pGroup Q hw₃_pm
  have hw₄_rev : reverse w₄ = w₄ := by
    rw [reverse_eq_of_mem_gradeSubmodule hw₄_mem, show Nat.choose 4 2 = 6 from rfl,
      Even.neg_one_pow (by decide : Even 6), one_smul]
  have hw₄_star : star w₄ = w₄ := by
    rw [star_def, involute_eq_of_mem_gradeSubmodule hw₄_mem,
      Even.neg_one_pow (by decide : Even 4), one_smul, hw₄_rev]
  have hw₃_rev_calc : reverse w₃.val * w₃.val =
      algebraMap K _ (1 + t₃ ^ 2 * s₄_sq) + (2 * t₃) • w₄ := by
    change reverse (1 + t₃ • w₄) * (1 + t₃ • w₄) = _
    rw [map_add, reverse.map_one, map_smul, hw₄_rev]
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, hw₄_sq, Algebra.algebraMap_eq_smul_one]; module
  have hw₃_not_a : w₃ ∉ aGroup Q := fun h ↦ by
    have hmem : reverse w₃.val * w₃.val ∈ gradePair Q 0 (finrank K V) := by
      rw [gradePair_zero_top_eq_center Q hQ hodd, Subalgebra.mem_toSubmodule]
      exact mem_aGroup_iff.mp h
    have hproj := gradeProj_eq_zero_of_mem_gradePair_zero_top (k := 4) (by decide) (by omega) hmem
    rw [hw₃_rev_calc, map_add, gradeProj_eq_zero_of_mem (by decide : 4 ≠ 0)
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
      gradeProj_eq_self_of_mem hw₄_mem] at hproj
    exact hw₄_ne ((smul_eq_zero.mp hproj).resolve_left (mul_ne_zero two_ne_zero ht₃))
  have hw₃_not_am : w₃ ∉ aPlusMinus Q := fun h ↦ hw₃_not_a (aPlusMinus_le_aGroup Q h)
  have hw₃_not_q : w₃ ∉ qGroup Q := fun h ↦ hw₃_not_a (mem_qGroup_iff.mp h).2
  have hw₃_not_qm : w₃ ∉ qPlusMinus Q := fun h ↦ hw₃_not_am (qPlusMinus_le_aPlusMinus Q h)
  have hw₃_not_b : w₃ ∉ bPlusMinus Q := fun h ↦ by
    have hproj : gradeProj Q 4 (star w₃.val * w₃.val) = 0 :=
      gradeProj_eq_zero_of_mem (by decide : 4 ≠ 0)
        (gradeSubmodule_zero Q ▸ mem_bPlusMinus_iff.mp h)
    have hstar_eq : star w₃.val * w₃.val = reverse w₃.val * w₃.val := by
      change star (1 + t₃ • w₄) * _ = reverse (1 + t₃ • w₄) * _
      rw [star_add, star_one, CliffordAlgebra.star_smul, hw₄_star, map_add, reverse.map_one,
        map_smul, hw₄_rev]
    rw [hstar_eq, hw₃_rev_calc, map_add, gradeProj_eq_zero_of_mem (by decide : 4 ≠ 0)
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
      gradeProj_eq_self_of_mem hw₄_mem] at hproj
    exact hw₄_ne ((smul_eq_zero.mp hproj).resolve_left (mul_ne_zero two_ne_zero ht₃))
  -- Compare 4-bit membership signatures across all 8 subgroups
  let f : Fin 8 → Subgroup (CliffordAlgebra Q)ˣ :=
    ![⊤, pPlusMinus Q, pGroup Q, qPlusMinus Q, qGroup Q, aPlusMinus Q, aGroup Q, bPlusMinus Q]
  let sig : Subgroup (CliffordAlgebra Q)ˣ → Fin 4 → Bool :=
    fun G ↦ ![decide (w₀ ∈ G), decide (w₁ ∈ G), decide (w₂ ∈ G), decide (w₃ ∈ G)]
  let expected : Fin 8 → Fin 4 → Bool :=
    ![![true, true, true, true],
      ![false, false, false, true],
      ![true, false, false, true],
      ![false, false, false, false],
      ![true, false, false, false],
      ![false, true, false, false],
      ![true, true, false, false],
      ![true, false, true, false]]
  have hrow : ∀ {G : Subgroup (CliffordAlgebra Q)ˣ} {b₀ b₁ b₂ b₃ : Bool},
      decide (w₀ ∈ G) = b₀ → decide (w₁ ∈ G) = b₁ →
      decide (w₂ ∈ G) = b₂ → decide (w₃ ∈ G) = b₃ →
      sig G = ![b₀, b₁, b₂, b₃] := by
    intro G b₀ b₁ b₂ b₃ h0 h1 h2 h3
    funext k
    fin_cases k
    · simpa [sig] using h0
    · simpa [sig] using h1
    · simpa [sig] using h2
    · simpa [sig] using h3
  have hsig : ∀ i : Fin 8, sig (f i) = expected i := by
    intro i
    fin_cases i
    · exact hrow (decide_eq_true (Subgroup.mem_top _)) (decide_eq_true (Subgroup.mem_top _))
        (decide_eq_true (Subgroup.mem_top _)) (decide_eq_true (Subgroup.mem_top _))
    · exact hrow (decide_eq_false hw₀_not_pm) (decide_eq_false hw₁_not_pm)
        (decide_eq_false hw₂_not_pm) (decide_eq_true hw₃_pm)
    · exact hrow (decide_eq_true hw₀_p) (decide_eq_false hw₁_not_p)
        (decide_eq_false hw₂_not_p) (decide_eq_true hw₃_p)
    · exact hrow (decide_eq_false hw₀_not_qm) (decide_eq_false hw₁_not_qm)
        (decide_eq_false hw₂_not_qm) (decide_eq_false hw₃_not_qm)
    · exact hrow (decide_eq_true hw₀_q) (decide_eq_false hw₁_not_q)
        (decide_eq_false hw₂_not_q) (decide_eq_false hw₃_not_q)
    · exact hrow (decide_eq_false hw₀_not_am) (decide_eq_true hw₁_am)
        (decide_eq_false hw₂_not_am) (decide_eq_false hw₃_not_am)
    · exact hrow (decide_eq_true hw₀_a) (decide_eq_true hw₁_a)
        (decide_eq_false hw₂_not_a) (decide_eq_false hw₃_not_a)
    · exact hrow (decide_eq_true hw₀_b) (decide_eq_false hw₁_not_b)
        (decide_eq_true hw₂_b) (decide_eq_false hw₃_not_b)
  have hexp_inj : Function.Injective expected := by decide
  intro i j hij
  exact hexp_inj (by rw [← hsig i, ← hsig j]; exact congrArg sig hij)

end ClassificationFive

/-! ### Full classification and 6-group distinctness in dimension `6` -/

section ClassificationSix

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Full stabilizer group classification in dimension `6`: all stabilizers split into the six
equality classes `⊤`, `pPlusMinus Q`, `lipschitzGroup Q`, `qPlusMinus Q`, `aPlusMinus Q`, and
`bPlusMinus Q`. -/
theorem stabilizer_classification_of_finrank_eq_six (hQ : Q.Nondegenerate)
    (hn : finrank K V = 6) :
    (gammaCheck Q (gradeSubmodule Q 6) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤) ∧
    (gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 6) = pPlusMinus Q ∧
      gammaCheck Q (gradePair Q 0 6) = pPlusMinus Q ∧
      gammaAdj Q (gradePair Q 0 6) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 1) = pPlusMinus Q ∧
      gammaAdj Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaAdj Q (evenOdd Q 1) = pPlusMinus Q ∧
      pGroup Q = pPlusMinus Q) ∧
    (gammaCheck Q (gradeSubmodule Q 1) = lipschitzGroup Q ∧
      gammaCheck Q (gradeSubmodule Q 5) = lipschitzGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = lipschitzGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 5) = lipschitzGroup Q) ∧
    (gammaCheck Q (quatSubspace Q 0) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 4) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 0) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 4) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 2) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 2) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 2) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 3) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 3) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      qGroup Q = qPlusMinus Q ∧ qPrime Q hQ = qPlusMinus Q) ∧
    (gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = aPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = aPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = aPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = aPlusMinus Q ∧
      aGroup Q = aPlusMinus Q) ∧
    (gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = bPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = bPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = bPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = bPlusMinus Q ∧
      bGroup Q = bPlusMinus Q) := by
  obtain ⟨ha0, hc6, hc0, ha6, ha1, ha5, hc1, hc5, ha2, ha3, ha4, hc2, hc3, hc4, hqg, _, _, _⟩ :=
    gradeStabilizer_chain_of_finrank_eq_six hQ hn
  obtain ⟨hcq, haq, _, hqpr, _⟩ :=
    quatStabilizer_chain_of_four_le_and_mod_four_eq_two hQ (by omega) (by rw [hn]; decide)
  have heven : Even (finrank K V) := hn ▸ by decide
  have hp_eq : pGroup Q = pPlusMinus Q := (pPlusMinus_eq_pGroup_of_even hQ heven).symm
  have ha_eq : aGroup Q = aPlusMinus Q :=
    (aPlusMinus_eq_aGroup_of_mod_four hQ (by rw [hn]; decide)).symm
  have hb_eq : bGroup Q = bPlusMinus Q :=
    (bPlusMinus_eq_bGroup_of_mod_four hQ (by rw [hn]; decide)).symm
  refine ⟨⟨hc6, ha0⟩,
    ⟨hc0, ha6, by simpa [hn] using (gammaCheck_gradePair_zero_top hQ).trans hp_eq,
      by simpa [hn] using gammaAdj_gradePair_zero_top_of_even hQ heven,
      gammaCheck_evenOdd_zero hQ, gammaCheck_evenOdd_one hQ,
      (gammaAdj_evenOdd_zero hQ).trans hp_eq, (gammaAdj_evenOdd_one hQ).trans hp_eq, hp_eq⟩,
    ⟨hc1, hc5, ha1, ha5⟩,
    ⟨hcq 0, hc4, haq 0, ha4, hcq 1, haq 1, hcq 2, hc2, haq 2, ha2, hcq 3, hc3, haq 3, ha3,
      hqg, hqpr⟩,
    ⟨gammaCheck_quatSubspace_zero_sup_three hQ, gammaCheck_quatSubspace_one_sup_two hQ,
      (gammaAdj_quatSubspace_zero_sup_one Q).trans ha_eq,
      (gammaAdj_quatSubspace_two_sup_three hQ).trans ha_eq, ha_eq⟩,
    ⟨gammaCheck_quatSubspace_zero_sup_one hQ, gammaCheck_quatSubspace_two_sup_three hQ,
      (gammaAdj_quatSubspace_zero_sup_three hQ).trans hb_eq,
      (gammaAdj_quatSubspace_one_sup_two Q).trans hb_eq, hb_eq⟩⟩

/-- Pairwise distinctness of the six classification groups `⊤`, `pPlusMinus Q`,
`lipschitzGroup Q`, `qPlusMinus Q`, `aPlusMinus Q`, and `bPlusMinus Q` in dimension `6`. -/
theorem stabilizer_six_groups_pairwise_ne_of_finrank_eq_six (hQ : Q.Nondegenerate)
    (hn : finrank K V = 6) :
    ⊤ ≠ pPlusMinus Q ∧ ⊤ ≠ lipschitzGroup Q ∧ ⊤ ≠ qPlusMinus Q ∧ ⊤ ≠ aPlusMinus Q ∧
      ⊤ ≠ bPlusMinus Q ∧ pPlusMinus Q ≠ lipschitzGroup Q ∧ pPlusMinus Q ≠ qPlusMinus Q ∧
      pPlusMinus Q ≠ aPlusMinus Q ∧ pPlusMinus Q ≠ bPlusMinus Q ∧
      lipschitzGroup Q ≠ qPlusMinus Q ∧ lipschitzGroup Q ≠ aPlusMinus Q ∧
      lipschitzGroup Q ≠ bPlusMinus Q ∧ qPlusMinus Q ≠ aPlusMinus Q ∧
      qPlusMinus Q ≠ bPlusMinus Q ∧ aPlusMinus Q ≠ bPlusMinus Q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl_q, hq_p, hp_top⟩ :=
    gradeStabilizer_chain_of_finrank_eq_six hQ hn
  obtain ⟨hp_a, hp_b, ha_b⟩ := pPlusMinus_aPlusMinus_bPlusMinus_pairwise_ne hQ (by omega)
  have hl_p : lipschitzGroup Q < pPlusMinus Q := lt_trans hl_q hq_p
  have hl_top : lipschitzGroup Q < ⊤ := lt_trans hl_p hp_top
  have hq_top : qPlusMinus Q < ⊤ := lt_trans hq_p hp_top
  have hq_a : qPlusMinus Q < aPlusMinus Q := qPlusMinus_lt_aPlusMinus hQ (by omega)
  have hq_b : qPlusMinus Q < bPlusMinus Q := qPlusMinus_lt_bPlusMinus hQ (by omega)
  have hl_a : lipschitzGroup Q < aPlusMinus Q := lt_trans hl_q hq_a
  have hl_b : lipschitzGroup Q < bPlusMinus Q := lt_trans hl_q hq_b
  have ha_top : ⊤ ≠ aPlusMinus Q := fun heq ↦ hq_p.ne (by
    rw [qPlusMinus_eq_aPlusMinus_inf_pPlusMinus, ← heq, top_inf_eq])
  have hb_top : ⊤ ≠ bPlusMinus Q := fun heq ↦ hq_p.ne (by
    rw [qPlusMinus_eq_bPlusMinus_inf_pPlusMinus, ← heq, top_inf_eq])
  exact ⟨hp_top.ne', hl_top.ne', hq_top.ne', ha_top, hb_top, hl_p.ne', hq_p.ne', hp_a, hp_b,
    hl_q.ne, hl_a.ne, hl_b.ne, hq_a.ne, hq_b.ne, ha_b⟩

/-- In dimension `6`, the six classification groups `⊤`, `pPlusMinus Q`, `lipschitzGroup Q`,
`qPlusMinus Q`, `aPlusMinus Q`, and `bPlusMinus Q` are pairwise distinct (`Function.Injective`).
-/
theorem stabilizer_six_groups_injective_of_finrank_eq_six (hQ : Q.Nondegenerate)
    (hn : finrank K V = 6) :
    Function.Injective (![⊤, pPlusMinus Q, lipschitzGroup Q, qPlusMinus Q, aPlusMinus Q,
      bPlusMinus Q] : Fin 6 → Subgroup (CliffordAlgebra Q)ˣ) := by
  obtain ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩ :=
    stabilizer_six_groups_pairwise_ne_of_finrank_eq_six hQ hn
  exact fin6_injective_of_ne h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56

end ClassificationSix

/-! ### Concrete instantiations on real and complex geometric algebras (`n = 1..6`) -/

section ConcreteInstantiations

/-- Concrete real instantiation (`p + q = 1`): the 2 distinct stabilizer classes on
`realCliffordForm p q`. -/
theorem stabilizer_two_groups_injective_realCliffordForm_one {p q : ℕ} (hpq : p + q = 1) :
    Function.Injective (![pPlusMinus (realCliffordForm p q), ⊤] :
      Fin 2 → Subgroup (CliffordAlgebra (realCliffordForm p q))ˣ) :=
  stabilizer_two_groups_injective_of_finrank_eq_one (nondegenerate_realCliffordForm p q)
    (by simp [hpq])

/-- Concrete complex instantiation (`n = 1`): the 2 distinct stabilizer classes on
`complexCliffordForm 1`. -/
theorem stabilizer_two_groups_injective_complexCliffordForm_one :
    Function.Injective (![pPlusMinus (complexCliffordForm 1), ⊤] :
      Fin 2 → Subgroup (CliffordAlgebra (complexCliffordForm 1))ˣ) :=
  stabilizer_two_groups_injective_of_finrank_eq_one (nondegenerate_complexCliffordForm 1)
    (by simp)

/-- Concrete real instantiation (`p + q = 2`): the 2 distinct stabilizer classes on
`realCliffordForm p q`. -/
theorem stabilizer_two_groups_injective_realCliffordForm_two {p q : ℕ} (hpq : p + q = 2) :
    Function.Injective (![pPlusMinus (realCliffordForm p q), ⊤] :
      Fin 2 → Subgroup (CliffordAlgebra (realCliffordForm p q))ˣ) :=
  stabilizer_two_groups_injective_of_finrank_eq_two (nondegenerate_realCliffordForm p q)
    (by simp [hpq])

/-- Concrete complex instantiation (`n = 2`): the 2 distinct stabilizer classes on
`complexCliffordForm 2`. -/
theorem stabilizer_two_groups_injective_complexCliffordForm_two :
    Function.Injective (![pPlusMinus (complexCliffordForm 2), ⊤] :
      Fin 2 → Subgroup (CliffordAlgebra (complexCliffordForm 2))ˣ) :=
  stabilizer_two_groups_injective_of_finrank_eq_two (nondegenerate_complexCliffordForm 2)
    (by simp)

/-- Concrete real instantiation (`p + q = 3`): the 4 distinct stabilizer classes on
`realCliffordForm p q`. -/
theorem stabilizer_four_groups_injective_realCliffordForm_three {p q : ℕ} (hpq : p + q = 3) :
    Function.Injective (![⊤, pPlusMinus (realCliffordForm p q), bPlusMinus (realCliffordForm p q),
      pGroup (realCliffordForm p q)] :
      Fin 4 → Subgroup (CliffordAlgebra (realCliffordForm p q))ˣ) :=
  stabilizer_four_groups_injective_of_finrank_eq_three (nondegenerate_realCliffordForm p q)
    (by simp [hpq])

/-- Concrete complex instantiation (`n = 3`): the 4 distinct stabilizer classes on
`complexCliffordForm 3`. -/
theorem stabilizer_four_groups_injective_complexCliffordForm_three :
    Function.Injective (![⊤, pPlusMinus (complexCliffordForm 3),
      bPlusMinus (complexCliffordForm 3), pGroup (complexCliffordForm 3)] :
      Fin 4 → Subgroup (CliffordAlgebra (complexCliffordForm 3))ˣ) :=
  stabilizer_four_groups_injective_of_finrank_eq_three (nondegenerate_complexCliffordForm 3)
    (by simp)

/-- Concrete real instantiation (`p + q = 4`): the 5 distinct stabilizer classes on
`realCliffordForm p q`. -/
theorem stabilizer_five_groups_injective_realCliffordForm_four {p q : ℕ} (hpq : p + q = 4) :
    Function.Injective (![⊤, pPlusMinus (realCliffordForm p q), qPlusMinus (realCliffordForm p q),
      aPlusMinus (realCliffordForm p q), bPlusMinus (realCliffordForm p q)] :
      Fin 5 → Subgroup (CliffordAlgebra (realCliffordForm p q))ˣ) :=
  stabilizer_five_groups_injective_of_finrank_eq_four (nondegenerate_realCliffordForm p q)
    (by simp [hpq])

/-- Concrete complex instantiation (`n = 4`): the 5 distinct stabilizer classes on
`complexCliffordForm 4`. -/
theorem stabilizer_five_groups_injective_complexCliffordForm_four :
    Function.Injective (![⊤, pPlusMinus (complexCliffordForm 4),
      qPlusMinus (complexCliffordForm 4), aPlusMinus (complexCliffordForm 4),
      bPlusMinus (complexCliffordForm 4)] :
      Fin 5 → Subgroup (CliffordAlgebra (complexCliffordForm 4))ˣ) :=
  stabilizer_five_groups_injective_of_finrank_eq_four (nondegenerate_complexCliffordForm 4)
    (by simp)

/-- Concrete real instantiation (`p + q = 5`): the 8 distinct stabilizer classes on
`realCliffordForm p q`. -/
theorem stabilizer_eight_groups_injective_realCliffordForm_five {p q : ℕ} (hpq : p + q = 5) :
    Function.Injective (![⊤, pPlusMinus (realCliffordForm p q), pGroup (realCliffordForm p q),
      qPlusMinus (realCliffordForm p q), qGroup (realCliffordForm p q),
      aPlusMinus (realCliffordForm p q), aGroup (realCliffordForm p q),
      bPlusMinus (realCliffordForm p q)] :
      Fin 8 → Subgroup (CliffordAlgebra (realCliffordForm p q))ˣ) :=
  stabilizer_eight_groups_injective_of_finrank_eq_five (nondegenerate_realCliffordForm p q)
    (by simp [hpq])

/-- Concrete complex instantiation (`n = 5`): the 8 distinct stabilizer classes on
`complexCliffordForm 5`. -/
theorem stabilizer_eight_groups_injective_complexCliffordForm_five :
    Function.Injective (![⊤, pPlusMinus (complexCliffordForm 5), pGroup (complexCliffordForm 5),
      qPlusMinus (complexCliffordForm 5), qGroup (complexCliffordForm 5),
      aPlusMinus (complexCliffordForm 5), aGroup (complexCliffordForm 5),
      bPlusMinus (complexCliffordForm 5)] :
      Fin 8 → Subgroup (CliffordAlgebra (complexCliffordForm 5))ˣ) :=
  stabilizer_eight_groups_injective_of_finrank_eq_five (nondegenerate_complexCliffordForm 5)
    (by simp)

/-- Concrete real instantiation (`p + q = 6`): the 6 distinct stabilizer classes on
`realCliffordForm p q`. -/
theorem stabilizer_six_groups_injective_realCliffordForm_six {p q : ℕ} (hpq : p + q = 6) :
    Function.Injective (![⊤, pPlusMinus (realCliffordForm p q),
      lipschitzGroup (realCliffordForm p q), qPlusMinus (realCliffordForm p q),
      aPlusMinus (realCliffordForm p q), bPlusMinus (realCliffordForm p q)] :
      Fin 6 → Subgroup (CliffordAlgebra (realCliffordForm p q))ˣ) :=
  stabilizer_six_groups_injective_of_finrank_eq_six (nondegenerate_realCliffordForm p q)
    (by simp [hpq])

/-- Concrete complex instantiation (`n = 6`): the 6 distinct stabilizer classes on
`complexCliffordForm 6`. -/
theorem stabilizer_six_groups_injective_complexCliffordForm_six :
    Function.Injective (![⊤, pPlusMinus (complexCliffordForm 6),
      lipschitzGroup (complexCliffordForm 6), qPlusMinus (complexCliffordForm 6),
      aPlusMinus (complexCliffordForm 6), bPlusMinus (complexCliffordForm 6)] :
      Fin 6 → Subgroup (CliffordAlgebra (complexCliffordForm 6))ˣ) :=
  stabilizer_six_groups_injective_of_finrank_eq_six (nondegenerate_complexCliffordForm 6)
    (by simp)

/-- Concrete real instantiation (`p + q = 6`): `Γ̌^2 = Q^±` on `realCliffordForm p q`. -/
theorem gammaCheck_gradeSubmodule_two_realCliffordForm_six {p q : ℕ} (hpq : p + q = 6) :
    gammaCheck (realCliffordForm p q) (gradeSubmodule (realCliffordForm p q) 2) =
      qPlusMinus (realCliffordForm p q) :=
  gammaCheck_gradeSubmodule_two_eq_qPlusMinus_of_finrank_eq_six
    (nondegenerate_realCliffordForm p q) (by simp [hpq])

/-- Concrete complex instantiation (`n = 6`): `Γ̌^2 = Q^±` on `complexCliffordForm 6`. -/
theorem gammaCheck_gradeSubmodule_two_complexCliffordForm_six :
    gammaCheck (complexCliffordForm 6) (gradeSubmodule (complexCliffordForm 6) 2) =
      qPlusMinus (complexCliffordForm 6) :=
  gammaCheck_gradeSubmodule_two_eq_qPlusMinus_of_finrank_eq_six
    (nondegenerate_complexCliffordForm 6) (by simp)

end ConcreteInstantiations

end Papers.arxiv_2205_06045
