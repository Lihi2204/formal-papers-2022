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

public import Papers.arxiv_2205_06045.GradeStabilizers
public import Papers.arxiv_2205_06045.NormStabilizers
public import Papers.arxiv_2205_06045.QuaternionChains

import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Grade Stabilizer Chains (n ≤ 6) and Full Classifications (n ≤ 4)

This module formalizes the first part of Section 7 (`\label{sectSmall}`, `L1166–1277`) of
`arXiv:2205.06045`, establishing the grade stabilizer chains and distinct group counts in
dimensions `n = 1, 2, 3, 4` (`\label{small1}`–`\label{small4}`), `n = 5`
(`\label{n5_1}`–`\label{n5_2}`), and `n = 6` (`\label{n=6gg'}`, `\label{n6_1}`–`\label{n6_2}`),
including the dimension-6 coincidence `Γ̌^2 = Q^±` proved via `scalarTrace`, together with the
full stabilizer classifications and pairwise distinctness in dimensions `n = 1, 2, 3, 4`. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06045.pPlusMinus_lt_top`, `qPlusMinus_lt_aPlusMinus`,
  `pGroup_eq_centerUnits_sup_pPlus_of_odd_finrank`: structural strictness and odd-dimension
  decomposition helpers.
* `Papers.arxiv_2205_06045.gradeStabilizer_chain_of_finrank_eq_one`,
  `gradeStabilizer_chain_of_finrank_eq_two`, `gradeStabilizer_chain_of_finrank_eq_three`,
  `gradeStabilizer_chain_of_finrank_eq_four`: Lemma 7.1 (`(\ref{small1})`–`(\ref{small4})`).
* `Papers.arxiv_2205_06045.gradeStabilizer_chain_of_finrank_eq_five`,
  `gradeStabilizer_four_groups_injective_of_finrank_eq_five`: Lemma 7.2
  (`(\ref{n5_1})`–`(\ref{n5_2})`).
* `Papers.arxiv_2205_06045.gammaCheck_gradeSubmodule_two_eq_qPlusMinus_of_finrank_eq_six`,
  `gradeStabilizer_chain_of_finrank_eq_six`,
  `gradeStabilizer_four_groups_injective_of_finrank_eq_six`: Lemma 7.3 (`\label{n=6gg'}`,
  `(\ref{n6_1})`–`(\ref{n6_2})`).
* `Papers.arxiv_2205_06045.stabilizer_classification_of_finrank_eq_one`,
  `stabilizer_classification_of_finrank_eq_two`,
  `stabilizer_classification_of_finrank_eq_three`,
  `stabilizer_four_groups_pairwise_ne_of_finrank_eq_three`,
  `stabilizer_four_groups_injective_of_finrank_eq_three`,
  `stabilizer_classification_of_finrank_eq_four`,
  `stabilizer_five_groups_pairwise_ne_of_finrank_eq_four`,
  `stabilizer_five_groups_injective_of_finrank_eq_four`: full small-dimension classifications
  (`L1239–1277`).

## Source correspondence

Corresponds to Section 7 (`\label{sectSmall}`, `L1166–1277`) in
`wileyNJD-Doc.tex`. At `L1263` (`n = 3`), the source displays
`P = Z^× C^{0×}` as a typographic shorthand for `Z^× C^{(0)×}` (`centerUnits Q ⊔ pPlus Q`),
verified here in `stabilizer_classification_of_finrank_eq_three` and discussed in
`Papers/arxiv_2205_06045/Errata.lean`.
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module TauCeti

section StructuralHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma isUnit_ι_of_ne_zero' {Q : QuadraticForm K V} {v : V} (hv : Q v ≠ 0) :
    IsUnit (ι Q v) :=
  ⟨⟨ι Q v, (Q v)⁻¹ • ι Q v,
    by rw [Algebra.mul_smul_comm, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
         inv_mul_cancel₀ hv, one_smul],
    by rw [Algebra.smul_mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
         inv_mul_cancel₀ hv, one_smul]⟩, rfl⟩

private lemma exists_scalar_quad_ne_zero' [CharZero K] {a b : K} (ha : a ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ a - t ^ 2 * b ≠ 0 := by
  by_cases h1 : a - 1 ^ 2 * b ≠ 0
  · exact ⟨1, one_ne_zero, h1⟩
  · push Not at h1
    refine ⟨2, two_ne_zero, fun h2 ↦ ha ?_⟩
    have hb0 : b = 0 := (mul_eq_zero.mp (show (3 : K) * b = 0 by
      linear_combination h1 - h2)).resolve_left (by norm_num)
    linear_combination h1 + hb0

private def commQuadUnit' {Q : QuadraticForm K V} {u w : CliffordAlgebra Q} {s₁ s₂ : K}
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

private lemma not_mem_pPlusMinus_of_even_add_odd' [Invertible (2 : K)] [CharZero K]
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

private lemma quatSubspace_eq_gradeSubmodule_of_unique_fin {Q : QuadraticForm K V}
    [Invertible (2 : K)] [FiniteDimensional K V] {k : ZMod 4} {m : ℕ}
    (hmk : (m : ZMod 4) = k) (hu : ∀ j ≤ finrank K V, (j : ZMod 4) = k → j = m) :
    quatSubspace Q k = gradeSubmodule Q m := by
  refine le_antisymm (fun x hx ↦ ?_) (hmk ▸ gradeSubmodule_le_quatSubspace Q m)
  rw [← sum_gradeProj_eq_self Q x]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  by_cases hjk : (j : ZMod 4) = k
  · rw [hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk]
    exact gradeProj_mem Q m x
  · have h1 : gradeProj Q j x ∈ quatSubspace Q (j : ZMod 4) :=
      gradeSubmodule_le_quatSubspace Q j (gradeProj_mem Q j x)
    have h2 : gradeProj Q j x ∈ quatSubspace Q k := by
      rw [mem_quatSubspace_iff, involute_gradeProj, ← gradeProj_involute, reverse_gradeProj,
        ← gradeProj_reverse, (mem_quatSubspace_iff.mp hx).1, (mem_quatSubspace_iff.mp hx).2,
        map_smul, map_smul]
      exact ⟨rfl, rfl⟩
    have hbot : gradeProj Q j x ∈ quatSubspace Q (j : ZMod 4) ⊓ quatSubspace Q k := ⟨h1, h2⟩
    rw [quatSubspace_inf_eq_bot Q hjk, Submodule.mem_bot] at hbot
    rw [hbot]
    exact Submodule.zero_mem _

private lemma quatSubspace_two_of_finrank_eq_four {Q : QuadraticForm K V} [Invertible (2 : K)]
    [FiniteDimensional K V] (hn : finrank K V = 4) :
    quatSubspace Q 2 = gradeSubmodule Q 2 :=
  quatSubspace_eq_gradeSubmodule_of_unique_fin rfl fun j hj hk ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · rfl
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)

private lemma quatSubspace_three_of_finrank_eq_six {Q : QuadraticForm K V} [Invertible (2 : K)]
    [FiniteDimensional K V] (hn : finrank K V = 6) :
    quatSubspace Q 3 = gradeSubmodule Q 3 :=
  quatSubspace_eq_gradeSubmodule_of_unique_fin rfl fun j hj hk ↦ by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · rfl
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)

/-- Over a characteristic-zero field, for a nondegenerate quadratic form in positive dimension,
`pPlusMinus Q` is a proper subgroup of `(CliffordAlgebra Q)ˣ`. -/
theorem pPlusMinus_lt_top [CharZero K] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : 1 ≤ finrank K V) : pPlusMinus Q < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  obtain ⟨b, _, haniso⟩ := hQ.exists_orthogonal_basis
  let i₀ : Fin (finrank K V) := ⟨0, hn⟩
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero' (K := K) (b := Q (b i₀)) one_ne_zero
  let S : (CliffordAlgebra Q)ˣ :=
    commQuadUnit' (u := 1) (w := ι Q (b i₀)) (s₁ := 1) (by simp) (ι_sq_scalar Q (b i₀))
      ((one_mul _).trans (mul_one _).symm) t (by simpa using hd)
  have hnot : S ∉ pPlusMinus Q := not_mem_pPlusMinus_of_even_add_odd'
    (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩))
    (Submodule.smul_mem _ t (ι_mem_evenOdd_one Q (b i₀)))
    (one_ne_zero' _) (by simpa [ht0] using (isUnit_ι_of_ne_zero' (haniso i₀)).ne_zero) rfl
  exact hnot (htop.symm ▸ Subgroup.mem_top S)

/-- Over a characteristic-zero field, for a nondegenerate quadratic form of dimension `3 ≤ n`,
`qPlusMinus Q` is a proper subgroup of `aPlusMinus Q`. -/
theorem qPlusMinus_lt_aPlusMinus [CharZero K] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : 3 ≤ finrank K V) : qPlusMinus Q < aPlusMinus Q := by
  refine lt_of_le_of_ne (qPlusMinus_le_aPlusMinus Q) fun hqa ↦ ?_
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
  let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
  let i₂ : Fin (finrank K V) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
  let u := ι Q (b i₀)
  let v := ι Q (b i₁) * ι Q (b i₂)
  have ha12 := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₂ i₁ h12.symm)
  have hu_sq : u * u = algebraMap K _ (Q (b i₀)) := ι_sq_scalar Q (b i₀)
  have hv_sq : v * v = algebraMap K _ (-(Q (b i₁) * Q (b i₂))) := by
    calc (ι Q (b i₁) * ι Q (b i₂)) * (ι Q (b i₁) * ι Q (b i₂))
        = ι Q (b i₁) * (ι Q (b i₂) * ι Q (b i₁)) * ι Q (b i₂) := by simp only [mul_assoc]
      _ = -(ι Q (b i₁) * ι Q (b i₁) * (ι Q (b i₂) * ι Q (b i₂))) := by
          rw [ha12]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = algebraMap K _ (-(Q (b i₁) * Q (b i₂))) := by
          rw [ι_sq_scalar, ι_sq_scalar, ← map_mul, map_neg]
  have huv_comm : u * v = v * u := by
    calc ι Q (b i₀) * (ι Q (b i₁) * ι Q (b i₂))
        = -(ι Q (b i₁) * (ι Q (b i₀) * ι Q (b i₂))) := by
          rw [← mul_assoc, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₀ i₁ h01),
            neg_mul, mul_assoc]
      _ = (ι Q (b i₁) * ι Q (b i₂)) * ι Q (b i₀) := by
          rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₀ i₂ h02),
            mul_neg, neg_neg, mul_assoc]
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero' (K := K)
    (b := -(Q (b i₁) * Q (b i₂))) (haniso i₀)
  let T := commQuadUnit' hu_sq hv_sq huv_comm t hd
  have hTa : T ∈ aPlusMinus Q := mem_aPlusMinus_iff.mpr (Submodule.mem_one.mpr
    ⟨Q (b i₀) - t ^ 2 * (-(Q (b i₁) * Q (b i₂))), by
      have hrev_u : reverse u = u := reverse_ι _
      have hrev_v : reverse v = -v := by
        dsimp only [v]; rw [reverse.map_mul, reverse_ι, reverse_ι, ha12]
      change algebraMap K _ _ = reverse (u + t • v) * (u + t • v)
      rw [map_add, hrev_u, map_smul, hrev_v, smul_neg, ← sub_eq_add_neg]
      simp only [sub_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, huv_comm,
        hu_sq, hv_sq, Algebra.algebraMap_eq_smul_one, smul_smul]; module⟩)
  have hTp : T ∉ pPlusMinus Q := not_mem_pPlusMinus_of_even_add_odd'
    (Submodule.smul_mem _ t (by
      simpa [v, show (0 : ZMod 2) = 1 + 1 from rfl] using evenOdd_mul_le Q 1 1
        (Submodule.mul_mem_mul (ι_mem_evenOdd_one Q _) (ι_mem_evenOdd_one Q _))))
    (ι_mem_evenOdd_one Q (b i₀))
    (by simpa [ht0] using ((isUnit_ι_of_ne_zero' (haniso i₁)).mul
      (isUnit_ι_of_ne_zero' (haniso i₂))).ne_zero)
    (isUnit_ι_of_ne_zero' (haniso i₀)).ne_zero (add_comm _ _)
  exact hTp (qPlusMinus_le_pPlusMinus Q (hqa.symm ▸ hTa))

/-- In odd dimension for a nondegenerate quadratic form, `pGroup Q = centerUnits Q ⊔ pPlus Q`. -/
theorem pGroup_eq_centerUnits_sup_pPlus_of_odd_finrank [Invertible (2 : K)]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate)
    (hodd : Odd (finrank K V)) :
    pGroup Q = centerUnits Q ⊔ pPlus Q := by
  refine le_antisymm ?_ (sup_le (pGroup_def Q ▸ le_sup_left)
    ((pPlus_le_pPlusMinus Q).trans (pPlusMinus_le_pGroup Q)))
  rw [pGroup_def]
  refine sup_le le_sup_left fun T hT ↦ ?_
  rcases mem_pPlusMinus_iff.mp hT with h0 | h1
  · exact Subgroup.mem_sup_right (mem_pPlus_iff.mpr h0)
  · obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
    have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
      QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
    let ωu : (CliffordAlgebra Q)ˣ :=
      (isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit).unit
    have hωc : ωu ∈ centerUnits Q := mem_centerUnits_iff.mpr
      (basis_univ_mem_center_of_odd_card hb (by simpa using hodd))
    have hω_odd : (ωu : CliffordAlgebra Q) ∈ evenOdd Q 1 := by
      have hmod : (finrank K V : ZMod 2) = 1 := by
        rw [← ZMod.natCast_mod _ 2, Nat.odd_iff.mp hodd, Nat.cast_one]
      simpa [ωu] using hmod ▸ gradeSubmodule_le_evenOdd Q (finrank K V)
        (by simpa using basis_mem_gradeSubmodule Q b Finset.univ)
    have hprod_even : ωu * T ∈ pPlus Q := by
      rw [mem_pPlus_iff, Units.val_mul, show (0 : ZMod 2) = 1 + 1 from rfl]
      exact evenOdd_mul_le Q 1 1 (Submodule.mul_mem_mul hω_odd h1)
    have hT_eq : T = ωu⁻¹ * (ωu * T) := (inv_mul_cancel_left ωu T).symm
    rw [hT_eq]
    exact Subgroup.mul_mem_sup ((centerUnits Q).inv_mem hωc) hprod_even

private lemma fin_injective_of_lt {α : Type*} {n : ℕ} (f : Fin n → α)
    (h : ∀ i j : ℕ, ∀ (hi : i < n) (hj : j < n), i < j → f ⟨i, hi⟩ ≠ f ⟨j, hj⟩) :
    Function.Injective f := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (h i j hi hj hlt)
  · rfl
  · exact absurd hij.symm (h j i hj hi hgt)

private lemma fin2_injective_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective ![a, b] :=
  fin_injective_of_lt _ fun i j hi hj hij ↦ by
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; exact hab

private lemma fin4_injective_of_ne {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] :=
  fin_injective_of_lt _ fun i j hi hj hij ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · exact hab
    · exact hac
    · exact had
    · omega
    · exact hbc
    · exact hbd
    · omega
    · omega
    · exact hcd

private lemma fin5_injective_of_ne {α : Type*} {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : Function.Injective ![a, b, c, d, e] :=
  fin_injective_of_lt _ fun i j hi hj hij ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    · exact hab
    · exact hac
    · exact had
    · exact hae
    · omega
    · exact hbc
    · exact hbd
    · exact hbe
    · omega
    · omega
    · exact hcd
    · exact hce
    · omega
    · omega
    · omega
    · exact hde

end StructuralHelpers

/-! ### Lemma 7.1: Grade stabilizer chains for `n = 1, 2, 3, 4` -/

section Lemma71

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Grade stabilizer chain in dimension `1`:
`Γ̌^0 = Γ̌^1 = P^± = A_± = Q^± < Γ^0 = Γ^1 = Q = Q' = ⊤`. -/
theorem gradeStabilizer_chain_of_finrank_eq_one (hQ : Q.Nondegenerate) (hn : finrank K V = 1) :
    gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = pPlusMinus Q ∧
      aPlusMinus Q = pPlusMinus Q ∧
      qPlusMinus Q = pPlusMinus Q ∧
      pPlusMinus Q < ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 1) = ⊤ ∧
      qGroup Q = ⊤ ∧
      qPrime Q hQ = ⊤ := by
  obtain ⟨_, _, hq_lt, _, _, _, hqg_top, hqp_top⟩ := quatStabilizer_chain_of_finrank_eq_one hQ hn
  have hqp : qPlusMinus Q = pPlusMinus Q :=
    qPlusMinus_eq_pPlusMinus_of_finrank_le_three (by omega)
  have hodd : Odd (finrank K V) := hn ▸ by decide
  refine ⟨gammaCheck_gradeSubmodule_zero Q, ?_, aPlusMinus_eq_pPlusMinus_of_finrank_le_two hQ
      (by omega), hqp, hqp ▸ hq_lt, gammaAdj_gradeSubmodule_zero Q, ?_, hqg_top, hqp_top⟩
  · rw [gammaCheck_gradeSubmodule_one_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega),
      hqp]
  · simpa [hn] using gammaAdj_gradeSubmodule_top_of_odd hQ hodd

/-- Grade stabilizer chain in dimension `2`:
`Γ̌^0 = Γ̌^1 = Γ^1 = Γ^2 = P^± = A_± = Q^± = Q = Q' < Γ̌^2 = Γ^0 = ⊤`. -/
theorem gradeStabilizer_chain_of_finrank_eq_two (hQ : Q.Nondegenerate) (hn : finrank K V = 2) :
    gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = pPlusMinus Q ∧
      aPlusMinus Q = pPlusMinus Q ∧
      qPlusMinus Q = pPlusMinus Q ∧
      qGroup Q = pPlusMinus Q ∧
      qPrime Q hQ = pPlusMinus Q ∧
      pPlusMinus Q < ⊤ ∧
      gammaCheck Q (gradeSubmodule Q 2) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤ := by
  obtain ⟨_, _, _, _, hqg, hqpr, hq_lt, _, _, _, _⟩ :=
    quatStabilizer_chain_of_finrank_eq_two hQ hn
  have hqp : qPlusMinus Q = pPlusMinus Q :=
    qPlusMinus_eq_pPlusMinus_of_finrank_le_three (by omega)
  have heven : Even (finrank K V) := hn ▸ by decide
  have hg1c : gammaCheck Q (gradeSubmodule Q 1) = pPlusMinus Q := by
    rw [gammaCheck_gradeSubmodule_one_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega),
      hqp]
  have hg1a : gammaAdj Q (gradeSubmodule Q 1) = pPlusMinus Q := by
    rw [gammaAdj_gradeSubmodule_one_eq_qGroup_of_finrank_le_five hQ (by omega) (by omega),
      hqg, hqp]
  exact ⟨gammaCheck_gradeSubmodule_zero Q, hg1c, hg1a,
    by simpa [hn] using gammaAdj_gradeSubmodule_top_of_even hQ heven,
    aPlusMinus_eq_pPlusMinus_of_finrank_le_two hQ (by omega), hqp, hqg.trans hqp, hqpr.trans hqp,
    hqp ▸ hq_lt, by simpa [hn] using gammaCheck_gradeSubmodule_top_of_even hQ heven,
    gammaAdj_gradeSubmodule_zero Q⟩

/-- Grade stabilizer chain in dimension `3`:
`Γ̌^0 = Γ̌^1 = Γ̌^2 = Γ̌^3 = Q^± = P^± < Γ^1 = Γ^2 = Q = Q' < Γ^0 = Γ^3 = ⊤`. -/
theorem gradeStabilizer_chain_of_finrank_eq_three (hQ : Q.Nondegenerate) (hn : finrank K V = 3) :
    gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 2) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 3) = pPlusMinus Q ∧
      qPlusMinus Q = pPlusMinus Q ∧
      pPlusMinus Q < qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = qGroup Q ∧
      qPrime Q hQ = qGroup Q ∧
      qGroup Q < ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 3) = ⊤ := by
  obtain ⟨_, hqp_lt, _, _, hqpr, hqg_lt, _, _⟩ := quatStabilizer_chain_of_finrank_eq_three hQ hn
  have hqp : qPlusMinus Q = pPlusMinus Q :=
    qPlusMinus_eq_pPlusMinus_of_finrank_le_three (by omega)
  have hodd : Odd (finrank K V) := hn ▸ by decide
  have hc1 : gammaCheck Q (gradeSubmodule Q 1) = pPlusMinus Q := by
    rw [gammaCheck_gradeSubmodule_one_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega),
      hqp]
  have hc2 : gammaCheck Q (gradeSubmodule Q 2) = pPlusMinus Q := by
    have hsub := gammaCheck_gradeSubmodule_sub hQ (k := 1) (by omega) (by omega)
    rw [hn] at hsub
    exact hsub.symm.trans hc1
  have ha1 : gammaAdj Q (gradeSubmodule Q 1) = qGroup Q :=
    gammaAdj_gradeSubmodule_one_eq_qGroup_of_finrank_le_five hQ (by omega) (by omega)
  have ha2 : gammaAdj Q (gradeSubmodule Q 2) = qGroup Q := by
    have hsub := gammaAdj_gradeSubmodule_sub hQ (k := 1) (by omega) (by omega)
    rw [hn] at hsub
    exact hsub.symm.trans ha1
  exact ⟨gammaCheck_gradeSubmodule_zero Q, hc1, hc2,
    by simpa [hn] using gammaCheck_gradeSubmodule_top_of_odd hQ hodd, hqp, hqp ▸ hqp_lt,
    ha1, ha2, hqpr, hqg_lt, gammaAdj_gradeSubmodule_zero Q,
    by simpa [hn] using gammaAdj_gradeSubmodule_top_of_odd hQ hodd⟩

/-- Grade stabilizer chain in dimension `4`:
`Γ̌^1 = Γ̌^3 = Γ^1 = Γ^3 = Q^± = Q < Γ̌^0 = Γ̌^2 = Γ^2 = Γ^4 = Q' = P^± < Γ^0 = Γ̌^4 = ⊤`. -/
theorem gradeStabilizer_chain_of_finrank_eq_four (hQ : Q.Nondegenerate) (hn : finrank K V = 4) :
    gammaCheck Q (gradeSubmodule Q 1) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      qGroup Q = qPlusMinus Q ∧
      qPlusMinus Q < pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 2) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 4) = pPlusMinus Q ∧
      qPrime Q hQ = pPlusMinus Q ∧
      pPlusMinus Q < ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaCheck Q (gradeSubmodule Q 4) = ⊤ := by
  obtain ⟨_, _, _, _, hqg, hq_lt, _, hc_q2, _, ha_q2, hqpr_lt⟩ :=
    quatStabilizer_chain_of_four_le_and_mod_four_eq_zero hQ (by omega) (by rw [hn]; rfl)
  have hqpr : qPrime Q hQ = pPlusMinus Q := qPrime_eq_pPlusMinus_of_finrank_eq_four hQ hn
  have hq2 : quatSubspace Q 2 = gradeSubmodule Q 2 := quatSubspace_two_of_finrank_eq_four hn
  have heven : Even (finrank K V) := hn ▸ by decide
  have hc1 : gammaCheck Q (gradeSubmodule Q 1) = qPlusMinus Q :=
    gammaCheck_gradeSubmodule_one_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega)
  have hc3 : gammaCheck Q (gradeSubmodule Q 3) = qPlusMinus Q := by
    have hsub := gammaCheck_gradeSubmodule_sub hQ (k := 1) (by omega) (by omega)
    rw [hn] at hsub
    exact hsub.symm.trans hc1
  have ha1 : gammaAdj Q (gradeSubmodule Q 1) = qPlusMinus Q := by
    rw [gammaAdj_gradeSubmodule_one_eq_qGroup_of_finrank_le_five hQ (by omega) (by omega), hqg]
  have ha3 : gammaAdj Q (gradeSubmodule Q 3) = qPlusMinus Q := by
    have hsub := gammaAdj_gradeSubmodule_sub hQ (k := 1) (by omega) (by omega)
    rw [hn] at hsub
    exact hsub.symm.trans ha1
  exact ⟨hc1, hc3, ha1, ha3, hqg, hqpr ▸ hq_lt, gammaCheck_gradeSubmodule_zero Q,
    by rw [← hq2, hc_q2, hqpr], by rw [← hq2, ha_q2, hqpr],
    by simpa [hn] using gammaAdj_gradeSubmodule_top_of_even hQ heven, hqpr, hqpr ▸ hqpr_lt,
    gammaAdj_gradeSubmodule_zero Q,
    by simpa [hn] using gammaCheck_gradeSubmodule_top_of_even hQ heven⟩

end Lemma71

/-! ### Lemma 7.2: Grade stabilizer chains and four distinct groups in dimension `5` -/

section Lemma72

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Grade stabilizer chain in dimension `5`:
`Γ̌^1 = Γ̌^2 = Γ̌^3 = Γ̌^4 = Q^± < P^± < ⊤` and `Q^± < Γ^1 = Γ^2 = Γ^3 = Γ^4 = Q = Q' < ⊤`,
`Γ̌^0 = Γ̌^5 = P^±`, `Γ^0 = Γ^5 = ⊤`, and `P^± ≠ Q`. -/
theorem gradeStabilizer_chain_of_finrank_eq_five (hQ : Q.Nondegenerate) (hn : finrank K V = 5) :
    gammaCheck Q (gradeSubmodule Q 1) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 2) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 4) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 3) = qGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 4) = qGroup Q ∧
      qPrime Q hQ = qGroup Q ∧
      gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 5) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 5) = ⊤ ∧
      qPlusMinus Q < pPlusMinus Q ∧ pPlusMinus Q < ⊤ ∧
      qPlusMinus Q < qGroup Q ∧ qGroup Q < ⊤ ∧ pPlusMinus Q ≠ qGroup Q := by
  have hodd : Odd (finrank K V) := hn ▸ by decide
  have hc1 : gammaCheck Q (gradeSubmodule Q 1) = qPlusMinus Q :=
    gammaCheck_gradeSubmodule_one_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega)
  have hck {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
      gammaCheck Q (gradeSubmodule Q k) = qPlusMinus Q :=
    le_antisymm
      (gammaCheck_gradeSubmodule_le_qPlusMinus_of_mod_four_ne_zero hQ hk1 (by omega)
        (by rw [hn]; decide))
      (hc1 ▸ gammaCheck_gradeSubmodule_one_le hQ (by omega) k)
  have hak {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
      gammaAdj Q (gradeSubmodule Q k) = qGroup Q := by
    rw [gammaAdj_gradeSubmodule_eq_centerUnits_sup_gammaCheck hQ hk1 (by omega), hck hk1 hk4,
      qGroup_eq_centerUnits_sup_qPlusMinus hQ]
  obtain ⟨_, hqq_lt, _, hqq', hqg_top⟩ := quatStabilizer_chain_of_four_le_and_mod_four_odd hQ
    (by omega) (Or.inl (by rw [hn]; decide))
  have hqp_lt : qPlusMinus Q < pPlusMinus Q := lt_of_le_of_ne
    (qPlusMinus_le_pPlusMinus Q) (qPlusMinus_ne_pPlusMinus_of_four_le hQ (by omega))
  have hp_ne_q : pPlusMinus Q ≠ qGroup Q := fun heq ↦ by
    have hinf : pPlusMinus Q ⊓ qGroup Q ≤ qPlusMinus Q := fun T ⟨hp, hq⟩ ↦ by
      have ha := (mem_qGroup_iff.mp hq).2
      have hcent := mem_aGroup_iff.mp ha
      rw [← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ hodd] at hcent
      obtain ⟨a, ha0, c, hc5, hsum⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hcent)
      have hev : reverse T.val * T.val ∈ evenOdd Q 0 := by
        rw [← involute_eq_self_iff, map_mul, ← star_def', star_def]
        rcases mem_pPlusMinus_iff_involute.mp hp with hpos | hneg
        · rw [hpos]
        · rw [hneg, map_neg, neg_mul_neg]
      have hmod1 : (finrank K V : ZMod 2) = 1 := by
        rw [← ZMod.natCast_mod _ 2, Nat.odd_iff.mp hodd, Nat.cast_one]
      have hc_bot : c ∈ evenOdd Q 0 ⊓ evenOdd Q 1 :=
        ⟨by rw [eq_sub_of_add_eq' hsum]
            exact Submodule.sub_mem _ hev (gradeSubmodule_le_evenOdd Q 0 ha0),
          hmod1 ▸ gradeSubmodule_le_evenOdd Q (finrank K V) hc5⟩
      rw [(evenOdd_isCompl Q).inf_eq_bot, Submodule.mem_bot] at hc_bot
      have ha_one : reverse T.val * T.val ∈ (1 : Submodule K (CliffordAlgebra Q)) := by
        rw [← hsum, hc_bot, add_zero, ← gradeSubmodule_zero Q]
        exact ha0
      exact mem_qPlusMinus_iff.mpr ⟨hp, mem_aPlusMinus_iff.mpr ha_one⟩
    have hle : pPlusMinus Q ≤ qPlusMinus Q := by
      simpa [heq] using hinf
    exact not_le_of_gt hqp_lt hle
  exact ⟨hc1, hck (by omega) (by omega), hck (by omega) (by omega), hck (by omega) (by omega),
    hak (by omega) (by omega), hak (by omega) (by omega), hak (by omega) (by omega),
    hak (by omega) (by omega), hqq'.symm, gammaCheck_gradeSubmodule_zero Q,
    by simpa [hn] using gammaCheck_gradeSubmodule_top_of_odd hQ hodd,
    gammaAdj_gradeSubmodule_zero Q,
    by simpa [hn] using gammaAdj_gradeSubmodule_top_of_odd hQ hodd,
    hqp_lt, pPlusMinus_lt_top hQ (by omega), hqq_lt, hqg_top, hp_ne_q⟩

/-- In dimension `5`, the four groups `Q^±`, `P^±`, `Q`, and `⊤` are pairwise distinct. -/
theorem gradeStabilizer_four_groups_injective_of_finrank_eq_five (hQ : Q.Nondegenerate)
    (hn : finrank K V = 5) :
    Function.Injective
      (![qPlusMinus Q, pPlusMinus Q, qGroup Q, ⊤] : Fin 4 → Subgroup (CliffordAlgebra Q)ˣ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hqp, hp_top, hqq, hq_top, hpq⟩ :=
    gradeStabilizer_chain_of_finrank_eq_five hQ hn
  have hq_ne_top : qPlusMinus Q ≠ ⊤ := (lt_trans hqp hp_top).ne
  exact fin4_injective_of_ne hqp.ne hqq.ne hq_ne_top hpq hp_top.ne hq_top.ne

end Lemma72

/-! ### Lemma 7.3: Grade stabilizer chains and four distinct groups in dimension `6` -/

section Lemma73

private lemma scalarTrace_eq_zero_of_mem_gradeSubmodule_pos {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Invertible (2 : K)] {Q : QuadraticForm K V} {k : ℕ}
    (hk : k ≠ 0) {x : CliffordAlgebra Q} (hx : x ∈ gradeSubmodule Q k) :
    scalarTrace Q x = 0 := by
  apply algebraMap_injective Q
  rw [map_zero, ← gradeProj_zero Q x]
  exact gradeProj_eq_zero_of_mem hk.symm hx

/-- In dimension `6` for a nondegenerate form, `Γ̌^2 = Q^±`. -/
theorem gammaCheck_gradeSubmodule_two_eq_qPlusMinus_of_finrank_eq_six {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (hn : finrank K V = 6) :
    gammaCheck Q (gradeSubmodule Q 2) = qPlusMinus Q := by
  refine le_antisymm
    (gammaCheck_gradeSubmodule_le_qPlusMinus_of_mod_four_ne_zero hQ (k := 2) (by omega)
      (by omega) (by rw [hn]; decide))
    fun T hT ↦ mem_gammaCheck_iff.mpr fun U₂ hU₂ ↦ ?_
  have hTp : T ∈ pPlusMinus Q := qPlusMinus_le_pPlusMinus Q hT
  have hTq2 : T ∈ gammaCheck Q (quatSubspace Q 2) := qPlusMinus_le_gammaCheck_quatSubspace Q 2 hT
  have hTU₂_q2 : twistedAd Q T U₂ ∈ quatSubspace Q 2 :=
    mem_gammaCheck_iff.mp hTq2 U₂ (gradeSubmodule_le_quatSubspace Q 2 hU₂)
  have hproj_zero {j : ℕ} (hjk : (j : ZMod 4) ≠ 2) :
      gradeProj Q j (twistedAd Q T U₂) = 0 := by
    have h1 : gradeProj Q j (twistedAd Q T U₂) ∈ quatSubspace Q (j : ZMod 4) :=
      gradeSubmodule_le_quatSubspace Q j (gradeProj_mem Q j _)
    have h2 : gradeProj Q j (twistedAd Q T U₂) ∈ quatSubspace Q 2 := by
      rw [mem_quatSubspace_iff, involute_gradeProj, ← gradeProj_involute, reverse_gradeProj,
        ← gradeProj_reverse, (mem_quatSubspace_iff.mp hTU₂_q2).1,
        (mem_quatSubspace_iff.mp hTU₂_q2).2, map_smul, map_smul]
      exact ⟨rfl, rfl⟩
    have hbot : gradeProj Q j (twistedAd Q T U₂) ∈
        quatSubspace Q (j : ZMod 4) ⊓ quatSubspace Q 2 :=
      ⟨h1, h2⟩
    rwa [quatSubspace_inf_eq_bot Q hjk, Submodule.mem_bot] at hbot
  have hdecomp : twistedAd Q T U₂ =
      gradeProj Q 2 (twistedAd Q T U₂) + gradeProj Q 6 (twistedAd Q T U₂) := by
    have hsum := (sum_gradeProj_eq_self Q (twistedAd Q T U₂)).symm
    rw [hn] at hsum
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hproj_zero (j := 0) (by decide), hproj_zero (j := 1) (by decide),
      hproj_zero (j := 3) (by decide), hproj_zero (j := 4) (by decide),
      hproj_zero (j := 5) (by decide), add_zero] using hsum
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hω_span : gradeSubmodule Q 6 = K ∙ ω := by
    rw [← hn, gradeSubmodule_eq_span_basis Q b (finrank K V)]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨s, hs⟩, h⟩ ↦ h ▸ congrArg (basis Q b)
      (Finset.eq_univ_of_card s (by simpa using hs)), fun h ↦ ⟨⟨Finset.univ, by simp⟩, h.symm⟩⟩
  have hω_unit : IsUnit ω := isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit
  let ωU : (CliffordAlgebra Q)ˣ := hω_unit.unit
  have hωU_val : (ωU : CliffordAlgebra Q) = ω := hω_unit.unit_spec
  obtain ⟨s, hs0, hω_sq⟩ : ∃ s : K, s ≠ 0 ∧ ω * ω = algebraMap K _ s := by
    have hsq := basis_mul_basis hb Finset.univ Finset.univ
    rw [symmDiff_self, Finset.bot_eq_empty, basis_empty, ← Algebra.algebraMap_eq_smul_one] at hsq
    exact ⟨_, fun h0 ↦ (hω_unit.mul hω_unit).ne_zero (by rw [hsq, h0, map_zero]), hsq⟩
  have hω_inv : ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = s⁻¹ • ω :=
    (Units.mul_right_inj ωU).mp (by
      change (ωU : CliffordAlgebra Q) * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        (ωU : CliffordAlgebra Q) * (s⁻¹ • ω)
      rw [Units.mul_inv, hωU_val, Algebra.mul_smul_comm, hω_sq, Algebra.algebraMap_eq_smul_one,
        smul_smul, inv_mul_cancel₀ hs0, one_smul])
  have hω_ι (v : V) : ω * ι Q v = -(ι Q v * ω) := by
    let g := (LinearMap.mulLeft K ω + LinearMap.mulRight K ω) ∘ₗ ι Q
    refine eq_neg_of_add_eq_zero_left
      (LinearMap.congr_fun (f := g) (g := 0) (b.ext fun i ↦ ?_) v)
    change ω * ι Q (b i) + ι Q (b i) * ω = 0
    have hcard : Odd ((Finset.univ : Finset (Fin (finrank K V))).card - 1) := by
      rw [Finset.card_fin, hn]; decide
    rw [basis_mul_ι_of_mem hb (Finset.mem_univ i), hcard.neg_one_pow, neg_one_smul,
      neg_add_cancel]
  have hX_ω (X : CliffordAlgebra Q) : X * ω = ω * involute X := by
    induction X using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
    | ι v => rw [involute_ι, mul_neg, hω_ι v, neg_neg]
    | mul a c ha hc => rw [mul_assoc, hc, ← mul_assoc, ha, map_mul, mul_assoc]
    | add a c ha hc => rw [add_mul, map_add, mul_add, ha, hc]
  have h6_mem : gradeProj Q 6 (twistedAd Q T U₂) ∈ K ∙ ω :=
    hω_span ▸ gradeProj_mem Q 6 (twistedAd Q T U₂)
  obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp h6_mem
  let V₂ := gradeProj Q 2 (twistedAd Q T U₂)
  have hV₂_mem : V₂ ∈ gradeSubmodule Q 2 := gradeProj_mem Q 2 _
  have hV₂_eq : twistedAd Q T U₂ = V₂ + c • ω := by
    rw [hdecomp, hc_eq]
  have htr_mul_grade2 {x : CliffordAlgebra Q} (hx : x ∈ gradeSubmodule Q 2) :
      scalarTrace Q (((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x) = 0 := by
    rw [hω_inv, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
    have hmul : ω * x ∈ gradeSubmodule Q 4 := by
      simpa [ω, Fintype.card_fin, hn] using basis_univ_mul_mem_gradeSubmodule_sub Q hb hx
    rw [scalarTrace_eq_zero_of_mem_gradeSubmodule_pos (by decide) hmul, mul_zero]
  have htr_lhs : scalarTrace Q
      (((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * twistedAd Q T U₂) = c := by
    rw [hV₂_eq, mul_add, Algebra.mul_smul_comm, ← hωU_val, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_add, map_smul, htr_mul_grade2 hV₂_mem, zero_add, scalarTrace_one,
      smul_eq_mul, mul_one]
  have htr_rhs : scalarTrace Q
      (((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * twistedAd Q T U₂) = 0 := by
    rcases mem_pPlusMinus_iff_involute.mp hTp with hTe | hTo
    · have hTi : involute T⁻¹.val = T⁻¹.val := by
        calc involute T⁻¹.val = (involute T⁻¹.val * involute T.val) * T⁻¹.val := by
              rw [hTe, mul_assoc, Units.mul_inv, mul_one]
          _ = T⁻¹.val := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
      have hcomm : T⁻¹.val * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
          ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * T⁻¹.val := by
        rw [hω_inv, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hX_ω T⁻¹.val, hTi]
      have heq : ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * twistedAd Q T U₂ =
          (((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (T.val * U₂)) * T⁻¹.val := by
        rw [twistedAd_apply, hTe,
          mul_assoc ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)]
      rw [heq, scalarTrace_mul_comm, ← mul_assoc, hcomm, mul_assoc, ← mul_assoc T⁻¹.val,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact htr_mul_grade2 hU₂
    · have hTi : involute T⁻¹.val = -T⁻¹.val := by
        calc involute T⁻¹.val = -(involute T⁻¹.val * involute T.val) * T⁻¹.val := by
              rw [hTo, mul_neg, neg_neg, mul_assoc, Units.mul_inv, mul_one]
          _ = -T⁻¹.val := by rw [← map_mul, Units.inv_mul, map_one, neg_one_mul]
      have hcomm : T⁻¹.val * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
          -(((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * T⁻¹.val) := by
        rw [hω_inv, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hX_ω T⁻¹.val, hTi, mul_neg,
          smul_neg]
      have heq : ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * twistedAd Q T U₂ =
          -((((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (T.val * U₂)) * T⁻¹.val) := by
        rw [twistedAd_apply, hTo, neg_mul, neg_mul, mul_neg,
          mul_assoc ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)]
      rw [heq, map_neg, scalarTrace_mul_comm, ← mul_assoc, hcomm, neg_mul, map_neg, neg_neg,
        mul_assoc, ← mul_assoc T⁻¹.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact htr_mul_grade2 hU₂
  have hc0 : c = 0 := htr_lhs.symm.trans htr_rhs
  rw [hV₂_eq, hc0, zero_smul, add_zero]
  exact hV₂_mem

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Grade stabilizer chain in dimension `6`:
`Γ^1 = Γ^5 = Γ̌^1 = Γ̌^5 = Γ^± < Γ^2 = Γ^3 = Γ^4 = Γ̌^2 = Γ̌^3 = Γ̌^4 = Q = Q^±`
`< Γ̌^0 = Γ^6 = P^± < Γ^0 = Γ̌^6 = ⊤`. -/
theorem gradeStabilizer_chain_of_finrank_eq_six (hQ : Q.Nondegenerate) (hn : finrank K V = 6) :
    gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaCheck Q (gradeSubmodule Q 6) = ⊤ ∧
      gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 6) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = lipschitzGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 5) = lipschitzGroup Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = lipschitzGroup Q ∧
      gammaCheck Q (gradeSubmodule Q 5) = lipschitzGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 4) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 2) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 4) = qPlusMinus Q ∧
      qGroup Q = qPlusMinus Q ∧
      lipschitzGroup Q < qPlusMinus Q ∧ qPlusMinus Q < pPlusMinus Q ∧ pPlusMinus Q < ⊤ := by
  have heven : Even (finrank K V) := hn ▸ by decide
  obtain ⟨_, _, hq_eq, _, _⟩ :=
    quatStabilizer_chain_of_four_le_and_mod_four_eq_two hQ (by omega) (by rw [hn]; decide)
  have hc1 : gammaCheck Q (gradeSubmodule Q 1) = lipschitzGroup Q :=
    (lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ (by omega)).symm
  have hc5 : gammaCheck Q (gradeSubmodule Q 5) = lipschitzGroup Q := by
    have hsub := gammaCheck_gradeSubmodule_sub hQ (k := 1) (by omega) (by omega)
    rw [hn] at hsub
    exact hsub.symm.trans hc1
  have ha1 : gammaAdj Q (gradeSubmodule Q 1) = lipschitzGroup Q :=
    (gammaCheck_gradeSubmodule_eq_gammaAdj_of_even hQ heven (by omega) (by omega)).symm.trans hc1
  have ha5 : gammaAdj Q (gradeSubmodule Q 5) = lipschitzGroup Q :=
    (gammaCheck_gradeSubmodule_eq_gammaAdj_of_even hQ heven (by omega) (by omega)).symm.trans hc5
  have hc2 : gammaCheck Q (gradeSubmodule Q 2) = qPlusMinus Q :=
    gammaCheck_gradeSubmodule_two_eq_qPlusMinus_of_finrank_eq_six hQ hn
  have hc4 : gammaCheck Q (gradeSubmodule Q 4) = qPlusMinus Q := by
    have hsub := gammaCheck_gradeSubmodule_sub hQ (k := 2) (by omega) (by omega)
    rw [hn] at hsub
    exact hsub.symm.trans hc2
  have ha2 : gammaAdj Q (gradeSubmodule Q 2) = qPlusMinus Q :=
    (gammaCheck_gradeSubmodule_eq_gammaAdj_of_even hQ heven (by omega) (by omega)).symm.trans hc2
  have ha4 : gammaAdj Q (gradeSubmodule Q 4) = qPlusMinus Q :=
    (gammaCheck_gradeSubmodule_eq_gammaAdj_of_even hQ heven (by omega) (by omega)).symm.trans hc4
  have hc3 : gammaCheck Q (gradeSubmodule Q 3) = qPlusMinus Q := by
    rw [← quatSubspace_three_of_finrank_eq_six hn]
    exact gammaCheck_quatSubspace_three_of_three_le hQ (by omega)
  have ha3 : gammaAdj Q (gradeSubmodule Q 3) = qPlusMinus Q :=
    (gammaCheck_gradeSubmodule_eq_gammaAdj_of_even hQ heven (by omega) (by omega)).symm.trans hc3
  have hl_lt : lipschitzGroup Q < qPlusMinus Q :=
    lipschitzGroup_lt_qPlusMinus_of_six_le hQ (by omega)
  have hqp_lt : qPlusMinus Q < pPlusMinus Q := lt_of_le_of_ne
    (qPlusMinus_le_pPlusMinus Q) (qPlusMinus_ne_pPlusMinus_of_four_le hQ (by omega))
  exact ⟨gammaAdj_gradeSubmodule_zero Q,
    by simpa [hn] using gammaCheck_gradeSubmodule_top_of_even hQ heven,
    gammaCheck_gradeSubmodule_zero Q,
    by simpa [hn] using gammaAdj_gradeSubmodule_top_of_even hQ heven,
    ha1, ha5, hc1, hc5, ha2, ha3, ha4, hc2, hc3, hc4, hq_eq,
    hl_lt, hqp_lt, pPlusMinus_lt_top hQ (by omega)⟩

/-- In dimension `6`, the four groups `Γ^±`, `Q^±`, `P^±`, and `⊤` are pairwise distinct. -/
theorem gradeStabilizer_four_groups_injective_of_finrank_eq_six (hQ : Q.Nondegenerate)
    (hn : finrank K V = 6) :
    Function.Injective (![lipschitzGroup Q, qPlusMinus Q, pPlusMinus Q, ⊤] :
      Fin 4 → Subgroup (CliffordAlgebra Q)ˣ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, h23, h34⟩ :=
    gradeStabilizer_chain_of_finrank_eq_six hQ hn
  have h13 : lipschitzGroup Q < pPlusMinus Q := lt_trans h12 h23
  have h14 : lipschitzGroup Q < ⊤ := lt_trans h13 h34
  have h24 : qPlusMinus Q < ⊤ := lt_trans h23 h34
  exact fin4_injective_of_ne h12.ne h13.ne h14.ne h23.ne h24.ne h34.ne

end Lemma73

/-! ### Full small-dimension stabilizer classifications (`n = 1, 2, 3, 4`) -/

section ClassificationsOneToFour

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Full stabilizer group classification in dimension `1`: all stabilizers split into the two
distinct equality classes `⊤` and `pPlusMinus Q`, with `pPlusMinus Q < ⊤`. -/
theorem stabilizer_classification_of_finrank_eq_one (hQ : Q.Nondegenerate)
    (hn : finrank K V = 1) :
    (gammaAdj Q (quatSubspace Q 0) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 1) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 1) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = ⊤ ∧
      gammaAdj Q (gradePair Q 0 1) = ⊤ ∧
      gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = ⊤ ∧
      gammaCheck Q (gradePair Q 0 1) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = ⊤ ∧
      gammaAdj Q (evenOdd Q 0) = ⊤ ∧
      gammaAdj Q (evenOdd Q 1) = ⊤ ∧
      pGroup Q = ⊤ ∧ aGroup Q = ⊤ ∧ bGroup Q = ⊤ ∧ bPlusMinus Q = ⊤ ∧
      qGroup Q = ⊤ ∧ qPrime Q hQ = ⊤) ∧
    (gammaCheck Q (quatSubspace Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 1) = pPlusMinus Q ∧
      lipschitzGroup Q = pPlusMinus Q ∧
      aPlusMinus Q = pPlusMinus Q ∧
      qPlusMinus Q = pPlusMinus Q) ∧
    pPlusMinus Q < ⊤ := by
  obtain ⟨hc0, hc1, ha_pm, hqp, hp_lt, hg0, hg1, hqg, hqpr⟩ :=
    gradeStabilizer_chain_of_finrank_eq_one hQ hn
  obtain ⟨hcq0, hcq1, _, hqa, _, _, _, _⟩ := quatStabilizer_chain_of_finrank_eq_one hQ hn
  have hodd : Odd (finrank K V) := hn ▸ by decide
  have hb_pm : bPlusMinus Q = ⊤ := bPlusMinus_eq_top_of_finrank_le_two (by omega)
  have hb_top : bGroup Q = ⊤ := bGroup_eq_top_of_finrank_le_two (by omega)
  have hcent_top : centerUnits Q = ⊤ := eq_top_iff.mpr fun S _ ↦ mem_centerUnits_iff.mpr (by
    rw [← Subalgebra.mem_toSubmodule, ← gradePair_zero_top_eq_center Q hQ hodd,
      ← sum_gradeProj_eq_self Q S.val, hn, show Finset.range 2 = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    exact mem_gradePair_iff.mpr
      (Submodule.add_mem_sup (gradeProj_mem Q 0 _) (gradeProj_mem Q 1 _)))
  have hp_top : pGroup Q = ⊤ := pGroup_def Q ▸ eq_top_iff.mpr (hcent_top ▸ le_sup_left)
  have ha_top : aGroup Q = ⊤ := (aGroup_eq_pGroup_of_finrank_le_three hQ (by omega)).trans hp_top
  refine ⟨⟨hqa 0, hg0, hqa 1, hg1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp_top, ha_top, hb_top,
    hb_pm, hqg, hqpr⟩, ⟨hcq0.trans hqp, hc0, hcq1.trans hqp, hc1, ?_, ?_,
    gammaCheck_evenOdd_zero hQ, gammaCheck_evenOdd_one hQ, ?_, ha_pm, hqp⟩, hp_lt⟩
  · rw [gammaAdj_quatSubspace_zero_sup_one, ha_top]
  · simpa [hn] using gammaAdj_gradePair_zero_top_of_odd hQ hodd
  · rw [gammaCheck_quatSubspace_zero_sup_one hQ, hb_pm]
  · simpa [hn] using (gammaCheck_gradePair_zero_top hQ).trans hp_top
  · rw [gammaAdj_quatSubspace_zero_sup_three hQ, hb_top]
  · rw [gammaAdj_quatSubspace_one_sup_two, hb_top]
  · rw [gammaAdj_evenOdd_zero hQ, hp_top]
  · rw [gammaAdj_evenOdd_one hQ, hp_top]
  · rw [gammaCheck_quatSubspace_zero_sup_three hQ, ha_pm]
  · rw [gammaCheck_quatSubspace_one_sup_two hQ, ha_pm]
  · rw [lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega), hqp]

/-- In dimension `1`, the two classification groups `pPlusMinus Q` and `⊤` are distinct. -/
theorem stabilizer_two_groups_injective_of_finrank_eq_one (hQ : Q.Nondegenerate)
    (hn : finrank K V = 1) :
    Function.Injective (![pPlusMinus Q, ⊤] : Fin 2 → Subgroup (CliffordAlgebra Q)ˣ) := by
  exact fin2_injective_of_ne (pPlusMinus_lt_top hQ (by omega)).ne

/-- Full stabilizer group classification in dimension `2`: all stabilizers split into the two
distinct equality classes `⊤` and `pPlusMinus Q`, with `pPlusMinus Q < ⊤`. -/
theorem stabilizer_classification_of_finrank_eq_two (hQ : Q.Nondegenerate)
    (hn : finrank K V = 2) :
    (gammaAdj Q (quatSubspace Q 0) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaCheck Q (quatSubspace Q 2) = ⊤ ∧
      gammaCheck Q (gradeSubmodule Q 2) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 3) = ⊤ ∧
      gammaCheck Q (quatSubspace Q 3) = ⊤ ∧
      gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = ⊤ ∧
      gammaCheck Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = ⊤ ∧
      bPlusMinus Q = ⊤ ∧ bGroup Q = ⊤) ∧
    (gammaCheck Q (quatSubspace Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = pPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 1) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = pPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 2) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = pPlusMinus Q ∧
      gammaCheck Q (gradePair Q 0 2) = pPlusMinus Q ∧
      gammaAdj Q (gradePair Q 0 2) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = pPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = pPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 1) = pPlusMinus Q ∧
      gammaAdj Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaAdj Q (evenOdd Q 1) = pPlusMinus Q ∧
      lipschitzGroup Q = pPlusMinus Q ∧
      pGroup Q = pPlusMinus Q ∧ aPlusMinus Q = pPlusMinus Q ∧ aGroup Q = pPlusMinus Q ∧
      qPlusMinus Q = pPlusMinus Q ∧ qGroup Q = pPlusMinus Q ∧ qPrime Q hQ = pPlusMinus Q) ∧
    pPlusMinus Q < ⊤ := by
  obtain ⟨hc0, hc1, ha1, ha2, ha_pm, hqp, hqg, hqpr, hp_lt, hc2, ha0⟩ :=
    gradeStabilizer_chain_of_finrank_eq_two hQ hn
  obtain ⟨hcq0, hcq1, haq1, haq2, _, _, _, hcq2, haq0, haq3, hcq3⟩ :=
    quatStabilizer_chain_of_finrank_eq_two hQ hn
  have heven : Even (finrank K V) := hn ▸ by decide
  have hp_eq : pGroup Q = pPlusMinus Q := (pPlusMinus_eq_pGroup_of_even hQ heven).symm
  have ha_eq : aGroup Q = pPlusMinus Q :=
    (aGroup_eq_pGroup_of_finrank_le_three hQ (by omega)).trans hp_eq
  have hb_pm : bPlusMinus Q = ⊤ := bPlusMinus_eq_top_of_finrank_le_two (by omega)
  have hb_top : bGroup Q = ⊤ := bGroup_eq_top_of_finrank_le_two (by omega)
  refine ⟨⟨haq0, ha0, hcq2, hc2, haq3, hcq3, ?_, ?_, ?_, ?_, hb_pm, hb_top⟩,
    ⟨hcq0.trans hqp, hc0, hcq1.trans hqp, hc1, haq1.trans hqp, ha1, haq2.trans hqp, ha2,
      ?_, ?_, ?_, ?_, ?_, ?_, gammaCheck_evenOdd_zero hQ, gammaCheck_evenOdd_one hQ, ?_, ?_, ?_,
      hp_eq, ha_pm, ha_eq, hqp, hqg, hqpr⟩, hp_lt⟩
  · rw [gammaCheck_quatSubspace_zero_sup_one hQ, hb_pm]
  · rw [gammaCheck_quatSubspace_two_sup_three hQ, hb_pm]
  · rw [gammaAdj_quatSubspace_zero_sup_three hQ, hb_top]
  · rw [gammaAdj_quatSubspace_one_sup_two, hb_top]
  · simpa [hn] using (gammaCheck_gradePair_zero_top hQ).trans hp_eq
  · simpa [hn] using gammaAdj_gradePair_zero_top_of_even hQ heven
  · rw [gammaCheck_quatSubspace_one_sup_two hQ, ha_pm]
  · rw [gammaCheck_quatSubspace_zero_sup_three hQ, ha_pm]
  · rw [gammaAdj_quatSubspace_two_sup_three hQ, ha_eq]
  · rw [gammaAdj_quatSubspace_zero_sup_one, ha_eq]
  · rw [gammaAdj_evenOdd_zero hQ, hp_eq]
  · rw [gammaAdj_evenOdd_one hQ, hp_eq]
  · rw [lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega), hqp]

/-- In dimension `2`, the two classification groups `pPlusMinus Q` and `⊤` are distinct. -/
theorem stabilizer_two_groups_injective_of_finrank_eq_two (hQ : Q.Nondegenerate)
    (hn : finrank K V = 2) :
    Function.Injective (![pPlusMinus Q, ⊤] : Fin 2 → Subgroup (CliffordAlgebra Q)ˣ) := by
  exact fin2_injective_of_ne (pPlusMinus_lt_top hQ (by omega)).ne

/-- Full stabilizer group classification in dimension `3`: all stabilizers split into the four
classes `⊤`, `pPlusMinus Q`, `bPlusMinus Q`, and `pGroup Q = centerUnits Q ⊔ pPlus Q` (for the
group `Z^× C^{(0)×}`). -/
theorem stabilizer_classification_of_finrank_eq_three (hQ : Q.Nondegenerate)
    (hn : finrank K V = 3) :
    (gammaAdj Q (quatSubspace Q 0) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 3) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 3) = ⊤ ∧
      gammaAdj Q (gradePair Q 0 3) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = ⊤ ∧
      gammaAdj Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = ⊤ ∧
      bGroup Q = ⊤) ∧
    (gammaCheck Q (quatSubspace Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 1) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 2) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 2) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 3) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 3) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 1) = pPlusMinus Q ∧
      lipschitzGroup Q = pPlusMinus Q ∧
      qPlusMinus Q = pPlusMinus Q) ∧
    (gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = bPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = bPlusMinus Q) ∧
    (gammaAdj Q (quatSubspace Q 1) = pGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = pGroup Q ∧
      gammaAdj Q (quatSubspace Q 2) = pGroup Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = pGroup Q ∧
      gammaCheck Q (gradePair Q 0 3) = pGroup Q ∧
      gammaAdj Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = pGroup Q ∧
      gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = pGroup Q ∧
      gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = pGroup Q ∧
      gammaCheck Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = pGroup Q ∧
      gammaAdj Q (evenOdd Q 0) = pGroup Q ∧
      gammaAdj Q (evenOdd Q 1) = pGroup Q ∧
      qGroup Q = pGroup Q ∧ qPrime Q hQ = pGroup Q ∧
      aGroup Q = pGroup Q ∧ aPlusMinus Q = pGroup Q ∧
      centerUnits Q ⊔ pPlus Q = pGroup Q) := by
  obtain ⟨hc0, hc1, hc2, hc3, hqp, _, ha1, ha2, hqpr, _, hg0, hg3⟩ :=
    gradeStabilizer_chain_of_finrank_eq_three hQ hn
  obtain ⟨hcq, _, haq1, haq2, _, _, haq0, haq3⟩ :=
    quatStabilizer_chain_of_finrank_eq_three hQ hn
  have hodd : Odd (finrank K V) := hn ▸ by decide
  obtain ⟨hp_apm, hapm_a⟩ := pGroup_eq_aPlusMinus_and_aGroup_of_finrank_eq_three hQ hn
  have ha_p : aGroup Q = pGroup Q := hapm_a.symm.trans hp_apm.symm
  have hapm_p : aPlusMinus Q = pGroup Q := hp_apm.symm
  have hqg_p : qGroup Q = pGroup Q := by rw [qGroup_def, ha_p, inf_idem]
  have hb_top : bGroup Q = ⊤ := bGroup_eq_top_of_finrank_le_three hQ (by omega)
  refine ⟨⟨haq0, hg0, haq3, hg3, ?_, ?_, ?_, hb_top⟩,
    ⟨(hcq 0).trans hqp, hc0, (hcq 1).trans hqp, hc1, (hcq 2).trans hqp, hc2, (hcq 3).trans hqp,
      hc3, gammaCheck_evenOdd_zero hQ, gammaCheck_evenOdd_one hQ, ?_, hqp⟩,
    ⟨gammaCheck_quatSubspace_zero_sup_one hQ, gammaCheck_quatSubspace_two_sup_three hQ⟩,
    ⟨haq1.trans hqg_p, ha1.trans hqg_p, haq2.trans hqg_p, ha2.trans hqg_p, ?_, ?_, ?_, ?_, ?_,
      gammaAdj_evenOdd_zero hQ, gammaAdj_evenOdd_one hQ, hqg_p, hqpr.trans hqg_p, ha_p, hapm_p,
      (pGroup_eq_centerUnits_sup_pPlus_of_odd_finrank hQ hodd).symm⟩⟩
  · simpa [hn] using gammaAdj_gradePair_zero_top_of_odd hQ hodd
  · rw [gammaAdj_quatSubspace_zero_sup_three hQ, hb_top]
  · rw [gammaAdj_quatSubspace_one_sup_two, hb_top]
  · rw [lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega), hqp]
  · simpa [hn] using gammaCheck_gradePair_zero_top hQ
  · rw [gammaAdj_quatSubspace_two_sup_three hQ, ha_p]
  · rw [gammaAdj_quatSubspace_zero_sup_one, ha_p]
  · rw [gammaCheck_quatSubspace_zero_sup_three hQ, hapm_p]
  · rw [gammaCheck_quatSubspace_one_sup_two hQ, hapm_p]

/-- Pairwise distinctness of the four classification groups `⊤`, `pPlusMinus Q`, `bPlusMinus Q`,
and `pGroup Q` in dimension `3`. -/
theorem stabilizer_four_groups_pairwise_ne_of_finrank_eq_three (hQ : Q.Nondegenerate)
    (hn : finrank K V = 3) :
    ⊤ ≠ pPlusMinus Q ∧ ⊤ ≠ bPlusMinus Q ∧ ⊤ ≠ pGroup Q ∧
      pPlusMinus Q ≠ bPlusMinus Q ∧ pPlusMinus Q ≠ pGroup Q ∧ bPlusMinus Q ≠ pGroup Q := by
  obtain ⟨hp_apm, _⟩ := pGroup_eq_aPlusMinus_and_aGroup_of_finrank_eq_three hQ hn
  obtain ⟨hp_a, hp_b, ha_b⟩ := pPlusMinus_aPlusMinus_bPlusMinus_pairwise_ne hQ (by omega)
  have hp_lt_p : pPlusMinus Q < pGroup Q := pPlusMinus_lt_pGroup_of_finrank_eq_three hQ hn
  obtain ⟨_, _, _, _, _, _, _, _, _, hq_lt_top, _, _⟩ :=
    gradeStabilizer_chain_of_finrank_eq_three hQ hn
  have hqg_p : qGroup Q = pGroup Q := by
    rw [qGroup_def, aGroup_eq_pGroup_of_finrank_le_three hQ (by omega), inf_idem]
  have hp_lt_top : pPlusMinus Q < ⊤ := pPlusMinus_lt_top hQ (by omega)
  have hqg_lt_top : pGroup Q < ⊤ := hqg_p ▸ hq_lt_top
  obtain ⟨_, _, hqa⟩ := qPlusMinus_relations_of_finrank_eq_three hQ hn
  have hb_ne_top : bPlusMinus Q ≠ ⊤ := fun heq ↦ hqa (by
    rw [qPlusMinus_eq_aPlusMinus_inf_bPlusMinus, heq, inf_top_eq])
  exact ⟨hp_lt_top.ne', hb_ne_top.symm, hqg_lt_top.ne', hp_b, hp_lt_p.ne,
    by rw [hp_apm]; exact ha_b.symm⟩

/-- In dimension `3`, the four classification groups `⊤`, `pPlusMinus Q`, `bPlusMinus Q`, and
`pGroup Q` are pairwise distinct (`Function.Injective`). -/
theorem stabilizer_four_groups_injective_of_finrank_eq_three (hQ : Q.Nondegenerate)
    (hn : finrank K V = 3) :
    Function.Injective
      (![⊤, pPlusMinus Q, bPlusMinus Q, pGroup Q] : Fin 4 → Subgroup (CliffordAlgebra Q)ˣ) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    stabilizer_four_groups_pairwise_ne_of_finrank_eq_three hQ hn
  exact fin4_injective_of_ne h12 h13 h14 h23 h24 h34

/-- Full stabilizer group classification in dimension `4`: all stabilizers split into the five
classes `⊤`, `pPlusMinus Q`, `qPlusMinus Q`, `aPlusMinus Q`, and `bPlusMinus Q`. -/
theorem stabilizer_classification_of_finrank_eq_four (hQ : Q.Nondegenerate)
    (hn : finrank K V = 4) :
    (gammaCheck Q (gradeSubmodule Q 4) = ⊤ ∧
      gammaAdj Q (gradeSubmodule Q 0) = ⊤) ∧
    (gammaCheck Q (quatSubspace Q 0) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 0) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 4) = pPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 2) = pPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 2) = pPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 2) = pPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 2) = pPlusMinus Q ∧
      gammaCheck Q (gradePair Q 0 4) = pPlusMinus Q ∧
      gammaAdj Q (gradePair Q 0 4) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaCheck Q (evenOdd Q 1) = pPlusMinus Q ∧
      gammaAdj Q (evenOdd Q 0) = pPlusMinus Q ∧
      gammaAdj Q (evenOdd Q 1) = pPlusMinus Q ∧
      pGroup Q = pPlusMinus Q ∧ qPrime Q hQ = pPlusMinus Q) ∧
    (gammaCheck Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 1) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 1) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 1) = qPlusMinus Q ∧
      gammaCheck Q (quatSubspace Q 3) = qPlusMinus Q ∧
      gammaCheck Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      gammaAdj Q (quatSubspace Q 3) = qPlusMinus Q ∧
      gammaAdj Q (gradeSubmodule Q 3) = qPlusMinus Q ∧
      lipschitzGroup Q = qPlusMinus Q ∧ qGroup Q = qPlusMinus Q) ∧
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
  obtain ⟨hc1, hc3, ha1, ha3, hqg, _, hc0, hc2, ha2, ha4, hqpr, _, ha0, hc4⟩ :=
    gradeStabilizer_chain_of_finrank_eq_four hQ hn
  obtain ⟨hcq1, hcq3, haq1, haq3, _, _, hcq0, hcq2, haq0, haq2, _⟩ :=
    quatStabilizer_chain_of_four_le_and_mod_four_eq_zero hQ (by omega) (by rw [hn]; rfl)
  have heven : Even (finrank K V) := hn ▸ by decide
  have hp_eq : pGroup Q = pPlusMinus Q := (pPlusMinus_eq_pGroup_of_even hQ heven).symm
  have ha_eq : aGroup Q = aPlusMinus Q :=
    (aPlusMinus_eq_aGroup_of_mod_four hQ (by rw [hn]; decide)).symm
  have hb_eq : bGroup Q = bPlusMinus Q :=
    (bPlusMinus_eq_bGroup_of_mod_four hQ (by rw [hn]; decide)).symm
  refine ⟨⟨hc4, ha0⟩,
    ⟨hcq0.trans hqpr, hc0, haq0.trans hqpr, ha4, hcq2.trans hqpr, hc2, haq2.trans hqpr, ha2,
      ?_, ?_, gammaCheck_evenOdd_zero hQ, gammaCheck_evenOdd_one hQ, ?_, ?_, hp_eq, hqpr⟩,
    ⟨hcq1, hc1, haq1, ha1, hcq3, hc3, haq3, ha3,
      lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ (by omega) (by omega), hqg⟩,
    ⟨gammaCheck_quatSubspace_zero_sup_three hQ, gammaCheck_quatSubspace_one_sup_two hQ,
      (gammaAdj_quatSubspace_zero_sup_one Q).trans ha_eq,
      (gammaAdj_quatSubspace_two_sup_three hQ).trans ha_eq, ha_eq⟩,
    ⟨gammaCheck_quatSubspace_zero_sup_one hQ, gammaCheck_quatSubspace_two_sup_three hQ,
      (gammaAdj_quatSubspace_zero_sup_three hQ).trans hb_eq,
      (gammaAdj_quatSubspace_one_sup_two Q).trans hb_eq, hb_eq⟩⟩
  · simpa [hn] using (gammaCheck_gradePair_zero_top hQ).trans hp_eq
  · simpa [hn] using gammaAdj_gradePair_zero_top_of_even hQ heven
  · rw [gammaAdj_evenOdd_zero hQ, hp_eq]
  · rw [gammaAdj_evenOdd_one hQ, hp_eq]

/-- Pairwise distinctness of the five classification groups `⊤`, `pPlusMinus Q`, `qPlusMinus Q`,
`aPlusMinus Q`, and `bPlusMinus Q` in dimension `4`. -/
theorem stabilizer_five_groups_pairwise_ne_of_finrank_eq_four (hQ : Q.Nondegenerate)
    (hn : finrank K V = 4) :
    ⊤ ≠ pPlusMinus Q ∧ ⊤ ≠ qPlusMinus Q ∧ ⊤ ≠ aPlusMinus Q ∧ ⊤ ≠ bPlusMinus Q ∧
      pPlusMinus Q ≠ qPlusMinus Q ∧ pPlusMinus Q ≠ aPlusMinus Q ∧
      pPlusMinus Q ≠ bPlusMinus Q ∧ qPlusMinus Q ≠ aPlusMinus Q ∧
      qPlusMinus Q ≠ bPlusMinus Q ∧ aPlusMinus Q ≠ bPlusMinus Q := by
  have hp_lt_top : pPlusMinus Q < ⊤ := pPlusMinus_lt_top hQ (by omega)
  have hqp_lt_p : qPlusMinus Q < pPlusMinus Q := lt_of_le_of_ne
    (qPlusMinus_le_pPlusMinus Q) (qPlusMinus_ne_pPlusMinus_of_four_le hQ (by omega))
  have hqp_lt_top : qPlusMinus Q < ⊤ := lt_trans hqp_lt_p hp_lt_top
  obtain ⟨hp_a, hp_b, ha_b⟩ := pPlusMinus_aPlusMinus_bPlusMinus_pairwise_ne hQ (by omega)
  have hq_a : qPlusMinus Q ≠ aPlusMinus Q := (qPlusMinus_lt_aPlusMinus hQ (by omega)).ne
  have hq_b : qPlusMinus Q ≠ bPlusMinus Q := (qPlusMinus_lt_bPlusMinus hQ (by omega)).ne
  have ha_top : ⊤ ≠ aPlusMinus Q := fun heq ↦ hqp_lt_p.ne (by
    rw [qPlusMinus_eq_aPlusMinus_inf_pPlusMinus, ← heq, top_inf_eq])
  have hb_top : ⊤ ≠ bPlusMinus Q := fun heq ↦ hqp_lt_p.ne (by
    rw [qPlusMinus_eq_bPlusMinus_inf_pPlusMinus, ← heq, top_inf_eq])
  exact ⟨hp_lt_top.ne', hqp_lt_top.ne', ha_top, hb_top, hqp_lt_p.ne', hp_a, hp_b,
    hq_a, hq_b, ha_b⟩

/-- In dimension `4`, the five classification groups `⊤`, `pPlusMinus Q`, `qPlusMinus Q`,
`aPlusMinus Q`, and `bPlusMinus Q` are pairwise distinct (`Function.Injective`). -/
theorem stabilizer_five_groups_injective_of_finrank_eq_four (hQ : Q.Nondegenerate)
    (hn : finrank K V = 4) :
    Function.Injective (![⊤, pPlusMinus Q, qPlusMinus Q, aPlusMinus Q, bPlusMinus Q] :
      Fin 5 → Subgroup (CliffordAlgebra Q)ˣ) := by
  obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ :=
    stabilizer_five_groups_pairwise_ne_of_finrank_eq_four hQ hn
  exact fin5_injective_of_ne h12 h13 h14 h15 h23 h24 h25 h34 h35 h45

end ClassificationsOneToFour

end Papers.arxiv_2205_06045
