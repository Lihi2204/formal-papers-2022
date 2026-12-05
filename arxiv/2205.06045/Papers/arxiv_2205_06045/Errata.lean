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

public import Papers.arxiv_2205_06045.GeneralizedSpin
public import Papers.arxiv_2205_06045.LieAlgebras
public import Papers.arxiv_2205_06045.LieDimensions

import Papers.arxiv_2205_06045.QuaternionChains
import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Generators
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.PBW
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

This module records genuine-carrier counterexamples and sharp mathematical repairs for the four
discrepancies verified in `wileyNJD-Doc.tex` (`arXiv:2205.06045`).
All results are proved under standard Lean axioms.

## Main declarations

* Erratum 1 (`A'`, `B'`, `𝔞'`, `𝔟'` non-closure for `4 ∣ n`, `n ≥ 4`):
  `exists_aPrimeSet_not_mul_closed_of_mod_four_eq_zero`,
  `exists_bPrimeSet_not_mul_closed_of_mod_four_eq_zero`,
  `exists_lieAPrimeSubspace_not_lie_closed_of_mod_four_eq_zero`,
  `exists_lieBPrimeSubspace_not_lie_closed_of_mod_four_eq_zero` (with concrete witnesses on
  `realCliffordForm 4 0` and `complexCliffordForm 4`), and sharp repairs
  `aPrimeSet_eq_aGroup_of_mod_four_ne_zero`, `bPrimeSet_eq_bGroup_of_mod_four_ne_zero`,
  `aPrimeSet_mul_mem_of_mod_four_ne_zero`, `bPrimeSet_mul_mem_of_mod_four_ne_zero`,
  `lie_mem_lieAPrimeSubspace_of_mod_four_ne_zero`,
  `lie_mem_lieBPrimeSubspace_of_mod_four_ne_zero`.
* Erratum 2 (Table 1 row 12 `𝔰^Q` dimension formula):
  `finrank_lieSpinQ_ne_table1_formula_three`, `finrank_lieSpinQ_real_eq`,
  `finrank_lieSpinQ_real_zpow_eq`.
* Erratum 3 (Section 7 small-dimension display typos at `n = 3` and `n = 5`):
  `pGroup_ne_centerUnits_sup_scalarUnits_of_two_le`,
  `pGroup_ne_centerUnits_sup_scalarUnits_realCliffordForm_three`,
  `pGroup_eq_centerUnits_sup_pPlus_of_odd`, `pGroup_eq_centerUnits_sup_pPlus_of_finrank_eq_three`,
  `gammaAdj_quatSubspace_two_ne_qPlusMinus_realCliffordForm_five`,
  `gammaCheck_quatSubspace_two_eq_qPlusMinus_of_finrank_eq_five`,
  `gammaAdj_quatSubspace_two_eq_qGroup_of_finrank_eq_five`.
* Erratum 4 (Section 8 vector-product length bound at `n = 1`):
  `exists_lipschitzGroup_not_prod_le_one_realCliffordForm_one`,
  `exists_lipschitzEven_not_even_prod_le_one_realCliffordForm_one`, `isUnit_ι_iff_ne_zero`,
  `mem_lipschitzGroup_iff_exists_prod_le_max_two`, `mem_lipschitzGroup_iff_exists_prod_le_finrank`,
  `mem_lipschitzEven_iff_exists_even_prod_le_max_two`,
  `mem_lipschitzEven_iff_exists_even_prod_le_finrank`.

## Source correspondence

1. **Erratum 1 (`A'`, `B'`, `𝔞'`, `𝔟'` non-closure at `n ≡ 0 (mod 4)`)**:
   `wileyNJD-Doc.tex` (`L764–769`, Table 1 `L1431`, `L1433`, Theorem 9.1 `L1451`, `L1464–1480`)
   calls `A'`, `B'` "groups" and `𝔞'`, `𝔟'` their "Lie algebras". For `n ≥ 4` with `4 ∣ n`,
   neither `aPrimeSet Q` nor `bPrimeSet Q` is closed under multiplication, and neither
   `lieAPrimeSubspace Q` nor `lieBPrimeSubspace Q` is closed under the commutator bracket. For
   `n % 4 ≠ 0`, `aPrimeSet Q = aGroup Q`, `bPrimeSet Q = bGroup Q`, and `lieAPrimeSubspace Q`,
   `lieBPrimeSubspace Q` are genuine Lie subalgebras.
2. **Erratum 2 (Table 1 row 12 `𝔰^Q` dimension formula)**:
   Table 1 row 12 (`L1438`) duplicates the `𝔰^A` formula
   `2 ^ (n - 1) - 2 ^ (n / 2 - 1) * (sin (π n / 4) + cos (π n / 4))` (giving `4` instead of `3`
   on `realCliffordForm 3 0`), contradicting `dim C^{\overline{2}} = 2 ^ (n - 2) - 2 ^ (n / 2 - 1)
   * cos (π n / 4)` (`L1514`).
3. **Erratum 3 (Section 7 small-dimension display typos)**:
   - `L1263` (`n = 3`) writes `P = Z^× C^{0×}` instead of `Z^× C^{(0)×}` (`centerUnits Q ⊔
     pPlus Q`, which holds for all odd `n`).
   - `L1287` (`n = 5`) writes `Γ^{\overline{2}}` (`gammaAdj`) in place of `Γ̌^{\overline{2}}`
     (`gammaCheck`) inside the `Q^±` equality chain (`gammaAdj ≠ qPlusMinus`, while
     `gammaCheck Q (quatSubspace Q 2) = qPlusMinus Q` and `gammaAdj Q (quatSubspace Q 2) =
     qGroup Q`).
4. **Erratum 4 (Section 8 vector-product length bound at `n = 1`)**:
   `L1319` and `L1324` (`L222`) state `m ≤ n` for `Γ^±` and `2m ≤ n` for `Γ^+`, which fail at
   `n = 1` for `2 • 1` (`max n 2 = 2` factors are needed for `n = 1`, while `m ≤ n` holds for
   `n ≥ 2`; see `GeneralizedSpin.lean`).
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module TauCeti
open scoped symmDiff

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma finrank_fin_fun (K : Type*) [DivisionRing K] (n : ℕ) :
    finrank K (Fin n → K) = n := by simp

private lemma isUnit_ι_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {v : V} (hv : Q v ≠ 0) : IsUnit (ι Q v) := by
  refine ⟨⟨ι Q v, (Q v)⁻¹ • ι Q v, ?_, ?_⟩, rfl⟩
  · rw [Algebra.mul_smul_comm, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hv, one_smul]
  · rw [Algebra.smul_mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hv, one_smul]

/-! ### Erratum 1: Non-closure of `A'`, `B'`, `𝔞'`, `𝔟'` when `4 ∣ n` (`n ≥ 4`) -/

section ErratumOne

private lemma even_of_mod_four_eq_zero {n : ℕ} (hmod : (n : ZMod 4) = 0) : Even n := by
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast, ZMod.val_zero] at hval
  exact Nat.even_iff.mpr (by omega)

private lemma exists_ne_zero_one_sub_sq_mul {K : Type*} [Field K] [CharZero K] (s : K) :
    ∃ t : K, t ≠ 0 ∧ 1 - t ^ 2 * s ≠ 0 := by
  by_cases h1 : 1 - (1 : K) ^ 2 * s ≠ 0
  · exact ⟨1, one_ne_zero, h1⟩
  · push Not at h1
    have hs : s = 1 := by linear_combination -h1
    exact ⟨2, two_ne_zero, by rw [hs]; norm_num⟩

private def oneAddUnit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {w : CliffordAlgebra Q} {s : K}
    (hw : w * w = algebraMap K (CliffordAlgebra Q) s) (t : K) (hd : 1 - t ^ 2 * s ≠ 0) :
    (CliffordAlgebra Q)ˣ :=
  have hm1 : (1 + t • w) * (1 - t • w) = (1 - t ^ 2 * s) • (1 : CliffordAlgebra Q) := by
    simp only [add_mul, mul_sub, one_mul, mul_one, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, hw, Algebra.algebraMap_eq_smul_one]
    module
  have hm2 : (1 - t • w) * (1 + t • w) = (1 - t ^ 2 * s) • (1 : CliffordAlgebra Q) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, hw, Algebra.algebraMap_eq_smul_one]
    module
  ⟨1 + t • w, (1 - t ^ 2 * s)⁻¹ • (1 - t • w),
    by rw [Algebra.mul_smul_comm, hm1, smul_smul, inv_mul_cancel₀ hd, one_smul],
    by rw [Algebra.smul_mul_assoc, hm2, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩

private lemma one_sub_mul_one_add_sq_mul_one_add {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {w z : CliffordAlgebra Q} {s q : K}
    (hw : w * w = algebraMap K _ s) (hz : z * z = algebraMap K _ q) (hwz : w * z = -(z * w))
    (t u : K) :
    (1 - u • z) * (1 + t • w) * ((1 + t • w) * (1 + u • z)) =
      algebraMap K _ ((1 + t ^ 2 * s) * (1 - u ^ 2 * q)) +
        (2 * t * (1 + u ^ 2 * q)) • w + (-4 * t * u) • (z * w) := by
  have hww : (1 + t • w) * (1 + t • w) =
      (1 + t ^ 2 * s) • (1 : CliffordAlgebra Q) + (2 * t) • w := by
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hw]
    module
  have hzz : (1 - u • z) * (1 + u • z) = (1 - u ^ 2 * q) • (1 : CliffordAlgebra Q) := by
    simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hz]
    module
  have hzwz : z * w * z = -(q • w) := by
    rw [mul_assoc, hwz, mul_neg, ← mul_assoc, hz, Algebra.algebraMap_eq_smul_one,
      Algebra.smul_mul_assoc, one_mul]
  have hzw : (1 - u • z) * w * (1 + u • z) = (1 + u ^ 2 * q) • w + (-2 * u) • (z * w) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, hwz, hzwz, smul_neg]
    module
  calc (1 - u • z) * (1 + t • w) * ((1 + t • w) * (1 + u • z))
      = (1 - u • z) * ((1 + t • w) * (1 + t • w)) * (1 + u • z) := by simp only [mul_assoc]
    _ = (1 - u • z) * ((1 + t ^ 2 * s) • (1 : CliffordAlgebra Q) + (2 * t) • w) *
          (1 + u • z) := by rw [hww]
    _ = (1 + t ^ 2 * s) • ((1 - u • z) * (1 + u • z)) +
          (2 * t) • ((1 - u • z) * w * (1 + u • z)) := by
          simp only [mul_add, add_mul, mul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            smul_add, smul_smul]
          module
    _ = _ := by
          rw [hzz, hzw, Algebra.algebraMap_eq_smul_one]
          simp only [smul_add, smul_smul]
          module

private lemma gradeProj_gradePair_zero_top_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] {Q : QuadraticForm K V} {n k : ℕ}
    (hk0 : k ≠ 0) (hkn : k ≠ n) {x : CliffordAlgebra Q} (hx : x ∈ gradePair Q 0 n) :
    gradeProj Q k x = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hx)
  rw [map_add, gradeProj_eq_zero_of_mem hk0 ha, gradeProj_eq_zero_of_mem hkn hb, add_zero]

private lemma volume_mul_iota_neg_of_even {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] {Q : QuadraticForm K V}
    {b : Basis (Fin (finrank K V)) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (heven : Even (finrank K V)) (hpos : 0 < finrank K V) (i : Fin (finrank K V)) :
    basis Q b Finset.univ * ι Q (b i) = -(ι Q (b i) * basis Q b Finset.univ) := by
  have hcard : Odd (finrank K V - 1) := by
    obtain ⟨m, hm⟩ := heven
    cases m with
    | zero => omega
    | succ m => exact ⟨m, by omega⟩
  have hm := basis_mul_ι_of_mem hb (Finset.mem_univ i)
  rwa [Finset.card_univ, Fintype.card_fin, hcard.neg_one_pow, neg_one_smul] at hm

private lemma volume_sq_scalar_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] {Q : QuadraticForm K V}
    {b : Basis (Fin (finrank K V)) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (haniso : ∀ i, Q (b i) ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ basis Q b Finset.univ * basis Q b Finset.univ = algebraMap K _ s := by
  have hunit : IsUnit (basis Q b Finset.univ) :=
    isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit
  have hsq := basis_mul_basis hb Finset.univ Finset.univ
  rw [symmDiff_self, Finset.bot_eq_empty, basis_empty, ← Algebra.algebraMap_eq_smul_one] at hsq
  exact ⟨_, fun h0 ↦ (hunit.mul hunit).ne_zero (by rw [hsq, h0, map_zero]), hsq⟩

private lemma basis_mul_volume_grade_and_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] {Q : QuadraticForm K V}
    {b : Basis (Fin (finrank K V)) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (haniso : ∀ i, Q (b i) ≠ 0) (s : Finset (Fin (finrank K V))) :
    basis Q b s * basis Q b Finset.univ ∈ gradeSubmodule Q (finrank K V - s.card) ∧
      basis Q b s * basis Q b Finset.univ ≠ 0 := by
  rw [basis_mul_basis hb s Finset.univ]
  have hsd : s ∆ Finset.univ = Finset.univ \ s := by
    ext i
    simp [Finset.mem_symmDiff]
  have hcard : (s ∆ Finset.univ).card = finrank K V - s.card := by
    rw [hsd, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  have hc0 : (-1 : K) ^ (∑ i ∈ s, (Finset.univ.filter (· < i)).card) *
      ∏ i ∈ s ∩ Finset.univ, Q (b i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ haniso i)
  refine ⟨Submodule.smul_mem _ _ (hcard ▸ basis_mem_gradeSubmodule Q b (s ∆ Finset.univ)),
    smul_ne_zero hc0 ((basis Q b).ne_zero _)⟩

private lemma volume_mul_trivector_neg_of_even {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] {Q : QuadraticForm K V}
    {b : Basis (Fin (finrank K V)) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (heven : Even (finrank K V)) (hn : 4 ≤ finrank K V) :
    let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
    let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
    let i₂ : Fin (finrank K V) := ⟨2, by omega⟩
    let E : CliffordAlgebra Q := basis Q b ({i₀, i₁, i₂} : Finset (Fin (finrank K V)))
    basis Q b Finset.univ * E = -(E * basis Q b Finset.univ) := by
  intro i₀ i₁ i₂ E
  have h01 : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
  have h12 : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
  have h02 : i₀ < i₂ := h01.trans h12
  have hE_eq : E = ι Q (b i₀) * (ι Q (b i₁) * ι Q (b i₂)) := by
    have hs12 : ∀ x ∈ ({i₁, i₂} : Finset (Fin (finrank K V))), i₀ < x := by
      rintro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hs2 : ∀ x ∈ ({i₂} : Finset (Fin (finrank K V))), i₁ < x := by
      rintro x hx
      rw [Finset.mem_singleton.mp hx]
      exact h12
    rw [show E = basis Q b (insert i₀ {i₁, i₂}) from rfl,
      basis_insert_of_forall_lt hb hs12,
      show ({i₁, i₂} : Finset _) = insert i₁ {i₂} from rfl,
      basis_insert_of_forall_lt hb hs2,
      show ({i₂} : Finset _) = insert i₂ ∅ from rfl,
      basis_insert_of_forall_lt hb (by simp), basis_empty, mul_one]
  have hc (i : Fin (finrank K V)) := volume_mul_iota_neg_of_even hb heven (by omega) i
  rw [hE_eq]
  calc basis Q b Finset.univ * (ι Q (b i₀) * (ι Q (b i₁) * ι Q (b i₂)))
      = (basis Q b Finset.univ * ι Q (b i₀)) * (ι Q (b i₁) * ι Q (b i₂)) := by
        simp only [mul_assoc]
    _ = -(ι Q (b i₀) * (basis Q b Finset.univ * ι Q (b i₁)) * ι Q (b i₂)) := by
        rw [hc i₀]; simp only [neg_mul, mul_assoc]
    _ = ι Q (b i₀) * (ι Q (b i₁) * (basis Q b Finset.univ * ι Q (b i₂))) := by
        rw [hc i₁]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(ι Q (b i₀) * (ι Q (b i₁) * ι Q (b i₂)) * basis Q b Finset.univ) := by
        rw [hc i₂]; simp only [mul_neg, mul_assoc]

private lemma exists_ortho_basis_volume {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) :
    ∃ b : Basis (Fin (finrank K V)) K V,
      (QuadraticMap.associated Q).IsOrthoᵢ b ∧ (∀ i, Q (b i) ≠ 0) ∧
      basis Q b Finset.univ ∈ gradeSubmodule Q (finrank K V) ∧
      (∃ s : K, s ≠ 0 ∧ basis Q b Finset.univ * basis Q b Finset.univ = algebraMap K _ s) := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  obtain ⟨s, hs0, hω_sq⟩ := volume_sq_scalar_ne_zero hb haniso
  exact ⟨b, hb, haniso, by simpa using basis_mem_gradeSubmodule Q b Finset.univ, s, hs0, hω_sq⟩

private lemma basis_trivector_data {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] {Q : QuadraticForm K V}
    {b : Basis (Fin (finrank K V)) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (haniso : ∀ i, Q (b i) ≠ 0) (heven : Even (finrank K V)) (hn : 4 ≤ finrank K V) :
    let s₃ : Finset (Fin (finrank K V)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    let E : CliffordAlgebra Q := basis Q b s₃
    reverse E = -E ∧
      basis Q b Finset.univ * E = -(E * basis Q b Finset.univ) ∧
      E * basis Q b Finset.univ ∈ gradeSubmodule Q (finrank K V - 3) ∧
      E * basis Q b Finset.univ ≠ 0 ∧
      (∃ q : K, q ≠ 0 ∧ E * E = algebraMap K _ q) := by
  intro s₃ E
  let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
  let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
  let i₂ : Fin (finrank K V) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
  have hcard : s₃.card = 3 := Finset.card_eq_three.mpr ⟨i₀, i₁, i₂, h01, h02, h12, rfl⟩
  have hE_mem : E ∈ gradeSubmodule Q 3 := hcard ▸ basis_mem_gradeSubmodule Q b s₃
  have hrev_E : reverse E = -E :=
    (mem_quatSubspace_three_iff.mp (gradeSubmodule_le_quatSubspace Q 3 hE_mem)).2
  have hunit : IsUnit E := isUnit_basis hb s₃ fun i _ ↦ (haniso i).isUnit
  have hsq := basis_mul_basis hb s₃ s₃
  rw [symmDiff_self, Finset.bot_eq_empty, basis_empty, ← Algebra.algebraMap_eq_smul_one] at hsq
  obtain ⟨hEω_mem, hEω_ne⟩ := basis_mul_volume_grade_and_ne_zero hb haniso s₃
  rw [hcard] at hEω_mem
  exact ⟨hrev_E, volume_mul_trivector_neg_of_even hb heven hn, hEω_mem, hEω_ne,
    _, fun h0 ↦ (hunit.mul hunit).ne_zero (by rw [hsq, h0, map_zero]), hsq⟩

private lemma basis_vector_zero_data {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] {Q : QuadraticForm K V}
    {b : Basis (Fin (finrank K V)) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (haniso : ∀ i, Q (b i) ≠ 0) (heven : Even (finrank K V)) (hn : 4 ≤ finrank K V) :
    let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
    let e₀ : CliffordAlgebra Q := ι Q (b i₀)
    star e₀ = -e₀ ∧
      basis Q b Finset.univ * e₀ = -(e₀ * basis Q b Finset.univ) ∧
      e₀ * basis Q b Finset.univ ∈ gradeSubmodule Q (finrank K V - 1) ∧
      e₀ * basis Q b Finset.univ ≠ 0 ∧
      e₀ * e₀ = algebraMap K _ (Q (b i₀)) := by
  intro i₀ e₀
  obtain ⟨he₀ω_mem, he₀ω_ne⟩ := basis_mul_volume_grade_and_ne_zero hb haniso {i₀}
  have he₀_eq : basis Q b {i₀} = e₀ := by simp [e₀]
  rw [Finset.card_singleton] at he₀ω_mem
  rw [he₀_eq] at he₀ω_mem he₀ω_ne
  exact ⟨star_ι _, volume_mul_iota_neg_of_even hb heven (by omega) i₀, he₀ω_mem, he₀ω_ne,
    ι_sq_scalar _ _⟩

private lemma one_add_sq_mem_gradePair_zero_top {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] {Q : QuadraticForm K V} {n : ℕ} {w : CliffordAlgebra Q}
    {s : K} (hw_mem : w ∈ gradeSubmodule Q n) (hw_sq : w * w = algebraMap K _ s) (t : K) :
    (1 + t • w) * (1 + t • w) ∈ gradePair Q 0 n := by
  have hsq : (1 + t • w) * (1 + t • w) = algebraMap K _ (1 + t ^ 2 * s) + (2 * t) • w := by
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hw_sq]
    module
  rw [hsq]
  exact mem_gradePair_iff.mpr (Submodule.add_mem_sup
    (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩) (Submodule.smul_mem _ _ hw_mem))

private lemma one_sub_mul_one_add_mem_gradePair_zero_top {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] {Q : QuadraticForm K V} (n : ℕ) {z : CliffordAlgebra Q}
    {q : K} (hz_sq : z * z = algebraMap K _ q) (u : K) :
    (1 - u • z) * (1 + u • z) ∈ gradePair Q 0 n := by
  have hprod : (1 - u • z) * (1 + u • z) = algebraMap K _ (1 - u ^ 2 * q) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, hz_sq, Algebra.algebraMap_eq_smul_one]
    module
  rw [hprod]
  exact mem_gradePair_iff.mpr (Submodule.mem_sup_left
    (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩))

private lemma not_mem_gradePair_zero_top_of_add_smul {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] {Q : QuadraticForm K V} {n k : ℕ}
    (hk0 : k ≠ 0) (hkn : k ≠ n) {w y : CliffordAlgebra Q}
    (hw : w ∈ gradeSubmodule Q n) (hy : y ∈ gradeSubmodule Q k) (hy0 : y ≠ 0)
    (a b c : K) (hc : c ≠ 0) :
    algebraMap K (CliffordAlgebra Q) a + b • w + c • y ∉ gradePair Q 0 n := by
  intro hmem
  have hproj0 := gradeProj_gradePair_zero_top_eq_zero hk0 hkn hmem
  rw [map_add, map_add,
    gradeProj_eq_zero_of_mem hk0 (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩),
    zero_add, map_smul, gradeProj_eq_zero_of_mem hkn hw, smul_zero, zero_add,
    map_smul, gradeProj_eq_self_of_mem hy] at hproj0
  exact hy0 ((smul_eq_zero.mp hproj0).resolve_left hc)

/-- Whenever `4 ≤ finrank K V` and `4 ∣ finrank K V` over a characteristic-zero field,
`aPrimeSet Q` is not closed under multiplication. -/
theorem exists_aPrimeSet_not_mul_closed_of_mod_four_eq_zero {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : 4 ≤ finrank K V) (hmod : (finrank K V : ZMod 4) = 0) :
    ∃ S ∈ aPrimeSet Q, ∃ T ∈ aPrimeSet Q, S * T ∉ aPrimeSet Q := by
  obtain ⟨b, hb, haniso, hω_mem, s, _, hω_sq⟩ := exists_ortho_basis_volume hQ
  let ω := basis Q b Finset.univ
  change ω ∈ gradeSubmodule Q (finrank K V) at hω_mem
  change ω * ω = algebraMap K _ s at hω_sq
  have hrev_ω : reverse ω = ω :=
    (mem_quatSubspace_zero_iff.mp (hmod ▸ gradeSubmodule_le_quatSubspace Q _ hω_mem)).2
  obtain ⟨t, ht0, hdt⟩ := exists_ne_zero_one_sub_sq_mul s
  let S := oneAddUnit hω_sq t hdt
  have hS : S ∈ aPrimeSet Q := by
    rw [mem_aPrimeSet_iff]
    change reverse (1 + t • ω) * (1 + t • ω) ∈ gradePair Q 0 (finrank K V)
    rw [map_add, reverse.map_one, map_smul, hrev_ω]
    exact one_add_sq_mem_gradePair_zero_top hω_mem hω_sq t
  let s₃ : Finset (Fin (finrank K V)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let E : CliffordAlgebra Q := basis Q b s₃
  obtain ⟨hrev_E, hω_E, hEω_mem, hEω_ne, qE, _, hE_sq⟩ :=
    basis_trivector_data hb haniso (even_of_mod_four_eq_zero hmod) hn
  change reverse E = -E at hrev_E
  change ω * E = -(E * ω) at hω_E
  change E * ω ∈ gradeSubmodule Q (finrank K V - 3) at hEω_mem
  change E * ω ≠ 0 at hEω_ne
  change E * E = algebraMap K _ qE at hE_sq
  obtain ⟨u, hu0, hdu⟩ := exists_ne_zero_one_sub_sq_mul qE
  let T := oneAddUnit hE_sq u hdu
  have hT : T ∈ aPrimeSet Q := by
    rw [mem_aPrimeSet_iff]
    change reverse (1 + u • E) * (1 + u • E) ∈ gradePair Q 0 (finrank K V)
    rw [map_add, reverse.map_one, map_smul, hrev_E, smul_neg, ← sub_eq_add_neg]
    exact one_sub_mul_one_add_mem_gradePair_zero_top (finrank K V) hE_sq u
  refine ⟨S, hS, T, hT, fun hST ↦ ?_⟩
  rw [mem_aPrimeSet_iff] at hST
  have hprod_eq : reverse ((S * T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((S * T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      algebraMap K _ ((1 + t ^ 2 * s) * (1 - u ^ 2 * qE)) +
        (2 * t * (1 + u ^ 2 * qE)) • ω + (-4 * t * u) • (E * ω) := by
    change reverse ((1 + t • ω) * (1 + u • E)) * ((1 + t • ω) * (1 + u • E)) = _
    rw [reverse.map_mul, map_add, map_add, reverse.map_one, map_smul, map_smul, hrev_ω, hrev_E,
      smul_neg, ← sub_eq_add_neg]
    exact one_sub_mul_one_add_sq_mul_one_add hω_sq hE_sq hω_E t u
  exact not_mem_gradePair_zero_top_of_add_smul (by omega) (by omega) hω_mem hEω_mem hEω_ne
    _ _ _ (mul_ne_zero (mul_ne_zero (by norm_num) ht0) hu0) (hprod_eq ▸ hST)

/-- Whenever `4 ≤ finrank K V` and `4 ∣ finrank K V` over a characteristic-zero field,
`bPrimeSet Q` is not closed under multiplication. -/
theorem exists_bPrimeSet_not_mul_closed_of_mod_four_eq_zero {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : 4 ≤ finrank K V) (hmod : (finrank K V : ZMod 4) = 0) :
    ∃ S ∈ bPrimeSet Q, ∃ T ∈ bPrimeSet Q, S * T ∉ bPrimeSet Q := by
  obtain ⟨b, hb, haniso, hω_mem, s, _, hω_sq⟩ := exists_ortho_basis_volume hQ
  let ω := basis Q b Finset.univ
  change ω ∈ gradeSubmodule Q (finrank K V) at hω_mem
  change ω * ω = algebraMap K _ s at hω_sq
  have hω_q0 := hmod ▸ gradeSubmodule_le_quatSubspace Q (finrank K V) hω_mem
  have hstar_ω : star ω = ω :=
    mem_quatSubspace_zero_sup_three_iff.mp (Submodule.mem_sup_left hω_q0)
  obtain ⟨t, ht0, hdt⟩ := exists_ne_zero_one_sub_sq_mul s
  let S := oneAddUnit hω_sq t hdt
  have hS : S ∈ bPrimeSet Q := by
    rw [mem_bPrimeSet_iff]
    change star (1 + t • ω) * (1 + t • ω) ∈ gradePair Q 0 (finrank K V)
    rw [star_add, star_one, CliffordAlgebra.star_smul, hstar_ω]
    exact one_add_sq_mem_gradePair_zero_top hω_mem hω_sq t
  let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
  let e₀ : CliffordAlgebra Q := ι Q (b i₀)
  obtain ⟨hstar_e₀, hω_e₀, he₀ω_mem, he₀ω_ne, he₀_sq⟩ :=
    basis_vector_zero_data hb haniso (even_of_mod_four_eq_zero hmod) hn
  change star e₀ = -e₀ at hstar_e₀
  change ω * e₀ = -(e₀ * ω) at hω_e₀
  change e₀ * ω ∈ gradeSubmodule Q (finrank K V - 1) at he₀ω_mem
  change e₀ * ω ≠ 0 at he₀ω_ne
  change e₀ * e₀ = algebraMap K _ (Q (b i₀)) at he₀_sq
  obtain ⟨u, hu0, hdu⟩ := exists_ne_zero_one_sub_sq_mul (Q (b i₀))
  let T := oneAddUnit he₀_sq u hdu
  have hT : T ∈ bPrimeSet Q := by
    rw [mem_bPrimeSet_iff]
    change star (1 + u • e₀) * (1 + u • e₀) ∈ gradePair Q 0 (finrank K V)
    rw [star_add, star_one, CliffordAlgebra.star_smul, hstar_e₀, smul_neg, ← sub_eq_add_neg]
    exact one_sub_mul_one_add_mem_gradePair_zero_top (finrank K V) he₀_sq u
  refine ⟨S, hS, T, hT, fun hST ↦ ?_⟩
  rw [mem_bPrimeSet_iff] at hST
  have hprod_eq : star ((S * T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((S * T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      algebraMap K _ ((1 + t ^ 2 * s) * (1 - u ^ 2 * Q (b i₀))) +
        (2 * t * (1 + u ^ 2 * Q (b i₀))) • ω + (-4 * t * u) • (e₀ * ω) := by
    change star ((1 + t • ω) * (1 + u • e₀)) * ((1 + t • ω) * (1 + u • e₀)) = _
    simp only [star_mul, star_add, star_one, CliffordAlgebra.star_smul, hstar_ω, hstar_e₀, smul_neg]
    rw [← sub_eq_add_neg]
    exact one_sub_mul_one_add_sq_mul_one_add hω_sq he₀_sq hω_e₀ t u
  exact not_mem_gradePair_zero_top_of_add_smul (by omega) (by omega) hω_mem he₀ω_mem he₀ω_ne
    _ _ _ (mul_ne_zero (mul_ne_zero (by norm_num) ht0) hu0) (hprod_eq ▸ hST)

/-- Whenever `4 ≤ finrank K V` and `4 ∣ finrank K V`, `lieAPrimeSubspace Q` is not closed under
the Lie bracket. -/
theorem exists_lieAPrimeSubspace_not_lie_closed_of_mod_four_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (hn : 4 ≤ finrank K V)
    (hmod : (finrank K V : ZMod 4) = 0) :
    ∃ X ∈ lieAPrimeSubspace Q, ∃ Y ∈ lieAPrimeSubspace Q, ⁅X, Y⁆ ∉ lieAPrimeSubspace Q := by
  obtain ⟨b, hb, haniso, hω_mem, _, _, _⟩ := exists_ortho_basis_volume hQ
  let ω := basis Q b Finset.univ
  change ω ∈ gradeSubmodule Q (finrank K V) at hω_mem
  have hrev_ω : reverse ω = ω :=
    (mem_quatSubspace_zero_iff.mp (hmod ▸ gradeSubmodule_le_quatSubspace Q _ hω_mem)).2
  let s₃ : Finset (Fin (finrank K V)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let E : CliffordAlgebra Q := basis Q b s₃
  obtain ⟨hrev_E, hω_E, hEω_mem, hEω_ne, _, _, _⟩ :=
    basis_trivector_data hb haniso (even_of_mod_four_eq_zero hmod) hn
  change reverse E = -E at hrev_E
  change ω * E = -(E * ω) at hω_E
  change E * ω ∈ gradeSubmodule Q (finrank K V - 3) at hEω_mem
  change E * ω ≠ 0 at hEω_ne
  have hX : E ∈ lieAPrimeSubspace Q := by
    rw [mem_lieAPrimeSubspace_iff_reverse_add_self, hrev_E, neg_add_cancel]
    exact Submodule.zero_mem _
  have hY : ω ∈ lieAPrimeSubspace Q := by
    rw [mem_lieAPrimeSubspace_iff_reverse_add_self, hrev_ω, ← two_smul K]
    exact mem_gradePair_iff.mpr (Submodule.mem_sup_right (Submodule.smul_mem _ _ hω_mem))
  refine ⟨E, hX, ω, hY, fun hXY ↦ ?_⟩
  rw [mem_lieAPrimeSubspace_iff_reverse_add_self] at hXY
  have hlie : ⁅E, ω⁆ = (2 : K) • (E * ω) := by
    rw [Ring.lie_def, hω_E, sub_neg_eq_add, two_smul]
  have hrev_Eω : reverse (E * ω) = E * ω := by
    rw [reverse.map_mul, hrev_ω, hrev_E, mul_neg, hω_E, neg_neg]
  have hsum : reverse ⁅E, ω⁆ + ⁅E, ω⁆ = (4 : K) • (E * ω) := by
    rw [hlie, map_smul, hrev_Eω, ← smul_add, ← two_smul K, smul_smul]
    norm_num
  have hproj0 := gradeProj_gradePair_zero_top_eq_zero (k := finrank K V - 3) (n := finrank K V)
    (by omega) (by omega) (hsum ▸ hXY)
  rw [map_smul, gradeProj_eq_self_of_mem hEω_mem] at hproj0
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero (Invertible.ne_zero 2) (Invertible.ne_zero 2)
  exact hEω_ne ((smul_eq_zero.mp hproj0).resolve_left h4)

/-- Whenever `4 ≤ finrank K V` and `4 ∣ finrank K V`, `lieBPrimeSubspace Q` is not closed under
the Lie bracket. -/
theorem exists_lieBPrimeSubspace_not_lie_closed_of_mod_four_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (hn : 4 ≤ finrank K V)
    (hmod : (finrank K V : ZMod 4) = 0) :
    ∃ X ∈ lieBPrimeSubspace Q, ∃ Y ∈ lieBPrimeSubspace Q, ⁅X, Y⁆ ∉ lieBPrimeSubspace Q := by
  obtain ⟨b, hb, haniso, hω_mem, _, _, _⟩ := exists_ortho_basis_volume hQ
  let ω := basis Q b Finset.univ
  change ω ∈ gradeSubmodule Q (finrank K V) at hω_mem
  have hω_q0 := hmod ▸ gradeSubmodule_le_quatSubspace Q (finrank K V) hω_mem
  have hstar_ω : star ω = ω :=
    mem_quatSubspace_zero_sup_three_iff.mp (Submodule.mem_sup_left hω_q0)
  let e₀ : CliffordAlgebra Q := ι Q (b ⟨0, by omega⟩)
  obtain ⟨hstar_e₀, hω_e₀, he₀ω_mem, he₀ω_ne, _⟩ :=
    basis_vector_zero_data hb haniso (even_of_mod_four_eq_zero hmod) hn
  change star e₀ = -e₀ at hstar_e₀
  change ω * e₀ = -(e₀ * ω) at hω_e₀
  change e₀ * ω ∈ gradeSubmodule Q (finrank K V - 1) at he₀ω_mem
  change e₀ * ω ≠ 0 at he₀ω_ne
  have hX : e₀ ∈ lieBPrimeSubspace Q := by
    rw [mem_lieBPrimeSubspace_iff_star_add_self, hstar_e₀, neg_add_cancel]
    exact Submodule.zero_mem _
  have hY : ω ∈ lieBPrimeSubspace Q := by
    rw [mem_lieBPrimeSubspace_iff_star_add_self, hstar_ω, ← two_smul K]
    exact mem_gradePair_iff.mpr (Submodule.mem_sup_right (Submodule.smul_mem _ _ hω_mem))
  refine ⟨e₀, hX, ω, hY, fun hXY ↦ ?_⟩
  rw [mem_lieBPrimeSubspace_iff_star_add_self] at hXY
  have hlie : ⁅e₀, ω⁆ = (2 : K) • (e₀ * ω) := by
    rw [Ring.lie_def, hω_e₀, sub_neg_eq_add, two_smul]
  have hstar_e₀ω : star (e₀ * ω) = e₀ * ω := by
    rw [star_mul, hstar_ω, hstar_e₀, mul_neg, hω_e₀, neg_neg]
  have hsum : star ⁅e₀, ω⁆ + ⁅e₀, ω⁆ = (4 : K) • (e₀ * ω) := by
    rw [hlie, CliffordAlgebra.star_smul, hstar_e₀ω, ← smul_add, ← two_smul K, smul_smul]
    norm_num
  have hproj0 := gradeProj_gradePair_zero_top_eq_zero (k := finrank K V - 1) (n := finrank K V)
    (by omega) (by omega) (hsum ▸ hXY)
  rw [map_smul, gradeProj_eq_self_of_mem he₀ω_mem] at hproj0
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero (Invertible.ne_zero 2) (Invertible.ne_zero 2)
  exact he₀ω_ne ((smul_eq_zero.mp hproj0).resolve_left h4)

/-- On `realCliffordForm 4 0`, `aPrimeSet` is not closed under multiplication. -/
theorem exists_aPrimeSet_not_mul_closed_realCliffordForm_four :
    ∃ S ∈ aPrimeSet (realCliffordForm 4 0), ∃ T ∈ aPrimeSet (realCliffordForm 4 0),
      S * T ∉ aPrimeSet (realCliffordForm 4 0) :=
  exists_aPrimeSet_not_mul_closed_of_mod_four_eq_zero
    (nondegenerate_realCliffordForm 4 0) (by rw [finrank_fin_fun])
    (by rw [finrank_fin_fun]; decide)

/-- On `realCliffordForm 4 0`, `bPrimeSet` is not closed under multiplication. -/
theorem exists_bPrimeSet_not_mul_closed_realCliffordForm_four :
    ∃ S ∈ bPrimeSet (realCliffordForm 4 0), ∃ T ∈ bPrimeSet (realCliffordForm 4 0),
      S * T ∉ bPrimeSet (realCliffordForm 4 0) :=
  exists_bPrimeSet_not_mul_closed_of_mod_four_eq_zero
    (nondegenerate_realCliffordForm 4 0) (by rw [finrank_fin_fun])
    (by rw [finrank_fin_fun]; decide)

/-- On `realCliffordForm 4 0`, `lieAPrimeSubspace` is not closed under the Lie bracket. -/
theorem exists_lieAPrimeSubspace_not_lie_closed_realCliffordForm_four :
    ∃ X ∈ lieAPrimeSubspace (realCliffordForm 4 0),
      ∃ Y ∈ lieAPrimeSubspace (realCliffordForm 4 0),
        ⁅X, Y⁆ ∉ lieAPrimeSubspace (realCliffordForm 4 0) :=
  exists_lieAPrimeSubspace_not_lie_closed_of_mod_four_eq_zero
    (nondegenerate_realCliffordForm 4 0) (by rw [finrank_fin_fun])
    (by rw [finrank_fin_fun]; decide)

/-- On `realCliffordForm 4 0`, `lieBPrimeSubspace` is not closed under the Lie bracket. -/
theorem exists_lieBPrimeSubspace_not_lie_closed_realCliffordForm_four :
    ∃ X ∈ lieBPrimeSubspace (realCliffordForm 4 0),
      ∃ Y ∈ lieBPrimeSubspace (realCliffordForm 4 0),
        ⁅X, Y⁆ ∉ lieBPrimeSubspace (realCliffordForm 4 0) :=
  exists_lieBPrimeSubspace_not_lie_closed_of_mod_four_eq_zero
    (nondegenerate_realCliffordForm 4 0) (by rw [finrank_fin_fun])
    (by rw [finrank_fin_fun]; decide)

/-- On `complexCliffordForm 4`, `aPrimeSet` is not closed under multiplication. -/
theorem exists_aPrimeSet_not_mul_closed_complexCliffordForm_four :
    ∃ S ∈ aPrimeSet (complexCliffordForm 4), ∃ T ∈ aPrimeSet (complexCliffordForm 4),
      S * T ∉ aPrimeSet (complexCliffordForm 4) :=
  exists_aPrimeSet_not_mul_closed_of_mod_four_eq_zero
    (nondegenerate_complexCliffordForm 4) (by rw [finrank_fin_fun])
    (by rw [finrank_fin_fun]; decide)

/-- On `complexCliffordForm 4`, `bPrimeSet` is not closed under multiplication. -/
theorem exists_bPrimeSet_not_mul_closed_complexCliffordForm_four :
    ∃ S ∈ bPrimeSet (complexCliffordForm 4), ∃ T ∈ bPrimeSet (complexCliffordForm 4),
      S * T ∉ bPrimeSet (complexCliffordForm 4) :=
  exists_bPrimeSet_not_mul_closed_of_mod_four_eq_zero
    (nondegenerate_complexCliffordForm 4) (by rw [finrank_fin_fun])
    (by rw [finrank_fin_fun]; decide)

/-- On `complexCliffordForm 4`, `lieAPrimeSubspace` is not closed under the Lie bracket. -/
theorem exists_lieAPrimeSubspace_not_lie_closed_complexCliffordForm_four :
    ∃ X ∈ lieAPrimeSubspace (complexCliffordForm 4),
      ∃ Y ∈ lieAPrimeSubspace (complexCliffordForm 4),
        ⁅X, Y⁆ ∉ lieAPrimeSubspace (complexCliffordForm 4) :=
  exists_lieAPrimeSubspace_not_lie_closed_of_mod_four_eq_zero
    (nondegenerate_complexCliffordForm 4) (by rw [finrank_fin_fun])
    (by rw [finrank_fin_fun]; decide)

/-- On `complexCliffordForm 4`, `lieBPrimeSubspace` is not closed under the Lie bracket. -/
theorem exists_lieBPrimeSubspace_not_lie_closed_complexCliffordForm_four :
    ∃ X ∈ lieBPrimeSubspace (complexCliffordForm 4),
      ∃ Y ∈ lieBPrimeSubspace (complexCliffordForm 4),
        ⁅X, Y⁆ ∉ lieBPrimeSubspace (complexCliffordForm 4) :=
  exists_lieBPrimeSubspace_not_lie_closed_of_mod_four_eq_zero
    (nondegenerate_complexCliffordForm 4) (by rw [finrank_fin_fun])
    (by rw [finrank_fin_fun]; decide)

section ErratumOneRepairs

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Sharp repair: when `finrank K V ≢ 0 (mod 4)` for nondegenerate `Q`, `aPrimeSet Q` equals the
subgroup `aGroup Q`. -/
theorem aPrimeSet_eq_aGroup_of_mod_four_ne_zero (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) :
    aPrimeSet Q = (aGroup Q : Set (CliffordAlgebra Q)ˣ) :=
  aPrimeSet_eq_aGroup_of_mod_four hQ hmod

/-- Sharp repair: when `finrank K V ≢ 0 (mod 4)` for nondegenerate `Q`, `bPrimeSet Q` equals the
subgroup `bGroup Q`. -/
theorem bPrimeSet_eq_bGroup_of_mod_four_ne_zero (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) :
    bPrimeSet Q = (bGroup Q : Set (CliffordAlgebra Q)ˣ) :=
  bPrimeSet_eq_bGroup_of_mod_four hQ hmod

/-- Sharp repair: when `finrank K V ≢ 0 (mod 4)`, `aPrimeSet Q` is closed under multiplication. -/
theorem aPrimeSet_mul_mem_of_mod_four_ne_zero (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) {S T : (CliffordAlgebra Q)ˣ}
    (hS : S ∈ aPrimeSet Q) (hT : T ∈ aPrimeSet Q) : S * T ∈ aPrimeSet Q := by
  have heq := aPrimeSet_eq_aGroup_of_mod_four hQ hmod
  rw [heq] at hS hT ⊢
  exact (aGroup Q).mul_mem hS hT

/-- Sharp repair: when `finrank K V ≢ 0 (mod 4)`, `bPrimeSet Q` is closed under multiplication. -/
theorem bPrimeSet_mul_mem_of_mod_four_ne_zero (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) {S T : (CliffordAlgebra Q)ˣ}
    (hS : S ∈ bPrimeSet Q) (hT : T ∈ bPrimeSet Q) : S * T ∈ bPrimeSet Q := by
  have heq := bPrimeSet_eq_bGroup_of_mod_four hQ hmod
  rw [heq] at hS hT ⊢
  exact (bGroup Q).mul_mem hS hT

/-- Sharp repair: when `finrank K V ≢ 0 (mod 4)` for nondegenerate `Q`, `lieAPrimeSubspace Q`
equals `lieAPlusMinus Q ⊔ center` and is closed under the Lie bracket. -/
theorem lie_mem_lieAPrimeSubspace_of_mod_four_ne_zero (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) {X Y : CliffordAlgebra Q}
    (hX : X ∈ lieAPrimeSubspace Q) (hY : Y ∈ lieAPrimeSubspace Q) :
    ⁅X, Y⁆ ∈ lieAPrimeSubspace Q :=
  lie_mem_lieAPrimeSubspace hQ hmod hX hY

/-- Sharp repair: when `finrank K V ≢ 0 (mod 4)` for nondegenerate `Q`, `lieBPrimeSubspace Q`
equals `lieBPlusMinus Q ⊔ center` and is closed under the Lie bracket. -/
theorem lie_mem_lieBPrimeSubspace_of_mod_four_ne_zero (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 0) {X Y : CliffordAlgebra Q}
    (hX : X ∈ lieBPrimeSubspace Q) (hY : Y ∈ lieBPrimeSubspace Q) :
    ⁅X, Y⁆ ∈ lieBPrimeSubspace Q :=
  lie_mem_lieBPrimeSubspace hQ hmod hX hY

end ErratumOneRepairs

end ErratumOne

/-! ### Erratum 2: Dimension formula for `𝔰^Q = C^{\overline{2}}` -/

section ErratumTwo

/-- On `realCliffordForm 3 0`, `finrank ℝ (lieSpinQ (realCliffordForm 3 0)) = 3 ≠ 4`, refuting the
copied formula in the published summary table. -/
theorem finrank_lieSpinQ_ne_table1_formula_three :
    (finrank ℝ (lieSpinQ (realCliffordForm 3 0)) : ℝ) ≠
      2 ^ (3 - 1 : ℕ) - (2 : ℝ) ^ ((3 : ℝ) / 2 - 1) *
        (Real.sin (Real.pi * 3 / 4) + Real.cos (Real.pi * 3 / 4)) := by
  have hdim : finrank ℝ (lieSpinQ (realCliffordForm 3 0)) = 3 := by
    have hfin : finrank ℝ (Fin (3 + 0) → ℝ) = 3 := by simp
    have hsub : (lieSpinQ (realCliffordForm 3 0)).toSubmodule =
        gradeSubmodule (realCliffordForm 3 0) 2 := by
      rw [← lieSpinStd_eq_lieSpinQ_of_finrank_le_five (realCliffordForm 3 0) (by omega),
        lieSpinStd_toSubmodule]
    change finrank ℝ (lieSpinQ (realCliffordForm 3 0)).toSubmodule = 3
    rw [hsub, finrank_gradeSubmodule_two, hfin]
  have hang : Real.pi * 3 / 4 = Real.pi - Real.pi / 4 := by ring
  have htrig : Real.sin (Real.pi * 3 / 4) + Real.cos (Real.pi * 3 / 4) = 0 := by
    rw [hang, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  rw [hdim, htrig]
  norm_num

/-- Sharp repair: for `0 < finrank K V`, the generalized spin Lie algebra `lieSpinQ Q` has
dimension `2 ^ (n - 2) - 2 ^ (n / 2 - 1) * cos (π n / 4)` (using real exponent `((n : ℝ) - 2)`
matching `finrank_quatSubspace_two_real`). -/
theorem finrank_lieSpinQ_real_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] [FiniteDimensional K V] (Q : QuadraticForm K V) (hn : 0 < finrank K V) :
    (finrank K (lieSpinQ Q) : ℝ) =
      (2 : ℝ) ^ ((finrank K V : ℝ) - 2) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) * Real.cos (Real.pi * finrank K V / 4) := by
  change (finrank K (lieSpinQ Q).toSubmodule : ℝ) = _
  rw [lieSpinQ_toSubmodule]
  exact finrank_quatSubspace_two_real Q hn

/-- Integer-exponent variant of `finrank_lieSpinQ_real_eq`. -/
theorem finrank_lieSpinQ_real_zpow_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] [FiniteDimensional K V] (Q : QuadraticForm K V) (hn : 0 < finrank K V) :
    (finrank K (lieSpinQ Q) : ℝ) =
      (2 : ℝ) ^ ((finrank K V : ℤ) - 2) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) * Real.cos (Real.pi * finrank K V / 4) := by
  rw [finrank_lieSpinQ_real_eq Q hn, ← Real.rpow_intCast (2 : ℝ) ((finrank K V : ℤ) - 2)]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]

end ErratumTwo

/-! ### Erratum 3: Small-dimension display typos (`n = 3` and `n = 5`) -/

section ErratumThree

/-- For any nondegenerate quadratic form of dimension `2 ≤ finrank K V` (`2` invertible),
`pGroup Q ≠ centerUnits Q ⊔ scalarUnits Q` because invertible bivectors lie in `pPlus Q ≤ pGroup Q`
without being central. -/
theorem pGroup_ne_centerUnits_sup_scalarUnits_of_two_le {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : 2 ≤ finrank K V) :
    pGroup Q ≠ centerUnits Q ⊔ scalarUnits Q := by
  have hsc : scalarUnits Q ≤ centerUnits Q := fun _ hT ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_scalarUnits_iff.mp hT)
    exact mem_centerUnits_iff.mpr (hr ▸ Subalgebra.algebraMap_mem _ r)
  rw [sup_eq_left.mpr hsc]
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
  let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let e₀ := ι Q (b i₀)
  let e₁ := ι Q (b i₁)
  have hu₀ : IsUnit e₀ := isUnit_ι_of_ne_zero (haniso i₀)
  have hu₁ : IsUnit e₁ := isUnit_ι_of_ne_zero (haniso i₁)
  let T : (CliffordAlgebra Q)ˣ := (hu₀.mul hu₁).unit
  have hTp : T ∈ pGroup Q := by
    refine pPlusMinus_le_pGroup Q (pPlus_le_pPlusMinus Q (mem_pPlus_iff.mpr ?_))
    change e₀ * e₁ ∈ evenOdd Q 0
    rw [show (0 : ZMod 2) = 1 + 1 from rfl]
    exact evenOdd_mul_le Q 1 1 (Submodule.mul_mem_mul (ι_mem_evenOdd_one Q _)
      (ι_mem_evenOdd_one Q _))
  intro heq
  have hcent := Subalgebra.mem_center_iff.mp (mem_centerUnits_iff.mp (heq ▸ hTp)) e₀
  have hanti : T.val * e₀ = -(e₀ * T.val) := by
    change (e₀ * e₁) * e₀ = -(e₀ * (e₀ * e₁))
    rw [mul_assoc, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (hortho i₁ i₀ h01.symm), mul_neg,
      ← mul_assoc]
  have h0 : (2 : K) • (e₀ * T.val) = 0 := by
    rw [two_smul]
    calc e₀ * T.val + e₀ * T.val = T.val * e₀ + e₀ * T.val := by rw [hcent]
      _ = -(e₀ * T.val) + e₀ * T.val := by rw [hanti]
      _ = 0 := neg_add_cancel _
  exact (hu₀.mul T.isUnit).ne_zero ((isUnit_of_invertible (2 : K)).smul_eq_zero.mp h0)

/-- Counterexample at `n = 3`: `pGroup (realCliffordForm 3 0) ≠ centerUnits ⊔ scalarUnits`. -/
theorem pGroup_ne_centerUnits_sup_scalarUnits_realCliffordForm_three :
    pGroup (realCliffordForm 3 0) ≠
      centerUnits (realCliffordForm 3 0) ⊔ scalarUnits (realCliffordForm 3 0) :=
  pGroup_ne_centerUnits_sup_scalarUnits_of_two_le (nondegenerate_realCliffordForm 3 0)
    (by rw [finrank_fin_fun]; omega)

/-- Sharp repair: for any nondegenerate quadratic form in odd dimension (in particular `n = 3`),
`pGroup Q = centerUnits Q ⊔ pPlus Q` (`Z^× C^{(0)×}`). -/
theorem pGroup_eq_centerUnits_sup_pPlus_of_odd {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hodd : Odd (finrank K V)) :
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

/-- Sharp repair specialized to `n = 3`: `pGroup Q = centerUnits Q ⊔ pPlus Q`. -/
theorem pGroup_eq_centerUnits_sup_pPlus_of_finrank_eq_three {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : finrank K V = 3) :
    pGroup Q = centerUnits Q ⊔ pPlus Q :=
  pGroup_eq_centerUnits_sup_pPlus_of_odd hQ (hn ▸ by decide)

/-- Counterexample at `n = 5`: `gammaAdj` of `quatSubspace _ 2` equals `qGroup`, not `qPlusMinus`.
-/
theorem gammaAdj_quatSubspace_two_ne_qPlusMinus_realCliffordForm_five :
    gammaAdj (realCliffordForm 5 0) (quatSubspace (realCliffordForm 5 0) 2) ≠
      qPlusMinus (realCliffordForm 5 0) := by
  have h := quatStabilizer_chain_of_four_le_and_mod_four_odd
    (nondegenerate_realCliffordForm 5 0) (by rw [finrank_fin_fun]; omega)
    (Or.inl (by rw [finrank_fin_fun]; decide))
  rw [h.2.2.1 2]
  exact h.2.1.ne'

/-- Sharp repair for the `n = 5` chain: the twisted-adjoint stabilizer `Γ̌(C^{\overline{2}})`
equals `qPlusMinus Q`, whereas the adjoint stabilizer `Γ(C^{\overline{2}})` equals `qGroup Q`. -/
theorem gammaCheck_quatSubspace_two_eq_qPlusMinus_of_finrank_eq_five {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (hn : finrank K V = 5) :
    gammaCheck Q (quatSubspace Q 2) = qPlusMinus Q := by
  rw [gammaCheck_quatSubspace_two_of_three_le hQ (by omega),
    ite_eq_right (by rw [hn]; decide)]

/-- In dimension `5` over a characteristic-zero field, `Γ(C^{\overline{2}}) = qGroup Q`. -/
theorem gammaAdj_quatSubspace_two_eq_qGroup_of_finrank_eq_five {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : finrank K V = 5) :
    gammaAdj Q (quatSubspace Q 2) = qGroup Q :=
  (quatStabilizer_chain_of_four_le_and_mod_four_odd hQ (by omega)
    (Or.inl (by rw [hn]; decide))).2.2.1 2

end ErratumThree

/-! ### Erratum 4: Vector-product length bound at `n = 1` -/

section ErratumFour

private lemma scalar_two_mem_lipschitzEven_realCliffordForm_one :
    Units.map (algebraMap ℝ (CliffordAlgebra (realCliffordForm 1 0))).toMonoidHom
      (Units.mk0 (2 : ℝ) two_ne_zero) ∈ lipschitzEven (realCliffordForm 1 0) := by
  let Q := realCliffordForm 1 0
  refine mem_lipschitzEven_iff.mpr ⟨?_, mem_pPlus_iff.mpr ?_⟩
  · refine unitsMap_algebraMap_mem_lipschitzGroup ⟨Pi.single 0 1, ?_⟩ _
    rw [realCliffordForm_zero_single_one]
    exact isUnit_one
  · exact one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨2, rfl⟩)

private lemma scalar_two_not_prod_le_one_realCliffordForm_one (l : List (Fin (1 + 0) → ℝ))
    (hlen : l.length ≤ 1) :
    (l.map (ι (realCliffordForm 1 0))).prod ≠ algebraMap ℝ _ 2 := by
  let Q := realCliffordForm 1 0
  intro hprod
  cases l with
  | nil =>
    have h12 : (1 : ℝ) = 2 := algebraMap_injective Q (by simpa using hprod.symm)
    norm_num at h12
  | cons v tl =>
    simp only [List.length_cons] at hlen
    obtain rfl : tl = [] := List.length_eq_zero_iff.mp (by omega)
    change (List.map (ι Q) [v]).prod = algebraMap ℝ _ 2 at hprod
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hv_odd : (algebraMap ℝ (CliffordAlgebra Q) 2) ∈ evenOdd Q 1 :=
      hprod ▸ ι_mem_evenOdd_one Q v
    have h0_even : (algebraMap ℝ (CliffordAlgebra Q) 2) ∈ evenOdd Q 0 :=
      one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨2, rfl⟩)
    have hbot : (algebraMap ℝ (CliffordAlgebra Q) 2) ∈ evenOdd Q 0 ⊓ evenOdd Q 1 :=
      ⟨h0_even, hv_odd⟩
    rw [(evenOdd_isCompl Q).inf_eq_bot, Submodule.mem_bot] at hbot
    have h20 : (2 : ℝ) = 0 := algebraMap_injective Q (hbot.trans (map_zero _).symm)
    norm_num at h20

/-- Counterexample at `n = 1` for `Γ^±`: `2 • 1 ∈ lipschitzGroup (realCliffordForm 1 0)` cannot be
written as a product of at most `1` invertible vector. -/
theorem exists_lipschitzGroup_not_prod_le_one_realCliffordForm_one :
    ∃ T ∈ lipschitzGroup (realCliffordForm 1 0),
      ¬ ∃ l : List (Fin (1 + 0) → ℝ), l.length ≤ 1 ∧
        (∀ v ∈ l, IsUnit (ι (realCliffordForm 1 0) v)) ∧
        (l.map (ι (realCliffordForm 1 0))).prod = T := by
  let T : (CliffordAlgebra (realCliffordForm 1 0))ˣ :=
    Units.map (algebraMap ℝ (CliffordAlgebra (realCliffordForm 1 0))).toMonoidHom
      (Units.mk0 (2 : ℝ) two_ne_zero)
  refine ⟨T, (mem_lipschitzEven_iff.mp scalar_two_mem_lipschitzEven_realCliffordForm_one).1, ?_⟩
  rintro ⟨l, hlen, _, hprod⟩
  exact scalar_two_not_prod_le_one_realCliffordForm_one l hlen hprod

/-- Counterexample at `n = 1` for `Γ^+`: `2 • 1 ∈ lipschitzEven (realCliffordForm 1 0)` cannot be
written as a product of an even number `≤ 1` of invertible vectors. -/
theorem exists_lipschitzEven_not_even_prod_le_one_realCliffordForm_one :
    ∃ T ∈ lipschitzEven (realCliffordForm 1 0),
      ¬ ∃ l : List (Fin (1 + 0) → ℝ), Even l.length ∧ l.length ≤ 1 ∧
        (∀ v ∈ l, IsUnit (ι (realCliffordForm 1 0) v)) ∧
        (l.map (ι (realCliffordForm 1 0))).prod = T := by
  let T : (CliffordAlgebra (realCliffordForm 1 0))ˣ :=
    Units.map (algebraMap ℝ (CliffordAlgebra (realCliffordForm 1 0))).toMonoidHom
      (Units.mk0 (2 : ℝ) two_ne_zero)
  refine ⟨T, scalar_two_mem_lipschitzEven_realCliffordForm_one, ?_⟩
  rintro ⟨l, _, hlen, _, hprod⟩
  exact scalar_two_not_prod_le_one_realCliffordForm_one l hlen hprod

section ErratumFourRepairs

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- Over a field, a vector `v` has invertible Clifford image `ι Q v` iff `Q v ≠ 0`. -/
theorem isUnit_ι_iff_ne_zero (v : V) : IsUnit (ι Q v) ↔ Q v ≠ 0 := by
  refine ⟨fun hu h0 ↦ ?_, isUnit_ι_of_ne_zero⟩
  obtain ⟨u, hu⟩ := hu
  have hsq : (u : CliffordAlgebra Q) * u = 0 := by rw [hu, ι_sq_scalar, h0, map_zero]
  have hmul := congrArg ((u⁻¹ : (CliffordAlgebra Q)ˣ).val * ·) hsq
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hmul
  have hone : (1 : CliffordAlgebra Q) ≠ 0 := by
    simpa using prod_map_ι_ofFn_ne_zero Q (Fin.elim0 : Fin 0 → V) linearIndependent_empty_type
  exact hone (by rw [← Units.inv_mul u, hmul, mul_zero])

variable [Invertible (2 : K)] [FiniteDimensional K V]

/-- Sharp repair for all `n ≥ 1`: for a nondegenerate form with `1 ≤ finrank K V`, `T ∈ Γ^±`
iff `T` is a product of at most `max (finrank K V) 2` invertible vectors. -/
theorem mem_lipschitzGroup_iff_exists_prod_le_max_two (hQ : Q.Nondegenerate)
    (hn : 1 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzGroup Q ↔
      ∃ l : List V, l.length ≤ max (finrank K V) 2 ∧ (∀ v ∈ l, IsUnit (ι Q v)) ∧
        (l.map (ι Q)).prod = T := by
  rw [mem_lipschitzGroup_iff_exists_vector_prod_le_max_two hQ hn]
  constructor <;> rintro ⟨l, hlen, hl, hprod⟩
  · exact ⟨l, hlen, fun v hv ↦ (isUnit_ι_iff_ne_zero v).mpr (hl v hv), hprod.symm⟩
  · exact ⟨l, hlen, fun v hv ↦ (isUnit_ι_iff_ne_zero v).mp (hl v hv), hprod.symm⟩

/-- Sharp repair for `n ≥ 2`: for a nondegenerate form with `2 ≤ finrank K V`, `T ∈ Γ^±` iff `T`
is a product of at most `finrank K V` invertible vectors. -/
theorem mem_lipschitzGroup_iff_exists_prod_le_finrank (hQ : Q.Nondegenerate)
    (hn : 2 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzGroup Q ↔
      ∃ l : List V, l.length ≤ finrank K V ∧ (∀ v ∈ l, IsUnit (ι Q v)) ∧
        (l.map (ι Q)).prod = T := by
  rw [mem_lipschitzGroup_iff_exists_prod_le_max_two hQ (by omega), max_eq_left hn]

/-- Sharp repair for all `n ≥ 1`: for a nondegenerate form with `1 ≤ finrank K V`, `T ∈ Γ^+`
iff `T` is a product of an even number `≤ max (finrank K V) 2` of invertible vectors. -/
theorem mem_lipschitzEven_iff_exists_even_prod_le_max_two (hQ : Q.Nondegenerate)
    (hn : 1 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzEven Q ↔
      ∃ l : List V, Even l.length ∧ l.length ≤ max (finrank K V) 2 ∧
        (∀ v ∈ l, IsUnit (ι Q v)) ∧ (l.map (ι Q)).prod = T := by
  rw [mem_lipschitzEven_iff_exists_even_vector_prod_le_max_two hQ hn]
  constructor <;> rintro ⟨l, heven, hlen, hl, hprod⟩
  · exact ⟨l, heven, hlen, fun v hv ↦ (isUnit_ι_iff_ne_zero v).mpr (hl v hv), hprod.symm⟩
  · exact ⟨l, heven, hlen, fun v hv ↦ (isUnit_ι_iff_ne_zero v).mp (hl v hv), hprod.symm⟩

/-- Sharp repair for `n ≥ 2`: for a nondegenerate form with `2 ≤ finrank K V`, `T ∈ Γ^+` iff `T`
is a product of an even number `≤ finrank K V` of invertible vectors. -/
theorem mem_lipschitzEven_iff_exists_even_prod_le_finrank (hQ : Q.Nondegenerate)
    (hn : 2 ≤ finrank K V) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ lipschitzEven Q ↔
      ∃ l : List V, Even l.length ∧ l.length ≤ finrank K V ∧ (∀ v ∈ l, IsUnit (ι Q v)) ∧
        (l.map (ι Q)).prod = T := by
  rw [mem_lipschitzEven_iff_exists_even_prod_le_max_two hQ (by omega), max_eq_left hn]

end ErratumFourRepairs

end ErratumFour

end Papers.arxiv_2205_06045
