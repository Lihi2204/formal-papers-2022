module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00086.Defs
public import Papers.arxiv_2210_00086.CheckSolution
public import Papers.arxiv_2210_00086.RationalBase
public import PaperLib.NumberTheory.Polynomial.LacunaryPolynomial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Gap, Block-Structure, and Maximum-Span Bounds for a Single Equation (`arXiv:2210.00086`, §3.1–3.3)

This module formalizes Sections 3.1–3.3 of Mandel–Ushakov (`arXiv:2210.00086v2`), proving:

1. **Block decomposition and shifting (`§3.1`)**:
   - `exists_blockDecomp_of_isZeroSubsum` and `exists_isBlockStructure_of_isSolution`: existence of
     a pairwise-disjoint cover by minimal zero-subsum blocks.
   - `isSolution_add_sum_blockDelta` and `isBlockStructure_add_sum_blockDelta` (`Lemma 3.2`,
     `le:shift-blocks`): shifting blocks by integer multiples of `blockDelta I` preserves
     solutions and block structures.
2. **Gap bounds (`§3.2`, `Lemma 3.3`, `le:gap-bound`)**:
   - `gapBoundReal`, `isGapBound_of_hasIntCoeffs`, `gapEq_le_ceil_gapBoundReal`: lacunary height
     gap bound via Voutier's Corollary 2 (`NumberField.voutierSimpleLowerBound`).
   - `gapEq_le_uniformSize_cube_of_hasIntCoeffs` (`O(size^3(E))`),
     `gapEq_le_uniformSize_pow_six` (general rational-coefficient bound via `clearDenomEq`),
     `gapEq_le_fixedBaseSize_of_hasIntCoeffs` (`O(size(E))` for fixed base), and
     `gapEq_le_fixedBaseSize_of_ratBase` (`O(size(E))` uniformly across rational bases).
3. **Maximum-span bounds and bounded `NP`-certificates (`§3.2–3.3`)**:
   - `blockSpan_le_card_mul_gapEq` and `maxSpanEq_le_mul_gapEq` (`Lemma 3.4`, `le:max-span`),
     together with uniform (`O(size^4(E))` / `O(size^8(E))`), fixed-base (`O(size^2(E))`),
     and rational-base (`O(size(E))`) bounds.
   - `exists_bounded_solution_of_isHomogeneous` (`Theorem 3.5`, `th:Semenov-NP`): bounded
     nonnegative solution `0 ≤ x_j ≤ maxSpanEq E`.
-/

public section

namespace Papers.arxiv_2210_00086

open Polynomial PaperLib PaperLib.Polynomial

/-! ### Section 3.1: Block Decomposition and Block Shifting (`le:shift-blocks`) -/

private lemma isZeroSubsum_sdiff {k : ℕ} {E : ExpEquation k} {x : Fin k → ℤ}
    {S I : Finset (Fin k)} (hIS : I ⊆ S) (hS : E.IsZeroSubsum x S)
    (hI : E.IsZeroSubsum x I) : E.IsZeroSubsum x (S \ I) := by
  rw [ExpEquation.isZeroSubsum_iff] at hS hI ⊢
  have hsplit := Finset.sum_sdiff hIS (f := fun j ↦ E.lhsCoeff 0 j * (E.base 0) ^ (x j))
  rw [hI, hS, add_zero] at hsplit; exact hsplit

private lemma exists_blockDecomp_aux {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ) :
    ∀ n : ℕ, ∀ S : Finset (Fin k), S.card = n → E.IsZeroSubsum x S →
      ∃ ℬ : Finset (Finset (Fin k)),
        (∀ I ∈ ℬ, E.IsBlock x I) ∧
        (ℬ : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        ℬ.biUnion id = S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp, by simp⟩
    · classical
      let cand : Finset (Finset (Fin k)) :=
        S.powerset.filter (fun I ↦ I.Nonempty ∧ E.IsZeroSubsum x I)
      have hS_mem : S ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hS_ne, hS⟩
      obtain ⟨I₀, hI₀_mem, hI₀_min⟩ := Finset.exists_min_image cand Finset.card ⟨S, hS_mem⟩
      have hI₀_sub : I₀ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₀_mem).1
      have hI₀_ne : I₀.Nonempty := (Finset.mem_filter.mp hI₀_mem).2.1
      have hI₀_zero : E.IsZeroSubsum x I₀ := (Finset.mem_filter.mp hI₀_mem).2.2
      have hI₀_block : E.IsBlock x I₀ := by
        refine (ExpEquation.isBlock_iff E x I₀).mpr
          ⟨hI₀_ne, hI₀_zero, fun J hJ_ne hJ_ssub hJ_z ↦ ?_⟩
        have hJ_mem : J ∈ cand := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hJ_ssub.subset.trans hI₀_sub), hJ_ne, hJ_z⟩
        have hle := hI₀_min J hJ_mem; have hlt := Finset.card_lt_card hJ_ssub; omega
      have hsdiff_lt : (S \ I₀).card < n := by
        rw [← hcard, Finset.card_sdiff_of_subset hI₀_sub]
        have hpos : 0 < I₀.card := Finset.card_pos.mpr hI₀_ne
        have hle : I₀.card ≤ S.card := Finset.card_le_card hI₀_sub; omega
      obtain ⟨ℬ', hℬ'_blk, hℬ'_disj, hℬ'_uni⟩ :=
        ih (S \ I₀).card hsdiff_lt (S \ I₀) rfl (isZeroSubsum_sdiff hI₀_sub hS hI₀_zero)
      refine ⟨insert I₀ ℬ', fun I hI ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hI with rfl | hI'
        · exact hI₀_block
        · exact hℬ'_blk I hI'
      · rw [Finset.coe_insert]
        refine hℬ'_disj.insert fun I hI _ ↦ ?_
        have hI_sub : I ⊆ S \ I₀ := hℬ'_uni ▸ Finset.subset_biUnion_of_mem id hI
        exact disjoint_sdiff_self_right.mono_right hI_sub
      · rw [Finset.biUnion_insert, id_eq, hℬ'_uni, Finset.union_sdiff_of_subset hI₀_sub]

/-- Every index subset `S : Finset (Fin k)` satisfying condition `(B1)` (`IsZeroSubsum`) admits a
pairwise-disjoint cover by blocks (`IsBlock`). -/
theorem exists_blockDecomp_of_isZeroSubsum {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (S : Finset (Fin k)) (hS : E.IsZeroSubsum x S) :
    ∃ ℬ : Finset (Finset (Fin k)),
      (∀ I ∈ ℬ, E.IsBlock x I) ∧
      (ℬ : Set (Finset (Fin k))).PairwiseDisjoint id ∧
      ℬ.biUnion id = S :=
  exists_blockDecomp_aux E x S.card S rfl hS

/-- Every solution `x` of a homogeneous equation `E` admits a block structure `ℬ`. -/
theorem exists_isBlockStructure_of_isSolution {k : ℕ} {E : ExpEquation k}
    (hHom : E.IsHomogeneous) {x : Fin k → ℤ} (hx : E.IsSolution x) :
    ∃ ℬ : Finset (Finset (Fin k)), E.IsBlockStructure x ℬ := by
  have huniv : E.IsZeroSubsum x Finset.univ := by
    rw [ExpEquation.isZeroSubsum_iff]
    have hx0 := (ExpSystem.isSolution_iff E x).mp hx 0
    rwa [ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom 0] at hx0
  obtain ⟨ℬ, h1, h2, h3⟩ := exists_blockDecomp_of_isZeroSubsum E x Finset.univ huniv
  exact ⟨ℬ, (ExpEquation.isBlockStructure_iff E x ℬ).mpr ⟨h1, h2, h3⟩⟩

private lemma sum_mul_blockDelta_eq {k : ℕ} {ℬ : Finset (Finset (Fin k))}
    (hdisj : (ℬ : Set (Finset (Fin k))).PairwiseDisjoint id)
    (b : Finset (Fin k) → ℤ) {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℬ) {i : Fin k} (hi : i ∈ I₀) :
    ∑ I ∈ ℬ, b I * blockDelta I i = b I₀ := by
  rw [Finset.sum_eq_single I₀]
  · simp [blockDelta_def, hi]
  · intro I hI hne
    have hni : i ∉ I := Finset.disjoint_right.mp (hdisj hI hI₀ hne) hi
    simp [blockDelta_def, hni]
  · exact fun habs ↦ absurd hI₀ habs

private lemma isZeroSubsum_add_const_of_subset {k : ℕ} {E : ExpEquation k} {x x' : Fin k → ℤ}
    {I₀ J : Finset (Fin k)} (hJI₀ : J ⊆ I₀) (c : ℤ)
    (hx' : ∀ i ∈ I₀, x' i = x i + c) :
    E.IsZeroSubsum x' J ↔ E.IsZeroSubsum x J := by
  have hbase0 : E.base 0 ≠ 0 := E.base_ne_zero 0
  have hpow0 : (E.base 0) ^ c ≠ 0 := zpow_ne_zero c hbase0
  rw [ExpEquation.isZeroSubsum_iff, ExpEquation.isZeroSubsum_iff]
  have hsum : (∑ i ∈ J, E.lhsCoeff 0 i * (E.base 0) ^ (x' i)) =
      (∑ i ∈ J, E.lhsCoeff 0 i * (E.base 0) ^ (x i)) * (E.base 0) ^ c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hx' i (hJI₀ hi), zpow_add₀ hbase0, mul_assoc]
  rw [hsum, mul_eq_zero, or_iff_left hpow0]

/-- Shifting each block `I ∈ ℬ` of a block structure by an arbitrary integer `b I` preserves the
block structure (`Lemma 3.2`). -/
theorem isBlockStructure_add_sum_blockDelta {k : ℕ} {E : ExpEquation k} {x : Fin k → ℤ}
    {ℬ : Finset (Finset (Fin k))} (hℬ : E.IsBlockStructure x ℬ) (b : Finset (Fin k) → ℤ) :
    E.IsBlockStructure (fun i ↦ x i + ∑ I ∈ ℬ, b I * blockDelta I i) ℬ := by
  obtain ⟨hblk, hdisj, huni⟩ := (ExpEquation.isBlockStructure_iff E x ℬ).mp hℬ
  set x' : Fin k → ℤ := fun i ↦ x i + ∑ I ∈ ℬ, b I * blockDelta I i
  refine (ExpEquation.isBlockStructure_iff E x' ℬ).mpr ⟨fun I₀ hI₀ ↦ ?_, hdisj, huni⟩
  obtain ⟨hI₀_ne, hI₀_z, hI₀_min⟩ := (ExpEquation.isBlock_iff E x I₀).mp (hblk I₀ hI₀)
  have hx'_on : ∀ i ∈ I₀, x' i = x i + b I₀ := fun i hi ↦ by
    simp only [x', sum_mul_blockDelta_eq hdisj b hI₀ hi]
  refine (ExpEquation.isBlock_iff E x' I₀).mpr ⟨hI₀_ne, ?_, fun J hJ_ne hJ_ssub ↦ ?_⟩
  · exact (isZeroSubsum_add_const_of_subset Finset.Subset.rfl (b I₀) hx'_on).mpr hI₀_z
  · rw [isZeroSubsum_add_const_of_subset hJ_ssub.subset (b I₀) hx'_on]
    exact hI₀_min J hJ_ne hJ_ssub

/-- **Lemma 3.2 (`le:shift-blocks`)**: shifting each block `I ∈ ℬ` of a homogeneous equation
solution `x` by an arbitrary integer `b I` yields another solution of `E`. -/
theorem isSolution_add_sum_blockDelta {k : ℕ} {E : ExpEquation k} (hHom : E.IsHomogeneous)
    {x : Fin k → ℤ} {ℬ : Finset (Finset (Fin k))} (hℬ : E.IsBlockStructure x ℬ)
    (b : Finset (Fin k) → ℤ) :
    E.IsSolution (fun i ↦ x i + ∑ I ∈ ℬ, b I * blockDelta I i) := by
  have hℬ' := isBlockStructure_add_sum_blockDelta hℬ b
  obtain ⟨hblk', hdisj', huni'⟩ := (ExpEquation.isBlockStructure_iff E _ ℬ).mp hℬ'
  rw [ExpSystem.isSolution_iff]; intro i
  rw [Subsingleton.elim i 0, ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom 0, ← huni',
    Finset.sum_biUnion (fun I₁ hI₁ I₂ hI₂ hne ↦ hdisj' hI₁ hI₂ hne)]
  exact Finset.sum_eq_zero fun I hI ↦ ((ExpEquation.isBlock_iff E _ I).mp (hblk' I hI)).2.1

/-! ### Section 3.2: Lacunary Height Gap Bound (`le:gap-bound`) -/

/-- Explicit real-valued gap threshold from Lemma 3.3 (`eq:gap-ineq`, `main.tex:651–654`)
using Voutier's Corollary 2 lower bound `NumberField.voutierSimpleLowerBound`. -/
noncomputable def gapBoundReal {k : ℕ} (E : ExpEquation k) : ℝ :=
  (E.baseDeg 0 : ℝ) +
    (1 / NumberField.voutierSimpleLowerBound (E.baseDeg 0)) *
      (Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) +
        ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
          Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1))

theorem gapBoundReal_def {k : ℕ} (E : ExpEquation k) :
    gapBoundReal E =
      (E.baseDeg 0 : ℝ) +
        (1 / NumberField.voutierSimpleLowerBound (E.baseDeg 0)) *
          (Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) +
            ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
              Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1)) := by
  rfl

private lemma one_le_abs_int_add_one (z : ℤ) : (1 : ℝ) ≤ (|z| : ℝ) + 1 := by
  linarith [abs_nonneg (z : ℝ)]

private lemma log_coord_sum_nonneg {k : ℕ} (E : ExpEquation k) :
    0 ≤ ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
      Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1) :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun h _ ↦
    Real.log_nonneg (one_le_abs_int_add_one (E.lhsCoord 0 j h).num)

private lemma baseDeg_lt_gapBoundReal {k : ℕ} (hk : 2 ≤ k) (E : ExpEquation k) :
    (E.baseDeg 0 : ℝ) < gapBoundReal E := by
  rw [gapBoundReal_def]
  have hd : 1 ≤ E.baseDeg 0 := E.one_le_baseDeg 0
  have hv : 0 < NumberField.voutierSimpleLowerBound (E.baseDeg 0) :=
    NumberField.voutierSimpleLowerBound_pos hd
  have hlog1 : 0 < Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < E.baseDeg 0 * k))
  have hmul : 0 < (1 / NumberField.voutierSimpleLowerBound (E.baseDeg 0)) *
      (Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) +
        ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
          Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1)) :=
    mul_pos (by positivity) (add_pos_of_pos_of_nonneg hlog1 (log_coord_sum_nonneg E))
  linarith

theorem gapBoundReal_nonneg {k : ℕ} (E : ExpEquation k) : 0 ≤ gapBoundReal E := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [gapBoundReal_def]
    simp only [CharP.cast_eq_zero, mul_zero, Real.log_zero, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    exact Nat.cast_nonneg _
  · rw [gapBoundReal_def]
    have hv := NumberField.voutierSimpleLowerBound_pos (E.one_le_baseDeg 0)
    have hlog1 : 0 ≤ Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos (E.one_le_baseDeg 0) hk)
    have hmul : 0 ≤ (1 / NumberField.voutierSimpleLowerBound (E.baseDeg 0)) *
        (Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) +
          ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
            Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1)) :=
      mul_nonneg (by positivity) (add_nonneg hlog1 (log_coord_sum_nonneg E))
    linarith [Nat.cast_nonneg (α := ℝ) (E.baseDeg 0)]

private lemma nat_sum_add_one_le_prod {ι : Type*} (s : Finset ι) (u : ι → ℕ) :
    (∑ a ∈ s, u a) + 1 ≤ ∏ a ∈ s, (u a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hprod_ge : 1 ≤ ∏ b ∈ s, (u b + 1) := Finset.one_le_prod fun _ _ ↦ Nat.le_add_left 1 _
    nlinarith

private lemma natDegree_sum_monomial_mul_X_pow_lt {d : ℕ} (hd : 1 ≤ d) (f : Fin d → ℤ)
    {e M : ℕ} (he : e ≤ M) :
    ((∑ h : Fin d, Polynomial.monomial (h : ℕ) (f h)) * X ^ e).natDegree ≤ (d - 1) + M := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [Polynomial.coeff_mul_X_pow']; split_ifs with hne
  · rw [Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]; intro heq; have := h.isLt; omega
  · rfl

private lemma support_card_sum_monomial_mul_X_pow_le {d : ℕ} (f : Fin d → ℤ) (e : ℕ) :
    ((∑ h : Fin d, Polynomial.monomial (h : ℕ) (f h)) * X ^ e).support.card ≤ d := by
  have hsub : ((∑ h : Fin d, Polynomial.monomial (h : ℕ) (f h)) * X ^ e).support ⊆
      Finset.univ.image (fun h : Fin d ↦ (h : ℕ) + e) := fun n hn ↦ by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_mul_X_pow'] at hn; split_ifs at hn with hne
    · rw [Polynomial.finsetSum_coeff] at hn
      obtain ⟨h, _, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [Polynomial.coeff_monomial_apply] at hh
      by_cases heq : (h : ℕ) = n - e
      · exact Finset.mem_image.mpr ⟨h, Finset.mem_univ h, by omega⟩
      · simp [heq] at hh
    · exact absurd rfl hn
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma support_card_finset_sum_le' {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((Finset.card_le_card (Polynomial.support_add (p := f a) (q := ∑ i ∈ s, f i))).trans
      (Finset.card_union_le _ _)).trans (Nat.add_le_add_left ih _)

private lemma log_natAbsMax_sum_le {k : ℕ} (E : ExpEquation k) (e : Fin k → ℕ)
    {P : ℤ[X]} (hP_ne : P ≠ 0)
    (hP_eq : P = ∑ j : Fin k,
      (∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
        Polynomial.monomial (h : ℕ) (E.lhsCoord 0 j h).num) * X ^ e j) :
    Real.log (natAbsMax P : ℝ) ≤
      ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
        Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1) := by
  have hH_pos : 1 ≤ natAbsMax P := Polynomial.one_le_natAbsMax_of_ne_zero hP_ne
  have hH_le : natAbsMax P ≤
      ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
        (E.lhsCoord 0 j h).num.natAbs := by
    rw [hP_eq]
    refine (Polynomial.natAbsMax_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Polynomial.natAbsMax_mul_X_pow]
    refine (Polynomial.natAbsMax_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    refine Polynomial.natAbsMax_le_iff.mpr fun m ↦ ?_
    rw [Polynomial.coeff_monomial_apply]; split_ifs <;> simp
  have h1 : (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
        (E.lhsCoord 0 j h).num.natAbs) + 1 ≤
      ∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base 0)).natDegree,
        ((E.lhsCoord 0 j h).num.natAbs + 1) := by
    calc (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
            (E.lhsCoord 0 j h).num.natAbs) + 1
        = (∑ p : Fin k × Fin (minpoly ℚ (E.base 0)).natDegree,
            (E.lhsCoord 0 p.1 p.2).num.natAbs) + 1 := by rw [Fintype.sum_prod_type]
      _ ≤ ∏ p : Fin k × Fin (minpoly ℚ (E.base 0)).natDegree,
            ((E.lhsCoord 0 p.1 p.2).num.natAbs + 1) := nat_sum_add_one_le_prod _ _
      _ = ∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base 0)).natDegree,
            ((E.lhsCoord 0 j h).num.natAbs + 1) := Fintype.prod_prod_type _
  have hH_prod : (natAbsMax P : ℝ) ≤
      ∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base 0)).natDegree,
        ((|(E.lhsCoord 0 j h).num| : ℝ) + 1) := by
    have hcast : (natAbsMax P : ℝ) ≤
        ∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base 0)).natDegree,
          (((E.lhsCoord 0 j h).num.natAbs : ℝ) + 1) := by
      exact_mod_cast hH_le.trans (le_trans (Nat.le_succ _) h1)
    refine hcast.trans_eq (Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun h _ ↦ ?_)
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hpos_prod : ∀ j : Fin k, ∀ h : Fin (minpoly ℚ (E.base 0)).natDegree,
      (0 : ℝ) < (|(E.lhsCoord 0 j h).num| : ℝ) + 1 := fun j h ↦
    lt_of_lt_of_le zero_lt_one (one_le_abs_int_add_one (E.lhsCoord 0 j h).num)
  calc Real.log (natAbsMax P : ℝ)
      ≤ Real.log (∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base 0)).natDegree,
          ((|(E.lhsCoord 0 j h).num| : ℝ) + 1)) :=
        Real.log_le_log (by exact_mod_cast hH_pos) hH_prod
    _ = ∑ j : Fin k, Real.log (∏ h : Fin (minpoly ℚ (E.base 0)).natDegree,
          ((|(E.lhsCoord 0 j h).num| : ℝ) + 1)) :=
        Real.log_prod (fun j _ ↦ (Finset.prod_pos fun h _ ↦ hpos_prod j h).ne')
    _ = ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
          Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1) :=
        Finset.sum_congr rfl fun j _ ↦ Real.log_prod (fun h _ ↦ (hpos_prod j h).ne')

/-- **Lemma 3.3 (`le:gap-bound`)**: for any homogeneous equation `E` with integer coefficients and
non-root-of-unity base `E.base 0`, `Nat.ceil (gapBoundReal E)` satisfies `E.IsGapBound`. -/
theorem isGapBound_of_hasIntCoeffs {k : ℕ} {E : ExpEquation k} (hHom : E.IsHomogeneous)
    (hNonROU : ¬IsOfFinOrder (E.base 0)) (hInt : E.HasIntCoeffs) :
    E.IsGapBound (Nat.ceil (gapBoundReal E)) := by
  rw [ExpEquation.isGapBound_iff]
  intro x S₁ S₂ h₁ h₂ hx hdisj hunion hgap
  have hk2 : 2 ≤ k := by
    have hcard : k = S₁.card + S₂.card := by
      calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
        _ = (S₁ ∪ S₂).card := by rw [hunion]
        _ = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have h1 := Finset.card_pos.mpr h₁; have h2 := Finset.card_pos.mpr h₂; omega
  set d := E.baseDeg 0; have hd : 1 ≤ d := E.one_le_baseDeg 0
  set α := E.base 0; have hα0 : α ≠ 0 := E.base_ne_zero 0
  have hα_alg : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  set m₀ : ℤ := (blockSet x S₁).min' (h₁.image x)
  set m₁ : ℤ := (blockSet x S₁).max' (h₁.image x)
  set m₂ : ℤ := (blockSet x S₂).min' (h₂.image x)
  have hm₀_le_m₁ : m₀ ≤ m₁ := Finset.min'_le _ m₁ (Finset.max'_mem _ _)
  have hceil_lt : (gapBoundReal E) < (m₂ - m₁ : ℝ) := by
    have hlt : ((Nat.ceil (gapBoundReal E) : ℤ) : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := by exact_mod_cast hgap
    push_cast at hlt; linarith [Nat.le_ceil (gapBoundReal E)]
  have hd_lt_int : (d : ℤ) < m₂ - m₁ := by
    exact_mod_cast (baseDeg_lt_gapBoundReal hk2 E).trans hceil_lt
  have hm₀_lt_m₂ : m₀ < m₂ := by omega
  have hx_S₁_ge : ∀ j ∈ S₁, m₀ ≤ x j := fun j hj ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem x hj)
  have hx_S₁_le : ∀ j ∈ S₁, x j ≤ m₁ := fun j hj ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem x hj)
  have hx_S₂_ge : ∀ j ∈ S₂, m₂ ≤ x j := fun j hj ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem x hj)
  set r : ℕ := (m₂ - m₀).toNat
  let f : Fin k → ℤ[X] := fun j ↦
    ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
      Polynomial.monomial (h : ℕ) (E.lhsCoord 0 j h).num
  let P₀ : ℤ[X] := ∑ j ∈ S₁, f j * X ^ (x j - m₀).toNat
  let P₁ : ℤ[X] := ∑ j ∈ S₂, f j * X ^ (x j - m₂).toNat
  let P : ℤ[X] := P₀ + X ^ r * P₁
  have hP_eq : P = ∑ j : Fin k, f j * X ^ (x j - m₀).toNat := by
    have hS₂_mul : X ^ r * P₁ = ∑ j ∈ S₂, f j * X ^ (x j - m₀).toNat := by
      dsimp only [P₁]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 := hx_S₂_ge j hj
      rw [← mul_assoc, mul_comm (X ^ r), mul_assoc, ← pow_add,
        show r + (x j - m₂).toNat = (x j - m₀).toNat by omega]
    dsimp only [P]; rw [hS₂_mul, ← Finset.sum_union hdisj, hunion]
  have hP₀_deg_le : P₀.natDegree ≤ (d - 1) + (m₁ - m₀).toNat := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    have h1 := hx_S₁_ge j hj; have h2 := hx_S₁_le j hj
    exact natDegree_sum_monomial_mul_X_pow_lt hd _ (by omega)
  have hP₀_deg_lt : P₀.natDegree < r := by
    have hr_z : (r : ℤ) = m₂ - m₀ := Int.toNat_of_nonneg (by omega)
    have hm_z : ((m₁ - m₀).toNat : ℤ) = m₁ - m₀ := Int.toNat_of_nonneg (by omega)
    have hle_z : (P₀.natDegree : ℤ) ≤ ((d - 1 : ℕ) : ℤ) + ((m₁ - m₀).toNat : ℤ) := by
      exact_mod_cast hP₀_deg_le
    have hd_z : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    omega
  have haeval_f : ∀ j : Fin k, aeval α (f j) = E.lhsCoeff 0 j := fun j ↦ by
    rw [ExpSystem.lhsCoeff_def]; simp only [f, map_sum, Polynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hden := (ExpSystem.hasIntCoeffs_iff E).mp hInt |>.1 0 j h
    have hq : ((E.lhsCoord 0 j h).num : ℚ) = E.lhsCoord 0 j h := by
      have := (E.lhsCoord 0 j h).num_div_den; rwa [hden, Nat.cast_one, div_one] at this
    rw [eq_intCast, ← Rat.cast_intCast, hq]
  have haeval_sub : ∀ (S : Finset (Fin k)) (m : ℤ), (∀ j ∈ S, m ≤ x j) →
      aeval α (∑ j ∈ S, f j * X ^ (x j - m).toNat) =
        (∑ j ∈ S, E.lhsCoeff 0 j * α ^ (x j)) * α ^ (-m) := fun S m hm ↦ by
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_X, haeval_f j, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm j hj)), sub_eq_add_neg, zpow_add₀ hα0, mul_assoc]
  have hP_aeval : aeval α P = 0 := by
    rw [hP_eq, haeval_sub Finset.univ m₀ fun j _ ↦ ?_]
    · have hx0 := (ExpSystem.isSolution_iff E x).mp hx 0
      rw [ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom 0] at hx0; rw [hx0, zero_mul]
    · rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ j) with h1' | h2'
      · exact hx_S₁_ge j h1'
      · exact le_of_lt (lt_of_lt_of_le hm₀_lt_m₂ (hx_S₂_ge j h2'))
  have hsplit : aeval α P₀ = 0 ∧ aeval α P₁ = 0 := by
    refine (Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_div_voutierSimple_lt
      hα_alg hα0 hNonROU (d := d) le_rfl (Or.inr hP₀_deg_lt) ?_).mp hP_aeval
    intro hP₀ hP₁
    have hcard_ge : 2 ≤ P.support.card :=
      Polynomial.two_le_card_support_of_add_X_pow_mul hP₀ hP₁ hP₀_deg_lt
    have hcard_le : P.support.card ≤ d * k := by
      rw [hP_eq]
      refine (support_card_finset_sum_le' _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ support_card_sum_monomial_mul_X_pow_le _ _).trans ?_
      simp [d, ExpSystem.baseDeg_def, mul_comm]
    have hP_ne : P ≠ 0 := Polynomial.support_nonempty.mp (Finset.card_pos.mp (by omega))
    have hcard_R1 : (0 : ℝ) < (P.support.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (P.support.card : ℝ) := by exact_mod_cast hcard_ge
      linarith
    have hcard_R2 : (P.support.card : ℝ) - 1 ≤ (d : ℝ) * (k : ℝ) := by
      have : (P.support.card : ℝ) ≤ (d : ℝ) * (k : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hlog_card : Real.log ((P.support.card : ℝ) - 1) ≤ Real.log ((d : ℝ) * (k : ℝ)) :=
      Real.log_le_log hcard_R1 hcard_R2
    have hlog_H := log_natAbsMax_sum_le E (fun j ↦ (x j - m₀).toNat) hP_ne hP_eq
    have hv_pos := NumberField.voutierSimpleLowerBound_pos hd
    have hdiv_le : (Real.log ((P.support.card : ℝ) - 1) + Real.log (natAbsMax P : ℝ)) /
          NumberField.voutierSimpleLowerBound d ≤ gapBoundReal E - (d : ℝ) := by
      have heq : (Real.log ((d : ℝ) * (k : ℝ)) +
          ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
            Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1)) /
          NumberField.voutierSimpleLowerBound d = gapBoundReal E - (d : ℝ) := by
        rw [gapBoundReal_def, show E.baseDeg 0 = d from rfl]; ring
      rw [← heq]
      exact div_le_div_of_nonneg_right (add_le_add hlog_card hlog_H) hv_pos.le
    have hr_sub : gapBoundReal E - (d : ℝ) < (r : ℝ) - (P₀.natDegree : ℝ) := by
      have hP₀_R : (P₀.natDegree : ℝ) ≤ (d : ℝ) - 1 + (m₁ - m₀ : ℝ) := by
        have h1 : (P₀.natDegree : ℝ) ≤ ((d - 1 : ℕ) : ℝ) + ((m₁ - m₀).toNat : ℝ) := by
          exact_mod_cast hP₀_deg_le
        rw [Nat.cast_sub hd, Nat.cast_one] at h1
        have h3 : ((m₁ - m₀).toNat : ℝ) = (m₁ - m₀ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hm₀_le_m₁)
        linarith
      have hr_R : (r : ℝ) = (m₂ - m₀ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hm₀_lt_m₂.le)
      linarith
    exact hdiv_le.trans_lt hr_sub
  have hS₁_zero : E.IsZeroSubsum x S₁ := by
    rw [ExpEquation.isZeroSubsum_iff]
    have h0 := haeval_sub S₁ m₀ hx_S₁_ge; rw [h0] at hsplit
    exact (mul_eq_zero.mp hsplit.1).resolve_right (zpow_ne_zero (-m₀) hα0)
  have hS₂_zero : E.IsZeroSubsum x S₂ := by
    rw [ExpEquation.isZeroSubsum_iff]
    have h0 := haeval_sub S₂ m₂ hx_S₂_ge; rw [h0] at hsplit
    exact (mul_eq_zero.mp hsplit.2).resolve_right (zpow_ne_zero (-m₂) hα0)
  obtain ⟨ℬ₁, hℬ₁_blk, hℬ₁_disj, hℬ₁_uni⟩ := exists_blockDecomp_of_isZeroSubsum E x S₁ hS₁_zero
  obtain ⟨ℬ₂, hℬ₂_blk, hℬ₂_disj, hℬ₂_uni⟩ := exists_blockDecomp_of_isZeroSubsum E x S₂ hS₂_zero
  refine ⟨ℬ₁ ∪ ℬ₂, (ExpEquation.isBlockStructure_iff E x _).mpr ⟨?_, ?_, ?_⟩,
    ⟨ℬ₁, Finset.subset_union_left, hℬ₁_uni⟩, ⟨ℬ₂, Finset.subset_union_right, hℬ₂_uni⟩⟩
  · intro I hI; rcases Finset.mem_union.mp hI with hI1 | hI2
    · exact hℬ₁_blk I hI1
    · exact hℬ₂_blk I hI2
  · rw [Finset.coe_union]
    refine hℬ₁_disj.union hℬ₂_disj fun I₁ hI₁ I₂ hI₂ _ ↦ hdisj.mono
      (hℬ₁_uni ▸ Finset.subset_biUnion_of_mem id hI₁)
      (hℬ₂_uni ▸ Finset.subset_biUnion_of_mem id hI₂)
  · rw [Finset.union_biUnion, hℬ₁_uni, hℬ₂_uni, hunion]

/-- Any homogeneous equation with non-root-of-unity base admits an `IsGapBound` witness, so
`gapEq E` itself satisfies `E.IsGapBound`. -/
theorem isGapBound_gapEq {k : ℕ} {E : ExpEquation k} (hHom : E.IsHomogeneous)
    (hNonROU : ¬IsOfFinOrder (E.base 0)) : E.IsGapBound (gapEq E) := by
  have hceil : E.IsGapBound (Nat.ceil (gapBoundReal (clearDenomEq E))) := by
    rw [← clearDenomEq_isGapBound_iff]
    exact isGapBound_of_hasIntCoeffs ((clearDenomSystem_isHomogeneous_iff E).mpr hHom)
      hNonROU (clearDenomSystem_hasIntCoeffs E)
  rw [gapEq_def]
  exact Nat.sInf_mem (s := {n : ℕ | E.IsGapBound n}) ⟨_, hceil⟩

/-- `gapEq E ≤ Nat.ceil (gapBoundReal E)` for integer-coefficient homogeneous equations. -/
theorem gapEq_le_ceil_gapBoundReal {k : ℕ} {E : ExpEquation k} (hHom : E.IsHomogeneous)
    (hNonROU : ¬IsOfFinOrder (E.base 0)) (hInt : E.HasIntCoeffs) :
    gapEq E ≤ Nat.ceil (gapBoundReal E) :=
  Nat.sInf_le (isGapBound_of_hasIntCoeffs hHom hNonROU hInt)

private lemma gapEq_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) (E : ExpEquation k) : gapEq E = 0 := by
  have h0 : E.IsGapBound 0 := fun x S₁ S₂ h₁ h₂ _ hdisj _ _ ↦ by
    have hcard : S₁.card + S₂.card ≤ k := by
      have hu : (S₁ ∪ S₂).card ≤ k := by simpa using Finset.card_le_univ (S₁ ∪ S₂)
      rwa [Finset.card_union_of_disjoint hdisj] at hu
    have := Finset.card_pos.mpr h₁; have := Finset.card_pos.mpr h₂; omega
  rw [gapEq_def, Nat.sInf_eq_zero]; exact Or.inl h0

private lemma inv_voutierSimpleLowerBound_le {d : ℕ} (hd : 1 ≤ d) :
    1 / NumberField.voutierSimpleLowerBound d ≤ 9 * (d : ℝ) ^ 2 := by
  rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | hd2
  · rw [NumberField.voutierSimpleLowerBound_one, Nat.cast_one, one_pow, mul_one,
      div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_two_gt_d9]
  · rw [NumberField.voutierSimpleLowerBound_of_two_le hd2, one_div_div]
    set t : ℝ := Real.log (3 * (d : ℝ))
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have ht_nn : 0 ≤ t := Real.log_nonneg (by linarith)
    have ht3 : t ^ 3 / 6 ≤ 3 * (d : ℝ) := by
      have hexp := Real.sum_le_exp_of_nonneg ht_nn 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hexp
      simp only [Nat.factorial, pow_zero, Nat.cast_one, div_one, pow_one] at hexp
      have hexp_eq : Real.exp t = 3 * (d : ℝ) := Real.exp_log (by linarith)
      have hterm0 : 0 ≤ 1 + t + t ^ 2 / ((2 : ℕ) : ℝ) := by positivity
      have h6 : ((2 * 1 * 3 : ℕ) : ℝ) = 6 := by norm_num
      linarith
    have hcub : t ^ 3 ≤ 18 * (d : ℝ) := by linarith
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    calc (d : ℝ) * t ^ 3 / 2 ≤ (d : ℝ) * (18 * (d : ℝ)) / 2 := by gcongr
      _ = 9 * (d : ℝ) ^ 2 := by ring

private lemma log_coord_sum_le_fixedBaseSize {k : ℕ} (E : ExpEquation k) :
    ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
      Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1) ≤ fixedBaseSize E := by
  rw [fixedBaseSize_def, Fin.sum_univ_one]
  have hrhs_nn : 0 ≤ ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree, ratBitSize (E.rhsCoord 0 h) :=
    Finset.sum_nonneg fun _ _ ↦ le_trans zero_le_one (one_le_ratBitSize _)
  have hsum_lhs : ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
      Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1) ≤
      ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree, ratBitSize (E.lhsCoord 0 j h) := by
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
    set q := E.lhsCoord 0 j h
    have hnum_eq : |(q.num : ℝ)| + 1 = (q.num.natAbs : ℝ) + 1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hlog_pos : 0 ≤ Real.logb 2 ((q.num.natAbs : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) q.num.natAbs])
    have hlog2_le : Real.log 2 ≤ 1 := by
      have hlt : Real.log 2 < Real.log (Real.exp 1) :=
        Real.log_lt_log two_pos (by linarith [Real.exp_one_gt_d9])
      rw [Real.log_exp] at hlt; exact hlt.le
    have hlog_eq : Real.log (|(q.num : ℝ)| + 1) =
        Real.log 2 * Real.logb 2 ((q.num.natAbs : ℝ) + 1) := by
      rw [Real.logb, hnum_eq]
      have hne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hne]
    have hden_nn : 0 ≤ Real.logb 2 ((q.den : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [(by exact_mod_cast q.pos : (1 : ℝ) ≤ q.den)])
    rw [hlog_eq, ratBitSize_def]
    calc Real.log 2 * Real.logb 2 ((q.num.natAbs : ℝ) + 1)
        ≤ 1 * Real.logb 2 ((q.num.natAbs : ℝ) + 1) := mul_le_mul_of_nonneg_right hlog2_le hlog_pos
      _ ≤ Real.logb 2 ((q.num.natAbs : ℝ) + 1) + Real.logb 2 ((q.den : ℝ) + 1) := by linarith
  linarith

private lemma log_baseDeg_mul_vars_le_fixedBaseSize {k : ℕ} (hk : 1 ≤ k) (E : ExpEquation k) :
    Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) ≤ fixedBaseSize E := by
  have hd : 1 ≤ E.baseDeg 0 := E.one_le_baseDeg 0
  have hlog_le : Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) ≤ (E.baseDeg 0 : ℝ) * (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (E.baseDeg 0 : ℝ) * (k : ℝ))]
  rw [fixedBaseSize_def, Fin.sum_univ_one]
  have hl : (E.baseDeg 0 : ℝ) * (k : ℝ) ≤
      ∑ j : Fin k, ∑ _h : Fin (minpoly ℚ (E.base 0)).natDegree,
        ratBitSize (E.lhsCoord 0 j _h) := by
    calc (E.baseDeg 0 : ℝ) * (k : ℝ)
        = ∑ _j : Fin k, ∑ _h : Fin (minpoly ℚ (E.base 0)).natDegree, (1 : ℝ) := by
            simp [ExpSystem.baseDeg_def, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ one_le_ratBitSize _
  have hr : 0 ≤ ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree, ratBitSize (E.rhsCoord 0 h) :=
    Finset.sum_nonneg fun _ _ ↦ le_trans zero_le_one (one_le_ratBitSize _)
  linarith

private lemma log_deg_mul_vars_add_coord_le {k : ℕ} (hk : 1 ≤ k) (E : ExpEquation k) :
    Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) +
      ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
        Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1) ≤ 2 * fixedBaseSize E := by
  linarith [log_baseDeg_mul_vars_le_fixedBaseSize hk E, log_coord_sum_le_fixedBaseSize E]

/-- Uniform polynomial gap bound (`Lemma 3.3`, `O(size^3(E))`) for integer-coefficient
equations with a universal constant `C > 0` independent of `E` and `k`. -/
theorem gapEq_le_uniformSize_cube_of_hasIntCoeffs :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (E : ExpEquation k), E.IsHomogeneous → ¬IsOfFinOrder (E.base 0) →
        E.HasIntCoeffs → (gapEq E : ℝ) ≤ C * (uniformSize E + 1) ^ 3 := by
  refine ⟨20, by norm_num, fun {k} E hHom hNonROU hInt ↦ ?_⟩
  rcases le_or_gt k 1 with hk1 | hk2
  · rw [gapEq_eq_zero_of_le_one hk1 E, Nat.cast_zero]
    have hu : 0 ≤ uniformSize E := by
      linarith [fixedBaseSize_add_two_le_uniformSize E 0, zero_le_fixedBaseSize E]
    positivity
  · have hceil : (gapEq E : ℝ) < gapBoundReal E + 1 :=
      (Nat.cast_le.mpr (gapEq_le_ceil_gapBoundReal hHom hNonROU hInt)).trans_lt
        (Nat.ceil_lt_add_one (gapBoundReal_nonneg E))
    have hd_lt : (E.baseDeg 0 : ℝ) < uniformSize E := natDegree_lt_uniformSize E 0
    have hfb_le : fixedBaseSize E + 2 ≤ uniformSize E := fixedBaseSize_add_two_le_uniformSize E 0
    have hfb_nn : 0 ≤ fixedBaseSize E := zero_le_fixedBaseSize E
    have hk1' : 1 ≤ k := by omega
    have hsum_le := log_deg_mul_vars_add_coord_le hk1' E
    have hsum_nn : 0 ≤ Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) +
        ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
          Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1) :=
      add_nonneg (Real.log_nonneg (by exact_mod_cast Nat.mul_pos (E.one_le_baseDeg 0) hk1'))
        (log_coord_sum_nonneg E)
    have hprod_le : (1 / NumberField.voutierSimpleLowerBound (E.baseDeg 0)) *
        (Real.log ((E.baseDeg 0 : ℝ) * (k : ℝ)) +
          ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
            Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1)) ≤
        9 * (E.baseDeg 0 : ℝ) ^ 2 * (2 * fixedBaseSize E) :=
      mul_le_mul (inv_voutierSimpleLowerBound_le (E.one_le_baseDeg 0)) hsum_le hsum_nn
        (by positivity)
    have hd_sq : (E.baseDeg 0 : ℝ) ^ 2 ≤ uniformSize E ^ 2 := by
      have hd_nn : 0 ≤ (E.baseDeg 0 : ℝ) := Nat.cast_nonneg _; nlinarith
    have hcube1 : 9 * (E.baseDeg 0 : ℝ) ^ 2 * (2 * fixedBaseSize E) ≤ 18 * uniformSize E ^ 3 := by
      nlinarith
    have hgb_le : gapBoundReal E + 1 ≤ uniformSize E + 18 * uniformSize E ^ 3 + 1 := by
      rw [gapBoundReal_def]; linarith
    have hfinal : uniformSize E + 18 * uniformSize E ^ 3 + 1 ≤ 20 * (uniformSize E + 1) ^ 3 := by
      nlinarith
    linarith

/-- Uniform polynomial gap bound (`O(size^6(E))`) for general rational-coefficient homogeneous
equations via `clearDenomEq` (`Lemma 3.3`). -/
theorem gapEq_le_uniformSize_pow_six :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (E : ExpEquation k), E.IsHomogeneous → ¬IsOfFinOrder (E.base 0) →
        (gapEq E : ℝ) ≤ C * (uniformSize E + 1) ^ 6 := by
  obtain ⟨C₀, hC₀, hbound⟩ := gapEq_le_uniformSize_cube_of_hasIntCoeffs
  refine ⟨8 * C₀, by positivity, fun {k} E hHom hNonROU ↦ ?_⟩
  have hle := hbound (clearDenomEq E) ((clearDenomSystem_isHomogeneous_iff E).mpr hHom)
    hNonROU (clearDenomSystem_hasIntCoeffs E)
  rw [gapEq_clearDenomEq] at hle
  have hu_nn : 0 ≤ uniformSize E := by
    linarith [fixedBaseSize_add_two_le_uniformSize E 0, zero_le_fixedBaseSize E]
  have huc_nn : 0 ≤ uniformSize (clearDenomEq E) := by
    linarith [fixedBaseSize_add_two_le_uniformSize (clearDenomEq E) 0,
      zero_le_fixedBaseSize (clearDenomEq E)]
  have hsz2 : uniformSize (clearDenomEq E) + 1 ≤ 2 * (uniformSize E + 1) ^ 2 := by
    nlinarith [uniformSize_clearDenomSystem_le E]
  have hcube : (uniformSize (clearDenomEq E) + 1) ^ 3 ≤ 8 * (uniformSize E + 1) ^ 6 := by
    calc (uniformSize (clearDenomEq E) + 1) ^ 3
        ≤ (2 * (uniformSize E + 1) ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hsz2 3
      _ = 8 * (uniformSize E + 1) ^ 6 := by ring
  calc (gapEq E : ℝ) ≤ C₀ * (uniformSize (clearDenomEq E) + 1) ^ 3 := hle
    _ ≤ C₀ * (8 * (uniformSize E + 1) ^ 6) := mul_le_mul_of_nonneg_left hcube hC₀.le
    _ = 8 * C₀ * (uniformSize E + 1) ^ 6 := by ring

/-- Fixed-base linear gap bound (`O(size(E))`) for integer-coefficient homogeneous equations with
a fixed non-root-of-unity base `α`. -/
theorem gapEq_le_fixedBaseSize_of_hasIntCoeffs {α : AlgebraicClosure ℚ} (hα : ¬IsOfFinOrder α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (E : ExpEquation k), E.base 0 = α → E.IsHomogeneous → E.HasIntCoeffs →
        (gapEq E : ℝ) ≤ C * (fixedBaseSize E + 1) := by
  set d₀ : ℕ := (minpoly ℚ α).natDegree
  have hd₀ : 1 ≤ d₀ := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hv₀ : 0 < NumberField.voutierSimpleLowerBound d₀ :=
    NumberField.voutierSimpleLowerBound_pos hd₀
  refine ⟨(d₀ : ℝ) + 1 + 2 / NumberField.voutierSimpleLowerBound d₀, by positivity,
    fun {k} E hbase hHom hInt ↦ ?_⟩
  rcases le_or_gt k 1 with hk1 | hk2
  · rw [gapEq_eq_zero_of_le_one hk1 E, Nat.cast_zero]
    have hfb := zero_le_fixedBaseSize E; positivity
  · have hNonROU : ¬IsOfFinOrder (E.base 0) := hbase ▸ hα
    have hceil : (gapEq E : ℝ) < gapBoundReal E + 1 :=
      (Nat.cast_le.mpr (gapEq_le_ceil_gapBoundReal hHom hNonROU hInt)).trans_lt
        (Nat.ceil_lt_add_one (gapBoundReal_nonneg E))
    have hd_eq : E.baseDeg 0 = d₀ := by rw [ExpSystem.baseDeg_def, hbase]
    have hsum_le := log_deg_mul_vars_add_coord_le (by omega) E
    have hgb : gapBoundReal E ≤ (d₀ : ℝ) + (2 / NumberField.voutierSimpleLowerBound d₀) *
        fixedBaseSize E := by
      rw [gapBoundReal_def, hd_eq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity :
        0 ≤ 1 / NumberField.voutierSimpleLowerBound d₀)
      rw [hd_eq] at hmul
      linarith [show (1 / NumberField.voutierSimpleLowerBound d₀) * (2 * fixedBaseSize E) =
        (2 / NumberField.voutierSimpleLowerBound d₀) * fixedBaseSize E by ring]
    have hfb_nn := zero_le_fixedBaseSize E
    have hd₀_nn : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg _
    have hmul_le : (2 / NumberField.voutierSimpleLowerBound d₀) * fixedBaseSize E ≤
        ((d₀ : ℝ) + 1 + 2 / NumberField.voutierSimpleLowerBound d₀) * fixedBaseSize E :=
      mul_le_mul_of_nonneg_right (by linarith) hfb_nn
    have hrhs_eq : ((d₀ : ℝ) + 1 + 2 / NumberField.voutierSimpleLowerBound d₀) *
        (fixedBaseSize E + 1) =
        ((d₀ : ℝ) + 1 + 2 / NumberField.voutierSimpleLowerBound d₀) * fixedBaseSize E +
          ((d₀ : ℝ) + 1 + 2 / NumberField.voutierSimpleLowerBound d₀) := by ring
    have hv_nn : 0 ≤ 2 / NumberField.voutierSimpleLowerBound d₀ := by positivity
    linarith

/-- Uniform linear fixed-base gap bound (`O(size(E))`) across all rational bases
`q ∈ ℚ \ {-1, 0, 1}` using `NumberField.voutierSimpleLowerBound 1 = Real.log 2`. -/
theorem gapEq_le_fixedBaseSize_of_ratBase :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (E : ExpEquation k) (q : ℚ),
        E.base 0 = (q : AlgebraicClosure ℚ) → q ∉ ({-1, 0, 1} : Set ℚ) →
        E.IsHomogeneous → E.HasIntCoeffs →
        (gapEq E : ℝ) ≤ C * (fixedBaseSize E + 1) := by
  refine ⟨4, by norm_num, fun {k} E q hbase hq hHom hInt ↦ ?_⟩
  rcases le_or_gt k 1 with hk1 | hk2
  · rw [gapEq_eq_zero_of_le_one hk1 E, Nat.cast_zero]
    have hfb := zero_le_fixedBaseSize E; positivity
  · have hNonROU : ¬IsOfFinOrder (E.base 0) := by
      intro hfin; obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      rw [hbase] at hpow
      have hq_abs : |q| ^ m = 1 := by rw [← abs_pow, (by exact_mod_cast hpow : q ^ m = 1), abs_one]
      have hq1 : |q| = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_one₀ (abs_nonneg q) hlt hm.ne').ne hq_abs
        · exact (one_lt_pow₀ hgt hm.ne').ne' hq_abs
      rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hq1 with rfl | rfl <;>
        exact hq (by simp)
    have hceil : (gapEq E : ℝ) < gapBoundReal E + 1 :=
      (Nat.cast_le.mpr (gapEq_le_ceil_gapBoundReal hHom hNonROU hInt)).trans_lt
        (Nat.ceil_lt_add_one (gapBoundReal_nonneg E))
    have hd1 : E.baseDeg 0 = 1 := by
      rw [ExpSystem.baseDeg_def, hbase,
        show (q : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) q from
          (map_ratCast (algebraMap ℚ (AlgebraicClosure ℚ)) q).symm,
        minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hk1' : 1 ≤ k := by omega
    have hsum_le := log_deg_mul_vars_add_coord_le hk1' E
    have hv1 : 1 / NumberField.voutierSimpleLowerBound 1 < 2 := by
      rw [NumberField.voutierSimpleLowerBound_one, div_lt_iff₀ (Real.log_pos one_lt_two)]
      linarith [Real.log_two_gt_d9]
    have hgb : gapBoundReal E ≤ 1 + 4 * fixedBaseSize E := by
      rw [gapBoundReal_def, hd1, Nat.cast_one]
      have h1 : (1 / NumberField.voutierSimpleLowerBound 1) *
          (Real.log ((1 : ℝ) * (k : ℝ)) +
            ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree,
              Real.log ((|(E.lhsCoord 0 j h).num| : ℝ) + 1)) ≤
          2 * (2 * fixedBaseSize E) := by
        refine mul_le_mul hv1.le ?_ ?_ (by positivity)
        · rwa [hd1, Nat.cast_one] at hsum_le
        · exact add_nonneg (Real.log_nonneg (by rw [one_mul]; exact_mod_cast hk1'))
            (log_coord_sum_nonneg E)
      linarith
    have hfb_nn := zero_le_fixedBaseSize E
    linarith

/-! ### Section 3.2–3.3: Maximum Span Bounds (`le:max-span`) and `th:Semenov-NP` -/

private lemma blockSet_shift_span {k : ℕ} (x x' : Fin k → ℤ) (I : Finset (Fin k))
    (hI : I.Nonempty) (c : ℤ) (hx' : ∀ i ∈ I, x' i = x i + c) :
    blockSpan x' I hI = blockSpan x I hI := by
  have himg : blockSet x' I = (blockSet x I).image (· + c) := by
    ext v; simp only [blockSet_def, Finset.mem_image]; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨x i, ⟨i, hi, rfl⟩, (hx' i hi).symm⟩
    · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, hx' i hi⟩
  have hmax : (blockSet x' I).max' (hI.image x') = (blockSet x I).max' (hI.image x) + c := by
    refine le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ ?_) (Finset.le_max' _ _ ?_)
    · rw [himg] at hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      linarith [Finset.le_max' _ u hu]
    · obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp (Finset.max'_mem (blockSet x I) (hI.image x))
      rw [← hix, ← hx' i hi]; exact Finset.mem_image_of_mem x' hi
  have hmin : (blockSet x' I).min' (hI.image x') = (blockSet x I).min' (hI.image x) + c := by
    refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun v hv ↦ ?_)
    · obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp (Finset.min'_mem (blockSet x I) (hI.image x))
      rw [← hix, ← hx' i hi]; exact Finset.mem_image_of_mem x' hi
    · rw [himg] at hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      linarith [Finset.min'_le _ u hu]
  rw [blockSpan_def, blockSpan_def, hmax, hmin]; congr 1; omega

/-- **Lemma 3.4 (`le:max-span`, block form)**: every block `I` of any solution `x` of a
homogeneous equation `E` with non-root-of-unity base satisfies
`blockSpan x I hI ≤ (I.card - 1) * gapEq E`. -/
theorem blockSpan_le_card_mul_gapEq {k : ℕ} {E : ExpEquation k} (hHom : E.IsHomogeneous)
    (hNonROU : ¬IsOfFinOrder (E.base 0)) {x : Fin k → ℤ} (hx : E.IsSolution x)
    {I : Finset (Fin k)} (hI : I.Nonempty) (hBlock : E.IsBlock x I) :
    blockSpan x I hI ≤ (I.card - 1) * gapEq E := by
  by_cases hcard1 : I.card ≤ 1
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (le_antisymm hcard1 (Finset.card_pos.mpr hI))
    subst hj₀
    simp only [blockSpan_def, blockSet_def, Finset.image_singleton, Finset.max'_singleton,
      Finset.min'_singleton, sub_self, Int.toNat_zero]
    exact Nat.zero_le _
  · have hcard2 : 2 ≤ I.card := by omega
    have huniv_z : E.IsZeroSubsum x Finset.univ := by
      rw [ExpEquation.isZeroSubsum_iff]
      have hx0 := (ExpSystem.isSolution_iff E x).mp hx 0
      rwa [ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom 0] at hx0
    have hsdiff_z : E.IsZeroSubsum x (Finset.univ \ I) :=
      isZeroSubsum_sdiff (Finset.subset_univ I) huniv_z
        ((ExpEquation.isBlock_iff E x I).mp hBlock).2.1
    obtain ⟨ℬ', hℬ'_blk, hℬ'_disj, hℬ'_uni⟩ :=
      exists_blockDecomp_of_isZeroSubsum E x (Finset.univ \ I) hsdiff_z
    let ℬ : Finset (Finset (Fin k)) := insert I ℬ'
    have hℬ_struct : E.IsBlockStructure x ℬ := by
      refine (ExpEquation.isBlockStructure_iff E x ℬ).mpr ⟨fun J hJ ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hJ with rfl | hJ'
        · exact hBlock
        · exact hℬ'_blk J hJ'
      · rw [Finset.coe_insert]
        refine hℬ'_disj.insert fun J hJ _ ↦ disjoint_sdiff_self_right.mono_right
          (hℬ'_uni ▸ Finset.subset_biUnion_of_mem id hJ)
      · rw [Finset.biUnion_insert, id_eq, hℬ'_uni,
          Finset.union_sdiff_of_subset (Finset.subset_univ I)]
    set mI_min : ℤ := (blockSet x I).min' (hI.image x)
    let b : Finset (Fin k) → ℤ := fun J ↦
      if hJ : J ∈ ℬ then
        if J = I then 0
        else mI_min - (blockSet x J).max' ((hℬ_struct.1 J hJ).1.image x) - (gapEq E : ℤ) - 1
      else 0
    let x' : Fin k → ℤ := fun j ↦ x j + ∑ J ∈ ℬ, b J * blockDelta J j
    have hx' : E.IsSolution x' := isSolution_add_sum_blockDelta hHom hℬ_struct b
    have hℬ'_struct := isBlockStructure_add_sum_blockDelta hℬ_struct b
    have hx'_on_I : ∀ i ∈ I, x' i = x i := fun i hi ↦ by
      have hbI : b I = 0 := by simp [b, ℬ]
      have hsum := sum_mul_blockDelta_eq hℬ_struct.2.1 b (Finset.mem_insert_self I ℬ') hi
      dsimp only [x']; rw [hsum, hbI, add_zero]
    have hspan_eq : blockSpan x' I hI = blockSpan x I hI :=
      blockSet_shift_span x x' I hI 0 (fun i hi ↦ by rw [hx'_on_I i hi, add_zero])
    have hBlock' : E.IsBlock x' I := hℬ'_struct.1 I (Finset.mem_insert_self I ℬ')
    have hx'_out : ∀ j : Fin k, j ∉ I → x' j + (gapEq E : ℤ) < mI_min := fun j hj ↦ by
      obtain ⟨J, hJ, hjJ⟩ := Finset.mem_biUnion.mp (hℬ_struct.2.2.symm ▸ Finset.mem_univ j)
      have hJ_ne : J ≠ I := fun heq ↦ hj (heq ▸ hjJ)
      have hsum := sum_mul_blockDelta_eq hℬ_struct.2.1 b hJ hjJ
      have hbJ : b J = mI_min - (blockSet x J).max' ((hℬ_struct.1 J hJ).1.image x) -
          (gapEq E : ℤ) - 1 := by simp [b, hJ, hJ_ne]
      have hle_max : x j ≤ (blockSet x J).max' ((hℬ_struct.1 J hJ).1.image x) :=
        Finset.le_max' _ (x j) (Finset.mem_image_of_mem x hjJ)
      have hx'j : x' j = x j + b J := by dsimp only [x']; rw [hsum]
      linarith
    let m : ℕ := I.card
    let e₀ : Fin m ≃ I := I.equivFin.symm
    let e : Fin m ≃ I := (Tuple.sort (fun r ↦ x' (e₀ r))).trans e₀
    let emb : Fin m → Fin k := fun r ↦ (e r : Fin k)
    have hy_mono : Monotone (fun r : Fin m ↦ x' (emb r)) := fun _ _ hr ↦
      Tuple.monotone_sort (fun r ↦ x' (e₀ r)) hr
    have himg_eq : Finset.univ.image (fun r : Fin m ↦ x' (emb r)) = blockSet x' I := by
      rw [blockSet_def]; ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨emb r, (e r).2, hr⟩,
        fun ⟨j, hj, hv⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simp [emb, hv]⟩⟩
    have hgap_eq := isGapBound_gapEq hHom hNonROU
    have hstep : ∀ r : ℕ, (hr : r + 1 < m) →
        x' (emb ⟨r + 1, hr⟩) - x' (emb ⟨r, by omega⟩) ≤ (gapEq E : ℤ) := by
      intro r hr; by_contra! hgt
      let cut : ℤ := x' (emb ⟨r, by omega⟩)
      let S₁ : Finset (Fin k) := Finset.univ.filter (fun j ↦ x' j ≤ cut)
      let S₂ : Finset (Fin k) := Finset.univ.filter (fun j ↦ cut < x' j)
      have hgap_nn : (0 : ℤ) ≤ (gapEq E : ℤ) := Int.natCast_nonneg _
      have h₁ : S₁.Nonempty := ⟨emb ⟨r, by omega⟩, by simp [S₁, cut]⟩
      have h₂ : S₂.Nonempty := ⟨emb ⟨r + 1, hr⟩, by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [cut]
        omega⟩
      have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ ha hb ↦ by omega
      have hunion12 : S₁ ∪ S₂ = Finset.univ := by
        ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact le_or_gt (x' j) cut
      have hS₁_max : (blockSet x' S₁).max' (h₁.image x') ≤ cut :=
        Finset.max'_le _ _ _ fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
      have hS₂_sub_I : S₂ ⊆ I := fun j hj ↦ by
        by_contra hjI
        have hcut_ge : mI_min ≤ cut := by
          rw [show cut = x' (emb ⟨r, by omega⟩) from rfl, hx'_on_I _ (e ⟨r, by omega⟩).2]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem x (e ⟨r, by omega⟩).2)
        have hj_gt : cut < x' j := (Finset.mem_filter.mp hj).2
        linarith [hx'_out j hjI]
      have hS₂_min : x' (emb ⟨r + 1, hr⟩) ≤ (blockSet x' S₂).min' (h₂.image x') := by
        refine Finset.le_min' _ _ _ fun v hv ↦ ?_
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        let t : Fin m := e.symm ⟨j, hS₂_sub_I hj⟩
        have hj_gt : cut < x' (emb t) := by
          rw [show emb t = j by simp [emb, t]]; exact (Finset.mem_filter.mp hj).2
        have ht_gt : r < (t : ℕ) := by
          by_contra! hle
          have hmono := hy_mono (show t ≤ ⟨r, by omega⟩ from Fin.le_def.mpr hle)
          dsimp only at hmono; dsimp only [cut] at hj_gt; omega
        exact (hy_mono (show ⟨r + 1, hr⟩ ≤ t from
          Fin.le_def.mpr (Nat.succ_le_of_lt ht_gt))).trans_eq (by simp [emb, t])
      obtain ⟨ℬ'', hℬ''_struct, _, ⟨ℬ₂, hℬ₂_sub, hℬ₂_uni⟩⟩ :=
        hgap_eq x' S₁ S₂ h₁ h₂ hx' hdisj12 hunion12 (by dsimp only [cut] at hS₁_max; omega)
      have hS₂_ssub : S₂ ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨hS₂_sub_I, fun heq ↦ by
        have hm1 : emb ⟨r, by omega⟩ ∈ S₂ := by rw [heq]; exact (e ⟨r, by omega⟩).2
        have hm2 := (Finset.mem_filter.mp hm1).2
        dsimp only [cut] at hm2; omega⟩
      have hS₂_zero : E.IsZeroSubsum x' S₂ := by
        rw [ExpEquation.isZeroSubsum_iff, ← hℬ₂_uni, Finset.sum_biUnion (fun B₁ hB₁ B₂ hB₂ hne ↦
          hℬ''_struct.2.1 (hℬ₂_sub hB₁) (hℬ₂_sub hB₂) hne)]
        exact Finset.sum_eq_zero fun B hB ↦
          ((ExpEquation.isBlock_iff E x' B).mp (hℬ''_struct.1 B (hℬ₂_sub hB))).2.1
      exact ((ExpEquation.isBlock_iff E x' I).mp hBlock').2.2 S₂ h₂ hS₂_ssub hS₂_zero
    have htele : ∀ n : ℕ, (hn : n < m) →
        x' (emb ⟨n, hn⟩) - x' (emb ⟨0, by omega⟩) ≤ (n : ℤ) * (gapEq E : ℤ) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih => intro hn; have := hstep n hn; have := ih (by omega); push_cast; linarith
    have hmax_eq : (blockSet x' I).max' (hI.image x') = x' (emb ⟨m - 1, by omega⟩) := by
      refine le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ ?_) (Finset.le_max' _ _ ?_)
      · rw [← himg_eq] at hv; rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
        exact hy_mono (Fin.le_def.mpr (by dsimp; have := t.isLt; omega))
      · rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmin_eq : (blockSet x' I).min' (hI.image x') = x' (emb ⟨0, by omega⟩) := by
      refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun v hv ↦ ?_)
      · rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [← himg_eq] at hv; rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
        exact hy_mono (Fin.le_def.mpr (Nat.zero_le _))
    have hbound_z := htele (m - 1) (by omega)
    dsimp only [m] at hbound_z
    rw [← hspan_eq, blockSpan_def, hmax_eq, hmin_eq]
    exact Int.toNat_le.mpr (by push_cast; exact hbound_z)

/-- The set of block spans defining `maxSpanEq E` is bounded above in `ℕ` whenever `E` is
homogeneous with a non-root-of-unity base. -/
theorem bddAbove_maxSpanEq_set {k : ℕ} (E : ExpEquation k) (hHom : E.IsHomogeneous)
    (hNonROU : ¬IsOfFinOrder (E.base 0)) :
    BddAbove {n : ℕ | ∃ (x : Fin k → ℤ) (I : Finset (Fin k)) (hI : I.Nonempty),
      E.IsSolution x ∧ E.IsBlock x I ∧ blockSpan x I hI = n} := by
  refine ⟨(k - 1) * gapEq E, ?_⟩
  rintro n ⟨x, I, hI, hx, hBlock, rfl⟩
  exact (blockSpan_le_card_mul_gapEq hHom hNonROU hx hI hBlock).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
      ((Finset.card_le_univ I).trans_eq (Fintype.card_fin k)) 1))

/-- **Lemma 3.4 (`le:max-span`)**: for any homogeneous equation `E` with non-root-of-unity base,
`maxSpanEq E ≤ (k - 1) * gapEq E`. -/
theorem maxSpanEq_le_mul_gapEq {k : ℕ} (E : ExpEquation k) (hHom : E.IsHomogeneous)
    (hNonROU : ¬IsOfFinOrder (E.base 0)) :
    maxSpanEq E ≤ (k - 1) * gapEq E := by
  rw [maxSpanEq_def]
  rcases Set.eq_empty_or_nonempty {n : ℕ | ∃ (x : Fin k → ℤ) (I : Finset (Fin k)) (hI : I.Nonempty),
      E.IsSolution x ∧ E.IsBlock x I ∧ blockSpan x I hI = n} with hEmp | hNe
  · rw [hEmp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hNe ?_
    rintro n ⟨x, I, hI, hx, hBlock, rfl⟩
    exact (blockSpan_le_card_mul_gapEq hHom hNonROU hx hI hBlock).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
        ((Finset.card_le_univ I).trans_eq (Fintype.card_fin k)) 1))

private lemma vars_le_fixedBaseSize {k : ℕ} (E : ExpEquation k) : (k : ℝ) ≤ fixedBaseSize E := by
  rw [fixedBaseSize_def, Fin.sum_univ_one]
  have hl : (k : ℝ) ≤ ∑ j : Fin k, ∑ _h : Fin (minpoly ℚ (E.base 0)).natDegree,
      ratBitSize (E.lhsCoord 0 j _h) := by
    calc (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦
          (one_le_ratBitSize _).trans (Finset.single_le_sum
            (fun h _ ↦ le_trans zero_le_one (one_le_ratBitSize _))
            (Finset.mem_univ (⟨0, E.one_le_baseDeg 0⟩ :
              Fin (minpoly ℚ (E.base 0)).natDegree)))
  have hr : 0 ≤ ∑ h : Fin (minpoly ℚ (E.base 0)).natDegree, ratBitSize (E.rhsCoord 0 h) :=
    Finset.sum_nonneg fun _ _ ↦ le_trans zero_le_one (one_le_ratBitSize _)
  linarith

/-- Uniform polynomial maximum-span bound (`O(size^4(E))`) for integer-coefficient homogeneous
equations (`Lemma 3.4`). -/
theorem maxSpanEq_le_uniformSize_pow_four_of_hasIntCoeffs :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (E : ExpEquation k), E.IsHomogeneous → ¬IsOfFinOrder (E.base 0) →
        E.HasIntCoeffs → (maxSpanEq E : ℝ) ≤ C * (uniformSize E + 1) ^ 4 := by
  obtain ⟨C₀, hC₀, hgap⟩ := gapEq_le_uniformSize_cube_of_hasIntCoeffs
  refine ⟨C₀, hC₀, fun {k} E hHom hNonROU hInt ↦ ?_⟩
  have h1 : (maxSpanEq E : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (gapEq E : ℝ) := by
    exact_mod_cast maxSpanEq_le_mul_gapEq E hHom hNonROU
  have hk_le : ((k - 1 : ℕ) : ℝ) ≤ uniformSize E + 1 := by
    have hsub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    linarith [vars_le_fixedBaseSize E, fixedBaseSize_add_two_le_uniformSize E 0]
  calc (maxSpanEq E : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (gapEq E : ℝ) := h1
    _ ≤ (uniformSize E + 1) * (C₀ * (uniformSize E + 1) ^ 3) :=
        mul_le_mul hk_le (hgap E hHom hNonROU hInt) (Nat.cast_nonneg _) (by
          linarith [zero_le_fixedBaseSize E, fixedBaseSize_add_two_le_uniformSize E 0])
    _ = C₀ * (uniformSize E + 1) ^ 4 := by ring

/-- Uniform polynomial maximum-span bound (`O(size^8(E))`) for general rational-coefficient
homogeneous equations via `clearDenomEq` (`Lemma 3.4`). -/
theorem maxSpanEq_le_uniformSize_pow_eight :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (E : ExpEquation k), E.IsHomogeneous → ¬IsOfFinOrder (E.base 0) →
        (maxSpanEq E : ℝ) ≤ C * (uniformSize E + 1) ^ 8 := by
  obtain ⟨C₀, hC₀, hbound⟩ := maxSpanEq_le_uniformSize_pow_four_of_hasIntCoeffs
  refine ⟨16 * C₀, by positivity, fun {k} E hHom hNonROU ↦ ?_⟩
  have hle := hbound (clearDenomEq E) ((clearDenomSystem_isHomogeneous_iff E).mpr hHom)
    hNonROU (clearDenomSystem_hasIntCoeffs E)
  rw [maxSpanEq_clearDenomEq] at hle
  have hu_nn : 0 ≤ uniformSize E := by
    linarith [fixedBaseSize_add_two_le_uniformSize E 0, zero_le_fixedBaseSize E]
  have huc_nn : 0 ≤ uniformSize (clearDenomEq E) := by
    linarith [fixedBaseSize_add_two_le_uniformSize (clearDenomEq E) 0,
      zero_le_fixedBaseSize (clearDenomEq E)]
  have hsz2 : uniformSize (clearDenomEq E) + 1 ≤ 2 * (uniformSize E + 1) ^ 2 := by
    nlinarith [uniformSize_clearDenomSystem_le E]
  have hpow : (uniformSize (clearDenomEq E) + 1) ^ 4 ≤ 16 * (uniformSize E + 1) ^ 8 := by
    calc (uniformSize (clearDenomEq E) + 1) ^ 4
        ≤ (2 * (uniformSize E + 1) ^ 2) ^ 4 := pow_le_pow_left₀ (by linarith) hsz2 4
      _ = 16 * (uniformSize E + 1) ^ 8 := by ring
  calc (maxSpanEq E : ℝ) ≤ C₀ * (uniformSize (clearDenomEq E) + 1) ^ 4 := hle
    _ ≤ C₀ * (16 * (uniformSize E + 1) ^ 8) := mul_le_mul_of_nonneg_left hpow hC₀.le
    _ = 16 * C₀ * (uniformSize E + 1) ^ 8 := by ring

/-- Fixed-base quadratic maximum-span bound (`O(size^2(E))`) for integer-coefficient homogeneous
equations with a fixed non-root-of-unity base `α` (`Lemma 3.4`). -/
theorem maxSpanEq_le_fixedBaseSize_sq_of_hasIntCoeffs {α : AlgebraicClosure ℚ}
    (hα : ¬IsOfFinOrder α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (E : ExpEquation k), E.base 0 = α → E.IsHomogeneous → E.HasIntCoeffs →
        (maxSpanEq E : ℝ) ≤ C * (fixedBaseSize E + 1) ^ 2 := by
  obtain ⟨C₀, hC₀, hgap⟩ := gapEq_le_fixedBaseSize_of_hasIntCoeffs hα
  refine ⟨C₀, hC₀, fun {k} E hbase hHom hInt ↦ ?_⟩
  have h1 : (maxSpanEq E : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (gapEq E : ℝ) := by
    exact_mod_cast maxSpanEq_le_mul_gapEq E hHom (hbase ▸ hα)
  have hk_le : ((k - 1 : ℕ) : ℝ) ≤ fixedBaseSize E + 1 := by
    have hsub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    linarith [vars_le_fixedBaseSize E]
  calc (maxSpanEq E : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (gapEq E : ℝ) := h1
    _ ≤ (fixedBaseSize E + 1) * (C₀ * (fixedBaseSize E + 1)) :=
        mul_le_mul hk_le (hgap E hbase hHom hInt) (Nat.cast_nonneg _)
          (by linarith [zero_le_fixedBaseSize E])
    _ = C₀ * (fixedBaseSize E + 1) ^ 2 := by ring

/-- Fixed rational-base linear maximum-span bound (`O(size(E))`, wrapping
`RationalBase.maxSpanEq_rational_linear_fixedBaseSize`). -/
theorem maxSpanEq_le_fixedBaseSize_of_ratBase {q : ℚ} (hq : q ∉ ({-1, 0, 1} : Set ℚ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (E : ExpEquation k), E.base 0 = (q : AlgebraicClosure ℚ) →
        E.HasIntCoeffs → (maxSpanEq E : ℝ) ≤ C * (fixedBaseSize E + 1) := by
  refine ⟨(|Real.logb 2 (|(q : ℝ)|)|)⁻¹, pos_inv_abs_logb_two_of_rat_base hq,
    fun {k} E hbase hInt ↦ ?_⟩
  have hlin := maxSpanEq_rational_linear_fixedBaseSize E hq hbase hInt
  have hpos := pos_inv_abs_logb_two_of_rat_base hq
  nlinarith

/-- **Theorem 3.5 (`th:Semenov-NP`)**: if a homogeneous equation `E` with non-root-of-unity base
has a solution, then it admits a nonnegative solution `x` bounded by `0 ≤ x j ≤ maxSpanEq E`. -/
theorem exists_bounded_solution_of_isHomogeneous {k : ℕ} {E : ExpEquation k}
    (hHom : E.IsHomogeneous) (hNonROU : ¬IsOfFinOrder (E.base 0)) (hHas : E.HasSolution) :
    ∃ x : Fin k → ℤ, E.IsSolution x ∧ ∀ j : Fin k, 0 ≤ x j ∧ x j ≤ (maxSpanEq E : ℤ) := by
  obtain ⟨x₀, hx₀⟩ := hHas
  obtain ⟨ℬ, hℬ⟩ := exists_isBlockStructure_of_isSolution hHom hx₀
  classical
  let b : Finset (Fin k) → ℤ := fun I ↦
    if hI : I ∈ ℬ then -((blockSet x₀ I).min' ((hℬ.1 I hI).1.image x₀)) else 0
  let x : Fin k → ℤ := fun j ↦ x₀ j + ∑ I ∈ ℬ, b I * blockDelta I j
  refine ⟨x, isSolution_add_sum_blockDelta hHom hℬ b, fun j ↦ ?_⟩
  obtain ⟨I, hI, hjI⟩ := Finset.mem_biUnion.mp (hℬ.2.2.symm ▸ Finset.mem_univ j)
  have hsum := sum_mul_blockDelta_eq hℬ.2.1 b hI hjI
  have hbI : b I = -((blockSet x₀ I).min' ((hℬ.1 I hI).1.image x₀)) := by
    dsimp only [b]; split_ifs; rfl
  have hx_eq : x j = x₀ j - (blockSet x₀ I).min' ((hℬ.1 I hI).1.image x₀) := by
    dsimp only [x]; rw [hsum, hbI, ← sub_eq_add_neg]
  have hmem : x₀ j ∈ blockSet x₀ I := Finset.mem_image_of_mem x₀ hjI
  have hmin_le : (blockSet x₀ I).min' ((hℬ.1 I hI).1.image x₀) ≤ x₀ j := Finset.min'_le _ _ hmem
  have hle_max : x₀ j ≤ (blockSet x₀ I).max' ((hℬ.1 I hI).1.image x₀) := Finset.le_max' _ _ hmem
  have hspan_le : blockSpan x₀ I (hℬ.1 I hI).1 ≤ maxSpanEq E := by
    rw [maxSpanEq_def]
    exact le_csSup (bddAbove_maxSpanEq_set E hHom hNonROU)
      ⟨x₀, I, (hℬ.1 I hI).1, hx₀, hℬ.1 I hI, rfl⟩
  have hsp : ((blockSpan x₀ I (hℬ.1 I hI).1 : ℕ) : ℤ) =
      (blockSet x₀ I).max' ((hℬ.1 I hI).1.image x₀) -
        (blockSet x₀ I).min' ((hℬ.1 I hI).1.image x₀) := by
    rw [blockSpan_def]; exact Int.toNat_of_nonneg (sub_nonneg.mpr (le_trans hmin_le hle_max))
  have hle_z : (blockSpan x₀ I (hℬ.1 I hI).1 : ℤ) ≤ (maxSpanEq E : ℤ) := by
    exact_mod_cast hspan_le
  rw [hx_eq]; exact ⟨sub_nonneg.mpr hmin_le, by omega⟩

end Papers.arxiv_2210_00086
