module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibragim A. Tlyustangelov, "On symmetries of
   3-dimensional algebraic continued fractions", arXiv:2212.04758 (arXiv:2212.04758v1),
   https://arxiv.org/abs/2212.04758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Papers.arxiv_2212_04758.Defs
public import Papers.arxiv_2212_04758.ModelClasses
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_04758.AlgebraicEigenbasis
import Papers.arxiv_2212_04758.LatticeSymmetryForms
import Papers.arxiv_2212_04758.ProperSubspaces
import Papers.arxiv_2212_04758.SymmetryAction
import Papers.arxiv_2212_04758.SymmetryMatricesPrime
import Papers.arxiv_2212_04758.SymmetryMatricesTilde

/-!
# Three-Dimensional Palindromicity Criteria and Non-Cyclic Quartic Example

This module proves Theorems 3 and 4 ( and )
and Proposition 2 for I. A. Tlyustangelov, *On symmetries of
3-dimensional algebraic continued fractions* (`arXiv:2212.04758v1`), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_04758.exists_properSymmetry_dim3_iff_mem_orbitTildeCFClass`,
  `Papers.arxiv_2212_04758.exists_properSymmetry_dim3_iff`
* `Papers.arxiv_2212_04758.exists_properCyclicSymmetry_dim3_iff_mem_orbitPrimeCFClass`,
  `Papers.arxiv_2212_04758.exists_properCyclicSymmetry_dim3_iff`
* `Papers.arxiv_2212_04758.exists_properSymmetry_and_not_properCyclic_and_not_normal`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 2, Theorem 3 (, `main.tex:246-273`), Theorem 4
  (, `main.tex:277-280`), Proposition 2 (,
  `main.tex:284-286`), and Section 6 (, `main.tex:3832-4015`).

## Formalization Notes

* Case `(5)` in the Section 6 proof (`main.tex:3902, 3994`) prints `\vec e_1 + \vec e_2` instead
  of `\vec e_1 + \vec e_2 + \vec e_4`; see `Papers.arxiv_2212_04758.ErrataWitnesses`.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron IntermediateField NumberField NumberField.InfinitePlace Polynomial
open scoped IntermediateField NumberField Polynomial

/-! ### Main criteria: Theorems 3 and 4 (`n = 4`) -/

/-- A 3-dimensional algebraic continued fraction admits a proper symmetry if and only if it belongs
to one of the ten `GL_4(ℤ)`-orbit classes `orbitTildeCFClass i` (`i : Fin 10`). -/
theorem exists_properSymmetry_dim3_iff_mem_orbitTildeCFClass
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry l G) ↔
      ∃ i : Fin 10, continuedFraction l ∈ orbitTildeCFClass i := by
  constructor
  · rintro ⟨G, hG⟩
    have hpal : IsPalindromicSymmetry l G := ((isProperSymmetry_def l G).mp hG).1
    let F := reducedSymmetry l G
    have hF_prop : IsProperSymmetry l F := (isProperSymmetry_iff_reducedSymmetry hl hpal).mp hG
    have hF_ord : orderOf (symPerm l F) = 2 := (isPalindromicSymmetry_reducedSymmetry hl hpal).2
    have hF_symZ : F ∈ symZ l := (isPalindromicSymmetry_iff.mp
      ((isProperSymmetry_def l F).mp hF_prop).1).1
    obtain ⟨z, _, hFz0, hFz1, hFz2, hFz3, ⟨j, hbj⟩, _⟩ := exists_basisCase22_of_properSymmetry hl hG
    obtain ⟨X, hXF⟩ := exists_glZ_conj_tildeG_of_basisCase22 hFz0 hFz1 hFz2 hFz3 hbj
    let i := tildeCaseTarget j
    let l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) :=
      fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l k)
    have hl' : IsAlgebraicCF l' := hl.map_glZ X
    have hGi_prop : IsProperSymmetry l' (tildeG i) := by
      have hp := (isProperSymmetry_map_glZ_iff hl X F).mpr hF_prop
      rwa [hXF] at hp
    have hGi_ord : orderOf (symPerm l' (tildeG i)) = 2 := by
      have hp := symPerm_map_glZ hl.isIrrationalFrame X hF_symZ
      rw [hXF] at hp
      exact (congrArg orderOf hp).trans hF_ord
    have hmem : glZLinearEquiv X '' continuedFraction l ∈ tildeCFClass i := by
      rw [glZLinearEquiv_image_continuedFraction X l]
      exact (mem_tildeCFClass_iff_properSymmetry_tildeG hl' i).mpr ⟨hGi_prop, hGi_ord⟩
    exact ⟨i, mem_orbitTildeCFClass_iff.mpr ⟨(algebraicCFSet_def 3) ▸ ⟨l, hl, rfl⟩, X, hmem⟩⟩
  · rintro ⟨i, horb⟩
    rcases mem_orbitTildeCFClass_iff.mp horb with ⟨_, X, hmem⟩
    let l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) :=
      fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l k)
    have hl' : IsAlgebraicCF l' := hl.map_glZ X
    have hcf : continuedFraction l' ∈ tildeCFClass i := by
      rwa [← glZLinearEquiv_image_continuedFraction X l]
    have hGi : IsProperSymmetry l' (tildeG i) :=
      ((mem_tildeCFClass_iff_properSymmetry_tildeG hl' i).mp hcf).1
    refine ⟨X⁻¹ * tildeG i * X, ?_⟩
    have hconj := (isProperSymmetry_map_glZ_iff hl X (X⁻¹ * tildeG i * X)).mp
    rw [show X * (X⁻¹ * tildeG i * X) * X⁻¹ = tildeG i by group] at hconj
    exact hconj hGi

/-- Theorem 3: A 3-dimensional algebraic continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` with
`l₁ = ℝ ∙ (1, α, β, γ)` admits a proper symmetry if and only if `Theorem3Condition i α β γ` holds
for some `i : Fin 10`. -/
theorem exists_properSymmetry_dim3_iff
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry l G) ↔
      ∃ i : Fin 10, Theorem3Condition i α β γ := by
  rw [exists_properSymmetry_dim3_iff_mem_orbitTildeCFClass hl]
  exact exists_congr fun i ↦ (theorem3Condition_iff_mem_orbitTildeCFClass hl hl0 i).symm

/-- A 3-dimensional algebraic continued fraction admits a proper cyclic symmetry if and only if it
belongs to one of the seven `GL_4(ℤ)`-orbit classes `orbitPrimeCFClass i` (`i : Fin 7`). -/
theorem exists_properCyclicSymmetry_dim3_iff_mem_orbitPrimeCFClass
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperCyclicSymmetry l G) ↔
      ∃ i : Fin 7, continuedFraction l ∈ orbitPrimeCFClass i := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨z, _, hGz0, hGz1, hGz2, hGz3, i, hbi⟩ := exists_basisCase4_of_properCyclicSymmetry hl hG
    obtain ⟨X, hXG⟩ := exists_glZ_conj_primeG_of_basisCase4 hGz0 hGz1 hGz2 hGz3 hbi
    let l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) :=
      fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l k)
    have hl' : IsAlgebraicCF l' := hl.map_glZ X
    have hGi_cyc : IsProperCyclicSymmetry l' (primeG i) := by
      have hp := (isProperCyclicSymmetry_map_glZ_iff hl X G).mpr hG
      rwa [hXG] at hp
    have hmem : glZLinearEquiv X '' continuedFraction l ∈ primeCFClass i := by
      rw [glZLinearEquiv_image_continuedFraction X l]
      exact (mem_primeCFClass_iff_properCyclicSymmetry_primeG hl' i).mpr hGi_cyc
    have hA3 : glZLinearEquiv X '' continuedFraction l ∈ primeA3 := by
      rcases mem_primeCFClass_iff.mp hmem with
        ⟨l₁, α₁, β₁, γ₁, hl₁, hcf₁, hgal₁, σ₁, hord₁, hgen₁, hlines₁, _, _, _⟩
      exact mem_primeA3_iff.mpr ⟨l₁, α₁, β₁, γ₁, hl₁, hcf₁, hgal₁, σ₁, hord₁, hgen₁, hlines₁⟩
    exact ⟨i, mem_orbitPrimeCFClass_iff.mpr
      ⟨(mem_primeA3_map_glZ_iff X (continuedFraction l)).mp hA3, X, hmem⟩⟩
  · rintro ⟨i, horb⟩
    rcases mem_orbitPrimeCFClass_iff.mp horb with ⟨_, X, hmem⟩
    let l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) :=
      fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l k)
    have hl' : IsAlgebraicCF l' := hl.map_glZ X
    have hcf : continuedFraction l' ∈ primeCFClass i := by
      rwa [← glZLinearEquiv_image_continuedFraction X l]
    have hGi : IsProperCyclicSymmetry l' (primeG i) :=
      (mem_primeCFClass_iff_properCyclicSymmetry_primeG hl' i).mp hcf
    refine ⟨X⁻¹ * primeG i * X, ?_⟩
    have hconj := (isProperCyclicSymmetry_map_glZ_iff hl X (X⁻¹ * primeG i * X)).mp
    rw [show X * (X⁻¹ * primeG i * X) * X⁻¹ = primeG i by group] at hconj
    exact hconj hGi

/-- Theorem 4: A 3-dimensional algebraic continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` with
`l₁ = ℝ ∙ (1, α, β, γ)` admits a proper cyclic symmetry if and only if `Theorem4Condition i α β γ`
holds for some `i : Fin 7`. -/
theorem exists_properCyclicSymmetry_dim3_iff
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperCyclicSymmetry l G) ↔
      ∃ i : Fin 7, Theorem4Condition i α β γ := by
  rw [exists_properCyclicSymmetry_dim3_iff_mem_orbitPrimeCFClass hl]
  exact exists_congr fun i ↦ (theorem4Condition_iff_mem_orbitPrimeCFClass hl hl0 i).symm

/-! ### Quartic and Proposition 2 (`ℚ(√(3 + √2))`) helpers -/

private lemma monic_and_natDegree_four_of_cubic_tail {R : Type*} [CommRing R] [Nontrivial R]
    {r : R[X]} (hr : r.degree ≤ ((3 : ℕ) : WithBot ℕ)) :
    (Polynomial.X ^ 4 + r).Monic ∧ (Polynomial.X ^ 4 + r).natDegree = 4 := by
  have hlt : r.degree < (Polynomial.X ^ 4 : R[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt hr (WithBot.coe_lt_coe.mpr (by decide))
  refine ⟨(Polynomial.monic_X_pow 4).add_of_left hlt, ?_⟩
  have hdeg : (Polynomial.X ^ 4 + r).degree = ((4 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_eq_left_of_degree_lt hlt).trans (Polynomial.degree_X_pow 4)
  have hne : (Polynomial.X ^ 4 + r : R[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  rw [Polynomial.degree_eq_natDegree hne] at hdeg
  exact WithBot.coe_inj.mp hdeg

private lemma linearIndependent_quartic_powers {x : ℝ}
    (hdeg : (minpoly ℚ x).natDegree = 4) :
    LinearIndependent ℚ (![1, x, x ^ 2, x ^ 3] : Fin 4 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : ℚ[X] := Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
    Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3
  have haev : Polynomial.aeval x P = 0 := by
    have hev : Polynomial.aeval x P =
        ∑ k : Fin 4, c k • (![1, x, x ^ 2, x ^ 3] : Fin 4 → ℝ) k := by
      simp only [P, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Rat.smul_def, map_add, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, eq_ratCast]
      ring
    exact hev.trans hc
  have hcoeff : ∀ k : Fin 4, P.coeff k.1 = c k := fun k ↦ by
    fin_cases k <;> simp [P, Polynomial.coeff_X_pow]
  by_contra hne
  push Not at hne
  rcases hne with ⟨k₀, hk₀⟩
  have hP0 : P ≠ 0 := fun h0 ↦ hk₀ (by simpa [h0] using (hcoeff k₀).symm)
  have hP_deg : P.natDegree ≤ 3 := by
    have h0 : (Polynomial.C (c 0)).natDegree ≤ 3 := (Polynomial.natDegree_C _).trans_le (by decide)
    have h1 : (Polynomial.C (c 1) * Polynomial.X).natDegree ≤ 3 :=
      ((Polynomial.natDegree_C_mul_le (c 1) Polynomial.X).trans_eq Polynomial.natDegree_X).trans
        (by decide)
    have h2 : (Polynomial.C (c 2) * Polynomial.X ^ 2).natDegree ≤ 3 :=
      (Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by decide)
    have h3 : (Polynomial.C (c 3) * Polynomial.X ^ 3).natDegree ≤ 3 :=
      Polynomial.natDegree_C_mul_X_pow_le _ 3
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le h0 h1)) h2)) h3)
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x haev) hP0
  omega

private lemma span_rat_eq_of_four_linIndep {K : IntermediateField ℚ ℝ}
    (hfin : Module.finrank ℚ K = 4) {v : Fin 4 → ℝ} (hv : ∀ i : Fin 4, v i ∈ K)
    (hli : LinearIndependent ℚ v) :
    Submodule.span ℚ (Set.range v) = K.toSubmodule := by
  let bK : Fin 4 → K := fun i ↦ ⟨v i, hv i⟩
  have hbK_li : LinearIndependent ℚ bK := Fintype.linearIndependent_iff.mpr fun c hc ↦
    Fintype.linearIndependent_iff.mp hli c (by simpa [bK] using congrArg (K.val : K → ℝ) hc)
  have hbK_span : Submodule.span ℚ (Set.range bK) = ⊤ :=
    hbK_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfin])
  have hmap := congrArg (Submodule.map K.val.toLinearMap) hbK_span
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_map,
    show (K.val.toLinearMap '' Set.range bK) = Set.range v by ext; simp [bK]] at hmap
  exact hmap.trans (by ext; simp)

private lemma rat_add_sqrt_two_eq_zero {a b : ℚ} (h : (a : ℝ) + (b : ℝ) * √2 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h; exact ⟨h, rfl⟩
  · exfalso
    apply irrational_sqrt_two
    refine ⟨-(a / b), ?_⟩
    have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
    push_cast
    rw [← neg_div, div_eq_iff hbR]
    linarith

private lemma zmod4_sq_ne_seven_or_fourteen :
    ∀ (n : ℕ), n = 7 ∨ n = 14 → ∀ a b : ZMod 4,
      ¬ (a.val % 2 = 0 ∧ b.val % 2 = 0) → a * a ≠ (n : ZMod 4) * (b * b) := by
  rintro n (rfl | rfl) a b <;> revert a b <;> decide

private lemma not_rat_sq_eq_seven_or_fourteen (q : ℚ) : q ^ 2 ≠ 7 ∧ q ^ 2 ≠ 14 := by
  have haux : ∀ n : ℕ, n = 7 ∨ n = 14 → q ^ 2 ≠ (n : ℚ) := fun n hn hq ↦ by
    have hmul : q.num * q.num = (n : ℤ) * (q.den * q.den) := by
      have hq' := congrArg (· * ((q.den : ℚ) * q.den)) hq
      apply Int.cast_injective (α := ℚ)
      push_cast
      calc ((q.num : ℚ) * q.num) = (q * q.den) * (q * q.den) := by rw [Rat.mul_den_eq_num]
        _ = q ^ 2 * ((q.den : ℚ) * q.den) := by ring
        _ = (n : ℚ) * ((q.den : ℚ) * q.den) := hq'
    have hnat : q.num.natAbs * q.num.natAbs = n * (q.den * q.den) := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    let a : ZMod 4 := (q.num.natAbs : ZMod 4)
    let b : ZMod 4 := (q.den : ZMod 4)
    have hmod : a * a = (n : ZMod 4) * (b * b) := by
      have := congrArg (Nat.cast : ℕ → ZMod 4) hnat
      simpa [a, b, Nat.cast_mul] using this
    have hcop : ¬ (a.val % 2 = 0 ∧ b.val % 2 = 0) := by
      rintro ⟨ha, hb⟩
      rw [ZMod.val_natCast] at ha hb
      have hd1 : 2 ∣ q.num.natAbs := by omega
      have hd2 : 2 ∣ q.den := by omega
      have hg := Nat.dvd_gcd hd1 hd2
      rw [q.reduced] at hg
      omega
    exact zmod4_sq_ne_seven_or_fourteen n hn a b hcop hmod
  exact ⟨by exact_mod_cast haux 7 (Or.inl rfl), by exact_mod_cast haux 14 (Or.inr rfl)⟩

private lemma real_root_of_splits {K : IntermediateField ℚ ℝ} (hnorm : Normal ℚ K)
    {x : K} {r : ℝ} (hr : Polynomial.aeval r (minpoly ℚ (x : ℝ)) = 0) : r ∈ K := by
  have hsp : ((minpoly ℚ x).map (algebraMap ℚ K)).Splits := Normal.splits hnorm x
  have hmin : minpoly ℚ (x : ℝ) = minpoly ℚ x := minpoly.algHom_eq K.val K.val.injective x
  have hmon : ((minpoly ℚ x).map (algebraMap ℚ K)).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map (algebraMap ℚ K)
  have hfacR := congrArg (Polynomial.map K.val.toRingHom) (hsp.eq_prod_roots_of_monic hmon)
  have hcomp : K.val.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℝ :=
    RingHom.ext fun q ↦ K.val.commutes q
  rw [Polynomial.map_map, hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at hfacR
  have hmap_eq : Multiset.map (Polynomial.map K.val.toRingHom ∘ fun y : K ↦
      Polynomial.X - Polynomial.C y) ((minpoly ℚ x).map (algebraMap ℚ K)).roots =
      Multiset.map (fun y : K ↦ Polynomial.X - Polynomial.C (y : ℝ))
        ((minpoly ℚ x).map (algebraMap ℚ K)).roots :=
    Multiset.map_congr rfl fun y _ ↦ by
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hmap_eq] at hfacR
  have hmap_eval : Multiset.map
      (fun y : K ↦ Polynomial.eval r (Polynomial.X - Polynomial.C (y : ℝ)))
      ((minpoly ℚ x).map (algebraMap ℚ K)).roots =
      Multiset.map (Polynomial.eval r) (Multiset.map (fun y : K ↦
        Polynomial.X - Polynomial.C (y : ℝ)) ((minpoly ℚ x).map (algebraMap ℚ K)).roots) := by
    rw [Multiset.map_map]; rfl
  have hev : (Multiset.map (fun y : K ↦ Polynomial.eval r (Polynomial.X - Polynomial.C (y : ℝ)))
      ((minpoly ℚ x).map (algebraMap ℚ K)).roots).prod = 0 := by
    rw [hmap_eval, ← Polynomial.eval_multiset_prod, ← hfacR, Polynomial.eval_map,
      ← Polynomial.aeval_def, ← hmin]
    exact hr
  rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev) with ⟨y, _, hyr⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hyr
  exact hyr ▸ y.2

private noncomputable def ringHomRealEquivRealComplex (K : Type*) [Field K] :
    (K →+* ℝ) ≃ { φ : K →+* ℂ // ComplexEmbedding.IsReal φ } where
  toFun σ := ⟨Complex.ofRealHom.comp σ, by
    rw [ComplexEmbedding.isReal_iff]; ext x; simp [ComplexEmbedding.conjugate_coe_eq]⟩
  invFun φ := φ.2.embedding
  left_inv σ := by
    ext x; exact Complex.ofReal_injective (by simp [ComplexEmbedding.IsReal.coe_embedding_apply])
  right_inv φ :=
    Subtype.ext <| RingHom.ext fun x ↦ ComplexEmbedding.IsReal.coe_embedding_apply φ.2 x

private theorem card_ringHom_real_eq_nrRealPlaces_local (K : Type*) [Field K] [NumberField K] :
    Fintype.card (K →+* ℝ) = nrRealPlaces K := by
  classical
  let instFin : Fintype (K →+* ℝ) := Fintype.ofEquiv _ (ringHomRealEquivRealComplex K).symm
  convert (Fintype.card_congr (ringHomRealEquivRealComplex K)).trans (card_real_embeddings K)

private lemma isTotallyReal_of_four_real_hom {K : IntermediateField ℚ ℝ}
    (hfin : Module.finrank ℚ K = 4)
    {f : Fin 4 → (K →ₐ[ℚ] ℝ)} (hf : Function.Injective f) :
    NumberField K ∧ NumberField.IsTotallyReal K := by
  have hFD : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hfin
  have hNF : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨hNF, ?_⟩
  rw [← nrComplexPlaces_eq_zero_iff]
  have hle : 4 ≤ Fintype.card (K →+* ℝ) := by
    have hinj : Function.Injective (fun k : Fin 4 ↦ (f k).toRingHom) := fun i j h ↦
      hf (AlgHom.ext fun x ↦ RingHom.congr_fun h x)
    simpa using Fintype.card_le_of_injective _ hinj
  have hreal : 4 ≤ nrRealPlaces K := by rwa [← card_ringHom_real_eq_nrRealPlaces_local K]
  have hsum := card_add_two_mul_card_eq_rank K
  omega

/-! ### Proposition 2: non-normal quartic example (`ℚ(√(3 + √2))`) -/

private noncomputable def prop2PolyZ : ℤ[X] :=
  Polynomial.X ^ 4 - Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 7

private lemma prop2PolyQ_monic_deg :
    (prop2PolyZ.map (Int.castRingHom ℚ)).Monic ∧
      (prop2PolyZ.map (Int.castRingHom ℚ)).natDegree = 4 := by
  have h_assoc : prop2PolyZ.map (Int.castRingHom ℚ) =
      Polynomial.X ^ 4 + (-(Polynomial.C (6 : ℚ) * Polynomial.X ^ 2) + Polynomial.C 7) := by
    simp only [prop2PolyZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.C_ofNat, Polynomial.map_ofNat]
    ring
  rw [h_assoc]
  refine monic_and_natDegree_four_of_cubic_tail ?_
  have h1 : (-(Polynomial.C (6 : ℚ) * Polynomial.X ^ 2)).degree ≤ ((3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_neg]
    exact (Polynomial.degree_C_mul_X_pow_le 2 (6 : ℚ)).trans (WithBot.coe_le_coe.mpr (by decide))
  have h2 : (Polynomial.C (7 : ℚ)).degree ≤ ((3 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (by decide))
  exact (Polynomial.degree_add_le _ _).trans (max_le h1 h2)

private lemma irreducible_prop2PolyQ :
    Irreducible (prop2PolyZ.map (Int.castRingHom ℚ)) := by
  let qZ : ℤ[X] := prop2PolyZ.comp (Polynomial.X + 1)
  have hqZ_eq : qZ = Polynomial.X ^ 4 + (Polynomial.C 4 * Polynomial.X ^ 3 -
      Polynomial.C 8 * Polynomial.X + Polynomial.C 2) := by
    simp only [qZ, prop2PolyZ, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_ofNat, Polynomial.ofNat_comp]
    ring
  have htail_deg : (Polynomial.C (4 : ℤ) * Polynomial.X ^ 3 - Polynomial.C 8 * Polynomial.X +
      Polynomial.C 2 : ℤ[X]).degree ≤ ((3 : ℕ) : WithBot ℕ) := by
    have h1 : (Polynomial.C (4 : ℤ) * Polynomial.X ^ 3).degree ≤ ((3 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_mul_X_pow_le 3 4
    have h2 : (Polynomial.C (8 : ℤ) * Polynomial.X).degree ≤ ((3 : ℕ) : WithBot ℕ) := by
      rw [← pow_one (Polynomial.X : ℤ[X])]
      exact (Polynomial.degree_C_mul_X_pow_le 1 (8 : ℤ)).trans
        (WithBot.coe_le_coe.mpr (by decide))
    have h3 : (Polynomial.C (2 : ℤ)).degree ≤ ((3 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (by decide))
    exact (Polynomial.degree_add_le _ _).trans
      (max_le ((Polynomial.degree_sub_le _ _).trans (max_le h1 h2)) h3)
  have hqZ_md := hqZ_eq ▸ monic_and_natDegree_four_of_cubic_tail htail_deg
  let P2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP2_ne : P2 ≠ ⊤ := fun h ↦ by
    have hm := Ideal.mem_span_singleton.mp (h.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ P2)
    omega
  have hP2_prime : P2.IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  have hqZ_mem : ∀ {n : ℕ}, n < qZ.natDegree → qZ.coeff n ∈ P2 := fun {n} hn ↦ by
    rw [hqZ_md.2] at hn; rw [hqZ_eq, Ideal.mem_span_singleton]
    interval_cases n
    · refine ⟨1, ?_⟩; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    · refine ⟨-4, ?_⟩; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    · refine ⟨0, ?_⟩; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    · refine ⟨2, ?_⟩; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hqZ_not : qZ.coeff 0 ∉ P2 ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hqZ_eq]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hqZ_eis := hqZ_md.1.isEisensteinAt_of_mem_of_notMem hP2_ne hqZ_mem hqZ_not
  have hqZ_irr : Irreducible qZ :=
    hqZ_eis.irreducible hP2_prime hqZ_md.1.isPrimitive (by rw [hqZ_md.2]; decide)
  have hqQ_irr : Irreducible (qZ.map (Int.castRingHom ℚ)) :=
    (hqZ_md.1.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hqZ_irr
  have hcomp_eq : qZ.map (Int.castRingHom ℚ) =
      (prop2PolyZ.map (Int.castRingHom ℚ)).comp (Polynomial.X + 1) := by
    simp [qZ, Polynomial.map_comp]
  rw [hcomp_eq] at hqQ_irr
  let pQ := prop2PolyZ.map (Int.castRingHom ℚ)
  have hpQ_not_unit : ¬ IsUnit pQ := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [prop2PolyQ_monic_deg.2] at h0
    omega
  refine ⟨hpQ_not_unit, fun a b hab ↦ ?_⟩
  have hcomp : pQ.comp (Polynomial.X + 1) =
      a.comp (Polynomial.X + 1) * b.comp (Polynomial.X + 1) := by
    change (prop2PolyZ.map (Int.castRingHom ℚ)).comp (Polynomial.X + 1) = _
    rw [hab, Polynomial.mul_comp]
  have hback : ∀ f : ℚ[X], IsUnit (f.comp (Polynomial.X + 1)) → IsUnit f := fun f ⟨u, hu⟩ ↦ by
    have hcancel : (f.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = f := by
      rw [Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
    refine isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹ : ℚ[X]).comp (Polynomial.X - 1), ?_⟩
    rw [← hcancel, ← hu, ← Polynomial.mul_comp]
    simp [Polynomial.one_comp]
  exact (hqQ_irr.isUnit_or_isUnit hcomp).imp (hback a) (hback b)

private noncomputable abbrev prop2S2 : ℝ := √2
private noncomputable def prop2U : ℝ := √(3 + prop2S2)
private noncomputable def prop2V : ℝ := √(3 - prop2S2)
private noncomputable abbrev prop2Alpha : ℝ := prop2S2 + prop2U
private noncomputable abbrev prop2Beta : ℝ := -prop2S2 + prop2U * prop2S2
private noncomputable abbrev prop2Gamma : ℝ := prop2S2 - prop2U
private noncomputable abbrev prop2K : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({prop2Alpha, prop2Beta, prop2Gamma} : Set ℝ)

private lemma prop2S2_sq : prop2S2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma prop2S2_pos : 0 < prop2S2 := Real.sqrt_pos.mpr (by norm_num)
private lemma prop2S2_lt : prop2S2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
private lemma prop2U_sq : prop2U ^ 2 = 3 + prop2S2 :=
  Real.sq_sqrt (by linarith [prop2S2_pos])
private lemma prop2V_sq : prop2V ^ 2 = 3 - prop2S2 :=
  Real.sq_sqrt (by linarith [prop2S2_lt])

private lemma prop2_poly_aeval (x : ℝ) (hx : x ^ 4 - 6 * x ^ 2 + 7 = 0) :
    Polynomial.aeval x (prop2PolyZ.map (Int.castRingHom ℚ)) = 0 := by
  have heq : Polynomial.aeval x (prop2PolyZ.map (Int.castRingHom ℚ)) =
      x ^ 4 - 6 * x ^ 2 + 7 := by
    simp [prop2PolyZ, map_ofNat]
  rw [heq]; exact hx

private lemma prop2U_root :
    Polynomial.aeval prop2U (prop2PolyZ.map (Int.castRingHom ℚ)) = 0 :=
  prop2_poly_aeval prop2U (by
    have h4 : prop2U ^ 4 = (prop2U ^ 2) ^ 2 := by ring
    nlinarith [prop2S2_sq, prop2U_sq])

private lemma prop2V_root :
    Polynomial.aeval prop2V (prop2PolyZ.map (Int.castRingHom ℚ)) = 0 :=
  prop2_poly_aeval prop2V (by
    have h4 : prop2V ^ 4 = (prop2V ^ 2) ^ 2 := by ring
    nlinarith [prop2S2_sq, prop2V_sq])

private lemma prop2U_minpoly :
    minpoly ℚ prop2U = prop2PolyZ.map (Int.castRingHom ℚ) :=
  (minpoly.eq_of_irreducible_of_monic irreducible_prop2PolyQ prop2U_root
    prop2PolyQ_monic_deg.1).symm

private lemma prop2U_integral : IsIntegral ℚ prop2U :=
  ⟨prop2PolyZ.map (Int.castRingHom ℚ), prop2PolyQ_monic_deg.1, prop2U_root⟩

private lemma prop2U_minpoly_deg : (minpoly ℚ prop2U).natDegree = 4 :=
  prop2U_minpoly ▸ prop2PolyQ_monic_deg.2

private lemma prop2_adjoin_eq : prop2K = ℚ⟮prop2U⟯ := by
  have hs2_Ku : prop2S2 ∈ (ℚ⟮prop2U⟯ : IntermediateField ℚ ℝ) := by
    rw [show prop2S2 = prop2U ^ 2 - 3 by linarith [prop2U_sq]]
    exact (ℚ⟮prop2U⟯).sub_mem ((ℚ⟮prop2U⟯).pow_mem
      (IntermediateField.mem_adjoin_simple_self ℚ prop2U) 2) ((ℚ⟮prop2U⟯).natCast_mem 3)
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_
  · rintro x (rfl | rfl | rfl)
    · exact (ℚ⟮prop2U⟯).add_mem hs2_Ku (IntermediateField.mem_adjoin_simple_self ℚ prop2U)
    · exact (ℚ⟮prop2U⟯).add_mem ((ℚ⟮prop2U⟯).neg_mem hs2_Ku)
        ((ℚ⟮prop2U⟯).mul_mem (IntermediateField.mem_adjoin_simple_self ℚ prop2U) hs2_Ku)
    · exact (ℚ⟮prop2U⟯).sub_mem hs2_Ku (IntermediateField.mem_adjoin_simple_self ℚ prop2U)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hαm : prop2Alpha ∈ prop2K := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hγm : prop2Gamma ∈ prop2K := IntermediateField.subset_adjoin ℚ _ (by simp)
    rw [show prop2U = (prop2Alpha - prop2Gamma) / 2 by dsimp only [prop2Alpha, prop2Gamma]; ring]
    exact prop2K.div_mem (prop2K.sub_mem hαm hγm) (prop2K.natCast_mem 2)

private lemma prop2_ku_embeddings :
    let Ku : IntermediateField ℚ ℝ := ℚ⟮prop2U⟯
    ∃ (_ : NumberField Ku), NumberField.IsTotallyReal Ku ∧
      ∃ (τKu : Ku ≃ₐ[ℚ] Ku) (σKu : Fin 4 → (Ku →+* ℝ)),
        τKu ⟨prop2U, IntermediateField.mem_adjoin_simple_self ℚ prop2U⟩ =
          -⟨prop2U, IntermediateField.mem_adjoin_simple_self ℚ prop2U⟩ ∧
        τKu.trans τKu = AlgEquiv.refl ∧
        Function.Bijective σKu ∧
        σKu 0 = Ku.val.toRingHom ∧
        (∀ x : Ku, σKu 2 x = (τKu x : ℝ)) ∧
        (∀ x : Ku, σKu 3 x = σKu 1 (τKu x)) := by
  let Ku : IntermediateField ℚ ℝ := ℚ⟮prop2U⟯
  have hu_pos : 0 < prop2U := Real.sqrt_pos.mpr (by linarith [prop2S2_pos])
  have hv_pos : 0 < prop2V := Real.sqrt_pos.mpr (by linarith [prop2S2_lt])
  have hvu : prop2V < prop2U := by
    have hsq : prop2V ^ 2 < prop2U ^ 2 := by linarith [prop2S2_pos, prop2U_sq, prop2V_sq]
    nlinarith
  have hmu_root : Polynomial.aeval (-prop2U) (prop2PolyZ.map (Int.castRingHom ℚ)) = 0 :=
    prop2_poly_aeval (-prop2U) (by
      have h4 : (-prop2U) ^ 4 = (prop2U ^ 2) ^ 2 := by ring
      nlinarith [prop2S2_sq, prop2U_sq])
  have hmv_root : Polynomial.aeval (-prop2V) (prop2PolyZ.map (Int.castRingHom ℚ)) = 0 :=
    prop2_poly_aeval (-prop2V) (by
      have h4 : (-prop2V) ^ 4 = (prop2V ^ 2) ^ 2 := by ring
      nlinarith [prop2S2_sq, prop2V_sq])
  have hKu_fin : Module.finrank ℚ Ku = 4 :=
    (IntermediateField.adjoin.finrank prop2U_integral).trans prop2U_minpoly_deg
  have hFD_Ku : FiniteDimensional ℚ Ku := Module.finite_of_finrank_eq_succ hKu_fin
  let uK : Ku := ⟨prop2U, IntermediateField.mem_adjoin_simple_self ℚ prop2U⟩
  have hKu_min_eq : minpoly ℚ prop2U = minpoly ℚ uK :=
    minpoly.algHom_eq Ku.val Ku.val.injective uK
  let roots4 : Fin 4 → ℝ := ![prop2U, prop2V, -prop2U, -prop2V]
  have hroots4_mem : ∀ k : Fin 4, roots4 k ∈ (minpoly ℚ prop2U).aroots ℝ := fun k ↦ by
    rw [Polynomial.mem_aroots]; refine ⟨minpoly.ne_zero prop2U_integral, ?_⟩
    rw [prop2U_minpoly]
    fin_cases k
    · exact prop2U_root
    · exact prop2V_root
    · exact hmu_root
    · exact hmv_root
  let eqvKu := IntermediateField.algHomAdjoinIntegralEquiv ℚ (K := ℝ) prop2U_integral
  let hom4 : Fin 4 → (Ku →ₐ[ℚ] ℝ) := fun k ↦ eqvKu.symm ⟨roots4 k, hroots4_mem k⟩
  have hhom4_u : ∀ k : Fin 4, hom4 k uK = roots4 k := fun k ↦ by
    change eqvKu.symm ⟨roots4 k, hroots4_mem k⟩ (IntermediateField.AdjoinSimple.gen ℚ prop2U) = _
    exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ prop2U_integral _
  have hhom4_inj : Function.Injective hom4 := fun j k hjk ↦ by
    have heq : roots4 j = roots4 k := by rw [← hhom4_u j, ← hhom4_u k, hjk]
    fin_cases j <;> fin_cases k <;> simp [roots4] at heq ⊢ <;> linarith
  rcases isTotallyReal_of_four_real_hom hKu_fin hhom4_inj with ⟨hNF_Ku, hTR_Ku⟩
  have huK_int : IsIntegral ℚ uK := Algebra.IsIntegral.isIntegral uK
  have hmuK_root : Polynomial.aeval (-uK) (minpoly ℚ uK) = 0 := by
    apply Ku.val.injective
    change Ku.val (Polynomial.aeval (-uK) (minpoly ℚ uK)) = Ku.val 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply Ku.val (-uK)]
    change Polynomial.aeval (-prop2U) (minpoly ℚ uK) = 0
    rw [← hKu_min_eq, prop2U_minpoly]; exact hmu_root
  let eqvAut := IntermediateField.algHomAdjoinIntegralEquiv ℚ (K := Ku) huK_int
  have h_gen_top : (IntermediateField.adjoin ℚ ({uK} : Set Ku)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx' : x ∈ IntermediateField.map Ku.val (IntermediateField.adjoin ℚ ({uK} : Set Ku)) := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; exact hx
    rcases hx' with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  let topEquiv : Ku ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({uK} : Set Ku) :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq h_gen_top).symm
  let τ₀ : Ku →ₐ[ℚ] Ku :=
    (eqvAut.symm ⟨-uK, (Polynomial.mem_aroots).mpr ⟨minpoly.ne_zero huK_int, hmuK_root⟩⟩).comp
      topEquiv.toAlgHom
  have hτ₀_u : τ₀ uK = -uK := by
    change eqvAut.symm _ (IntermediateField.AdjoinSimple.gen ℚ uK) = -uK
    exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ huK_int _
  have hτ₀_comp : τ₀.comp τ₀ = AlgHom.id ℚ Ku := by
    have hadj : Algebra.adjoin ℚ ({uK} : Set Ku) = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic uK), h_gen_top]; rfl
    have heq : uK ∈ AlgHom.equalizer (τ₀.comp τ₀) (AlgHom.id ℚ Ku) := by
      change τ₀ (τ₀ uK) = uK; rw [hτ₀_u, map_neg, hτ₀_u, neg_neg]
    have hle := Algebra.adjoin_le (Set.singleton_subset_iff.mpr heq)
    rw [hadj] at hle; exact AlgHom.ext fun z ↦ hle Algebra.mem_top
  let τKu : Ku ≃ₐ[ℚ] Ku := AlgEquiv.ofAlgHom τ₀ τ₀ hτ₀_comp hτ₀_comp
  have hτKu_u : τKu uK = -uK := hτ₀_u
  have hτKu_sq : τKu.trans τKu = AlgEquiv.refl :=
    AlgEquiv.ext fun x ↦ AlgHom.congr_fun hτ₀_comp x
  let σKu : Fin 4 → (Ku →+* ℝ) := fun k ↦
    match k with
    | ⟨0, _⟩ => Ku.val.toRingHom
    | ⟨1, _⟩ => (hom4 1).toRingHom
    | ⟨2, _⟩ => Ku.val.toRingHom.comp τKu.toAlgHom.toRingHom
    | ⟨3, _⟩ => (hom4 1).toRingHom.comp τKu.toAlgHom.toRingHom
  have hσKu_u : ∀ k : Fin 4, σKu k uK = roots4 k := fun k ↦ by
    fin_cases k
    · rfl
    · exact hhom4_u 1
    · change (τKu uK : ℝ) = -prop2U; rw [hτKu_u]; rfl
    · change hom4 1 (τKu uK) = -prop2V; rw [hτKu_u, map_neg, hhom4_u 1]; simp [roots4]
  have hσKu_bij : Function.Bijective σKu := by
    have hinj : Function.Injective σKu := fun j k hjk ↦ by
      have heq : roots4 j = roots4 k := by rw [← hσKu_u j, ← hσKu_u k, hjk]
      fin_cases j <;> fin_cases k <;> simp [roots4] at heq ⊢ <;> linarith
    have hcard : Fintype.card (Ku →+* ℝ) = Fintype.card (Fin 4) := by
      rw [card_ringHom_real_eq_nrRealPlaces_local Ku, ← IsTotallyReal.finrank, hKu_fin,
        Fintype.card_fin]
    exact (Fintype.bijective_iff_injective_and_card σKu).mpr ⟨hinj, hcard.symm⟩
  exact ⟨hNF_Ku, hTR_Ku, τKu, σKu, hτKu_u, hτKu_sq, hσKu_bij, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma prop2_alpha_beta_gamma_linIndep :
    LinearIndependent ℚ ![1, prop2Alpha, prop2Beta, prop2Gamma] := by
  have hu_sub_li : LinearIndependent ℚ ![1, prop2U, prop2U ^ 2, prop2U ^ 3] :=
    linearIndependent_quartic_powers prop2U_minpoly_deg
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h_expand : ∑ j : Fin 4, (![c 0 - 3 * c 1 + 3 * c 2 - 3 * c 3,
      c 1 - 3 * c 2 - c 3, c 1 - c 2 + c 3, c 2] : Fin 4 → ℚ) j •
      (![1, prop2U, prop2U ^ 2, prop2U ^ 3] : Fin 4 → ℝ) j = 0 := by
    have h1 : prop2Alpha = prop2U ^ 2 - 3 + prop2U := by
      dsimp only [prop2Alpha]; rw [prop2U_sq]; ring
    have h2 : prop2Beta = -(prop2U ^ 2 - 3) + prop2U * (prop2U ^ 2 - 3) := by
      dsimp only [prop2Beta]; rw [prop2U_sq]; ring
    have h3 : prop2Gamma = prop2U ^ 2 - 3 - prop2U := by
      dsimp only [prop2Gamma]; rw [prop2U_sq]; ring
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Rat.smul_def, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      at hc ⊢
    rw [h1, h2, h3] at hc
    linear_combination hc
  have hd := Fintype.linearIndependent_iff.mp hu_sub_li _ h_expand
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2; have hd3 := hd 3
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hd0 hd1 hd2 hd3
  fin_cases k <;> dsimp <;> linarith

private lemma prop2_field_setup :
    ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)),
      l 0 = ℝ ∙ ![1, prop2Alpha, prop2Beta, prop2Gamma] ∧
      IsAlgebraicCF l ∧
      ∃ (_ : NumberField prop2K),
        NumberField.IsTotallyReal prop2K ∧
        (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry l G) := by
  let Ku : IntermediateField ℚ ℝ := ℚ⟮prop2U⟯
  rcases prop2_ku_embeddings with
    ⟨hNF_Ku, hTR_Ku, τKu, σKu, hτKu_u, hτKu_sq, hσKu_bij, hσKu0, hσKu2, hσKu3⟩
  have hKu_fin : Module.finrank ℚ Ku = 4 :=
    (IntermediateField.adjoin.finrank prop2U_integral).trans prop2U_minpoly_deg
  let eK : Ku ≃ₐ[ℚ] prop2K := IntermediateField.equivOfEq prop2_adjoin_eq.symm
  have hK_fin : Module.finrank ℚ prop2K = 4 :=
    (LinearEquiv.finrank_eq eK.symm.toLinearEquiv).trans hKu_fin
  have hFD_K : FiniteDimensional ℚ prop2K := Module.finite_of_finrank_eq_succ hK_fin
  have hNF_K : NumberField prop2K := NumberField.of_module_finite ℚ prop2K
  have hTR_K : NumberField.IsTotallyReal prop2K :=
    (NumberField.isTotallyReal_iff_ofRingEquiv eK.toRingEquiv).mp hTR_Ku
  have hli := prop2_alpha_beta_gamma_linIndep
  have hcons_eq : Fin.cons (1 : ℝ) ![prop2Alpha, prop2Beta, prop2Gamma] =
      ![1, prop2Alpha, prop2Beta, prop2Gamma] := by ext i; fin_cases i <;> rfl
  have hspan_K : Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ)
      ![prop2Alpha, prop2Beta, prop2Gamma])) = prop2K.toSubmodule := by
    rw [hcons_eq]
    refine span_rat_eq_of_four_linIndep hK_fin (fun i ↦ ?_) hli
    fin_cases i
    · exact prop2K.one_mem
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
  let σK : Fin 4 → (prop2K →+* ℝ) := fun k ↦ (σKu k).comp eK.symm.toAlgHom.toRingHom
  have hσK_bij : Function.Bijective σK := by
    have hpre : Function.Bijective (fun φ : Ku →+* ℝ ↦ φ.comp eK.symm.toAlgHom.toRingHom) :=
      ⟨fun φ₁ φ₂ h ↦ RingHom.ext fun y ↦ by simpa using RingHom.congr_fun h (eK y),
        fun ψ ↦ ⟨ψ.comp eK.toAlgHom.toRingHom, RingHom.ext fun x ↦ by simp⟩⟩
    exact hpre.comp hσKu_bij
  let l : Fin 4 → Submodule ℝ (Fin 4 → ℝ) := fun k ↦ ℝ ∙ Fin.cons 1 (fun j ↦ σK k
    ⟨(![prop2Alpha, prop2Beta, prop2Gamma] : Fin 3 → ℝ) j, by
      change (Fin.cons (1 : ℝ) ![prop2Alpha, prop2Beta, prop2Gamma] : Fin 4 → ℝ) j.succ ∈
        prop2K.toSubmodule
      rw [← hspan_K]; exact Submodule.subset_span ⟨j.succ, rfl⟩⟩)
  have hl_alg : IsAlgebraicCF l :=
    isAlgebraicCF_of_totallyReal_qBasis prop2K (hcons_eq ▸ hli) hspan_K hσK_bij
  have hl0 : l 0 = ℝ ∙ ![1, prop2Alpha, prop2Beta, prop2Gamma] := by
    refine congrArg (ℝ ∙ ·) (by ext c; fin_cases c <;> simp [σK, hσKu0] <;> rfl)
  have hσK_tilde : IsTildeEmbeddingFamily prop2K σK := by
    let τK : prop2K ≃ₐ[ℚ] prop2K := eK.symm.trans (τKu.trans eK)
    have hτK_val : ∀ x : prop2K, (τK x : ℝ) = σK 2 x := fun x ↦ by
      rw [show σK 2 x = σKu 2 (eK.symm x) from rfl, hσKu2]
      rfl
    have hτK_sq : τK.trans τK = AlgEquiv.refl := by
      refine AlgEquiv.ext fun x ↦ ?_
      have h2 := AlgEquiv.congr_fun hτKu_sq (eK.symm x)
      simpa [τK, AlgEquiv.trans_apply] using congrArg eK h2
    have hσK0 : σK 0 = prop2K.val.toRingHom := by
      ext x; change (σKu 0 (eK.symm x)) = (x : ℝ); rw [hσKu0]; rfl
    have hσK3 : σK 3 = (σK 1).comp τK.toRingHom := by
      ext x; change σKu 3 (eK.symm x) = σKu 1 (eK.symm (τK x))
      rw [hσKu3]; simp [τK, AlgEquiv.trans_apply]
    refine (isTildeEmbeddingFamily_def prop2K σK).mpr
      ⟨hσK_bij, hσK0, ?_, ?_, τK, hτK_val, hτK_sq, hσK3⟩
    · ext x; simp only [Set.mem_range, SetLike.mem_coe]
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ hτK_val y ▸ (τK y).2, fun hx ↦ ⟨τK ⟨x, hx⟩, by
        rw [← hτK_val]; exact congrArg Subtype.val (AlgEquiv.congr_fun hτK_sq ⟨x, hx⟩)⟩⟩
    · rw [hσK3]; change Set.range ((σK 1) ∘ τK) = Set.range (σK 1)
      rw [Set.range_comp, τK.surjective.range_eq, Set.image_univ]
  have hs2_Ku : prop2S2 ∈ Ku := by
    rw [show prop2S2 = prop2U ^ 2 - 3 by linarith [prop2U_sq]]
    exact Ku.sub_mem (Ku.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ prop2U) 2)
      (Ku.natCast_mem 3)
  let uK : Ku := ⟨prop2U, IntermediateField.mem_adjoin_simple_self ℚ prop2U⟩
  have hs2_fix : σKu 2 ⟨prop2S2, hs2_Ku⟩ = prop2S2 := by
    have heq : (⟨prop2S2, hs2_Ku⟩ : Ku) = uK ^ 2 - 3 :=
      Subtype.ext (by change prop2S2 = prop2U ^ 2 - 3; linarith [prop2U_sq])
    rw [hσKu2, heq, map_sub, map_pow, map_ofNat, hτKu_u, neg_sq]
    change (prop2U ^ 2 - 3 : ℝ) = prop2S2; linarith [prop2U_sq]
  let ωK : prop2K := ⟨prop2Alpha, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let ψK : prop2K := ⟨prop2Beta, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hσ2_ωK : σK 2 ωK = prop2Gamma := by
    have heq : eK.symm ωK = ⟨prop2S2, hs2_Ku⟩ + uK := Subtype.ext rfl
    change σKu 2 (eK.symm ωK) = prop2Gamma
    rw [heq, map_add, hs2_fix, hσKu2, hτKu_u, IntermediateField.coe_neg]
    change prop2S2 + -(prop2U : ℝ) = prop2S2 - prop2U; ring
  have hσ2_ψK : σK 2 ψK = -prop2S2 - prop2U * prop2S2 := by
    have heq : eK.symm ψK = -⟨prop2S2, hs2_Ku⟩ + uK * ⟨prop2S2, hs2_Ku⟩ := Subtype.ext rfl
    change σKu 2 (eK.symm ψK) = _
    rw [heq, map_add, map_neg, map_mul, hs2_fix, hσKu2, hτKu_u, IntermediateField.coe_neg]
    change -prop2S2 + -(prop2U : ℝ) * prop2S2 = -prop2S2 - prop2U * prop2S2; ring
  have hdeg_ωK : (minpoly ℚ (ωK : ℝ)).degree = 4 := by
    refine degree_minpoly_eq_four_of_tildeEmbedding prop2K hσK_tilde (x := ωK) (by
      rw [hσ2_ωK]; change prop2Gamma ≠ prop2Alpha
      dsimp only [prop2Alpha, prop2Gamma]
      have hu_pos : 0 < prop2U := Real.sqrt_pos.mpr (by linarith [prop2S2_pos])
      linarith) ?_
    rintro ⟨q, hq⟩; rw [hσ2_ωK] at hq
    refine irrational_sqrt_two ⟨q / 2, ?_⟩
    push_cast
    change (q : ℝ) = prop2S2 + prop2U + (prop2S2 - prop2U) at hq
    change (q : ℝ) / 2 = prop2S2
    linarith
  have hdeg_ψK : (minpoly ℚ (ψK : ℝ)).degree = 4 := by
    refine degree_minpoly_eq_four_of_tildeEmbedding prop2K hσK_tilde (x := ψK) (by
      rw [hσ2_ψK]; change -prop2S2 - prop2U * prop2S2 ≠ prop2Beta
      dsimp only [prop2Beta]
      have hu_pos : 0 < prop2U := Real.sqrt_pos.mpr (by linarith [prop2S2_pos])
      nlinarith [prop2S2_pos]) ?_
    rintro ⟨q, hq⟩; rw [hσ2_ψK] at hq
    refine irrational_sqrt_two ⟨-q / 2, ?_⟩
    push_cast
    change (q : ℝ) = -prop2S2 + prop2U * prop2S2 + (-prop2S2 - prop2U * prop2S2) at hq
    change -(q : ℝ) / 2 = prop2S2
    linarith
  have hT3 : Theorem3Condition 0 prop2Alpha prop2Beta prop2Gamma := by
    refine (theorem3Condition_def 0 prop2Alpha prop2Beta prop2Gamma).mpr
      ⟨σK, hσK_tilde, ωK, ψK, hdeg_ωK, hdeg_ψK, ?_, ?_⟩
    · rw [tildeGamma_def, hσ2_ωK]; exact VecEquiv.refl _
    · rw [tildePsiSum_def, hσ2_ωK, hσ2_ψK]; dsimp only [prop2Alpha, prop2Beta, prop2Gamma]; ring
  exact ⟨l, hl0, hl_alg, hNF_K, hTR_K,
    (exists_properSymmetry_dim3_iff hl_alg hl0).mpr ⟨0, hT3⟩⟩

private lemma prop2_not_normal : ¬ Normal ℚ prop2K := by
  intro hnorm
  let Ku : IntermediateField ℚ ℝ := ℚ⟮prop2U⟯
  let uK : Ku := ⟨prop2U, IntermediateField.mem_adjoin_simple_self ℚ prop2U⟩
  let eK : Ku ≃ₐ[ℚ] prop2K := IntermediateField.equivOfEq prop2_adjoin_eq.symm
  have hKu_fin : Module.finrank ℚ Ku = 4 :=
    (IntermediateField.adjoin.finrank prop2U_integral).trans prop2U_minpoly_deg
  have hu_sub_li : LinearIndependent ℚ ![1, prop2U, prop2U ^ 2, prop2U ^ 3] :=
    linearIndependent_quartic_powers prop2U_minpoly_deg
  have hv_in_K : prop2V ∈ prop2K := real_root_of_splits hnorm (x := eK uK) (by
    change Polynomial.aeval prop2V (minpoly ℚ prop2U) = 0; rw [prop2U_minpoly]; exact prop2V_root)
  have hv_span : prop2V ∈ Submodule.span ℚ (Set.range ![1, prop2U, prop2U ^ 2, prop2U ^ 3]) := by
    have hsp := span_rat_eq_of_four_linIndep hKu_fin (fun i ↦ by
      fin_cases i
      · exact Ku.one_mem
      · exact uK.2
      · exact Ku.pow_mem uK.2 2
      · exact Ku.pow_mem uK.2 3) hu_sub_li
    rw [hsp]
    exact (eK.symm ⟨prop2V, hv_in_K⟩).2
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
  rcases hv_span with ⟨c, hc⟩
  let a : ℚ := c 0 + 3 * c 2; let b : ℚ := c 2
  let c' : ℚ := c 1 + 3 * c 3; let d : ℚ := c 3
  have hv_eq : prop2V =
      (a : ℝ) + (b : ℝ) * prop2S2 + ((c' : ℝ) + (d : ℝ) * prop2S2) * prop2U := by
    have hc' : ∑ i : Fin 4, c i • (![1, prop2U, prop2U ^ 2, prop2U ^ 3] : Fin 4 → ℝ) i = prop2V :=
      hc
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Rat.smul_def] at hc'
    have hu3 : prop2U ^ 3 = 3 * prop2U + prop2U * prop2S2 := by
      calc prop2U ^ 3 = prop2U * prop2U ^ 2 := by ring
        _ = prop2U * (3 + prop2S2) := by rw [prop2U_sq]
        _ = 3 * prop2U + prop2U * prop2S2 := by ring
    simp only [a, b, c', d]; push_cast
    linear_combination -hc' + (c 2 : ℝ) * prop2U_sq + (c 3 : ℝ) * hu3
  have hsq_eq : prop2V ^ 2 = ((a : ℝ) + (b : ℝ) * prop2S2) ^ 2 +
      ((c' : ℝ) + (d : ℝ) * prop2S2) ^ 2 * (3 + prop2S2) +
      2 * ((a : ℝ) + (b : ℝ) * prop2S2) * ((c' : ℝ) + (d : ℝ) * prop2S2) * prop2U := by
    rw [hv_eq]
    linear_combination ((c' : ℝ) + (d : ℝ) * prop2S2) ^ 2 * prop2U_sq
  let p : ℚ := a * c' + 2 * b * d; let q : ℚ := a * d + b * c'
  let r₀ : ℚ := a ^ 2 + 2 * b ^ 2 + 3 * c' ^ 2 + 6 * d ^ 2 + 4 * c' * d - 3
  let r₂ : ℚ := 2 * a * b + c' ^ 2 + 2 * d ^ 2 + 6 * c' * d + 1
  have hlin0 : r₀ • (1 : ℝ) + (2 * (p - 3 * q)) • prop2U +
      r₂ • (prop2U ^ 2 - 3) + (2 * q) • prop2U ^ 3 = 0 := by
    have hsub : 2 * (p - 3 * q : ℝ) * prop2U + 2 * (q : ℝ) * prop2U ^ 3 =
        2 * ((a : ℝ) + (b : ℝ) * prop2S2) * ((c' : ℝ) + (d : ℝ) * prop2S2) * prop2U := by
      have hs : prop2U * prop2S2 = prop2U ^ 3 - 3 * prop2U := by
        linear_combination -prop2U * prop2U_sq
      dsimp only [p, q]; push_cast
      linear_combination -2 * (b : ℝ) * d * prop2U * prop2S2_sq -
        2 * ((a : ℝ) * d + b * c') * hs
    have hrat0 : (r₀ : ℝ) + (r₂ : ℝ) * (prop2U ^ 2 - 3) =
        ((a : ℝ) + (b : ℝ) * prop2S2) ^ 2 + ((c' : ℝ) + (d : ℝ) * prop2S2) ^ 2 * (3 + prop2S2) -
          (3 - prop2S2) := by
      simp only [r₀, r₂]; push_cast
      have h1 : prop2U ^ 2 - 3 = prop2S2 := by linarith [prop2U_sq]
      rw [h1]
      linear_combination -(((b : ℝ) ^ 2 + 2 * c' * d + 3 * d ^ 2 + d ^ 2 * prop2S2) * prop2S2_sq)
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    linear_combination hsub + hrat0 - hsq_eq + prop2V_sq
  have hcoeff0 := Fintype.linearIndependent_iff.mp hu_sub_li
    ![r₀ - 3 * r₂, 2 * (p - 3 * q), r₂, 2 * q] (by
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Rat.smul_def, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] at hlin0 ⊢
      linear_combination hlin0)
  have hq0 : q = 0 := by have := hcoeff0 3; simp at this; linarith
  have hp0 : p = 0 := by have := hcoeff0 1; simp at this; linarith
  have hprod0 : ((a : ℝ) + (b : ℝ) * prop2S2) * ((c' : ℝ) + (d : ℝ) * prop2S2) = 0 := by
    calc ((a : ℝ) + (b : ℝ) * prop2S2) * ((c' : ℝ) + (d : ℝ) * prop2S2)
        = (p : ℝ) + (q : ℝ) * prop2S2 + (b : ℝ) * (d : ℝ) * (prop2S2 ^ 2 - 2) := by
          simp only [p, q]; push_cast; ring
      _ = 0 := by rw [hp0, hq0, prop2S2_sq]; norm_num
  rcases mul_eq_zero.mp hprod0 with hab0 | hcd0
  · simp only [hab0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      mul_zero, zero_mul, add_zero, prop2V_sq] at hsq_eq
    let x : ℚ := c' ^ 2 + 2 * d ^ 2; let y : ℚ := 2 * c' * d
    have hxy : ((3 * x + 2 * y - 3 : ℚ) : ℝ) + ((x + 3 * y + 1 : ℚ) : ℝ) * √2 = 0 := by
      simp only [x, y]; push_cast
      linear_combination -hsq_eq - (3 * (d : ℝ) ^ 2 + 2 * c' * d + d ^ 2 * √2) * prop2S2_sq
    rcases rat_add_sqrt_two_eq_zero hxy with ⟨hxy1, hxy2⟩
    have hx : x = 11 / 7 := by linarith
    have hy : y = -6 / 7 := by linarith
    have hdiff_sq : (c' ^ 2 - 2 * d ^ 2) ^ 2 = 1 := by
      calc (c' ^ 2 - 2 * d ^ 2) ^ 2 = x ^ 2 - 2 * y ^ 2 := by dsimp only [x, y]; ring
        _ = 1 := by rw [hx, hy]; norm_num
    rcases sq_eq_one_iff.mp hdiff_sq with h1 | hm1
    · have hc_sq : (7 * c' / 3) ^ 2 = 7 := by
        have : c' ^ 2 = 9 / 7 := by dsimp only [x] at hx; linarith
        calc (7 * c' / 3) ^ 2 = 49 / 9 * c' ^ 2 := by ring
          _ = 7 := by rw [this]; norm_num
      exact (not_rat_sq_eq_seven_or_fourteen (7 * c' / 3)).1 hc_sq
    · have hc_sq : (7 * c') ^ 2 = 14 := by
        have : c' ^ 2 = 2 / 7 := by dsimp only [x] at hx; linarith
        calc (7 * c') ^ 2 = 49 * c' ^ 2 := by ring
          _ = 14 := by rw [this]; norm_num
      exact (not_rat_sq_eq_seven_or_fourteen (7 * c')).2 hc_sq
  · simp only [hcd0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      prop2V_sq] at hsq_eq
    have hxy : ((a ^ 2 + 2 * b ^ 2 - 3 : ℚ) : ℝ) + ((2 * a * b + 1 : ℚ) : ℝ) * √2 = 0 := by
      push_cast
      linear_combination -hsq_eq - (b : ℝ) ^ 2 * prop2S2_sq
    rcases rat_add_sqrt_two_eq_zero hxy with ⟨hxy1, hxy2⟩
    have hsq7 : (a ^ 2 - 2 * b ^ 2) ^ 2 = 7 := by
      have h1 : a ^ 2 + 2 * b ^ 2 = 3 := by linarith
      have h2 : 2 * a * b = -1 := by linarith
      calc (a ^ 2 - 2 * b ^ 2) ^ 2 = (a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2 := by ring
        _ = 3 ^ 2 - 2 * (-1) ^ 2 := by rw [h1, h2]
        _ = 7 := by norm_num
    exact (not_rat_sq_eq_seven_or_fourteen (a ^ 2 - 2 * b ^ 2)).1 hsq7

/-- Proposition 2: There exist real numbers `α, β, γ` and a 3-dimensional algebraic continued
fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` with `l₁ = ℝ ∙ (1, α, β, γ)` such that the totally real
number field `K = ℚ(α, β, γ)` is not normal over `ℚ`, and `CF(l)` admits a proper symmetry but no
proper cyclic symmetry. -/
theorem exists_properSymmetry_and_not_properCyclic_and_not_normal :
    ∃ (α β γ : ℝ) (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)),
      l 0 = ℝ ∙ ![1, α, β, γ] ∧
      IsAlgebraicCF l ∧
      ∃ (_ : NumberField (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ))),
        NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
        ¬ Normal ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
        (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry l G) ∧
        ¬ ∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperCyclicSymmetry l G := by
  rcases prop2_field_setup with ⟨l, hl0, hl_alg, hNF_K, hTR_K, hprop⟩
  have hnot_norm : ¬ Normal ℚ prop2K := prop2_not_normal
  have hnot_cyc : ¬ ∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperCyclicSymmetry l G :=
    fun hex ↦ by
      rcases (exists_properCyclicSymmetry_dim3_iff hl_alg hl0).mp hex with ⟨i, hi⟩
      have hgal : IsGalois ℚ prop2K :=
        ((theorem4Condition_def i prop2Alpha prop2Beta prop2Gamma).mp hi).1
      exact hnot_norm hgal.to_normal
  exact ⟨prop2Alpha, prop2Beta, prop2Gamma, l, hl0, hl_alg,
    hNF_K, hTR_K, hnot_norm, hprop, hnot_cyc⟩

end Papers.arxiv_2212_04758
