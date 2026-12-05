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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2212_04758.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_04758.AlgebraicEigenbasis
import Papers.arxiv_2212_04758.LatticeSymmetryForms
import Papers.arxiv_2212_04758.ModelClasses
import Papers.arxiv_2212_04758.SymmetryAction
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Proper Symmetries, Rational Eigenspaces, and Lattice-Basis Configurations

This module formalizes the permutation normal forms, eigenvalue-product criteria, reduced
involution symmetries, rational invariant eigenspace decompositions, and four-dimensional
lattice-basis theorems for proper and proper cyclic symmetries of 3-dimensional algebraic continued
fractions in I. A. Tlyustangelov, *On symmetries of 3-dimensional algebraic continued fractions*
(`arXiv:2212.04758v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04758.permDoubleSwap0123`,
  `Papers.arxiv_2212_04758.permDoubleSwap0213`,
  `Papers.arxiv_2212_04758.permFourCycle`
* `Papers.arxiv_2212_04758.exists_perm_symPerm_doubleSwap_or_fourCycle`,
  `Papers.arxiv_2212_04758.orderOf_symPerm_eq_two_or_four`,
  `Papers.arxiv_2212_04758.isCyclicSymmetry_iff_orderOf_symPerm_eq_four`,
  `Papers.arxiv_2212_04758.exists_perm_symPerm_doubleSwap0213_of_order_two`,
  `Papers.arxiv_2212_04758.exists_perm_symPerm_fourCycle_of_order_four`
* `Papers.arxiv_2212_04758.isPalindromicSymmetry_reducedSymmetry`,
  `Papers.arxiv_2212_04758.isProperSymmetry_iff_prod_eq_one_of_cyclic_basis`,
  `Papers.arxiv_2212_04758.charpoly_eq_X_pow_four_sub_one_of_properCyclic`,
  `Papers.arxiv_2212_04758.isProperSymmetry_iff_prod_eq_one_of_involution_basis`,
  `Papers.arxiv_2212_04758.sq_eq_one_and_charpoly_of_proper_order_two`,
  `Papers.arxiv_2212_04758.isProperSymmetry_iff_reducedSymmetry`
* `Papers.arxiv_2212_04758.IsRationalSubspace`,
  `Papers.arxiv_2212_04758.exists_rational_eigenspaces_of_order_two`,
  `Papers.arxiv_2212_04758.exists_rational_subspaces_of_proper_cyclic`
* `Papers.arxiv_2212_04758.exists_basisCase22_of_properSymmetry`,
  `Papers.arxiv_2212_04758.exists_basisCase4_of_properCyclicSymmetry`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 3 (, , ,
  , , ,
  , lines 309–465) and Section 4 (,
  , lines 471–497 and 2244–2286).

## Formalization Notes

* In `main.tex:494`, item `(10)` of  prints `\frac{1}{2}\vec z_4` whereas the
  proof (`main.tex:1960`) uses `\frac{1}{4}\vec z_4`; `exists_basisCase22_of_properSymmetry`
  establishes both `BasisCase22` and `PrintedBasisCase22` (via a witness outside index `9`).
* In `main.tex:2249-2261`,  prints `{(4), (8), (7), (3), (10), (5), (1)}`,
  whereas the proof (`main.tex:2284`) eliminates `{(8), (9), (10), (11)}` leaving `(1)`–`(7)`;
  `exists_basisCase4_of_properCyclicSymmetry` proves the seven-case conclusion `BasisCase4`.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix

/-! ### Standard fixed-point-free permutations on `Fin 4` and permutation normal forms -/

/-- The double transposition `(0 1)(2 3)` in `Equiv.Perm (Fin 4)`. -/
def permDoubleSwap0123 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

/-- Definitional expansion of `permDoubleSwap0123`. -/
theorem permDoubleSwap0123_def :
    permDoubleSwap0123 = Equiv.swap 0 1 * Equiv.swap 2 3 := by rfl

@[simp] theorem permDoubleSwap0123_zero : permDoubleSwap0123 0 = 1 := by decide
@[simp] theorem permDoubleSwap0123_one : permDoubleSwap0123 1 = 0 := by decide
@[simp] theorem permDoubleSwap0123_two : permDoubleSwap0123 2 = 3 := by decide
@[simp] theorem permDoubleSwap0123_three : permDoubleSwap0123 3 = 2 := by decide

/-- The double transposition `(0 2)(1 3)` in `Equiv.Perm (Fin 4)`. -/
def permDoubleSwap0213 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

/-- Definitional expansion of `permDoubleSwap0213`. -/
theorem permDoubleSwap0213_def :
    permDoubleSwap0213 = Equiv.swap 0 2 * Equiv.swap 1 3 := by rfl

@[simp] theorem permDoubleSwap0213_zero : permDoubleSwap0213 0 = 2 := by decide
@[simp] theorem permDoubleSwap0213_one : permDoubleSwap0213 1 = 3 := by decide
@[simp] theorem permDoubleSwap0213_two : permDoubleSwap0213 2 = 0 := by decide
@[simp] theorem permDoubleSwap0213_three : permDoubleSwap0213 3 = 1 := by decide

/-- The four-cycle `(0 1 2 3)` sending `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` in `Equiv.Perm (Fin 4)`. -/
def permFourCycle : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- Definitional expansion of `permFourCycle`. -/
theorem permFourCycle_def :
    permFourCycle = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 := by rfl

@[simp] theorem permFourCycle_zero : permFourCycle 0 = 1 := by decide
@[simp] theorem permFourCycle_one : permFourCycle 1 = 2 := by decide
@[simp] theorem permFourCycle_two : permFourCycle 2 = 3 := by decide
@[simp] theorem permFourCycle_three : permFourCycle 3 = 0 := by decide

private def conjTo0123 (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  if σ 0 = 1 then 1 else if σ 0 = 2 then Equiv.swap 1 2 else Equiv.swap 1 3

private def conjTo0213 (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  if σ 0 = 2 then 1 else if σ 0 = 1 then Equiv.swap 1 2 else Equiv.swap 2 3

private def conjToFourCycle (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  if σ 0 = 1 then
    if σ 1 = 2 then 1 else Equiv.swap 2 3
  else if σ 0 = 2 then
    if σ 2 = 1 then Equiv.swap 1 2 else Equiv.swap 1 2 * Equiv.swap 2 3
  else
    if σ 3 = 1 then Equiv.swap 2 3 * Equiv.swap 1 2 else Equiv.swap 1 3

private lemma derangement_fin4_cases :
    ∀ σ : Equiv.Perm (Fin 4), (∀ i, σ i ≠ i) →
      (σ ^ 2 = 1 ∧ (conjTo0123 σ)⁻¹ * σ * conjTo0123 σ = permDoubleSwap0123 ∧
          (conjTo0213 σ)⁻¹ * σ * conjTo0213 σ = permDoubleSwap0213) ∨
        (σ ^ 2 ≠ 1 ∧ σ ^ 4 = 1 ∧
          (conjToFourCycle σ)⁻¹ * σ * conjToFourCycle σ = permFourCycle) := by
  decide

private lemma fourCycle_conj_iff_pow :
    ∀ σ : Equiv.Perm (Fin 4),
      (σ ^ 4 = 1 ∧ σ ^ 2 ≠ 1) ↔
        (conjToFourCycle σ)⁻¹ * σ * conjToFourCycle σ = permFourCycle := by
  decide

private lemma permFourCycle_isCycle : permFourCycle.IsCycle := by
  refine ⟨0, by decide, fun y _ ↦ ?_⟩
  fin_cases y
  · exact ⟨(0 : ℤ), rfl⟩
  · exact ⟨(1 : ℤ), by decide⟩
  · exact ⟨(2 : ℤ), by decide⟩
  · exact ⟨(3 : ℤ), by decide⟩

private lemma not_permDoubleSwap0123_isCycle : ¬ permDoubleSwap0123.IsCycle := by
  intro hc
  have hord : orderOf permDoubleSwap0123 = 4 :=
    hc.orderOf.trans (by decide : permDoubleSwap0123.support.card = 4)
  have hdvd : orderOf permDoubleSwap0123 ∣ 2 :=
    orderOf_dvd_iff_pow_eq_one.mpr (by decide : permDoubleSwap0123 ^ 2 = 1)
  rw [hord] at hdvd
  omega

private lemma orderOf_eq_two_of_sq_eq_one {σ : Equiv.Perm (Fin 4)} (h1 : σ ≠ 1) (h2 : σ ^ 2 = 1) :
    orderOf σ = 2 := by
  have hdvd : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
  have hne1 : orderOf σ ≠ 1 := mt orderOf_eq_one_iff.mp h1
  have hpos : 0 < orderOf σ := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf σ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  interval_cases orderOf σ <;> omega

private lemma orderOf_eq_four_iff_pow (σ : Equiv.Perm (Fin 4)) :
    orderOf σ = 4 ↔ σ ^ 4 = 1 ∧ σ ^ 2 ≠ 1 := by
  constructor
  · intro h4
    refine ⟨by have hp := pow_orderOf_eq_one σ; rwa [h4] at hp, fun hsq ↦ ?_⟩
    have hdvd : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
    rw [h4] at hdvd
    omega
  · rintro ⟨h4, h2⟩
    have hdvd : orderOf σ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr h4
    have hndvd : ¬ orderOf σ ∣ 2 := mt orderOf_dvd_iff_pow_eq_one.mp h2
    have hpos : 0 < orderOf σ := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : orderOf σ ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases orderOf σ <;> omega

/-- For any palindromic symmetry `G` of a 3-dimensional algebraic continued fraction `CF(l)`, some
permutation of the four lines conjugates `symPerm` to `(0 1)(2 3)` or `(0 1 2 3)`. -/
theorem exists_perm_symPerm_doubleSwap_or_fourCycle
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry l G) :
    ∃ π : Equiv.Perm (Fin 4),
      symPerm (l ∘ π) G = permDoubleSwap0123 ∨ symPerm (l ∘ π) G = permFourCycle := by
  have hGs : G ∈ symZ l := (isPalindromicSymmetry_iff.mp hG).1
  rcases derangement_fin4_cases (symPerm l G) (hG.symPerm_ne_self hl) with
    ⟨_, h0123, _⟩ | ⟨_, _, h4⟩
  · exact ⟨conjTo0123 (symPerm l G),
      Or.inl ((symPerm_comp_perm hl.isIrrationalFrame hGs _).trans h0123)⟩
  · exact ⟨conjToFourCycle (symPerm l G),
      Or.inr ((symPerm_comp_perm hl.isIrrationalFrame hGs _).trans h4)⟩

/-- Every palindromic symmetry of a 3-dimensional algebraic continued fraction induces a line
permutation of order `2` or `4`. -/
theorem orderOf_symPerm_eq_two_or_four
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry l G) :
    orderOf (symPerm l G) = 2 ∨ orderOf (symPerm l G) = 4 := by
  have hne1 : symPerm l G ≠ 1 := (isPalindromicSymmetry_iff.mp hG).2
  rcases derangement_fin4_cases (symPerm l G) (hG.symPerm_ne_self hl) with
    ⟨hsq, _, _⟩ | ⟨hsq, hpow4, _⟩
  · exact Or.inl (orderOf_eq_two_of_sq_eq_one hne1 hsq)
  · exact Or.inr ((orderOf_eq_four_iff_pow _).mpr ⟨hpow4, hsq⟩)

/-- A symmetry `G ∈ GL_4(ℤ)` of a four-line continued fraction is cyclic if and only if `G ∈ symZ l`
and `symPerm l G` has order `4`. -/
theorem isCyclicSymmetry_iff_orderOf_symPerm_eq_four
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} :
    IsCyclicSymmetry l G ↔ G ∈ symZ l ∧ orderOf (symPerm l G) = 4 := by
  rw [isCyclicSymmetry_iff]
  refine and_congr_right fun _ ↦ ?_
  set σ := symPerm l G
  constructor
  · rintro ⟨hc, hcard⟩
    have hfp : ∀ i : Fin 4, σ i ≠ i := by
      have huniv : σ.support = Finset.univ := Finset.eq_univ_of_card σ.support hcard
      exact fun i ↦ Equiv.Perm.mem_support.mp (huniv ▸ Finset.mem_univ i)
    rcases derangement_fin4_cases σ hfp with ⟨_, h0123, _⟩ | ⟨hsq, hpow4, _⟩
    · exfalso
      have hc' : ((conjTo0123 σ)⁻¹ * σ * ((conjTo0123 σ)⁻¹)⁻¹).IsCycle := hc.conj
      rw [inv_inv, h0123] at hc'
      exact not_permDoubleSwap0123_isCycle hc'
    · exact (orderOf_eq_four_iff_pow σ).mpr ⟨hpow4, hsq⟩
  · intro hord
    have hconj : (conjToFourCycle σ)⁻¹ * σ * conjToFourCycle σ = permFourCycle :=
      (fourCycle_conj_iff_pow σ).mp ((orderOf_eq_four_iff_pow σ).mp hord)
    let τ := conjToFourCycle σ
    have hσ_eq : σ = τ * permFourCycle * τ⁻¹ := by
      calc σ = τ * (τ⁻¹ * σ * τ) * τ⁻¹ := by group
        _ = τ * permFourCycle * τ⁻¹ := by rw [hconj]
    rw [hσ_eq]
    exact ⟨permFourCycle_isCycle.conj,
      (Equiv.Perm.card_support_conj.trans (by decide : permFourCycle.support.card = 4))⟩

/-- If a palindromic symmetry `G` of `CF(l) ∈ 𝔄_3` satisfies `orderOf (symPerm l G) = 2`, some
reindexing of `l` conjugates `symPerm` to `(0 2)(1 3)`. -/
theorem exists_perm_symPerm_doubleSwap0213_of_order_two
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry l G)
    (hord : orderOf (symPerm l G) = 2) :
    ∃ π : Equiv.Perm (Fin 4), symPerm (l ∘ π) G = permDoubleSwap0213 := by
  have hGs : G ∈ symZ l := (isPalindromicSymmetry_iff.mp hG).1
  rcases derangement_fin4_cases (symPerm l G) (hG.symPerm_ne_self hl) with
    ⟨_, _, h0213⟩ | ⟨hsq, _, _⟩
  · exact ⟨conjTo0213 (symPerm l G), (symPerm_comp_perm hl.isIrrationalFrame hGs _).trans h0213⟩
  · exact absurd (hord ▸ pow_orderOf_eq_one (symPerm l G)) hsq

/-- If a palindromic symmetry `G` of `CF(l) ∈ 𝔄_3` satisfies `orderOf (symPerm l G) = 4`, some
reindexing of `l` conjugates `symPerm` to `(0 1 2 3)`. -/
theorem exists_perm_symPerm_fourCycle_of_order_four
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry l G)
    (hord : orderOf (symPerm l G) = 4) :
    ∃ π : Equiv.Perm (Fin 4), symPerm (l ∘ π) G = permFourCycle := by
  have hGs : G ∈ symZ l := (isPalindromicSymmetry_iff.mp hG).1
  have hconj := (fourCycle_conj_iff_pow (symPerm l G)).mp ((orderOf_eq_four_iff_pow _).mp hord)
  exact ⟨conjToFourCycle (symPerm l G), (symPerm_comp_perm hl.isIrrationalFrame hGs _).trans hconj⟩

/-! ### Reduced involution symmetry and eigenvalue-product criteria -/

/-- For any palindromic symmetry `G` of `CF(l) ∈ 𝔄_3`, `reducedSymmetry l G` is a palindromic
symmetry whose induced line permutation has order `2`. -/
theorem isPalindromicSymmetry_reducedSymmetry
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry l G) :
    IsPalindromicSymmetry l (reducedSymmetry l G) ∧
      orderOf (symPerm l (reducedSymmetry l G)) = 2 := by
  have hGs : G ∈ symZ l := (isPalindromicSymmetry_iff.mp hG).1
  rw [reducedSymmetry_def]
  rcases orderOf_symPerm_eq_two_or_four hl hG with h2 | h4
  · simp only [h2, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨hG, trivial⟩
  · simp only [h4, ↓reduceIte]
    have hpow : symPerm l (G ^ 2) = (symPerm l G) ^ 2 := symPerm_pow hl.isIrrationalFrame hGs 2
    have hord2 : orderOf (symPerm l (G ^ 2)) = 2 := by
      rw [hpow, orderOf_pow, h4]
      decide
    refine ⟨isPalindromicSymmetry_iff.mpr ⟨(symZ l).pow_mem hGs 2, fun h1 ↦ ?_⟩, hord2⟩
    rw [h1, orderOf_one] at hord2
    omega

private noncomputable def basisOfLineGenerators {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsLineFrame l)
    {b : Fin n → (Fin n → ℝ)} (hb : ∀ i, b i ≠ 0 ∧ l i = ℝ ∙ b i) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfTopLeSpanOfCardEqFinrank b
    (by
      rw [← hl.iSup_eq_top]
      refine iSup_le fun i ↦ ?_
      rw [(hb i).2, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨i, rfl⟩)
    (by simp)

private lemma basisOfLineGenerators_apply {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsLineFrame l)
    {b : Fin n → (Fin n → ℝ)} (hb : ∀ i, b i ≠ 0 ∧ l i = ℝ ∙ b i) (i : Fin n) :
    basisOfLineGenerators hl hb i = b i := by
  simp [basisOfLineGenerators, coe_basisOfTopLeSpanOfCardEqFinrank]

private lemma det_basis_matrix_ne_zero (v : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ)) :
    (Matrix.of fun j i : Fin 4 ↦ v i j).det ≠ 0 := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j i ↦ v i j
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ v.repr (Pi.single j 1) i
  have hPQ : P * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [P, Q, Pi.single_apply, mul_comm, eq_comm] using
      congr_fun (v.sum_repr (Pi.single k 1)) j
  intro h0
  have h1 : (P * Q).det = 1 := by rw [hPQ, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma eq_of_glZLinearEquiv_basis_eq {G H : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (v : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ))
    (h : ∀ i, glZLinearEquiv G (v i) = glZLinearEquiv H (v i)) : G = H := by
  have heq : (glZLinearEquiv G).toLinearMap = (glZLinearEquiv H).toLinearMap :=
    v.ext h
  ext j k
  apply Int.cast_injective (α := ℝ)
  have hjk := congr_fun (LinearMap.congr_fun heq (Pi.single k 1)) j
  simpa [glZLinearEquiv_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hjk

private lemma charpoly_rat_eq_of_real {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} {p : Polynomial ℚ}
    (h : (G.1.map (Int.castRingHom ℝ)).charpoly = p.map (algebraMap ℚ ℝ)) :
    (G.1.map (Int.castRingHom ℚ)).charpoly = p := by
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [← h, ← Matrix.charpoly_map, Matrix.map_map]
  congr 1

/-- Eigenvalue-product criterion for properness of a palindromic symmetry whose matrix in a frame
basis `b 0, b 1, b 2, b 3` has cyclic form `b 0 ↦ μ 1 • b 1 ↦ … ↦ μ 0 • b 0`. -/
theorem isProperSymmetry_iff_prod_eq_one_of_cyclic_basis
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry l G)
    {b : Fin 4 → (Fin 4 → ℝ)} (hb : ∀ i, b i ≠ 0 ∧ l i = ℝ ∙ b i) {μ : Fin 4 → ℝ}
    (h0 : glZLinearEquiv G (b 0) = μ 1 • b 1)
    (h1 : glZLinearEquiv G (b 1) = μ 2 • b 2)
    (h2 : glZLinearEquiv G (b 2) = μ 3 • b 3)
    (h3 : glZLinearEquiv G (b 3) = μ 0 • b 0) :
    IsProperSymmetry l G ↔ μ 0 * μ 1 * μ 2 * μ 3 = 1 := by
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hl.isIrrationalFrame).1
  let v := basisOfLineGenerators hlf hb
  have hv_eq : ∀ i, v i = b i := basisOfLineGenerators_apply hlf hb
  have hv_line : ∀ i, l i = ℝ ∙ v i := fun i ↦ by rw [hv_eq, (hb i).2]
  rw [isProperSymmetry_iff_exists_fixed_notMem hl hG]
  constructor
  · rintro ⟨x, hxnot, hxG⟩
    have hc_ne : ∀ i, v.repr x i ≠ 0 := fun i h0' ↦
      hxnot i ((mem_hyperfaceSpan_basis_iff v hv_line i x).mpr h0')
    have hexp : glZLinearEquiv G x =
        (v.repr x 3 * μ 0) • v 0 + (v.repr x 0 * μ 1) • v 1 +
          (v.repr x 1 * μ 2) • v 2 + (v.repr x 2 * μ 3) • v 3 := by
      conv_lhs => rw [← v.sum_repr x]
      simp only [Fin.sum_univ_four, map_add, map_smul, hv_eq, h0, h1, h2, h3, smul_smul]
      abel
    rw [hxG] at hexp
    have e0 : v.repr x 0 = v.repr x 3 * μ 0 := by
      simpa using congrArg (fun y ↦ v.repr y 0) hexp
    have e1 : v.repr x 1 = v.repr x 0 * μ 1 := by
      simpa using congrArg (fun y ↦ v.repr y 1) hexp
    have e2 : v.repr x 2 = v.repr x 1 * μ 2 := by
      simpa using congrArg (fun y ↦ v.repr y 2) hexp
    have e3 : v.repr x 3 = v.repr x 2 * μ 3 := by
      simpa using congrArg (fun y ↦ v.repr y 3) hexp
    have hprod : v.repr x 3 * (μ 0 * μ 1 * μ 2 * μ 3) = v.repr x 3 * 1 := by
      calc v.repr x 3 * (μ 0 * μ 1 * μ 2 * μ 3)
          = ((v.repr x 3 * μ 0) * μ 1 * μ 2) * μ 3 := by ring
        _ = v.repr x 3 * 1 := by rw [← e0, ← e1, ← e2, ← e3, mul_one]
    exact mul_left_cancel₀ (hc_ne 3) hprod
  · intro hprod
    have hμ1 : μ 1 ≠ 0 := fun h ↦ by simp [h] at hprod
    have hμ2 : μ 2 ≠ 0 := fun h ↦ by simp [h] at hprod
    have hμ3 : μ 3 ≠ 0 := fun h ↦ by simp [h] at hprod
    let x : Fin 4 → ℝ :=
      v 0 + μ 1 • v 1 + (μ 1 * μ 2) • v 2 + (μ 1 * μ 2 * μ 3) • v 3
    refine ⟨x, fun i hmem ↦ ?_, ?_⟩
    · rw [mem_hyperfaceSpan_basis_iff v hv_line i x] at hmem
      fin_cases i
      · simp [x] at hmem
      · exact hμ1 (by simpa [x] using hmem)
      · exact mul_ne_zero hμ1 hμ2 (by simpa [x] using hmem)
      · exact mul_ne_zero (mul_ne_zero hμ1 hμ2) hμ3 (by simpa [x] using hmem)
    · dsimp only [x]
      simp only [map_add, map_smul, hv_eq, h0, h1, h2, h3, smul_smul]
      have h30 : (μ 1 * μ 2 * μ 3) * μ 0 = 1 := by rw [← hprod]; ring
      rw [h30, one_smul]
      abel

/-- Every proper cyclic symmetry `G` of `CF(l) ∈ 𝔄_3` has rational characteristic polynomial
`X^4 - 1` and satisfies `G^4 = 1`. -/
theorem charpoly_eq_X_pow_four_sub_one_of_properCyclic
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsProperCyclicSymmetry l G) :
    (G.1.map (Int.castRingHom ℚ)).charpoly = Polynomial.X ^ 4 - 1 ∧ G ^ 4 = 1 := by
  rcases isProperCyclicSymmetry_iff.mp hG with ⟨hprop, hcyc⟩
  have hord : orderOf (symPerm l G) = 4 :=
    (isCyclicSymmetry_iff_orderOf_symPerm_eq_four.mp hcyc).2
  obtain ⟨π, hπ⟩ := exists_perm_symPerm_fourCycle_of_order_four hl hcyc.isPalindromicSymmetry hord
  let l' := l ∘ π
  have hl' : IsAlgebraicCF l' := hl.comp_perm π
  have hpal' : IsPalindromicSymmetry l' G :=
    (isPalindromicSymmetry_comp_perm_iff hl.isIrrationalFrame π G).mpr hcyc.isPalindromicSymmetry
  have hprop' : IsProperSymmetry l' G :=
    (isProperSymmetry_comp_perm_iff hl.isIrrationalFrame π G).mpr hprop
  obtain ⟨v, hv⟩ := ((isIrrationalFrame_iff.mp hl'.isIrrationalFrame).1).exists_basis
  have hmap : ∀ i, ∃ c : ℝ, glZLinearEquiv G (v i) = c • v (permFourCycle i) := fun i ↦ by
    have hm := map_line_eq_symPerm hl'.isIrrationalFrame (isPalindromicSymmetry_iff.mp hpal').1 i
    rw [hπ, hv i, hv (permFourCycle i), Submodule.map_span, Set.image_singleton] at hm
    have hmem : glZLinearEquiv G (v i) ∈ ℝ ∙ v (permFourCycle i) :=
      hm ▸ Submodule.mem_span_singleton_self _
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose c hc using hmap
  let μ : Fin 4 → ℝ := ![c 3, c 0, c 1, c 2]
  have h0 : glZLinearEquiv G (v 0) = μ 1 • v 1 := by simpa [μ] using hc 0
  have h1 : glZLinearEquiv G (v 1) = μ 2 • v 2 := by simpa [μ] using hc 1
  have h2 : glZLinearEquiv G (v 2) = μ 3 • v 3 := by simpa [μ] using hc 2
  have h3 : glZLinearEquiv G (v 3) = μ 0 • v 0 := by simpa [μ] using hc 3
  have hprod : μ 0 * μ 1 * μ 2 * μ 3 = 1 :=
    (isProperSymmetry_iff_prod_eq_one_of_cyclic_basis hl' hpal'
      (fun i ↦ ⟨v.ne_zero i, hv i⟩) h0 h1 h2 h3).mp hprop'
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j i ↦ v i j
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 0, μ 0], ![μ 1, 0, 0, 0], ![0, μ 2, 0, 0], ![0, 0, μ 3, 0]]
  have hGP : (G.1.map (Int.castRingHom ℝ)) * P = P * M := by
    ext j i
    have hi : glZLinearEquiv G (v i) j = (P * M) j i := by
      fin_cases i <;>
        simp [P, M, h0, h1, h2, h3, Matrix.mul_apply, Fin.sum_univ_four, mul_comm]
    simpa [P, glZLinearEquiv_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi
  have hMchar : M.charpoly = Polynomial.X ^ 4 - 1 := by
    have hexp : M.charpoly = Polynomial.X ^ 4 - Polynomial.C (μ 0 * μ 1 * μ 2 * μ 3) := by
      rw [Matrix.charpoly, Matrix.det_fin_four]
      simp [M]
      ring
    rw [hexp, hprod, map_one]
  have hcharR : (G.1.map (Int.castRingHom ℝ)).charpoly =
      (Polynomial.X ^ 4 - 1 : Polynomial ℚ).map (algebraMap ℚ ℝ) := by
    rw [Matrix.charpoly_eq_of_mul_eq_mul (det_basis_matrix_ne_zero v) hGP, hMchar]
    simp
  refine ⟨charpoly_rat_eq_of_real hcharR, eq_of_glZLinearEquiv_basis_eq v fun i ↦ ?_⟩
  have hpow4 : ∀ x, glZLinearEquiv (G ^ 4) x =
      glZLinearEquiv G (glZLinearEquiv G (glZLinearEquiv G (glZLinearEquiv G x))) := fun x ↦ by
    simp [pow_succ, glZLinearEquiv_mul]
  rw [hpow4, glZLinearEquiv_one, ContinuousLinearEquiv.refl_apply]
  fin_cases i
  · simp only [Fin.zero_eta, h0, h1, h2, h3, map_smul, smul_smul]
    rw [show μ 1 * μ 2 * μ 3 * μ 0 = μ 0 * μ 1 * μ 2 * μ 3 by ring, hprod, one_smul]
  · simp only [Fin.mk_one, h0, h1, h2, h3, map_smul, smul_smul]
    rw [show μ 2 * μ 3 * μ 0 * μ 1 = μ 0 * μ 1 * μ 2 * μ 3 by ring, hprod, one_smul]
  · simp only [Fin.reduceFinMk, h0, h1, h2, h3, map_smul, smul_smul]
    rw [show μ 3 * μ 0 * μ 1 * μ 2 = μ 0 * μ 1 * μ 2 * μ 3 by ring, hprod, one_smul]
  · simp only [Fin.reduceFinMk, h0, h1, h2, h3, map_smul, smul_smul, hprod, one_smul]

/-- Pairwise eigenvalue-product criterion for properness of a palindromic symmetry swapping
`b 0 ↔ b 2` and `b 1 ↔ b 3` with scalars `μ 0, μ 1, μ 2, μ 3`. -/
theorem isProperSymmetry_iff_prod_eq_one_of_involution_basis
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry l G)
    {b : Fin 4 → (Fin 4 → ℝ)} (hb : ∀ i, b i ≠ 0 ∧ l i = ℝ ∙ b i) {μ : Fin 4 → ℝ}
    (h0 : glZLinearEquiv G (b 0) = μ 2 • b 2)
    (h1 : glZLinearEquiv G (b 1) = μ 3 • b 3)
    (h2 : glZLinearEquiv G (b 2) = μ 0 • b 0)
    (h3 : glZLinearEquiv G (b 3) = μ 1 • b 1) :
    IsProperSymmetry l G ↔ μ 0 * μ 2 = 1 ∧ μ 1 * μ 3 = 1 := by
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hl.isIrrationalFrame).1
  let v := basisOfLineGenerators hlf hb
  have hv_eq : ∀ i, v i = b i := basisOfLineGenerators_apply hlf hb
  have hv_line : ∀ i, l i = ℝ ∙ v i := fun i ↦ by rw [hv_eq, (hb i).2]
  rw [isProperSymmetry_iff_exists_fixed_notMem hl hG]
  constructor
  · rintro ⟨x, hxnot, hxG⟩
    have hc_ne : ∀ i, v.repr x i ≠ 0 := fun i h0' ↦
      hxnot i ((mem_hyperfaceSpan_basis_iff v hv_line i x).mpr h0')
    have hexp : glZLinearEquiv G x =
        (v.repr x 2 * μ 0) • v 0 + (v.repr x 3 * μ 1) • v 1 +
          (v.repr x 0 * μ 2) • v 2 + (v.repr x 1 * μ 3) • v 3 := by
      conv_lhs => rw [← v.sum_repr x]
      simp only [Fin.sum_univ_four, map_add, map_smul, hv_eq, h0, h1, h2, h3, smul_smul]
      abel
    rw [hxG] at hexp
    have e0 : v.repr x 0 = v.repr x 2 * μ 0 := by
      simpa using congrArg (fun y ↦ v.repr y 0) hexp
    have e1 : v.repr x 1 = v.repr x 3 * μ 1 := by
      simpa using congrArg (fun y ↦ v.repr y 1) hexp
    have e2 : v.repr x 2 = v.repr x 0 * μ 2 := by
      simpa using congrArg (fun y ↦ v.repr y 2) hexp
    have e3 : v.repr x 3 = v.repr x 1 * μ 3 := by
      simpa using congrArg (fun y ↦ v.repr y 3) hexp
    refine ⟨mul_left_cancel₀ (hc_ne 0) ?_, mul_left_cancel₀ (hc_ne 1) ?_⟩
    · calc v.repr x 0 * (μ 0 * μ 2) = (v.repr x 0 * μ 2) * μ 0 := by ring
        _ = v.repr x 0 * 1 := by rw [← e2, ← e0, mul_one]
    · calc v.repr x 1 * (μ 1 * μ 3) = (v.repr x 1 * μ 3) * μ 1 := by ring
        _ = v.repr x 1 * 1 := by rw [← e3, ← e1, mul_one]
  · rintro ⟨h02, h13⟩
    have hμ2 : μ 2 ≠ 0 := fun h ↦ by simp [h] at h02
    have hμ3 : μ 3 ≠ 0 := fun h ↦ by simp [h] at h13
    let x : Fin 4 → ℝ := v 0 + v 1 + μ 2 • v 2 + μ 3 • v 3
    refine ⟨x, fun i hmem ↦ ?_, ?_⟩
    · rw [mem_hyperfaceSpan_basis_iff v hv_line i x] at hmem
      fin_cases i
      · simp [x] at hmem
      · simp [x] at hmem
      · exact hμ2 (by simpa [x] using hmem)
      · exact hμ3 (by simpa [x] using hmem)
    · dsimp only [x]
      simp only [map_add, map_smul, hv_eq, h0, h1, h2, h3, smul_smul]
      rw [mul_comm (μ 2) (μ 0), h02, mul_comm (μ 3) (μ 1), h13, one_smul, one_smul]
      abel

/-- Every proper symmetry `G` of `CF(l) ∈ 𝔄_3` with `orderOf (symPerm l G) = 2` is an involution
with rational characteristic polynomial `(X - 1)^2 (X + 1)^2`. -/
theorem sq_eq_one_and_charpoly_of_proper_order_two
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsProperSymmetry l G)
    (hord : orderOf (symPerm l G) = 2) :
    G ^ 2 = 1 ∧
      (G.1.map (Int.castRingHom ℚ)).charpoly =
        (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
  have hpal : IsPalindromicSymmetry l G := (isProperSymmetry_def l G).mp hG |>.1
  obtain ⟨π, hπ⟩ := exists_perm_symPerm_doubleSwap0213_of_order_two hl hpal hord
  let l' := l ∘ π
  have hl' : IsAlgebraicCF l' := hl.comp_perm π
  have hpal' : IsPalindromicSymmetry l' G :=
    (isPalindromicSymmetry_comp_perm_iff hl.isIrrationalFrame π G).mpr hpal
  have hprop' : IsProperSymmetry l' G :=
    (isProperSymmetry_comp_perm_iff hl.isIrrationalFrame π G).mpr hG
  obtain ⟨v, hv⟩ := ((isIrrationalFrame_iff.mp hl'.isIrrationalFrame).1).exists_basis
  have hmap : ∀ i, ∃ c : ℝ, glZLinearEquiv G (v i) = c • v (permDoubleSwap0213 i) := fun i ↦ by
    have hm := map_line_eq_symPerm hl'.isIrrationalFrame (isPalindromicSymmetry_iff.mp hpal').1 i
    rw [hπ, hv i, hv (permDoubleSwap0213 i), Submodule.map_span, Set.image_singleton] at hm
    have hmem : glZLinearEquiv G (v i) ∈ ℝ ∙ v (permDoubleSwap0213 i) :=
      hm ▸ Submodule.mem_span_singleton_self _
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose c hc using hmap
  let μ : Fin 4 → ℝ := ![c 2, c 3, c 0, c 1]
  have h0 : glZLinearEquiv G (v 0) = μ 2 • v 2 := by simpa [μ] using hc 0
  have h1 : glZLinearEquiv G (v 1) = μ 3 • v 3 := by simpa [μ] using hc 1
  have h2 : glZLinearEquiv G (v 2) = μ 0 • v 0 := by simpa [μ] using hc 2
  have h3 : glZLinearEquiv G (v 3) = μ 1 • v 1 := by simpa [μ] using hc 3
  rcases (isProperSymmetry_iff_prod_eq_one_of_involution_basis hl' hpal'
      (fun i ↦ ⟨v.ne_zero i, hv i⟩) h0 h1 h2 h3).mp hprop' with ⟨h02, h13⟩
  have hsq : G ^ 2 = 1 := by
    refine eq_of_glZLinearEquiv_basis_eq v fun i ↦ ?_
    rw [sq, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply, glZLinearEquiv_one,
      ContinuousLinearEquiv.refl_apply]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, map_smul, smul_smul]
    · rw [mul_comm, h02, one_smul]
    · rw [mul_comm, h13, one_smul]
    · rw [h02, one_smul]
    · rw [h13, one_smul]
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j i ↦ v i j
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, μ 0, 0], ![0, 0, 0, μ 1], ![μ 2, 0, 0, 0], ![0, μ 3, 0, 0]]
  have hGP : (G.1.map (Int.castRingHom ℝ)) * P = P * M := by
    ext j i
    have hi : glZLinearEquiv G (v i) j = (P * M) j i := by
      fin_cases i <;>
        simp [P, M, h0, h1, h2, h3, Matrix.mul_apply, Fin.sum_univ_four, mul_comm]
    simpa [P, glZLinearEquiv_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi
  have hMchar : M.charpoly = (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
    have hexp : M.charpoly =
        (Polynomial.X ^ 2 - Polynomial.C (μ 0 * μ 2)) *
          (Polynomial.X ^ 2 - Polynomial.C (μ 1 * μ 3)) := by
      rw [Matrix.charpoly, Matrix.det_fin_four]
      simp [M]
      ring
    rw [hexp, h02, h13, map_one]
    ring
  have hcharR : (G.1.map (Int.castRingHom ℝ)).charpoly =
      ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 : Polynomial ℚ).map (algebraMap ℚ ℝ) := by
    rw [Matrix.charpoly_eq_of_mul_eq_mul (det_basis_matrix_ne_zero v) hGP, hMchar]
    simp
  exact ⟨hsq, charpoly_rat_eq_of_real hcharR⟩

/-- A palindromic symmetry `G` of `CF(l) ∈ 𝔄_3` is proper if and only if its reduced involution
symmetry `reducedSymmetry l G` is proper. -/
theorem isProperSymmetry_iff_reducedSymmetry
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsPalindromicSymmetry l G) :
    IsProperSymmetry l G ↔ IsProperSymmetry l (reducedSymmetry l G) := by
  have hpalF : IsPalindromicSymmetry l (reducedSymmetry l G) :=
    (isPalindromicSymmetry_reducedSymmetry hl hG).1
  rw [reducedSymmetry_def] at hpalF ⊢
  rcases orderOf_symPerm_eq_two_or_four hl hG with h2 | h4
  · simp only [h2, Nat.reduceEqDiff, ↓reduceIte]
  · simp only [h4, ↓reduceIte] at hpalF ⊢
    obtain ⟨π, hπ⟩ := exists_perm_symPerm_fourCycle_of_order_four hl hG h4
    let l' := l ∘ π
    have hl' : IsAlgebraicCF l' := hl.comp_perm π
    have hpalG' : IsPalindromicSymmetry l' G :=
      (isPalindromicSymmetry_comp_perm_iff hl.isIrrationalFrame π G).mpr hG
    have hpalF' : IsPalindromicSymmetry l' (G ^ 2) :=
      (isPalindromicSymmetry_comp_perm_iff hl.isIrrationalFrame π (G ^ 2)).mpr hpalF
    rw [← isProperSymmetry_comp_perm_iff hl.isIrrationalFrame π G,
      ← isProperSymmetry_comp_perm_iff hl.isIrrationalFrame π (G ^ 2)]
    obtain ⟨v, hv⟩ := ((isIrrationalFrame_iff.mp hl'.isIrrationalFrame).1).exists_basis
    have hmap : ∀ i, ∃ c : ℝ, glZLinearEquiv G (v i) = c • v (permFourCycle i) := fun i ↦ by
      have hm := map_line_eq_symPerm hl'.isIrrationalFrame
        (isPalindromicSymmetry_iff.mp hpalG').1 i
      rw [hπ, hv i, hv (permFourCycle i), Submodule.map_span, Set.image_singleton] at hm
      have hmem : glZLinearEquiv G (v i) ∈ ℝ ∙ v (permFourCycle i) :=
        hm ▸ Submodule.mem_span_singleton_self _
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    choose c hc using hmap
    let μ : Fin 4 → ℝ := ![c 3, c 0, c 1, c 2]
    have h0 : glZLinearEquiv G (v 0) = μ 1 • v 1 := by simpa [μ] using hc 0
    have h1 : glZLinearEquiv G (v 1) = μ 2 • v 2 := by simpa [μ] using hc 1
    have h2 : glZLinearEquiv G (v 2) = μ 3 • v 3 := by simpa [μ] using hc 2
    have h3 : glZLinearEquiv G (v 3) = μ 0 • v 0 := by simpa [μ] using hc 3
    let ν : Fin 4 → ℝ := ![μ 3 * μ 0, μ 0 * μ 1, μ 1 * μ 2, μ 2 * μ 3]
    have hF0 : glZLinearEquiv (G ^ 2) (v 0) = ν 2 • v 2 := by
      simp [ν, sq, glZLinearEquiv_mul, h0, h1, smul_smul]
    have hF1 : glZLinearEquiv (G ^ 2) (v 1) = ν 3 • v 3 := by
      simp [ν, sq, glZLinearEquiv_mul, h1, h2, smul_smul]
    have hF2 : glZLinearEquiv (G ^ 2) (v 2) = ν 0 • v 0 := by
      simp [ν, sq, glZLinearEquiv_mul, h2, h3, smul_smul]
    have hF3 : glZLinearEquiv (G ^ 2) (v 3) = ν 1 • v 1 := by
      simp [ν, sq, glZLinearEquiv_mul, h3, h0, smul_smul]
    have hv_gen : ∀ i, v i ≠ 0 ∧ l' i = ℝ ∙ v i := fun i ↦ ⟨v.ne_zero i, hv i⟩
    rw [isProperSymmetry_iff_prod_eq_one_of_cyclic_basis hl' hpalG' hv_gen h0 h1 h2 h3,
      isProperSymmetry_iff_prod_eq_one_of_involution_basis hl' hpalF' hv_gen hF0 hF1 hF2 hF3]
    exact ⟨fun hp ↦ ⟨by dsimp [ν]; rw [← hp]; ring, by dsimp [ν]; rw [← hp]; ring⟩,
      fun ⟨hp, _⟩ ↦ by dsimp [ν] at hp; rw [← hp]; ring⟩

/-! ### Rational invariant subspaces and four-dimensional lattice-basis configurations -/

/-- A subspace `W ≤ ℝ^n` is *rational* if it is spanned over `ℝ` by a subset of `ℤ^n`. -/
def IsRationalSubspace {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ S : Set (Fin n → ℝ), S ⊆ integerLattice (Fin n) ∧ Submodule.span ℝ S = W

/-- Definitional expansion of `IsRationalSubspace`. -/
theorem isRationalSubspace_def {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    IsRationalSubspace W ↔
      ∃ S : Set (Fin n → ℝ), S ⊆ integerLattice (Fin n) ∧ Submodule.span ℝ S = W := by rfl

/-- One-dimensional rational subspaces of `ℝ^n` are precisely the lines spanned by nonzero integer
lattice vectors. -/
theorem isRationalSubspace_and_finrank_eq_one_iff {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    IsRationalSubspace W ∧ Module.finrank ℝ W = 1 ↔
      ∃ z ∈ integerLattice (Fin n), z ≠ 0 ∧ W = ℝ ∙ z := by
  rw [isRationalSubspace_def]
  constructor
  · rintro ⟨⟨S, hS, hspan⟩, hfin⟩
    have hne : ∃ z ∈ S, z ≠ 0 := by
      by_contra! hall
      have hbot : W = ⊥ := hspan ▸ Submodule.span_eq_bot.mpr hall
      rw [hbot, finrank_bot] at hfin
      omega
    rcases hne with ⟨z, hzS, hz0⟩
    have hle : (ℝ ∙ z) ≤ W := by
      rw [← hspan]
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr hzS)
    refine ⟨z, hS hzS, hz0, (Submodule.eq_of_le_of_finrank_eq hle ?_).symm⟩
    rw [finrank_span_singleton hz0, hfin]
  · rintro ⟨z, hz, hz0, rfl⟩
    exact ⟨⟨{z}, Set.singleton_subset_iff.mpr hz, rfl⟩, finrank_span_singleton hz0⟩

private noncomputable def basisOfBasisCase22 {i : Fin 11} {z : Fin 4 → (Fin 4 → ℝ)}
    (hb : BasisCase22 i z) : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  basisOfTopLeSpanOfCardEqFinrank z
    (by
      have hlat : IsLatticeBasis4 (basisVecs22 i z) := (basisCase22_def i z).mp hb
      have hb_le : Submodule.span ℝ (Set.range (basisVecs22 i z)) ≤
          Submodule.span ℝ (Set.range z) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨m, rfl⟩
        have hm : ∀ k : Fin 4, z k ∈ Submodule.span ℝ (Set.range z) :=
          fun k ↦ Submodule.subset_span ⟨k, rfl⟩
        fin_cases i <;> fin_cases m <;>
          simp only [basisVecs22_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        all_goals
          repeat first
            | exact hm _
            | refine Submodule.sub_mem _ ?_ ?_
            | refine Submodule.add_mem _ ?_ ?_
            | refine Submodule.smul_mem _ _ ?_
      refine le_trans (fun x _ ↦ ?_) hb_le
      let eInt : Fin 4 → Fin 4 → ℤ := fun k ↦ Pi.single k 1
      have hx : x = ∑ k : Fin 4, x k • (fun j : Fin 4 ↦ (eInt k j : ℝ)) := by
        ext j
        simp [eInt, Finset.sum_apply, Pi.single_apply]
      rw [hx]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      have he : (fun j : Fin 4 ↦ (eInt k j : ℝ)) ∈
          Submodule.span ℤ (Set.range (basisVecs22 i z)) := by
        change _ ∈ (Submodule.span ℤ (Set.range (basisVecs22 i z)) : Set (Fin 4 → ℝ))
        rw [(isLatticeBasis4_def _).mp hlat]
        exact intCast_mem_integerLattice (eInt k)
      rw [Submodule.mem_span_range_iff_exists_fun] at he
      rcases he with ⟨c, hc⟩
      rw [← hc]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ (c m : ℝ) (Submodule.subset_span ⟨m, rfl⟩))
    (by simp)

private lemma basisOfBasisCase22_apply {i : Fin 11} {z : Fin 4 → (Fin 4 → ℝ)}
    (hb : BasisCase22 i z) (k : Fin 4) : basisOfBasisCase22 hb k = z k := by
  simp [basisOfBasisCase22, coe_basisOfTopLeSpanOfCardEqFinrank]

/-- Every proper symmetry `G` of `CF(l) ∈ 𝔄_3` with `orderOf (symPerm l G) = 2` decomposes `ℝ^4`
into four one-dimensional rational `G`-invariant eigenspaces, two for `+1` and two for `-1`. -/
theorem exists_rational_eigenspaces_of_order_two
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsProperSymmetry l G)
    (hord : orderOf (symPerm l G) = 2) :
    ∃ lPlus1 lPlus2 lMinus1 lMinus2 : Submodule ℝ (Fin 4 → ℝ),
      Module.finrank ℝ lPlus1 = 1 ∧ Module.finrank ℝ lPlus2 = 1 ∧
      Module.finrank ℝ lMinus1 = 1 ∧ Module.finrank ℝ lMinus2 = 1 ∧
      IsRationalSubspace lPlus1 ∧ IsRationalSubspace lPlus2 ∧
      IsRationalSubspace lMinus1 ∧ IsRationalSubspace lMinus2 ∧
      Submodule.map (glZLinearEquiv G).toLinearMap lPlus1 = lPlus1 ∧
      Submodule.map (glZLinearEquiv G).toLinearMap lPlus2 = lPlus2 ∧
      Submodule.map (glZLinearEquiv G).toLinearMap lMinus1 = lMinus1 ∧
      Submodule.map (glZLinearEquiv G).toLinearMap lMinus2 = lMinus2 ∧
      lPlus1 ⊔ lPlus2 ⊔ lMinus1 ⊔ lMinus2 = ⊤ ∧
      (∀ x ∈ lPlus1, glZLinearEquiv G x = x) ∧
      (∀ x ∈ lPlus2, glZLinearEquiv G x = x) ∧
      (∀ x ∈ lMinus1, glZLinearEquiv G x = -x) ∧
      (∀ x ∈ lMinus2, glZLinearEquiv G x = -x) := by
  rcases sq_eq_one_and_charpoly_of_proper_order_two hl hG hord with ⟨hsq, hchar⟩
  obtain ⟨z, hz_lat, hz0, hz1, hz2, hz3, ⟨i, hbc⟩, _⟩ := exists_basisCase22_of_involution hsq hchar
  let vz := basisOfBasisCase22 hbc
  have hvz : ∀ k, vz k = z k := basisOfBasisCase22_apply hbc
  let u₀ := vz 0 + vz 2
  let u₁ := vz 1 + vz 3
  let w₀ := vz 0 - vz 2
  let w₁ := vz 1 - vz 3
  have hu₀_ne : u₀ ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa [u₀] using congrArg (vz.repr · 0) h)
  have hu₁_ne : u₁ ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa [u₁] using congrArg (vz.repr · 1) h)
  have hw₀_ne : w₀ ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa [w₀] using congrArg (vz.repr · 0) h)
  have hw₁_ne : w₁ ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa [w₁] using congrArg (vz.repr · 1) h)
  have hu₀_G : glZLinearEquiv G u₀ = u₀ := by simp [u₀, hvz, map_add, hz0, hz2, add_comm]
  have hu₁_G : glZLinearEquiv G u₁ = u₁ := by simp [u₁, hvz, map_add, hz1, hz3, add_comm]
  have hw₀_G : glZLinearEquiv G w₀ = -w₀ := by simp [w₀, hvz, map_sub, hz0, hz2]
  have hw₁_G : glZLinearEquiv G w₁ = -w₁ := by simp [w₁, hvz, map_sub, hz1, hz3]
  have hspan_pos : ∀ {u : Fin 4 → ℝ}, glZLinearEquiv G u = u →
      Submodule.map (glZLinearEquiv G).toLinearMap (ℝ ∙ u) = (ℝ ∙ u) ∧
        ∀ x ∈ (ℝ ∙ u), glZLinearEquiv G x = x := fun {u} hu ↦
    ⟨by rw [Submodule.map_span, Set.image_singleton]; exact congrArg (ℝ ∙ ·) hu,
      fun x hx ↦ by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; simp [hu]⟩
  have hspan_neg : ∀ {w : Fin 4 → ℝ}, glZLinearEquiv G w = -w →
      Submodule.map (glZLinearEquiv G).toLinearMap (ℝ ∙ w) = (ℝ ∙ w) ∧
        ∀ x ∈ (ℝ ∙ w), glZLinearEquiv G x = -x := fun {w} hw ↦
    ⟨by
      rw [Submodule.map_span, Set.image_singleton]
      refine (congrArg (ℝ ∙ ·) hw).trans ?_
      ext x
      simp only [Submodule.mem_span_singleton]
      constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨-c, by simp⟩,
      fun x hx ↦ by
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        simp [hw, smul_neg]⟩
  have hu₀_lat : u₀ ∈ integerLattice (Fin 4) := by
    simpa [u₀, hvz] using add_mem_integerLattice (hz_lat 0) (hz_lat 2)
  have hu₁_lat : u₁ ∈ integerLattice (Fin 4) := by
    simpa [u₁, hvz] using add_mem_integerLattice (hz_lat 1) (hz_lat 3)
  have hw₀_lat : w₀ ∈ integerLattice (Fin 4) := by
    simpa [w₀, hvz] using sub_mem_integerLattice (hz_lat 0) (hz_lat 2)
  have hw₁_lat : w₁ ∈ integerLattice (Fin 4) := by
    simpa [w₁, hvz] using sub_mem_integerLattice (hz_lat 1) (hz_lat 3)
  refine ⟨ℝ ∙ u₀, ℝ ∙ u₁, ℝ ∙ w₀, ℝ ∙ w₁,
    finrank_span_singleton hu₀_ne, finrank_span_singleton hu₁_ne,
    finrank_span_singleton hw₀_ne, finrank_span_singleton hw₁_ne,
    ⟨{u₀}, Set.singleton_subset_iff.mpr hu₀_lat, rfl⟩,
    ⟨{u₁}, Set.singleton_subset_iff.mpr hu₁_lat, rfl⟩,
    ⟨{w₀}, Set.singleton_subset_iff.mpr hw₀_lat, rfl⟩,
    ⟨{w₁}, Set.singleton_subset_iff.mpr hw₁_lat, rfl⟩,
    (hspan_pos hu₀_G).1, (hspan_pos hu₁_G).1, (hspan_neg hw₀_G).1, (hspan_neg hw₁_G).1, ?_,
    (hspan_pos hu₀_G).2, (hspan_pos hu₁_G).2, (hspan_neg hw₀_G).2, (hspan_neg hw₁_G).2⟩
  rw [eq_top_iff, ← vz.span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  let S := (ℝ ∙ u₀) ⊔ (ℝ ∙ u₁) ⊔ (ℝ ∙ w₀) ⊔ (ℝ ∙ w₁)
  have mu₀ : u₀ ∈ S := Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₀)))
  have mu₁ : u₁ ∈ S := Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₁)))
  have mw₀ : w₀ ∈ S := Submodule.mem_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₀))
  have mw₁ : w₁ ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₁)
  fin_cases k
  · change vz 0 ∈ S
    rw [show vz 0 = (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • w₀ by ext j; simp [u₀, w₀]; ring]
    exact S.add_mem (S.smul_mem _ mu₀) (S.smul_mem _ mw₀)
  · change vz 1 ∈ S
    rw [show vz 1 = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • w₁ by ext j; simp [u₁, w₁]; ring]
    exact S.add_mem (S.smul_mem _ mu₁) (S.smul_mem _ mw₁)
  · change vz 2 ∈ S
    rw [show vz 2 = (1 / 2 : ℝ) • u₀ - (1 / 2 : ℝ) • w₀ by ext j; simp [u₀, w₀]; ring]
    exact S.sub_mem (S.smul_mem _ mu₀) (S.smul_mem _ mw₀)
  · change vz 3 ∈ S
    rw [show vz 3 = (1 / 2 : ℝ) • u₁ - (1 / 2 : ℝ) • w₁ by ext j; simp [u₁, w₁]; ring]
    exact S.sub_mem (S.smul_mem _ mu₁) (S.smul_mem _ mw₁)

/-- Every proper cyclic symmetry `G` of `CF(l) ∈ 𝔄_3` has characteristic polynomial `X^4 - 1`
(complex eigenvalues `1, -1, i, -i`) and decomposes `ℝ^4` into rational subspaces `lPlus`,
`lMinus` of dimension `1` and `L` of dimension `2` with `G^2|_L = -id` and no real `1`-dimensional
`G`-invariant subspace inside `L`. -/
theorem exists_rational_subspaces_of_proper_cyclic
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsProperCyclicSymmetry l G) :
    (G.1.map (Int.castRingHom ℚ)).charpoly = Polynomial.X ^ 4 - 1 ∧
      (∀ w : ℂ, ((G.1.map (Int.castRingHom ℂ)).charpoly).IsRoot w ↔
        w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I) ∧
      ∃ lPlus lMinus L : Submodule ℝ (Fin 4 → ℝ),
        Module.finrank ℝ lPlus = 1 ∧ Module.finrank ℝ lMinus = 1 ∧ Module.finrank ℝ L = 2 ∧
        IsRationalSubspace lPlus ∧ IsRationalSubspace lMinus ∧ IsRationalSubspace L ∧
        lPlus ⊔ lMinus ⊔ L = ⊤ ∧
        (∀ x, x ∈ lPlus ↔ glZLinearEquiv G x = x) ∧
        (∀ x, x ∈ lMinus ↔ glZLinearEquiv G x = -x) ∧
        (∀ x, x ∈ L ↔ glZLinearEquiv (G ^ 2) x = -x) ∧
        Submodule.map (glZLinearEquiv G).toLinearMap L = L ∧
        (∀ W : Submodule ℝ (Fin 4 → ℝ), W ≤ L → Module.finrank ℝ W = 1 →
          Submodule.map (glZLinearEquiv G).toLinearMap W ≠ W) := by
  have hchar : (G.1.map (Int.castRingHom ℚ)).charpoly = Polynomial.X ^ 4 - 1 :=
    (charpoly_eq_X_pow_four_sub_one_of_properCyclic hl hG).1
  have hroots : ∀ w : ℂ, ((G.1.map (Int.castRingHom ℂ)).charpoly).IsRoot w ↔
      w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I := fun w ↦ by
    have hcharC : (G.1.map (Int.castRingHom ℂ)).charpoly = Polynomial.X ^ 4 - 1 := by
      have hm : ((G.1.map (Int.castRingHom ℚ)).charpoly).map (algebraMap ℚ ℂ) =
          (G.1.map (Int.castRingHom ℂ)).charpoly := by
        rw [← Matrix.charpoly_map, Matrix.map_map]
        congr 1
      rw [← hm, hchar]; simp
    rw [hcharC, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have hfac : w ^ 4 - 1 = (w - 1) * (w + 1) * (w - Complex.I) * (w + Complex.I) := by
      calc w ^ 4 - 1 = (w - 1) * (w + 1) * (w ^ 2 - (-1 : ℂ)) := by ring
        _ = (w - 1) * (w + 1) * (w - Complex.I) * (w + Complex.I) := by
            rw [← Complex.I_sq]; ring
    rw [hfac]
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    tauto
  obtain ⟨z, hz_lat, hz0, hz1, hz2, hz3, ⟨i, hb4⟩⟩ := exists_basisCase4_of_order_four hchar
  let vz := basisOfBasisCase22 ((basisCase4_def i z).mp hb4)
  have hvz : ∀ k, vz k = z k := basisOfBasisCase22_apply ((basisCase4_def i z).mp hb4)
  let uP := vz 0 + vz 1 + vz 2 + vz 3
  let uM := vz 0 - vz 1 + vz 2 - vz 3
  let w₀ := vz 0 - vz 2
  let w₁ := vz 1 - vz 3
  let lPlus : Submodule ℝ (Fin 4 → ℝ) := ℝ ∙ uP
  let lMinus : Submodule ℝ (Fin 4 → ℝ) := ℝ ∙ uM
  let L : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {w₀, w₁}
  have huP_ne : uP ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa [uP] using congrArg (vz.repr · 0) h)
  have huM_ne : uM ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa [uM] using congrArg (vz.repr · 0) h)
  have huP_G : glZLinearEquiv G uP = uP := by
    simp only [uP, hvz, map_add, hz0, hz1, hz2, hz3]; abel
  have huM_G : glZLinearEquiv G uM = -uM := by
    simp only [uM, hvz, map_add, map_sub, hz0, hz1, hz2, hz3]; abel
  have hw₀_G : glZLinearEquiv G w₀ = w₁ := by simp [w₀, w₁, hvz, map_sub, hz0, hz2]
  have hw₁_G : glZLinearEquiv G w₁ = -w₀ := by simp [w₀, w₁, hvz, map_sub, hz1, hz3]
  have hli_w : LinearIndependent ℝ ![w₀, w₁] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
    rw [Fin.sum_univ_two] at hc
    fin_cases k
    · simpa [w₀, w₁] using congrArg (vz.repr · 0) hc
    · simpa [w₀, w₁] using congrArg (vz.repr · 1) hc
  have hL_finrank : Module.finrank ℝ L = 2 := by
    have hrng : ({w₀, w₁} : Set (Fin 4 → ℝ)) = Set.range ![w₀, w₁] := by ext x; simp [or_comm]
    calc Module.finrank ℝ L
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range ![w₀, w₁])) :=
          congrArg (fun s ↦ Module.finrank ℝ (Submodule.span ℝ s)) hrng
      _ = 2 := (finrank_span_eq_card hli_w).trans (Fintype.card_fin 2)
  have hlPlus_iff : ∀ x, x ∈ lPlus ↔ glZLinearEquiv G x = x := fun x ↦ by
    constructor
    · intro hx; rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; simp [huP_G]
    · intro hx
      have hexp : glZLinearEquiv G x =
          vz.repr x 3 • vz 0 + vz.repr x 0 • vz 1 + vz.repr x 1 • vz 2 + vz.repr x 2 • vz 3 := by
        conv_lhs => rw [← vz.sum_repr x]
        simp only [Fin.sum_univ_four, map_add, map_smul, hvz, hz0, hz1, hz2, hz3]; abel
      rw [hx] at hexp
      have h10 : vz.repr x 1 = vz.repr x 0 := by simpa using congrArg (vz.repr · 1) hexp
      have h21 : vz.repr x 2 = vz.repr x 1 := by simpa using congrArg (vz.repr · 2) hexp
      have h32 : vz.repr x 3 = vz.repr x 2 := by simpa using congrArg (vz.repr · 3) hexp
      refine Submodule.mem_span_singleton.mpr ⟨vz.repr x 0, ?_⟩
      conv_rhs => rw [← vz.sum_repr x]
      simp only [Fin.sum_univ_four, uP, h10, h21, h32, smul_add]
  have hlMinus_iff : ∀ x, x ∈ lMinus ↔ glZLinearEquiv G x = -x := fun x ↦ by
    constructor
    · intro hx; rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; simp [huM_G, smul_neg]
    · intro hx
      have hexp : glZLinearEquiv G x =
          vz.repr x 3 • vz 0 + vz.repr x 0 • vz 1 + vz.repr x 1 • vz 2 + vz.repr x 2 • vz 3 := by
        conv_lhs => rw [← vz.sum_repr x]
        simp only [Fin.sum_univ_four, map_add, map_smul, hvz, hz0, hz1, hz2, hz3]; abel
      rw [hx] at hexp
      have h10 : -vz.repr x 1 = vz.repr x 0 := by simpa using congrArg (vz.repr · 1) hexp
      have h21 : -vz.repr x 2 = vz.repr x 1 := by simpa using congrArg (vz.repr · 2) hexp
      have h32 : -vz.repr x 3 = vz.repr x 2 := by simpa using congrArg (vz.repr · 3) hexp
      refine Submodule.mem_span_singleton.mpr ⟨vz.repr x 0, ?_⟩
      conv_rhs => rw [← vz.sum_repr x]
      rw [Fin.sum_univ_four, show vz.repr x 1 = -vz.repr x 0 by linarith,
        show vz.repr x 2 = vz.repr x 0 by linarith,
        show vz.repr x 3 = -vz.repr x 0 by linarith]
      simp only [uM, smul_add, smul_sub, neg_smul]; abel
  have hL_iff : ∀ x, x ∈ L ↔ glZLinearEquiv (G ^ 2) x = -x := fun x ↦ by
    have hw₀_L : w₀ ∈ L := Submodule.subset_span (by simp)
    have hw₁_L : w₁ ∈ L := Submodule.subset_span (by simp)
    constructor
    · intro hx
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by simp [map_add, ha, hb, add_comm])
        (fun c a _ ha ↦ by simp [map_smul, ha]) hx
      rcases Set.mem_insert_iff.mp hy with rfl | hy1
      · rw [sq, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply, hw₀_G, hw₁_G]
      · rw [Set.mem_singleton_iff.mp hy1, sq, glZLinearEquiv_mul,
          ContinuousLinearEquiv.trans_apply, hw₁_G, map_neg, hw₀_G]
    · intro hx
      have hexp : glZLinearEquiv (G ^ 2) x =
          vz.repr x 2 • vz 0 + vz.repr x 3 • vz 1 + vz.repr x 0 • vz 2 + vz.repr x 1 • vz 3 := by
        conv_lhs => rw [← vz.sum_repr x]
        simp only [Fin.sum_univ_four, sq, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply,
          map_add, map_smul, hvz, hz0, hz1, hz2, hz3]; abel
      rw [hx] at hexp
      have h20 : -vz.repr x 2 = vz.repr x 0 := by simpa using congrArg (vz.repr · 2) hexp
      have h31 : -vz.repr x 3 = vz.repr x 1 := by simpa using congrArg (vz.repr · 3) hexp
      have hx_eq : x = vz.repr x 0 • w₀ + vz.repr x 1 • w₁ := by
        conv_lhs => rw [← vz.sum_repr x]
        rw [Fin.sum_univ_four, show vz.repr x 2 = -vz.repr x 0 by linarith,
          show vz.repr x 3 = -vz.repr x 1 by linarith]
        simp only [w₀, w₁, smul_sub, neg_smul]; abel
      rw [hx_eq]
      exact L.add_mem (L.smul_mem _ hw₀_L) (L.smul_mem _ hw₁_L)
  have hL_inv : Submodule.map (glZLinearEquiv G).toLinearMap L = L := by
    have hw₀_L : w₀ ∈ L := Submodule.subset_span (by simp)
    have hw₁_L : w₁ ∈ L := Submodule.subset_span (by simp)
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr fun y hy ↦ ?_
      rcases Set.mem_insert_iff.mp hy with rfl | hy1
      · change glZLinearEquiv G w₀ ∈ L; rw [hw₀_G]; exact hw₁_L
      · rw [Set.mem_singleton_iff.mp hy1]
        change glZLinearEquiv G w₁ ∈ L; rw [hw₁_G]; exact L.neg_mem hw₀_L
    · refine Submodule.span_le.mpr fun y hy ↦ ?_
      rcases Set.mem_insert_iff.mp hy with rfl | hy1
      · exact ⟨-w₁, L.neg_mem hw₁_L, by
          change glZLinearEquiv G (-w₁) = w₀; rw [map_neg, hw₁_G, neg_neg]⟩
      · rw [Set.mem_singleton_iff.mp hy1]; exact ⟨w₀, hw₀_L, hw₀_G⟩
  have huP_lat : uP ∈ integerLattice (Fin 4) := by
    simpa [uP, hvz] using add_mem_integerLattice
      (add_mem_integerLattice (add_mem_integerLattice (hz_lat 0) (hz_lat 1)) (hz_lat 2))
      (hz_lat 3)
  have huM_lat : uM ∈ integerLattice (Fin 4) := by
    simpa [uM, hvz] using sub_mem_integerLattice
      (add_mem_integerLattice (sub_mem_integerLattice (hz_lat 0) (hz_lat 1)) (hz_lat 2))
      (hz_lat 3)
  have hw₀_lat : w₀ ∈ integerLattice (Fin 4) := by
    simpa [w₀, hvz] using sub_mem_integerLattice (hz_lat 0) (hz_lat 2)
  have hw₁_lat : w₁ ∈ integerLattice (Fin 4) := by
    simpa [w₁, hvz] using sub_mem_integerLattice (hz_lat 1) (hz_lat 3)
  have hw_sub : ({w₀, w₁} : Set (Fin 4 → ℝ)) ⊆ integerLattice (Fin 4) := fun y hy ↦ by
    rcases Set.mem_insert_iff.mp hy with rfl | hy1
    · exact hw₀_lat
    · rw [Set.mem_singleton_iff.mp hy1]; exact hw₁_lat
  refine ⟨hchar, hroots, lPlus, lMinus, L,
    finrank_span_singleton huP_ne, finrank_span_singleton huM_ne, hL_finrank,
    ⟨{uP}, Set.singleton_subset_iff.mpr huP_lat, rfl⟩,
    ⟨{uM}, Set.singleton_subset_iff.mpr huM_lat, rfl⟩,
    ⟨{w₀, w₁}, hw_sub, rfl⟩,
    ?_, hlPlus_iff, hlMinus_iff, hL_iff, hL_inv, ?_⟩
  · rw [eq_top_iff, ← vz.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    let S := lPlus ⊔ lMinus ⊔ L
    have muP : uP ∈ S := Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self uP))
    have muM : uM ∈ S := Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self uM))
    have mw₀ : w₀ ∈ S := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    have mw₁ : w₁ ∈ S := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    fin_cases k
    · change vz 0 ∈ S
      rw [show vz 0 = (1 / 4 : ℝ) • uP + (1 / 4 : ℝ) • uM + (1 / 2 : ℝ) • w₀ by
        ext j; simp [uP, uM, w₀]; ring]
      exact S.add_mem (S.add_mem (S.smul_mem _ muP) (S.smul_mem _ muM)) (S.smul_mem _ mw₀)
    · change vz 1 ∈ S
      rw [show vz 1 = (1 / 4 : ℝ) • uP - (1 / 4 : ℝ) • uM + (1 / 2 : ℝ) • w₁ by
        ext j; simp [uP, uM, w₁]; ring]
      exact S.add_mem (S.sub_mem (S.smul_mem _ muP) (S.smul_mem _ muM)) (S.smul_mem _ mw₁)
    · change vz 2 ∈ S
      rw [show vz 2 = (1 / 4 : ℝ) • uP + (1 / 4 : ℝ) • uM - (1 / 2 : ℝ) • w₀ by
        ext j; simp [uP, uM, w₀]; ring]
      exact S.sub_mem (S.add_mem (S.smul_mem _ muP) (S.smul_mem _ muM)) (S.smul_mem _ mw₀)
    · change vz 3 ∈ S
      rw [show vz 3 = (1 / 4 : ℝ) • uP - (1 / 4 : ℝ) • uM - (1 / 2 : ℝ) • w₁ by
        ext j; simp [uP, uM, w₁]; ring]
      exact S.sub_mem (S.sub_mem (S.smul_mem _ muP) (S.smul_mem _ muM)) (S.smul_mem _ mw₁)
  · intro W hWL hW1 hGW
    obtain ⟨⟨w, hwW⟩, hw0, hw_span⟩ := (finrank_eq_one_iff' (K := ℝ) (V := W)).mp hW1
    have hw_ne : w ≠ 0 := fun h0 ↦ hw0 (Subtype.ext h0)
    have hGwW : glZLinearEquiv G w ∈ W := by
      rw [← hGW]; exact ⟨w, hwW, rfl⟩
    obtain ⟨c, hc⟩ := hw_span ⟨glZLinearEquiv G w, hGwW⟩
    have hGw : glZLinearEquiv G w = c • w := (congrArg Subtype.val hc).symm
    have hG2w : glZLinearEquiv (G ^ 2) w = (c * c) • w := by
      rw [sq, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply, hGw, map_smul, hGw, smul_smul]
    have hneg : glZLinearEquiv (G ^ 2) w = -w := (hL_iff w).mp (hWL hwW)
    have hsum0 : (c * c + 1) • w = 0 := by
      rw [add_smul, one_smul, ← hG2w, hneg, neg_add_cancel]
    have hc2 : c * c + 1 = 0 := (smul_eq_zero.mp hsum0).resolve_right hw_ne
    nlinarith

/-- For every proper symmetry `G` of `CF(l) ∈ 𝔄_3`, its reduced involution symmetry
`reducedSymmetry l G` admits four lattice vectors `z 0, z 1, z 2, z 3 ∈ ℤ^4` swapped as
`z 0 ↔ z 2` and `z 1 ↔ z 3` satisfying both `BasisCase22` and `PrintedBasisCase22`. -/
theorem exists_basisCase22_of_properSymmetry
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsProperSymmetry l G) :
    ∃ z : Fin 4 → (Fin 4 → ℝ), (∀ k, z k ∈ integerLattice (Fin 4)) ∧
      glZLinearEquiv (reducedSymmetry l G) (z 0) = z 2 ∧
      glZLinearEquiv (reducedSymmetry l G) (z 1) = z 3 ∧
      glZLinearEquiv (reducedSymmetry l G) (z 2) = z 0 ∧
      glZLinearEquiv (reducedSymmetry l G) (z 3) = z 1 ∧
      (∃ i : Fin 11, BasisCase22 i z) ∧
      (∃ i : Fin 11, PrintedBasisCase22 i z) := by
  have hpal : IsPalindromicSymmetry l G := (isProperSymmetry_def l G).mp hG |>.1
  have hord : orderOf (symPerm l (reducedSymmetry l G)) = 2 :=
    (isPalindromicSymmetry_reducedSymmetry hl hpal).2
  have hprop : IsProperSymmetry l (reducedSymmetry l G) :=
    (isProperSymmetry_iff_reducedSymmetry hl hpal).mp hG
  rcases sq_eq_one_and_charpoly_of_proper_order_two hl hprop hord with ⟨hsq, hchar⟩
  exact exists_basisCase22_of_involution hsq hchar

/-- Every proper cyclic symmetry `G` of `CF(l) ∈ 𝔄_3` admits four lattice vectors
`z 0, z 1, z 2, z 3 ∈ ℤ^4` cyclically permuted as `z 0 ↦ z 1 ↦ z 2 ↦ z 3 ↦ z 0` and satisfying
`BasisCase4 i z` for some `i : Fin 7`. -/
theorem exists_basisCase4_of_properCyclicSymmetry
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsProperCyclicSymmetry l G) :
    ∃ z : Fin 4 → (Fin 4 → ℝ), (∀ k, z k ∈ integerLattice (Fin 4)) ∧
      glZLinearEquiv G (z 0) = z 1 ∧
      glZLinearEquiv G (z 1) = z 2 ∧
      glZLinearEquiv G (z 2) = z 3 ∧
      glZLinearEquiv G (z 3) = z 0 ∧
      ∃ i : Fin 7, BasisCase4 i z :=
  exists_basisCase4_of_order_four (charpoly_eq_X_pow_four_sub_one_of_properCyclic hl hG).1

end Papers.arxiv_2212_04758
