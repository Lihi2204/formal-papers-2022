module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial Degree Slices, Short Intervals, Sums of Two Squares, and Character Orthogonality

Foundational definitions and identities for function-field sums of two squares over short intervals
in `F[X]` over a finite field `F` of cardinality `q = Fintype.card F`, proved under standard Lean
axioms:

1. **Polynomial norm, degree slices, and short intervals**:
   - `polyAbs`: the polynomial norm `|A| = q ^ deg A` (`|0| = 0`), with multiplicativity and power
     laws.
   - `polysDeg`, `polysDegLe`, `polysDegLt`: degree-sliced finite sets `𝒜_n`, `𝒜_{≤ n}`, `𝒜_{< n}`
     of polynomials in `F[X]`, together with coefficient-vector bijections and exact cardinalities.
   - `monicsDeg`, `monicsDegLe`, `monicsDegLt`: degree-sliced finite sets `ℳ_n`, `ℳ_{≤ n}`,
     `ℳ_{< n}` of monic polynomials in `F[X]`, together with coefficient-vector bijections and exact
     cardinalities.
   - `polyInterval`: short intervals `I(A; h) = {B ∈ F[X] : deg(B - A) < h}`, with exact cardinality
     `q ^ h`, symmetry, coefficient agreement above index `h`, and monic degree-slice reciprocity.
2. **Sum-of-two-squares representation counts**:
   - `bIndicator` (`b_{q; T}(B)`), `sumTwoSqT` (`S_T(B)`), `sumTwoSqConst` (`S_γ(B)`), and
     `sumTwoSqFixed` (`S_{γ; m}(B)`), together with parity degree bounds for `E^2 + X * F^2 = B`,
     monic degree concentration `B ∈ ℳ_{2n}` for `E ∈ ℳ_n` and `F ∈ ℳ_m` (`m < n`), and the fiber
     decomposition `S_γ(B) = ∑_{m < n} S_{γ; m}(B)`.
3. **Short-interval mean, variance, and polynomial-ambient reduction**:
   - `intervalMean` (`Mean_{2n, h}(S_{γ; m})`) and `intervalVariance` (`Var_{2n, h}(S_{γ; m})`),
     evaluating `intervalMean = q^{m + h - n}` and simplifying `intervalVariance` to the centered
     second-moment difference, plus the degree-slice ambient-sum identity replacing `A, B ∈ ℳ_{2n}`
     by `A, B ∈ 𝒜_{≤ 2n}` for all `h ≤ 2n`.
4. **Additive character orthogonality and zero-prefix sequences**:
   - `exists_nontrivial_addChar`, `addChar_orthogonality`, and `addChar_orthogonality_of_ne_zero` on
     `F`, together with coefficient-wise polynomial equality indicator expansion
     (`poly_eq_indicator_of_addChar`, `poly_eq_indicator_of_addChar_of_ne`) and the zero-prefix
     sequence set `zeroPrefixSeqFinset` (`𝓛_k^h`) of cardinality `q^{k + 1 - h}`.

## Main declarations

* `Papers.arxiv_2204_04459.polyAbs`, `Papers.arxiv_2204_04459.polysDeg`,
  `Papers.arxiv_2204_04459.polysDegLe`, `Papers.arxiv_2204_04459.polysDegLt`,
  `Papers.arxiv_2204_04459.monicsDeg`, `Papers.arxiv_2204_04459.monicsDegLe`,
  `Papers.arxiv_2204_04459.monicsDegLt`, `Papers.arxiv_2204_04459.polysDegLeEquivVec`,
  `Papers.arxiv_2204_04459.monicsDegEquivVec`, `Papers.arxiv_2204_04459.polyInterval`.
* `Papers.arxiv_2204_04459.bIndicator`, `Papers.arxiv_2204_04459.sumTwoSqT`,
  `Papers.arxiv_2204_04459.sumTwoSqConst`, `Papers.arxiv_2204_04459.sumTwoSqFixed`,
  `Papers.arxiv_2204_04459.sumTwoSqConst_eq_sum_sumTwoSqFixed`,
  `Papers.arxiv_2204_04459.sumTwoSqFixed_eq_zero_of_notMem_monicsDeg`.
* `Papers.arxiv_2204_04459.intervalMean`, `Papers.arxiv_2204_04459.intervalMean_eq`,
  `Papers.arxiv_2204_04459.intervalVariance`,
  `Papers.arxiv_2204_04459.intervalVariance_eq_sub_sq`,
  `Papers.arxiv_2204_04459.sum_monicsDeg_sq_eq_sum_polysDegLe_sq`.
* `Papers.arxiv_2204_04459.exists_nontrivial_addChar`,
  `Papers.arxiv_2204_04459.addChar_orthogonality`,
  `Papers.arxiv_2204_04459.zeroPrefixSeqFinset`,
  `Papers.arxiv_2204_04459.card_zeroPrefixSeqFinset`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 1, lines 171–178 (`\label{statement, b_q,T definition}`): `polyAbs`, `polysDeg`,
    `polysDegLe`, `polysDegLt`, `monicsDeg`, `monicsDegLe`, `monicsDegLt`, `polyInterval`,
    `bIndicator`.
  * Section 1, lines 201–219 & Section 2, line 449: `sumTwoSqT`, degree bounds for
    `B = E^2 + X * F^2`, `sumTwoSqConst`, `sumTwoSqFixed`, `sumTwoSqConst_eq_sum_sumTwoSqFixed`.
  * Section 1, lines 220–241 (`\label{statement, intro section, S_gamma,m variance}`):
    `intervalMean`, `intervalMean_eq`, `intervalVariance`, `intervalVariance_eq_sub_sq`.
  * Section 2, lines 370–418 (`\label{statement, intro, exp identity sum}`) & Section 4,
    lines 1220–1296: `exists_nontrivial_addChar`, `addChar_orthogonality`, `zeroPrefixSeqFinset`,
    `card_zeroPrefixSeqFinset`, `sum_monicsDeg_sq_eq_sum_polysDegLe_sq`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2204_04459

/-! ### 1. Polynomial Norm, Degree Slices, and Short Intervals -/

section PolynomialSlices

/-- Polynomial norm `|A| := q ^ deg A` for `A ≠ 0` and `|0| := 0`, where `q = Fintype.card F`. -/
noncomputable def polyAbs {F : Type*} [Field F] [Fintype F] (A : F[X]) : ℕ := by
  classical exact if A = 0 then 0 else Fintype.card F ^ A.natDegree

/-- Definitional unfolding of `polyAbs`. -/
theorem polyAbs_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (A : F[X]) :
    polyAbs A = if A = 0 then 0 else Fintype.card F ^ A.natDegree := by
  unfold polyAbs; split_ifs <;> rfl

@[simp, grind =]
theorem polyAbs_zero {F : Type*} [Field F] [Fintype F] : polyAbs (0 : F[X]) = 0 := by
  classical simp [polyAbs_def]

@[simp, grind =]
theorem polyAbs_of_ne_zero {F : Type*} [Field F] [Fintype F] {A : F[X]} (hA : A ≠ 0) :
    polyAbs A = Fintype.card F ^ A.natDegree := by
  classical simp [polyAbs_def, hA]

theorem polyAbs_one {F : Type*} [Field F] [Fintype F] : polyAbs (1 : F[X]) = 1 := by
  rw [polyAbs_of_ne_zero one_ne_zero, Polynomial.natDegree_one, pow_zero]

theorem polyAbs_X {F : Type*} [Field F] [Fintype F] :
    polyAbs (Polynomial.X : F[X]) = Fintype.card F := by
  rw [polyAbs_of_ne_zero Polynomial.X_ne_zero, Polynomial.natDegree_X, pow_one]

theorem polyAbs_monic {F : Type*} [Field F] [Fintype F] {A : F[X]} (hA : A.Monic) :
    polyAbs A = Fintype.card F ^ A.natDegree :=
  polyAbs_of_ne_zero hA.ne_zero

@[simp, grind =]
theorem polyAbs_mul {F : Type*} [Field F] [Fintype F] (A B : F[X]) :
    polyAbs (A * B) = polyAbs A * polyAbs B := by
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · simp [hB]
  rw [polyAbs_of_ne_zero (mul_ne_zero hA hB), polyAbs_of_ne_zero hA, polyAbs_of_ne_zero hB,
    Polynomial.natDegree_mul hA hB, pow_add]

@[simp, grind =]
theorem polyAbs_pow {F : Type*} [Field F] [Fintype F] (A : F[X]) (k : ℕ) :
    polyAbs (A ^ k) = polyAbs A ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, polyAbs_mul, ih, pow_succ]

@[simp, grind =]
theorem polyAbs_pos_iff {F : Type*} [Field F] [Fintype F] {A : F[X]} :
    0 < polyAbs A ↔ A ≠ 0 := by
  by_cases hA : A = 0
  · simp [hA]
  · simp [hA, pow_pos Fintype.card_pos]

private noncomputable def vecToPolyLt {F : Type*} [Field F] (n : ℕ) : (Fin n → F) ↪ F[X] where
  toFun v := ((Polynomial.degreeLTEquiv F n).symm v).1
  inj' v₁ v₂ h := by
    apply (Polynomial.degreeLTEquiv F n).symm.injective
    exact Subtype.ext h

/-- Finite set `𝒜_{< n}` of polynomials in `F[X]` of degree strictly less than `n`
(with `deg 0 = ⊥ < n`, so `0 ∈ polysDegLt n` for every `n : ℕ`). -/
noncomputable def polysDegLt {F : Type*} [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  Finset.univ.map (vecToPolyLt (F := F) n)

@[simp, grind =]
theorem mem_polysDegLt {F : Type*} [Field F] [Fintype F] {n : ℕ} {A : F[X]} :
    A ∈ polysDegLt (F := F) n ↔ A.degree < n := by
  simp only [polysDegLt, Finset.mem_map, Finset.mem_univ, true_and, vecToPolyLt]
  refine ⟨?_, fun hA ↦ ⟨Polynomial.degreeLTEquiv F n ⟨A, Polynomial.mem_degreeLT.mpr hA⟩, ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F n).symm v).2
  · change (((Polynomial.degreeLTEquiv F n).symm
      (Polynomial.degreeLTEquiv F n ⟨A, Polynomial.mem_degreeLT.mpr hA⟩)).1) = A
    rw [LinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem card_polysDegLt {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (polysDegLt (F := F) n).card = Fintype.card F ^ n := by
  simp [polysDegLt]

theorem zero_mem_polysDegLt {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (0 : F[X]) ∈ polysDegLt (F := F) n := by
  rw [mem_polysDegLt, Polynomial.degree_zero]
  exact WithBot.bot_lt_coe n

@[simp]
theorem polysDegLt_zero {F : Type*} [Field F] [Fintype F] :
    polysDegLt (F := F) 0 = {0} := by
  ext A
  rw [mem_polysDegLt, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hA
    rw [Polynomial.degree_eq_natDegree hA] at h
    exact absurd (WithBot.coe_lt_coe.mp h) (Nat.not_lt_zero _)
  · rintro rfl
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe 0

/-- Finite set `𝒜_{≤ n}` of polynomials in `F[X]` of degree at most `n`. -/
noncomputable def polysDegLe {F : Type*} [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  polysDegLt (F := F) (n + 1)

@[simp, grind =]
theorem mem_polysDegLe {F : Type*} [Field F] [Fintype F] {n : ℕ} {A : F[X]} :
    A ∈ polysDegLe (F := F) n ↔ A.degree ≤ n := by
  rw [polysDegLe, mem_polysDegLt, ← Polynomial.mem_degreeLT, Polynomial.degreeLT_succ_eq_degreeLE,
    Polynomial.mem_degreeLE]

theorem mem_polysDegLe_iff_natDegree_le {F : Type*} [Field F] [Fintype F] {n : ℕ} {A : F[X]} :
    A ∈ polysDegLe (F := F) n ↔ A.natDegree ≤ n := by
  rw [mem_polysDegLe, Polynomial.natDegree_le_iff_degree_le]

@[simp, grind =]
theorem card_polysDegLe {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (polysDegLe (F := F) n).card = Fintype.card F ^ (n + 1) := by
  rw [polysDegLe, card_polysDegLt]

/-- Coefficient-vector equivalence `{A : F[X] // A ∈ polysDegLe n} ≃ (Fin (n + 1) → F)` sending
`A` to `i ↦ A.coeff i`. -/
noncomputable def polysDegLeEquivVec {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    {A : F[X] // A ∈ polysDegLe (F := F) n} ≃ (Fin (n + 1) → F) where
  toFun A := Polynomial.degreeLTEquiv F (n + 1)
    ⟨A.1, Polynomial.mem_degreeLT.mpr (mem_polysDegLt.mp A.2)⟩
  invFun v := ⟨((Polynomial.degreeLTEquiv F (n + 1)).symm v).1,
    mem_polysDegLt.mpr (Polynomial.mem_degreeLT.mp
      ((Polynomial.degreeLTEquiv F (n + 1)).symm v).2)⟩
  left_inv A := Subtype.ext <| by
    change (((Polynomial.degreeLTEquiv F (n + 1)).symm
      (Polynomial.degreeLTEquiv F (n + 1) ⟨A.1, _⟩)).1) = A.1
    rw [LinearEquiv.symm_apply_apply]
  right_inv v := (Polynomial.degreeLTEquiv F (n + 1)).apply_symm_apply v

@[simp, grind =]
theorem polysDegLeEquivVec_apply {F : Type*} [Field F] [Fintype F] (n : ℕ)
    (A : {A : F[X] // A ∈ polysDegLe (F := F) n}) (i : Fin (n + 1)) :
    polysDegLeEquivVec n A i = A.1.coeff i := by
  unfold polysDegLeEquivVec
  rfl

@[simp, grind =]
theorem coeff_polysDegLeEquivVec_symm {F : Type*} [Field F] [Fintype F] (n : ℕ)
    (v : Fin (n + 1) → F) (i : Fin (n + 1)) :
    ((polysDegLeEquivVec (F := F) n).symm v).1.coeff i = v i := by
  have h := congr_fun ((polysDegLeEquivVec (F := F) n).apply_symm_apply v) i
  rwa [polysDegLeEquivVec_apply] at h

/-- Finite set `𝒜_n` of polynomials in `F[X]` of exact degree `n`
(`A ≠ 0` and `A.natDegree = n`). -/
noncomputable def polysDeg {F : Type*} [Field F] [Fintype F] (n : ℕ) : Finset F[X] := by
  classical exact (polysDegLe (F := F) n).filter (fun A ↦ A.degree = n)

@[simp, grind =]
theorem mem_polysDeg {F : Type*} [Field F] [Fintype F] {n : ℕ} {A : F[X]} :
    A ∈ polysDeg (F := F) n ↔ A.degree = n := by
  classical
  simp only [polysDeg, Finset.mem_filter, mem_polysDegLe, and_iff_right_iff_imp]
  intro h; rw [h]

theorem mem_polysDeg_iff_natDegree {F : Type*} [Field F] [Fintype F] {n : ℕ} {A : F[X]} :
    A ∈ polysDeg (F := F) n ↔ A ≠ 0 ∧ A.natDegree = n := by
  rw [mem_polysDeg]
  refine ⟨fun h ↦ ⟨?_, Polynomial.natDegree_eq_of_degree_eq_some h⟩,
    fun ⟨h0, hd⟩ ↦ Polynomial.degree_eq_natDegree h0 ▸ congrArg Nat.cast hd⟩
  intro h0; simp [h0] at h

@[simp, grind =]
theorem card_polysDeg {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (polysDeg (F := F) n).card = (Fintype.card F - 1) * Fintype.card F ^ n := by
  classical
  have hpart : polysDegLe (F := F) n = polysDeg (F := F) n ∪ polysDegLt (F := F) n := by
    ext A
    simp only [Finset.mem_union, mem_polysDegLe, mem_polysDeg, mem_polysDegLt]
    exact le_iff_eq_or_lt
  have hdisj : Disjoint (polysDeg (F := F) n) (polysDegLt (F := F) n) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    rw [mem_polysDeg] at h1
    rw [mem_polysDegLt, h1] at h2
    exact lt_irrefl _ h2
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, card_polysDegLe, card_polysDegLt] at hcard
  have hpow : Fintype.card F ^ (n + 1) =
      (Fintype.card F - 1) * Fintype.card F ^ n + Fintype.card F ^ n := by
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    calc Fintype.card F ^ (n + 1)
        = Fintype.card F * Fintype.card F ^ n := pow_succ' _ _
      _ = ((Fintype.card F - 1) + 1) * Fintype.card F ^ n := by rw [Nat.sub_add_cancel hq]
      _ = (Fintype.card F - 1) * Fintype.card F ^ n + Fintype.card F ^ n := by ring
  omega

/-- Finite set `ℳ_n` of monic polynomials in `F[X]` of exact degree `n`, constructed as
`X ^ n + D` for `D ∈ polysDegLt n`. -/
noncomputable def monicsDeg {F : Type*} [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  (polysDegLt (F := F) n).map ⟨fun D ↦ Polynomial.X ^ n + D, add_right_injective (Polynomial.X ^ n)⟩

@[simp, grind =]
theorem mem_monicsDeg {F : Type*} [Field F] [Fintype F] {n : ℕ} {E : F[X]} :
    E ∈ monicsDeg (F := F) n ↔ E.Monic ∧ E.natDegree = n := by
  simp only [monicsDeg, Finset.mem_map, mem_polysDegLt, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun ⟨hE, hd⟩ ↦ ⟨E - Polynomial.X ^ n, ?_, add_sub_cancel _ _⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have hlt : D.degree < (Polynomial.X ^ n : F[X]).degree := by rwa [Polynomial.degree_X_pow]
    refine ⟨(Polynomial.monic_X_pow n).add_of_left hlt, ?_⟩
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      Polynomial.natDegree_X_pow]
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp [← hd, hE.leadingCoeff]
    · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hgt)]

theorem mem_monicsDeg_iff_degree {F : Type*} [Field F] [Fintype F] {n : ℕ} {E : F[X]} :
    E ∈ monicsDeg (F := F) n ↔ E.Monic ∧ E.degree = n := by
  rw [mem_monicsDeg]
  refine ⟨fun ⟨hm, hd⟩ ↦ ⟨hm, Polynomial.degree_eq_natDegree hm.ne_zero ▸ congrArg Nat.cast hd⟩,
    fun ⟨hm, hd⟩ ↦ ⟨hm, Polynomial.natDegree_eq_of_degree_eq_some hd⟩⟩

theorem monicsDeg_subset_polysDeg {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    monicsDeg (F := F) n ⊆ polysDeg (F := F) n := by
  intro E hE
  rw [mem_monicsDeg_iff_degree] at hE
  exact mem_polysDeg.mpr hE.2

theorem monicsDeg_subset_polysDegLe {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    monicsDeg (F := F) n ⊆ polysDegLe (F := F) n := by
  intro E hE
  rw [mem_monicsDeg] at hE
  exact mem_polysDegLe_iff_natDegree_le.mpr hE.2.le

@[simp, grind =]
theorem card_monicsDeg {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (monicsDeg (F := F) n).card = Fintype.card F ^ n := by
  simp [monicsDeg]

@[simp]
theorem monicsDeg_zero {F : Type*} [Field F] [Fintype F] :
    monicsDeg (F := F) 0 = {1} := by
  ext E
  simp only [mem_monicsDeg, Finset.mem_singleton]
  refine ⟨fun ⟨hm, hd⟩ ↦ Polynomial.eq_one_of_monic_natDegree_zero hm hd, ?_⟩
  rintro rfl
  exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩

/-- Lower-coefficient equivalence `{E : F[X] // E ∈ monicsDeg n} ≃ (Fin n → F)` sending a monic
degree-`n` polynomial `E` to `(E.coeff 0, ..., E.coeff (n - 1))` (with top coefficient `1`). -/
noncomputable def monicsDegEquivVec {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    {E : F[X] // E ∈ monicsDeg (F := F) n} ≃ (Fin n → F) :=
  ((Equiv.subtypeEquivRight (fun _ ↦ mem_monicsDeg)).trans (Polynomial.monicEquivDegreeLT n)).trans
    (Polynomial.degreeLTEquiv F n).toEquiv

@[simp, grind =]
theorem monicsDegEquivVec_apply {F : Type*} [Field F] [Fintype F] (n : ℕ)
    (E : {E : F[X] // E ∈ monicsDeg (F := F) n}) (i : Fin n) :
    monicsDegEquivVec n E i = E.1.coeff i := by
  unfold monicsDegEquivVec
  obtain ⟨_, hd⟩ := mem_monicsDeg.mp E.2
  change E.1.eraseLead.coeff i = E.1.coeff i
  exact Polynomial.eraseLead_coeff_of_ne i (by omega)

@[simp, grind =]
theorem coeff_monicsDegEquivVec_symm_lt {F : Type*} [Field F] [Fintype F] (n : ℕ)
    (v : Fin n → F) (i : Fin n) :
    ((monicsDegEquivVec (F := F) n).symm v).1.coeff i = v i := by
  have h := congr_fun ((monicsDegEquivVec (F := F) n).apply_symm_apply v) i
  rwa [monicsDegEquivVec_apply] at h

@[simp, grind =]
theorem coeff_monicsDegEquivVec_symm_self {F : Type*} [Field F] [Fintype F] (n : ℕ)
    (v : Fin n → F) :
    ((monicsDegEquivVec (F := F) n).symm v).1.coeff n = 1 := by
  set E : F[X] := ((monicsDegEquivVec (F := F) n).symm v).1
  obtain ⟨hm, hd⟩ := mem_monicsDeg.mp ((monicsDegEquivVec (F := F) n).symm v).2
  rw [← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]

theorem disjoint_monicsDeg {F : Type*} [Field F] [Fintype F] {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (monicsDeg (F := F) m) (monicsDeg (F := F) n) := by
  rw [Finset.disjoint_left]
  intro E hm hn
  exact hmn ((mem_monicsDeg.mp hm).2.symm.trans (mem_monicsDeg.mp hn).2)

/-- Finite set `ℳ_{< n}` of monic polynomials in `F[X]` of degree strictly less than `n`. -/
noncomputable def monicsDegLt {F : Type*} [Field F] [Fintype F] (n : ℕ) : Finset F[X] := by
  classical exact (Finset.range n).biUnion (monicsDeg (F := F))

@[simp, grind =]
theorem mem_monicsDegLt {F : Type*} [Field F] [Fintype F] {n : ℕ} {E : F[X]} :
    E ∈ monicsDegLt (F := F) n ↔ E.Monic ∧ E.natDegree < n := by
  classical
  unfold monicsDegLt
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_monicsDeg]
  refine ⟨?_, fun ⟨hm, hd⟩ ↦ ⟨E.natDegree, hd, hm, rfl⟩⟩
  rintro ⟨k, hk, hm, rfl⟩
  exact ⟨hm, hk⟩

theorem mem_monicsDegLt_iff_degree {F : Type*} [Field F] [Fintype F] {n : ℕ} {E : F[X]} :
    E ∈ monicsDegLt (F := F) n ↔ E.Monic ∧ E.degree < n := by
  rw [mem_monicsDegLt]
  refine ⟨fun ⟨hm, hd⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hd⟩ ↦ ⟨hm, ?_⟩⟩
  · rw [Polynomial.degree_eq_natDegree hm.ne_zero]
    exact WithBot.coe_lt_coe.mpr hd
  · rw [Polynomial.degree_eq_natDegree hm.ne_zero] at hd
    exact WithBot.coe_lt_coe.mp hd

@[simp, grind =]
theorem card_monicsDegLt {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (monicsDegLt (F := F) n).card = ∑ k ∈ Finset.range n, Fintype.card F ^ k := by
  classical
  unfold monicsDegLt
  rw [Finset.card_biUnion]
  · simp_rw [card_monicsDeg]
  · intro i _ j _ hij
    exact disjoint_monicsDeg hij

/-- Finite set `ℳ_{≤ n}` of monic polynomials in `F[X]` of degree at most `n`. -/
noncomputable def monicsDegLe {F : Type*} [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  monicsDegLt (F := F) (n + 1)

@[simp, grind =]
theorem mem_monicsDegLe {F : Type*} [Field F] [Fintype F] {n : ℕ} {E : F[X]} :
    E ∈ monicsDegLe (F := F) n ↔ E.Monic ∧ E.natDegree ≤ n := by
  rw [monicsDegLe, mem_monicsDegLt, Nat.lt_succ_iff]

@[simp, grind =]
theorem card_monicsDegLe {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (monicsDegLe (F := F) n).card = ∑ k ∈ Finset.range (n + 1), Fintype.card F ^ k := by
  rw [monicsDegLe, card_monicsDegLt]

/-- Short interval `I(A; h) := {B ∈ F[X] : deg(B - A) < h}` of center `A` and radius `h`. -/
noncomputable def polyInterval {F : Type*} [Field F] [Fintype F] (A : F[X]) (h : ℕ) :
    Finset F[X] :=
  (polysDegLt (F := F) h).map ⟨fun D ↦ A + D, add_right_injective A⟩

@[simp, grind =]
theorem mem_polyInterval {F : Type*} [Field F] [Fintype F] {A B : F[X]} {h : ℕ} :
    B ∈ polyInterval A h ↔ (B - A).degree < h := by
  simp only [polyInterval, Finset.mem_map, mem_polysDegLt, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun hBA ↦ ⟨B - A, hBA, add_sub_cancel _ _⟩⟩
  rintro ⟨D, hD, rfl⟩
  simpa using hD

theorem self_mem_polyInterval {F : Type*} [Field F] [Fintype F] (A : F[X]) (h : ℕ) :
    A ∈ polyInterval A h := by
  rw [mem_polyInterval, sub_self, Polynomial.degree_zero]
  exact WithBot.bot_lt_coe h

@[simp, grind =]
theorem polyInterval_zero {F : Type*} [Field F] [Fintype F] (A : F[X]) :
    polyInterval A 0 = {A} := by
  simp [polyInterval]

@[simp, grind =]
theorem card_polyInterval {F : Type*} [Field F] [Fintype F] (A : F[X]) (h : ℕ) :
    (polyInterval A h).card = Fintype.card F ^ h := by
  simp [polyInterval]

theorem mem_polyInterval_comm {F : Type*} [Field F] [Fintype F] {A B : F[X]} {h : ℕ} :
    B ∈ polyInterval A h ↔ A ∈ polyInterval B h := by
  rw [mem_polyInterval, mem_polyInterval, ← neg_sub B A, Polynomial.degree_neg]

theorem mem_polyInterval_iff_coeff_eq {F : Type*} [Field F] [Fintype F] {A B : F[X]} {h : ℕ} :
    B ∈ polyInterval A h ↔ ∀ i ≥ h, B.coeff i = A.coeff i := by
  rw [mem_polyInterval, Polynomial.degree_lt_iff_coeff_zero]
  simp_rw [Polynomial.coeff_sub, sub_eq_zero]

/-- If `A ∈ ℳ_d` and `h ≤ d`, every `B ∈ I(A; h)` is also monic of degree `d` and agrees with `A`
on coefficients in `[h, d)`. -/
theorem mem_polyInterval_of_mem_monicsDeg_iff {F : Type*} [Field F] [Fintype F]
    {A B : F[X]} {h d : ℕ} (hA : A ∈ monicsDeg (F := F) d) (hhd : h ≤ d) :
    B ∈ polyInterval A h ↔
      B ∈ monicsDeg (F := F) d ∧ ∀ i ∈ Finset.Ico h d, B.coeff i = A.coeff i := by
  obtain ⟨hAm, hAd⟩ := mem_monicsDeg.mp hA
  rw [mem_polyInterval_iff_coeff_eq]
  refine ⟨fun hcoeff ↦ ?_, fun ⟨hB, hIco⟩ i hi ↦ ?_⟩
  · have htop : B.coeff d = 1 := by
      rw [hcoeff d hhd, ← hAd, ← Polynomial.leadingCoeff, hAm.leadingCoeff]
    have hzero : ∀ k > d, B.coeff k = 0 := by
      intro k hk
      rw [hcoeff k (le_trans hhd hk.le)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hAd ▸ hk)
    have hBd : B.natDegree = d := by
      refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hzero) ?_
      exact Polynomial.le_natDegree_of_ne_zero (htop ▸ one_ne_zero)
    have hBm : B.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hBd, htop]
    exact ⟨mem_monicsDeg.mpr ⟨hBm, hBd⟩, fun i hi ↦ hcoeff i (Finset.mem_Ico.mp hi).1⟩
  · obtain ⟨hBm, hBd⟩ := mem_monicsDeg.mp hB
    rcases lt_trichotomy i d with hlt | rfl | hgt
    · exact hIco i (Finset.mem_Ico.mpr ⟨hi, hlt⟩)
    · rw [← hBd, ← Polynomial.leadingCoeff, hBm.leadingCoeff,
        hBd, ← hAd, ← Polynomial.leadingCoeff, hAm.leadingCoeff]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hBd ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hAd ▸ hgt)]

/-- If `B ∈ ℳ_d`, `h ≤ d`, and `deg(B - A) < h`, then `A ∈ ℳ_d` (even at the endpoint `h = d`,
where `deg(B - A) < d` forces `A.coeff d = B.coeff d = 1` and `A.coeff k = 0` for `k > d`). -/
theorem mem_monicsDeg_of_degree_sub_lt {F : Type*} [Field F] [Fintype F]
    {A B : F[X]} {h d : ℕ} (hB : B ∈ monicsDeg (F := F) d) (hhd : h ≤ d)
    (hdeg : (B - A).degree < h) :
    A ∈ monicsDeg (F := F) d := by
  have hBA : A ∈ polyInterval B h := mem_polyInterval_comm.mp (mem_polyInterval.mpr hdeg)
  exact ((mem_polyInterval_of_mem_monicsDeg_iff hB hhd).mp hBA).1

/-- For `B ∈ ℳ_d` and `h ≤ d`, the set of centers `A ∈ ℳ_d` with `B ∈ I(A; h)` equals `I(B; h)`
and therefore has cardinality `q ^ h`. -/
theorem filter_monicsDeg_mem_polyInterval_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {B : F[X]} {h d : ℕ} (hB : B ∈ monicsDeg (F := F) d) (hhd : h ≤ d) :
    (monicsDeg (F := F) d).filter (fun A ↦ B ∈ polyInterval A h) = polyInterval B h := by
  ext A
  simp only [Finset.mem_filter, mem_polyInterval_comm (A := A) (B := B)]
  exact ⟨fun ⟨_, hAB⟩ ↦ hAB,
    fun hAB ↦ ⟨((mem_polyInterval_of_mem_monicsDeg_iff hB hhd).mp hAB).1, hAB⟩⟩

theorem card_filter_monicsDeg_mem_polyInterval {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {B : F[X]} {h d : ℕ} (hB : B ∈ monicsDeg (F := F) d) (hhd : h ≤ d) :
    ((monicsDeg (F := F) d).filter (fun A ↦ B ∈ polyInterval A h)).card =
      Fintype.card F ^ h := by
  rw [filter_monicsDeg_mem_polyInterval_eq hB hhd, card_polyInterval]

end PolynomialSlices

/-! ### 2. Sum-of-Two-Squares Arithmetic Functions -/

section SumOfTwoSquares

private theorem degree_sq_add_X_mul_sq_of_monic {F : Type*} [Field F] {E G : F[X]}
    (hE : E.Monic) (hG : G.Monic) :
    (E ^ 2 + Polynomial.X * G ^ 2).natDegree = max (2 * E.natDegree) (2 * G.natDegree + 1) := by
  have hE2m : (E ^ 2).Monic := hE.pow 2
  have hXG2m : (Polynomial.X * G ^ 2).Monic := Polynomial.monic_X.mul (hG.pow 2)
  have hdE2 : (E ^ 2).natDegree = 2 * E.natDegree := hE.natDegree_pow 2
  have hdXG2 : (Polynomial.X * G ^ 2).natDegree = 2 * G.natDegree + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (hG.pow 2).ne_zero,
      Polynomial.natDegree_X, hG.natDegree_pow, add_comm]
  rcases lt_or_gt_of_ne (by omega : 2 * E.natDegree ≠ 2 * G.natDegree + 1) with hlt | hgt
  · have hdeg : (E ^ 2).degree < (Polynomial.X * G ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree hE2m.ne_zero,
        Polynomial.degree_eq_natDegree hXG2m.ne_zero, hdE2, hdXG2]
      exact WithBot.coe_lt_coe.mpr hlt
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hdeg),
      hdXG2, max_eq_right hlt.le]
  · have hdeg : (Polynomial.X * G ^ 2).degree < (E ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree hE2m.ne_zero,
        Polynomial.degree_eq_natDegree hXG2m.ne_zero, hdE2, hdXG2]
      exact WithBot.coe_lt_coe.mpr hgt
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hdeg),
      hdE2, max_eq_left hgt.le]

/-- Parity degree bounds for representations `B = E ^ 2 + X * G ^ 2` with `E, G` monic:
`max (2 * E.natDegree) (2 * G.natDegree + 1) = B.natDegree`, so `E.natDegree ≤ B.natDegree` and
`G.natDegree ≤ B.natDegree`. -/
theorem natDegree_eq_max_of_eq_sq_add_X_mul_sq {F : Type*} [Field F] {B E G : F[X]}
    (hE : E.Monic) (hG : G.Monic) (hB : B = E ^ 2 + Polynomial.X * G ^ 2) :
    B.natDegree = max (2 * E.natDegree) (2 * G.natDegree + 1) := by
  subst hB
  exact degree_sq_add_X_mul_sq_of_monic hE hG

/-- If `B = E ^ 2 + X * G ^ 2` has even degree `2 * n` with `E, G` monic, then `E.natDegree = n`
and `G.natDegree < n` (`G.natDegree ≤ n - 1` when `1 ≤ n`). -/
theorem natDegree_of_eq_sq_add_X_mul_sq_even {F : Type*} [Field F] {B E G : F[X]} {n : ℕ}
    (hE : E.Monic) (hG : G.Monic) (hB : B = E ^ 2 + Polynomial.X * G ^ 2)
    (hd : B.natDegree = 2 * n) :
    E.natDegree = n ∧ G.natDegree < n := by
  have hmax := natDegree_eq_max_of_eq_sq_add_X_mul_sq hE hG hB
  rw [hd] at hmax
  omega

/-- Sharpness witness for the even-degree bound on `B = E ^ 2 + X * G ^ 2`: for `n = 2`,
`E = X ^ 2` and `G = X` satisfy `(E ^ 2 + X * G ^ 2).natDegree = 2 * 2` and
`G.natDegree = 1 = 2 - 1` (showing `G.natDegree ≤ n - 1` rather than `< n - 1`). -/
theorem exists_monic_sq_add_X_mul_sq_natDegree_eq_sub_one {F : Type*} [Field F] :
    let E : F[X] := Polynomial.X ^ 2
    let G : F[X] := Polynomial.X
    E.Monic ∧ G.Monic ∧ (E ^ 2 + Polynomial.X * G ^ 2).Monic ∧
      (E ^ 2 + Polynomial.X * G ^ 2).natDegree = 2 * 2 ∧ G.natDegree = 2 - 1 := by
  dsimp only
  have hEm : (Polynomial.X ^ 2 : F[X]).Monic := Polynomial.monic_X_pow 2
  have hGm : (Polynomial.X : F[X]).Monic := Polynomial.monic_X
  have hlt : (Polynomial.X * Polynomial.X ^ 2 : F[X]).degree <
      ((Polynomial.X ^ 2) ^ 2 : F[X]).degree := by
    rw [← pow_succ', ← pow_mul, Polynomial.degree_X_pow, Polynomial.degree_X_pow]
    decide
  refine ⟨hEm, hGm, (hEm.pow 2).add_of_left hlt, ?_, Polynomial.natDegree_X⟩
  rw [degree_sq_add_X_mul_sq_of_monic hEm hGm, Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
  decide

/-- If `B = E ^ 2 + X * G ^ 2` has odd degree `2 * n + 1` with `E, G` monic, then
`E.natDegree ≤ n` and `G.natDegree = n`. -/
theorem natDegree_of_eq_sq_add_X_mul_sq_odd {F : Type*} [Field F] {B E G : F[X]} {n : ℕ}
    (hE : E.Monic) (hG : G.Monic) (hB : B = E ^ 2 + Polynomial.X * G ^ 2)
    (hd : B.natDegree = 2 * n + 1) :
    E.natDegree ≤ n ∧ G.natDegree = n := by
  have hmax := natDegree_eq_max_of_eq_sq_add_X_mul_sq hE hG hB
  rw [hd] at hmax
  omega

/-- Finite set of monic pairs `(E, G) ∈ ℳ × ℳ` representing `B = E ^ 2 + X * G ^ 2`. -/
noncomputable def sumTwoSqTPairs {F : Type*} [Field F] [Fintype F] (B : F[X]) :
    Finset (F[X] × F[X]) := by
  classical
  exact (monicsDegLe (F := F) B.natDegree ×ˢ monicsDegLe (F := F) B.natDegree).filter
    (fun p ↦ B = p.1 ^ 2 + Polynomial.X * p.2 ^ 2)

@[simp, grind =]
theorem mem_sumTwoSqTPairs {F : Type*} [Field F] [Fintype F] {B : F[X]} {p : F[X] × F[X]} :
    p ∈ sumTwoSqTPairs B ↔
      p.1.Monic ∧ p.2.Monic ∧ B = p.1 ^ 2 + Polynomial.X * p.2 ^ 2 := by
  classical
  unfold sumTwoSqTPairs
  simp only [Finset.mem_filter, Finset.mem_product, mem_monicsDegLe]
  refine ⟨fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hB⟩ ↦ ⟨h1, h2, hB⟩, fun ⟨h1, h2, hB⟩ ↦ ?_⟩
  have hmax := natDegree_eq_max_of_eq_sq_add_X_mul_sq h1 h2 hB
  exact ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩, hB⟩

/-- Representation count `S_T(B) := |{(E, G) ∈ ℳ^2 : B = E^2 + X G^2}|`. -/
noncomputable def sumTwoSqT {F : Type*} [Field F] [Fintype F] (B : F[X]) : ℕ :=
  (sumTwoSqTPairs B).card

theorem sumTwoSqT_def {F : Type*} [Field F] [Fintype F] (B : F[X]) :
    sumTwoSqT B = (sumTwoSqTPairs B).card := by
  unfold sumTwoSqT
  rfl

/-- Indicator function `b_{q; T}(B)` taking value `1` if `B = E ^ 2 + X * G ^ 2` for some monic
polynomials `E, G ∈ F[X]`, and `0` otherwise. -/
noncomputable def bIndicator {F : Type*} [Field F] (B : F[X]) : ℕ := by
  classical exact if ∃ E G : F[X], E.Monic ∧ G.Monic ∧ B = E ^ 2 + Polynomial.X * G ^ 2 then 1
    else 0

theorem bIndicator_eq_one_of_exists {F : Type*} [Field F] {B : F[X]}
    (h : ∃ E G : F[X], E.Monic ∧ G.Monic ∧ B = E ^ 2 + Polynomial.X * G ^ 2) :
    bIndicator B = 1 := by
  classical
  unfold bIndicator
  exact ite_eq_left h

theorem bIndicator_eq_zero_of_not_exists {F : Type*} [Field F] {B : F[X]}
    (h : ¬ ∃ E G : F[X], E.Monic ∧ G.Monic ∧ B = E ^ 2 + Polynomial.X * G ^ 2) :
    bIndicator B = 0 := by
  classical
  unfold bIndicator
  exact ite_eq_right h

@[simp, grind =]
theorem bIndicator_eq_one_iff {F : Type*} [Field F] {B : F[X]} :
    bIndicator B = 1 ↔ ∃ E G : F[X], E.Monic ∧ G.Monic ∧ B = E ^ 2 + Polynomial.X * G ^ 2 := by
  by_cases h : ∃ E G : F[X], E.Monic ∧ G.Monic ∧ B = E ^ 2 + Polynomial.X * G ^ 2
  · rw [bIndicator_eq_one_of_exists h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [bIndicator_eq_zero_of_not_exists h]
    exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun h1 ↦ absurd h1 h⟩

@[simp, grind =]
theorem bIndicator_eq_zero_iff {F : Type*} [Field F] {B : F[X]} :
    bIndicator B = 0 ↔ ¬ ∃ E G : F[X], E.Monic ∧ G.Monic ∧ B = E ^ 2 + Polynomial.X * G ^ 2 := by
  by_cases h : ∃ E G : F[X], E.Monic ∧ G.Monic ∧ B = E ^ 2 + Polynomial.X * G ^ 2
  · rw [bIndicator_eq_one_of_exists h]
    exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun h0 ↦ absurd h h0⟩
  · rw [bIndicator_eq_zero_of_not_exists h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

theorem bIndicator_eq_ite_sumTwoSqT_pos {F : Type*} [Field F] [Fintype F] (B : F[X]) :
    bIndicator B = if 0 < sumTwoSqT B then 1 else 0 := by
  have heq : (∃ E G : F[X], E.Monic ∧ G.Monic ∧ B = E ^ 2 + Polynomial.X * G ^ 2) ↔
      0 < sumTwoSqT B := by
    rw [sumTwoSqT_def, Finset.card_pos, Finset.Nonempty]
    simp only [Prod.exists, mem_sumTwoSqTPairs]
  by_cases h : 0 < sumTwoSqT B
  · rw [ite_eq_left h, bIndicator_eq_one_of_exists (heq.mpr h)]
  · rw [ite_eq_right h, bIndicator_eq_zero_of_not_exists (mt heq.mp h)]

/-- Representation count `S_γ(B) := |{(E, G) ∈ ℳ_n × ℳ_{< n} : B = E^2 + C γ * G^2}|`. -/
noncomputable def sumTwoSqConst {F : Type*} [Field F] [Fintype F]
    (γ : F) (n : ℕ) (B : F[X]) : ℕ := by
  classical
  exact ((monicsDeg (F := F) n ×ˢ monicsDegLt (F := F) n).filter
    (fun p ↦ B = p.1 ^ 2 + Polynomial.C γ * p.2 ^ 2)).card

theorem sumTwoSqConst_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (n : ℕ) (B : F[X]) :
    sumTwoSqConst γ n B =
      ((monicsDeg (F := F) n ×ˢ monicsDegLt (F := F) n).filter
        (fun p ↦ B = p.1 ^ 2 + Polynomial.C γ * p.2 ^ 2)).card := by
  unfold sumTwoSqConst; congr

/-- Fixed-degree representation count
`S_{γ; m}(B) := |{(E, G) ∈ ℳ_n × ℳ_m : B = E^2 + C γ * G^2}|`. -/
noncomputable def sumTwoSqFixed {F : Type*} [Field F] [Fintype F]
    (γ : F) (n m : ℕ) (B : F[X]) : ℕ := by
  classical
  exact ((monicsDeg (F := F) n ×ˢ monicsDeg (F := F) m).filter
    (fun p ↦ B = p.1 ^ 2 + Polynomial.C γ * p.2 ^ 2)).card

theorem sumTwoSqFixed_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (n m : ℕ) (B : F[X]) :
    sumTwoSqFixed γ n m B =
      ((monicsDeg (F := F) n ×ˢ monicsDeg (F := F) m).filter
        (fun p ↦ B = p.1 ^ 2 + Polynomial.C γ * p.2 ^ 2)).card := by
  unfold sumTwoSqFixed; congr

/-- Partition identity `S_γ(B) = ∑_{m = 0}^{n - 1} S_{γ; m}(B)`. -/
theorem sumTwoSqConst_eq_sum_sumTwoSqFixed {F : Type*} [Field F] [Fintype F]
    (γ : F) (n : ℕ) (B : F[X]) :
    sumTwoSqConst γ n B = ∑ m ∈ Finset.range n, sumTwoSqFixed γ n m B := by
  classical
  rw [sumTwoSqConst_def]
  simp_rw [sumTwoSqFixed_def]
  have hprod : monicsDeg (F := F) n ×ˢ monicsDegLt (F := F) n =
      (Finset.range n).biUnion (fun m ↦ monicsDeg (F := F) n ×ˢ monicsDeg (F := F) m) := by
    ext ⟨E, G⟩
    simp only [Finset.mem_product, Finset.mem_biUnion, Finset.mem_range, mem_monicsDegLt,
      mem_monicsDeg]
    refine ⟨fun ⟨hE, hGm, hGd⟩ ↦ ⟨G.natDegree, hGd, hE, hGm, rfl⟩, ?_⟩
    rintro ⟨m, hm, hE, hGm, rfl⟩
    exact ⟨hE, hGm, hm⟩
  rw [hprod, Finset.filter_biUnion, Finset.card_biUnion]
  intro i _ j _ hij
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_left]
  rintro ⟨E, G⟩ h1 h2
  exact Finset.disjoint_left.mp (disjoint_monicsDeg hij) (Finset.mem_product.mp h1).2
    (Finset.mem_product.mp h2).2

/-- Whenever `E ∈ ℳ_n`, `G ∈ ℳ_m`, and `m < n`, the polynomial `E ^ 2 + C γ * G ^ 2` belongs to
`ℳ_{2 * n}` (for every `γ : F`, including `γ = 0`). -/
theorem sq_add_C_mul_sq_mem_monicsDeg {F : Type*} [Field F] [Fintype F]
    {γ : F} {n m : ℕ} {E G : F[X]}
    (hE : E ∈ monicsDeg (F := F) n) (hG : G ∈ monicsDeg (F := F) m) (hmn : m < n) :
    E ^ 2 + Polynomial.C γ * G ^ 2 ∈ monicsDeg (F := F) (2 * n) := by
  obtain ⟨hEm, hEd⟩ := mem_monicsDeg.mp hE
  obtain ⟨hGm, hGd⟩ := mem_monicsDeg.mp hG
  have hE2m : (E ^ 2).Monic := hEm.pow 2
  have hE2d : (E ^ 2).natDegree = 2 * n := by rw [hEm.natDegree_pow, hEd]
  have hlt : (Polynomial.C γ * G ^ 2).degree < (E ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hE2m.ne_zero, hE2d]
    have hCGle : (Polynomial.C γ * G ^ 2).degree ≤ ((2 * m : ℕ) : WithBot ℕ) := by
      calc (Polynomial.C γ * G ^ 2).degree
          ≤ (Polynomial.C γ).degree + (G ^ 2).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + ((2 * m : ℕ) : WithBot ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_eq_natDegree (hGm.pow 2).ne_zero, hGm.natDegree_pow, hGd]
        _ = ((2 * m : ℕ) : WithBot ℕ) := zero_add _
    have h2mn : 2 * m < 2 * n := by omega
    exact lt_of_le_of_lt hCGle (WithBot.coe_lt_coe.mpr h2mn)
  refine mem_monicsDeg.mpr ⟨hE2m.add_of_left hlt, ?_⟩
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt), hE2d]

/-- For `m < n`, `S_{γ; m}(B) = 0` whenever `B ∉ ℳ_{2 * n}`. -/
theorem sumTwoSqFixed_eq_zero_of_notMem_monicsDeg {F : Type*} [Field F] [Fintype F]
    {γ : F} {n m : ℕ} {B : F[X]} (hmn : m < n) (hB : B ∉ monicsDeg (F := F) (2 * n)) :
    sumTwoSqFixed γ n m B = 0 := by
  classical
  rw [sumTwoSqFixed_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨E, G⟩ hp rfl
  exact hB (sq_add_C_mul_sq_mem_monicsDeg (Finset.mem_product.mp hp).1
    (Finset.mem_product.mp hp).2 hmn)

/-- Summing `S_{γ; m}(B)` over all `B ∈ ℳ_{2 * n}` gives `q ^ (n + m)` when `m < n`. -/
theorem sum_monicsDeg_sumTwoSqFixed {F : Type*} [Field F] [Fintype F]
    {γ : F} {n m : ℕ} (hmn : m < n) :
    ∑ B ∈ monicsDeg (F := F) (2 * n), sumTwoSqFixed γ n m B =
      Fintype.card F ^ (n + m) := by
  classical
  simp_rw [sumTwoSqFixed_def]
  rw [← Finset.card_biUnion]
  · have hbij : (monicsDeg (F := F) (2 * n)).biUnion (fun B ↦
        (monicsDeg (F := F) n ×ˢ monicsDeg (F := F) m).filter
          (fun p ↦ B = p.1 ^ 2 + Polynomial.C γ * p.2 ^ 2)) =
        monicsDeg (F := F) n ×ˢ monicsDeg (F := F) m := by
      ext ⟨E, G⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun ⟨hE, hG⟩ ↦
        ⟨E ^ 2 + Polynomial.C γ * G ^ 2, sq_add_C_mul_sq_mem_monicsDeg hE hG hmn, ⟨hE, hG⟩, rfl⟩⟩
    rw [hbij, Finset.card_product, card_monicsDeg, card_monicsDeg, ← pow_add]
  · intro B₁ _ B₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨E, G⟩ h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.trans h2.2.symm)

/-- Double sum of `S_{γ; m}(B)` over `A ∈ ℳ_{2 * n}` and `B ∈ I(A; h)` for `m < n` and
`h ≤ 2 * n`. -/
theorem sum_monicsDeg_sum_polyInterval_sumTwoSqFixed {F : Type*} [Field F] [Fintype F]
    {γ : F} {n m h : ℕ} (hmn : m < n) (hh : h ≤ 2 * n) :
    ∑ A ∈ monicsDeg (F := F) (2 * n), ∑ B ∈ polyInterval A h, sumTwoSqFixed γ n m B =
      Fintype.card F ^ (n + m + h) := by
  classical
  have hrestrict : ∀ A ∈ monicsDeg (F := F) (2 * n),
      ∑ B ∈ polyInterval A h, sumTwoSqFixed γ n m B =
        ∑ B ∈ monicsDeg (F := F) (2 * n),
          if B ∈ polyInterval A h then sumTwoSqFixed γ n m B else 0 := by
    intro A hA
    rw [← Finset.sum_filter]
    have hsub : (monicsDeg (F := F) (2 * n)).filter (fun B ↦ B ∈ polyInterval A h) =
        polyInterval A h := by
      ext B
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, hBA⟩ ↦ hBA,
        fun hBA ↦ ⟨((mem_polyInterval_of_mem_monicsDeg_iff hA hh).mp hBA).1, hBA⟩⟩
    rw [hsub]
  rw [Finset.sum_congr rfl hrestrict, Finset.sum_comm]
  have dinner : ∀ B ∈ monicsDeg (F := F) (2 * n),
      (∑ A ∈ monicsDeg (F := F) (2 * n),
        if B ∈ polyInterval A h then sumTwoSqFixed γ n m B else 0) =
      Fintype.card F ^ h * sumTwoSqFixed γ n m B := by
    intro B hB
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_monicsDeg_mem_polyInterval hB hh,
      smul_eq_mul]
  rw [Finset.sum_congr rfl dinner, ← Finset.mul_sum, sum_monicsDeg_sumTwoSqFixed hmn]
  rw [← pow_add]
  ring_nf

end SumOfTwoSquares

/-! ### 3. Interval Mean, Interval Variance, and Ambient Reduction -/

section MeanAndVariance

/-- Mean of `S_{γ; m}` over short intervals `I(A; h)` centered at `A ∈ ℳ_{2 * n}`:
`Mean_{2n, h}(S_{γ; m}) := q^{-2n} ∑_{A ∈ ℳ_{2n}} ∑_{B ∈ I(A; h)} S_{γ; m}(B)`. -/
noncomputable def intervalMean {F : Type*} [Field F] [Fintype F] (γ : F) (n m h : ℕ) : ℝ :=
  ((Fintype.card F : ℝ) ^ (2 * n))⁻¹ *
    ∑ A ∈ monicsDeg (F := F) (2 * n), ∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)

theorem intervalMean_def {F : Type*} [Field F] [Fintype F] (γ : F) (n m h : ℕ) :
    intervalMean γ n m h =
      ((Fintype.card F : ℝ) ^ (2 * n))⁻¹ *
        ∑ A ∈ monicsDeg (F := F) (2 * n), ∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ) := by
  unfold intervalMean
  rfl

/-- Exact evaluation `Mean_{2n, h}(S_{γ; m}) = q ^ (m + h - n)` (as a `ℤ`-power in `ℝ`) for
`m < n` and `h ≤ 2 * n`. -/
theorem intervalMean_eq {F : Type*} [Field F] [Fintype F] {γ : F} {n m h : ℕ}
    (hmn : m < n) (hh : h ≤ 2 * n) :
    intervalMean γ n m h = (Fintype.card F : ℝ) ^ ((m + h : ℤ) - n) := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [intervalMean_def]
  have hsum : (∑ A ∈ monicsDeg (F := F) (2 * n),
      ∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) =
      (Fintype.card F : ℝ) ^ (n + m + h) := by
    exact_mod_cast sum_monicsDeg_sum_polyInterval_sumTwoSqFixed (γ := γ) hmn hh
  rw [hsum, ← zpow_natCast (Fintype.card F : ℝ) (2 * n), ← zpow_neg,
    ← zpow_natCast (Fintype.card F : ℝ) (n + m + h), ← zpow_add₀ hq0]
  congr 1
  omega

/-- Quotient form `Mean_{2n, h}(S_{γ; m}) = q ^ (m + h) / q ^ n` for `m < n` and `h ≤ 2 * n`. -/
theorem intervalMean_eq_div {F : Type*} [Field F] [Fintype F] {γ : F} {n m h : ℕ}
    (hmn : m < n) (hh : h ≤ 2 * n) :
    intervalMean γ n m h = (Fintype.card F : ℝ) ^ (m + h) / (Fintype.card F : ℝ) ^ n := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [intervalMean_eq hmn hh, zpow_sub₀ hq0]
  norm_cast

/-- Variance of `S_{γ; m}` over short intervals `I(A; h)` centered at `A ∈ ℳ_{2 * n}`:
`Var_{2n, h}(S_{γ; m}) := q^{-2n} ∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B) - Mean)^2`. -/
noncomputable def intervalVariance {F : Type*} [Field F] [Fintype F] (γ : F) (n m h : ℕ) : ℝ :=
  ((Fintype.card F : ℝ) ^ (2 * n))⁻¹ *
    ∑ A ∈ monicsDeg (F := F) (2 * n),
      ((∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) - intervalMean γ n m h) ^ 2

theorem intervalVariance_def {F : Type*} [Field F] [Fintype F] (γ : F) (n m h : ℕ) :
    intervalVariance γ n m h =
      ((Fintype.card F : ℝ) ^ (2 * n))⁻¹ *
        ∑ A ∈ monicsDeg (F := F) (2 * n),
          ((∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) - intervalMean γ n m h) ^ 2 := by
  unfold intervalVariance
  rfl

/-- Centered second-moment identity for `Var_{2n, h}(S_{γ; m})`:
`Var_{2n, h}(S_{γ; m}) = q^{-2n} ∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B))^2 - q^{2(m + h - n)}`
when `m < n` and `h ≤ 2 * n`. -/
theorem intervalVariance_eq_sub_sq {F : Type*} [Field F] [Fintype F] {γ : F} {n m h : ℕ}
    (hmn : m < n) (hh : h ≤ 2 * n) :
    intervalVariance γ n m h =
      ((Fintype.card F : ℝ) ^ (2 * n))⁻¹ *
        (∑ A ∈ monicsDeg (F := F) (2 * n),
          (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) -
        (Fintype.card F : ℝ) ^ (2 * ((m + h : ℤ) - n)) := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq2n : ((Fintype.card F : ℝ) ^ (2 * n)) ≠ 0 := pow_ne_zero _ hq0
  set μ : ℝ := intervalMean γ n m h
  have hsum_X : ∑ A ∈ monicsDeg (F := F) (2 * n),
      ∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ) =
      (Fintype.card F : ℝ) ^ (2 * n) * μ := by
    dsimp [μ]
    rw [intervalMean_def, ← mul_assoc, mul_inv_cancel₀ hq2n, one_mul]
  have hexpand : ∑ A ∈ monicsDeg (F := F) (2 * n),
      ((∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) - μ) ^ 2 =
      (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) -
      (Fintype.card F : ℝ) ^ (2 * n) * μ ^ 2 := by
    have hpt : ∀ A : F[X],
        ((∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) - μ) ^ 2 =
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2 -
          2 * μ * (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) + μ ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, card_monicsDeg, nsmul_eq_mul, Nat.cast_pow, hsum_X]
    ring
  rw [intervalVariance_def]
  change ((Fintype.card F : ℝ) ^ (2 * n))⁻¹ *
      (∑ A ∈ monicsDeg (F := F) (2 * n),
        ((∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) - μ) ^ 2) = _
  rw [hexpand, mul_sub, inv_mul_cancel_left₀ hq2n]
  congr 1
  dsimp [μ]
  rw [intervalMean_eq hmn hh, sq, ← zpow_add₀ hq0]
  congr 1
  ring

/-- Quotient form of the second-moment formula for `Var_{2n, h}(S_{γ; m})`. -/
theorem intervalVariance_eq_sub_div {F : Type*} [Field F] [Fintype F] {γ : F} {n m h : ℕ}
    (hmn : m < n) (hh : h ≤ 2 * n) :
    intervalVariance γ n m h =
      ((Fintype.card F : ℝ) ^ (2 * n))⁻¹ *
        (∑ A ∈ monicsDeg (F := F) (2 * n),
          (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) -
        (Fintype.card F : ℝ) ^ (2 * (m + h)) / (Fintype.card F : ℝ) ^ (2 * n) := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [intervalVariance_eq_sub_sq hmn hh]
  congr 1
  rw [show (2 * ((m + h : ℤ) - n) : ℤ) = (2 * (m + h) : ℕ) - (2 * n : ℕ) by omega,
    zpow_sub₀ hq0]
  norm_cast

/-- Short-interval ambient reduction (in `ℕ`): for `m < n` and `h ≤ 2 * n`, replacing
`A ∈ ℳ_{2 * n}` and `B ∈ I(A; h)` by `A ∈ 𝒜_{≤ 2 * n}` and `{B ∈ 𝒜_{≤ 2 * n} : deg(B - A) < h}`
leaves the second-moment sum unchanged because `S_{γ; m}(B) ≠ 0` forces `B ∈ ℳ_{2 * n}` and
`deg(B - A) < h` with `h ≤ 2 * n` then forces `A ∈ ℳ_{2 * n}` (including at `h = 2 * n`). -/
theorem sum_monicsDeg_sq_eq_sum_polysDegLe_sq {F : Type*} [Field F] [Fintype F]
    {γ : F} {n m h : ℕ} (hmn : m < n) (hh : h ≤ 2 * n) :
    ∑ A ∈ monicsDeg (F := F) (2 * n),
      (∑ B ∈ polyInterval A h, sumTwoSqFixed γ n m B) ^ 2 =
    ∑ A ∈ polysDegLe (F := F) (2 * n),
      (∑ B ∈ (polysDegLe (F := F) (2 * n)).filter (fun B ↦ (B - A).degree < h),
        sumTwoSqFixed γ n m B) ^ 2 := by
  classical
  symm
  rw [← Finset.sum_subset (monicsDeg_subset_polysDegLe (F := F) (2 * n))]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    congr 1
    have hfilt : (polysDegLe (F := F) (2 * n)).filter (fun B ↦ (B - A).degree < h) =
        polyInterval A h := by
      ext B
      simp only [Finset.mem_filter, mem_polyInterval]
      refine ⟨fun ⟨_, hdeg⟩ ↦ hdeg, fun hdeg ↦ ⟨?_, hdeg⟩⟩
      exact monicsDeg_subset_polysDegLe (2 * n)
        (((mem_polyInterval_of_mem_monicsDeg_iff hA hh).mp (mem_polyInterval.mpr hdeg)).1)
    rw [hfilt]
  · intro A _ hAnot
    have hzero : ∑ B ∈ (polysDegLe (F := F) (2 * n)).filter (fun B ↦ (B - A).degree < h),
        sumTwoSqFixed γ n m B = 0 := by
      refine Finset.sum_eq_zero fun B hB ↦ ?_
      rw [Finset.mem_filter] at hB
      by_cases hBm : B ∈ monicsDeg (F := F) (2 * n)
      · exact False.elim (hAnot (mem_monicsDeg_of_degree_sub_lt hBm hh hB.2))
      · exact sumTwoSqFixed_eq_zero_of_notMem_monicsDeg hmn hBm
    rw [hzero, zero_pow (by omega)]

/-- Real-cast version of `sum_monicsDeg_sq_eq_sum_polysDegLe_sq`. -/
theorem sum_monicsDeg_sq_eq_sum_polysDegLe_sq_real {F : Type*} [Field F] [Fintype F]
    {γ : F} {n m h : ℕ} (hmn : m < n) (hh : h ≤ 2 * n) :
    ∑ A ∈ monicsDeg (F := F) (2 * n),
      (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2 =
    ∑ A ∈ polysDegLe (F := F) (2 * n),
      (∑ B ∈ (polysDegLe (F := F) (2 * n)).filter (fun B ↦ (B - A).degree < h),
        (sumTwoSqFixed γ n m B : ℝ)) ^ 2 := by
  exact_mod_cast sum_monicsDeg_sq_eq_sum_polysDegLe_sq (γ := γ) hmn hh

end MeanAndVariance

/-! ### 4. Additive Character Orthogonality and Zero-Prefix Sequences -/

section AddCharAndZeroPrefix

/-- Every finite field `F` admits a nontrivial complex-valued additive character `ψ : AddChar F ℂ`
(`ψ ≠ 1`), constructed via the trace map to its prime field `ZMod (ringChar F)`. -/
theorem exists_nontrivial_addChar (F : Type*) [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  let p : ℕ := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hchar : CharP F p := ringChar.of_eq rfl
  have hne0 : NeZero p := ⟨hp.out.ne_zero⟩
  exact ⟨FiniteField.traceAddChar p F, FiniteField.traceAddChar_ne_one p F⟩

/-- Unnormalized character sum `∑ α : F, ψ (α * b)` vanishes for `b ≠ 0` when `ψ ≠ 1`. -/
theorem sum_addChar_mul_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    ∑ α : F, ψ (α * b) = 0 := by
  classical
  rw [AddChar.sum_mulShift b (AddChar.IsPrimitive.of_ne_one hψ), ite_eq_right hb, Nat.cast_zero]

/-- Normalized character sum `(Fintype.card F)⁻¹ * ∑ α : F, ψ (α * b) = 0` for `b ≠ 0` when
`ψ ≠ 1`, requiring no `DecidableEq` instance. -/
theorem addChar_orthogonality_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    ((Fintype.card F : ℂ))⁻¹ * ∑ α : F, ψ (α * b) = 0 := by
  rw [sum_addChar_mul_of_ne_zero hψ hb, mul_zero]

/-- Orthogonality relation for any nontrivial additive character `ψ : AddChar F ℂ` on a finite
field `F`: `(Fintype.card F)⁻¹ * ∑ α : F, ψ (α * b) = 1` if `b = 0` and `0` if `b ≠ 0`. -/
theorem addChar_orthogonality {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (b : F) :
    ((Fintype.card F : ℂ))⁻¹ * ∑ α : F, ψ (α * b) = if b = 0 then 1 else 0 := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [ite_eq_right hb, addChar_orthogonality_of_ne_zero hψ hb]

/-- Unnormalized character sum `∑ α : F, ψ (α * b)` for nontrivial `ψ : AddChar F ℂ`. -/
theorem sum_addChar_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (b : F) :
    ∑ α : F, ψ (α * b) = if b = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [ite_eq_right hb, sum_addChar_mul_of_ne_zero hψ hb]

/-- Coefficient-by-coefficient additive-character indicator expansion on `𝒜_{≤ k}`: for
`C, B ∈ 𝒜_{≤ k}` and a nontrivial character `ψ : AddChar F ℂ`,
`q^{-(k + 1)} ∑_{α : Fin (k + 1) → F} ∏_{i ≤ k} ψ (α_i (C_i - B_i))` equals `1` if `C = B` and
`0` otherwise. -/
theorem poly_eq_indicator_of_addChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {k : ℕ} {C B : F[X]}
    (hC : C ∈ polysDegLe (F := F) k) (hB : B ∈ polysDegLe (F := F) k) :
    ((Fintype.card F : ℂ) ^ (k + 1))⁻¹ *
      (∑ α : Fin (k + 1) → F, ∏ i : Fin (k + 1), ψ (α i * (C.coeff i - B.coeff i))) =
      if C = B then 1 else 0 := by
  have hfact : (∑ α : Fin (k + 1) → F, ∏ i : Fin (k + 1), ψ (α i * (C.coeff i - B.coeff i))) =
      ∏ i : Fin (k + 1), ∑ a : F, ψ (a * (C.coeff i - B.coeff i)) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i : Fin (k + 1)) (a : F) ↦ ψ (a * (C.coeff i - B.coeff i)))).symm
  have hconst : ((Fintype.card F : ℂ) ^ (k + 1))⁻¹ =
      ∏ _i : Fin (k + 1), ((Fintype.card F : ℂ))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hfact, hconst, ← Finset.prod_mul_distrib]
  simp_rw [addChar_orthogonality hψ, sub_eq_zero]
  split_ifs with hCB
  · subst hCB
    simp
  · have hex : ∃ i : Fin (k + 1), C.coeff i ≠ B.coeff i := by
      by_contra! hall
      apply hCB
      ext m
      rcases lt_or_ge m (k + 1) with hm | hm
      · exact hall ⟨m, hm⟩
      · have hCm := Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (mem_polysDegLe_iff_natDegree_le.mp hC) hm)
        have hBm := Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (mem_polysDegLe_iff_natDegree_le.mp hB) hm)
        rw [hCm, hBm]
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Off-diagonal (`C ≠ B`) vanishing of the additive-character polynomial indicator expansion on
`𝒜_{≤ k}`, requiring no `DecidableEq` instance. -/
theorem poly_eq_indicator_of_addChar_of_ne {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {k : ℕ} {C B : F[X]}
    (hC : C ∈ polysDegLe (F := F) k) (hB : B ∈ polysDegLe (F := F) k) (hCB : C ≠ B) :
    ((Fintype.card F : ℂ) ^ (k + 1))⁻¹ *
      (∑ α : Fin (k + 1) → F, ∏ i : Fin (k + 1), ψ (α i * (C.coeff i - B.coeff i))) = 0 := by
  classical
  simpa [hCB] using poly_eq_indicator_of_addChar hψ hC hB

/-- Zero-prefix sequence set `𝓛_k^h := {α ∈ F^{k + 1} : α_0 = ... = α_{h - 1} = 0}`. -/
noncomputable def zeroPrefixSeqFinset (F : Type*) [Zero F] [Fintype F] (k h : ℕ) :
    Finset (Fin (k + 1) → F) := by
  classical
  exact (Finset.univ : Finset (Fin (k + 1) → F)).filter
    (fun α ↦ ∀ i : Fin (k + 1), (i : ℕ) < h → α i = 0)

@[simp, grind =]
theorem mem_zeroPrefixSeqFinset {F : Type*} [Zero F] [Fintype F] {k h : ℕ}
    {α : Fin (k + 1) → F} :
    α ∈ zeroPrefixSeqFinset F k h ↔ ∀ i : Fin (k + 1), (i : ℕ) < h → α i = 0 := by
  classical
  unfold zeroPrefixSeqFinset
  simp

theorem zero_mem_zeroPrefixSeqFinset (F : Type*) [Zero F] [Fintype F] (k h : ℕ) :
    (0 : Fin (k + 1) → F) ∈ zeroPrefixSeqFinset F k h := by
  simp

theorem neg_mem_zeroPrefixSeqFinset {F : Type*} [AddGroup F] [Fintype F] {k h : ℕ}
    {α : Fin (k + 1) → F} (hα : α ∈ zeroPrefixSeqFinset F k h) :
    -α ∈ zeroPrefixSeqFinset F k h := by
  rw [mem_zeroPrefixSeqFinset] at hα ⊢
  intro i hi
  simp [hα i hi]

theorem neg_mem_zeroPrefixSeqFinset_iff {F : Type*} [AddGroup F] [Fintype F] {k h : ℕ}
    {α : Fin (k + 1) → F} :
    -α ∈ zeroPrefixSeqFinset F k h ↔ α ∈ zeroPrefixSeqFinset F k h :=
  ⟨fun h ↦ neg_neg α ▸ neg_mem_zeroPrefixSeqFinset h, neg_mem_zeroPrefixSeqFinset⟩

@[simp]
theorem zeroPrefixSeqFinset_zero (F : Type*) [Zero F] [Fintype F] (k : ℕ) :
    zeroPrefixSeqFinset F k 0 = Finset.univ := by
  ext α
  simp

theorem zeroPrefixSeqFinset_anti {F : Type*} [Zero F] [Fintype F] {k h h' : ℕ} (hh : h ≤ h') :
    zeroPrefixSeqFinset F k h' ⊆ zeroPrefixSeqFinset F k h := by
  intro α hα
  rw [mem_zeroPrefixSeqFinset] at hα ⊢
  exact fun i hi ↦ hα i (lt_of_lt_of_le hi hh)

/-- Equivalence between `zeroPrefixSeqFinset F k h` and `Fin (k + 1 - h) → F` when `h ≤ k + 1`,
reading off coordinates `(α_h, ..., α_k)`. -/
noncomputable def zeroPrefixSeqEquiv (F : Type*) [Zero F] [Fintype F] {k h : ℕ}
    (hh : h ≤ k + 1) :
    {α : Fin (k + 1) → F // α ∈ zeroPrefixSeqFinset F k h} ≃ (Fin (k + 1 - h) → F) where
  toFun α := fun j ↦ α.1 ⟨h + j.1, by omega⟩
  invFun v := ⟨fun i ↦ if hi : (i : ℕ) < h then 0 else v ⟨(i : ℕ) - h, by omega⟩, by
    rw [mem_zeroPrefixSeqFinset]
    intro i hi
    simp [hi]⟩
  left_inv α := Subtype.ext <| by
    ext i
    dsimp only
    split_ifs with hi
    · exact (mem_zeroPrefixSeqFinset.mp α.2 i hi).symm
    · exact congrArg α.1 (Fin.ext (by dsimp only; omega))
  right_inv v := by
    ext j
    dsimp only
    split_ifs with hi
    · omega
    · exact congrArg v (Fin.ext (by dsimp only; omega))

/-- Exact cardinality `|𝓛_k^h| = q ^ (k + 1 - h)` for all `h : ℕ` (since `ℕ` subtraction
gives `k + 1 - h = 0` and `q ^ 0 = 1` when `k + 1 ≤ h`, matching the singleton `{0}`). -/
@[simp, grind =]
theorem card_zeroPrefixSeqFinset (F : Type*) [Zero F] [Fintype F] (k h : ℕ) :
    (zeroPrefixSeqFinset F k h).card = Fintype.card F ^ (k + 1 - h) := by
  rcases le_or_gt h (k + 1) with hh | hh
  · rw [← Fintype.card_coe, Fintype.card_congr (zeroPrefixSeqEquiv F hh), Fintype.card_fun,
      Fintype.card_fin]
  · have hsingle : zeroPrefixSeqFinset F k h = {0} := by
      ext α
      simp only [mem_zeroPrefixSeqFinset, Finset.mem_singleton]
      refine ⟨fun hα ↦ funext fun i ↦ hα i (lt_trans i.isLt hh), ?_⟩
      rintro rfl _ _
      rfl
    have hsub : k + 1 - h = 0 := by omega
    rw [hsingle, Finset.card_singleton, hsub, pow_zero]

end AddCharAndZeroPrefix

end Papers.arxiv_2204_04459
