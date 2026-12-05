module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Hickman, James Wright, "A
   non-archimedean variant of Littlewood--Paley theory for curves", arXiv:2203.13644v1,
   https://arxiv.org/abs/2203.13644v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Phong–Stein–Sturm Sublevel Sets and Radius Cluster Bounds

This module formalizes the split monic polynomial Vieta expansion, the Phong–Stein–Sturm
root-cluster radii `pssRadius`, their coarse-scale, dilation, and self-referential cluster
identities, and the polynomial sublevel set decompositions from Section 3 and Appendix A.1 of
Hickman–Wright (`arXiv:2203.13644`).

## Main declarations

- `Papers.«arxiv-2203.13644».splitMonicPoly`, `Papers.«arxiv-2203.13644».coeff_splitMonicPoly`,
  `Papers.«arxiv-2203.13644».splitMonicPoly_eq_sum_esymm`: split monic polynomial
  `∏ j, (X - C (ξ j))` and its expansion in elementary symmetric polynomials.
- `Papers.«arxiv-2203.13644».pssValidClusters`, `Papers.«arxiv-2203.13644».pssRadius`,
  `Papers.«arxiv-2203.13644».pssSelfCluster`, `Papers.«arxiv-2203.13644».pssCluster`:
  Phong–Stein–Sturm root clusters (with multiplicity) and radii.
- `Papers.«arxiv-2203.13644».pssRadius_le_rpow_inv`,
  `Papers.«arxiv-2203.13644».rpow_inv_mul_pssRadius_le`,
  `Papers.«arxiv-2203.13644».pssRadius_mul_le`: coarse `ε ^ (1 / n)` and `lam`-dilation bounds.
- `Papers.«arxiv-2203.13644».pssRadius_le_selfCluster_term`,
  `Papers.«arxiv-2203.13644».selfCluster_term_le_mul_pssRadius`,
  `Papers.«arxiv-2203.13644».pssRadius_eq_pssCluster_term`: `lam`-self-referential bounds and exact
  self-referential formula.
- `Papers.«arxiv-2203.13644».splitMonicPoly_sublevel_eq_iUnion_closedBall`,
  `Papers.«arxiv-2203.13644».splitMonicPoly_unitSublevel_eq_iUnion`: exact ultrametric
  Phong–Stein–Sturm sublevel set decomposition.
- `Papers.«arxiv-2203.13644».iUnion_closedBall_pssRadius_subset_sublevel`,
  `Papers.«arxiv-2203.13644».sublevel_subset_iUnion_closedBall_pssRadius`: Kowalski–Wright two-sided
  sublevel set inclusions over arbitrary normed fields.

## Source correspondence

- `\eqref{eq: poly}`, `\eqref{eq: main prop 2 1}`: `splitMonicPoly`, `coeff_splitMonicPoly`,
  `splitMonicPoly_eq_sum_esymm`, `eval_splitMonicPoly_eq_sum_esymm`.
- `\eqref{eq: PSS radii}`: `pssValidClusters`, `pssRadius`.
- `\label{lem: PSS}`: `splitMonicPoly_unitSublevel_eq_iUnion`,
  `splitMonicPoly_sublevel_eq_iUnion_closedBall`.
- `\label{rmk: coarse scale}`: `pssRadius_le_rpow_inv`, `pssRadius_le_one`.
- `\label{self-ref lem}`: `pssCluster`, `pssRadius_eq_pssCluster_term`,
  `pssRadius_pow_mul_prod_eq`.
- Appendix `\label{appendix}` (Kowalski–Wright sublevel inclusions, radius dilation,
  `lam`-self-referential bounds): `iUnion_closedBall_pssRadius_subset_sublevel`,
  `sublevel_subset_iUnion_closedBall_pssRadius`, `rpow_inv_mul_pssRadius_le`, `pssRadius_mul_le`,
  `pssSelfCluster`, `pssRadius_le_selfCluster_term`, `selfCluster_term_le_mul_pssRadius`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13644

noncomputable section

open scoped Polynomial
open Polynomial

/-! ### 1. Split monic polynomial and Vieta symmetric expansion -/

section SplitMonicPoly

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The split monic polynomial `∏ j : Fin n, (X - C (ξ j))` associated to an `n`-tuple of roots
`ξ : Fin n → K`. -/
def splitMonicPoly (ξ : Fin n → K) : K[X] :=
  ∏ j : Fin n, (X - C (ξ j))

/-- Unfolding identity for `splitMonicPoly`. -/
theorem splitMonicPoly_def (ξ : Fin n → K) :
    splitMonicPoly ξ = ∏ j : Fin n, (X - C (ξ j)) := rfl

@[simp, grind =]
theorem eval_splitMonicPoly (ξ : Fin n → K) (z : K) :
    (splitMonicPoly ξ).eval z = ∏ j : Fin n, (z - ξ j) := by
  simp [splitMonicPoly, eval_prod]

@[simp, grind =]
theorem aeval_splitMonicPoly {A : Type*} [CommRing A] [Algebra K A] (ξ : Fin n → K) (z : A) :
    aeval z (splitMonicPoly ξ) = ∏ j : Fin n, (z - algebraMap K A (ξ j)) := by
  simp [splitMonicPoly, map_prod]

@[simp, grind =]
theorem map_splitMonicPoly {L : Type*} [CommRing L] (f : K →+* L) (ξ : Fin n → K) :
    (splitMonicPoly ξ).map f = splitMonicPoly (f ∘ ξ) := by
  simp [splitMonicPoly, Polynomial.map_prod]

/-- For any root tuple `ξ : Fin n → K`, `splitMonicPoly ξ` is monic. -/
theorem monic_splitMonicPoly (ξ : Fin n → K) : (splitMonicPoly ξ).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (ξ j)

/-- The `natDegree` of `splitMonicPoly ξ` is at most `n`. -/
theorem natDegree_splitMonicPoly_le (ξ : Fin n → K) : (splitMonicPoly ξ).natDegree ≤ n :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul Finset.univ (fun j : Fin n ↦ (X - C (ξ j)).natDegree) 1
      fun j _ ↦ natDegree_X_sub_C_le (ξ j)).trans_eq (by simp)

/-- Over a nontrivial commutative ring, `splitMonicPoly ξ` has degree `n`. -/
@[simp, grind =]
theorem natDegree_splitMonicPoly [Nontrivial K] (ξ : Fin n → K) :
    (splitMonicPoly ξ).natDegree = n := by
  rw [splitMonicPoly, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (ξ j)]
  simp

/-- Vieta coefficient formula for `splitMonicPoly ξ`: for `k ≤ n`, the `X ^ k`-coefficient is
`(-1) ^ (n - k)` times the `(n - k)`-th elementary symmetric polynomial evaluated at `ξ`. -/
theorem coeff_splitMonicPoly (ξ : Fin n → K) {k : ℕ} (hk : k ≤ n) :
    (splitMonicPoly ξ).coeff k =
      (-1 : K) ^ (n - k) * MvPolynomial.aeval ξ (MvPolynomial.esymm (Fin n) K (n - k)) := by
  let s : Multiset K := Finset.univ.val.map ξ
  have hcard : s.card = n := by simp [s]
  have hprod : splitMonicPoly ξ = (s.map fun t ↦ X - C t).prod := by
    simp [splitMonicPoly, s, Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hprod, Multiset.prod_X_sub_C_coeff s (hcard.symm ▸ hk), hcard,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- Coefficients of `splitMonicPoly ξ` strictly above degree `n` vanish. -/
theorem coeff_splitMonicPoly_of_lt (ξ : Fin n → K) {k : ℕ} (hk : n < k) :
    (splitMonicPoly ξ).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_splitMonicPoly_le ξ).trans_lt hk)

/-- Expansion of `splitMonicPoly ξ` in elementary symmetric polynomials:
`∏ j, (X - C (ξ j)) = ∑ j ∈ range (n + 1), C ((-1) ^ (n - j) * e_{n - j}(ξ)) * X ^ j`. -/
theorem splitMonicPoly_eq_sum_esymm (ξ : Fin n → K) :
    splitMonicPoly ξ =
      ∑ j ∈ Finset.range (n + 1),
        C ((-1 : K) ^ (n - j) * MvPolynomial.aeval ξ (MvPolynomial.esymm (Fin n) K (n - j))) *
          X ^ j := by
  ext k
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ n
  · simp [hk, coeff_splitMonicPoly ξ hk]
  · simp [hk, coeff_splitMonicPoly_of_lt ξ (Nat.lt_of_not_ge hk)]

/-- Pointwise evaluation of `splitMonicPoly ξ` as a linear combination of powers `z ^ j` weighted
by signed elementary symmetric polynomials. -/
theorem eval_splitMonicPoly_eq_sum_esymm (ξ : Fin n → K) (z : K) :
    (splitMonicPoly ξ).eval z =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ (n - j) * MvPolynomial.aeval ξ (MvPolynomial.esymm (Fin n) K (n - j)) *
          z ^ j := by
  rw [splitMonicPoly_eq_sum_esymm, ← coe_evalRingHom, map_sum]
  simp

end SplitMonicPoly

/-! ### 2. Phong–Stein–Sturm radii, scaling, and self-referential cluster bounds -/

section PssClusters

variable {K : Type*} {n : ℕ}

/-- Valid root index clusters around `j` for a root tuple `ξ : Fin n → K`, consisting of all
subsets `C ⊆ Finset.univ` containing `j` and every index `i` with `ξ i = ξ j` so that the
exterior product `∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖` is strictly positive. -/
def pssValidClusters (ξ : Fin n → K) (j : Fin n) : Finset (Finset (Fin n)) :=
  @Finset.filter _ (fun C : Finset (Fin n) ↦ j ∈ C ∧ ∀ i, i ∉ C → ξ i ≠ ξ j)
    (fun _ ↦ Classical.propDecidable _) Finset.univ.powerset

/-- Unfolding identity for `pssValidClusters`. -/
theorem pssValidClusters_def (ξ : Fin n → K) (j : Fin n) :
    pssValidClusters ξ j =
      @Finset.filter _ (fun C : Finset (Fin n) ↦ j ∈ C ∧ ∀ i, i ∉ C → ξ i ≠ ξ j)
        (fun _ ↦ Classical.propDecidable _) Finset.univ.powerset := rfl

@[simp, grind =]
theorem mem_pssValidClusters {ξ : Fin n → K} {j : Fin n} {C : Finset (Fin n)} :
    C ∈ pssValidClusters ξ j ↔ j ∈ C ∧ ∀ i, i ∉ C → ξ i ≠ ξ j := by
  simp [pssValidClusters]

/-- The full index set `Finset.univ` is always a valid root cluster around `j`. -/
theorem univ_mem_pssValidClusters (ξ : Fin n → K) (j : Fin n) :
    Finset.univ ∈ pssValidClusters ξ j := by
  simp

/-- The collection `pssValidClusters ξ j` is nonempty for every `j : Fin n`. -/
theorem pssValidClusters_nonempty (ξ : Fin n → K) (j : Fin n) :
    (pssValidClusters ξ j).Nonempty :=
  ⟨Finset.univ, univ_mem_pssValidClusters ξ j⟩

/-- Every valid root cluster `C ∈ pssValidClusters ξ j` has positive cardinality. -/
theorem card_pos_of_mem_pssValidClusters {ξ : Fin n → K} {j : Fin n} {C : Finset (Fin n)}
    (hC : C ∈ pssValidClusters ξ j) : 0 < C.card :=
  Finset.card_pos.mpr ⟨j, (mem_pssValidClusters.mp hC).1⟩

end PssClusters

section PssRadii

private lemma rpow_inv_natCast_pow {b : ℝ} (hb : 0 ≤ b) {k : ℕ} (hk : 0 < k) :
    (b ^ ((k : ℝ)⁻¹)) ^ k = b := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, inv_mul_cancel₀ hk0, Real.rpow_one]

private lemma pow_rpow_inv_natCast {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 0 < k) :
    (a ^ k) ^ ((k : ℝ)⁻¹) = a := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_inv_cancel₀ hk0, Real.rpow_one]

private lemma rpow_inv_natCast_le_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 0 < k) :
    b ^ ((k : ℝ)⁻¹) ≤ a ↔ b ≤ a ^ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [rpow_inv_natCast_pow hb hk] using pow_le_pow_left₀ (Real.rpow_nonneg hb _) h k
  · simpa [pow_rpow_inv_natCast ha hk] using
      Real.rpow_le_rpow hb h (inv_nonneg.mpr (Nat.cast_nonneg k))

private lemma le_rpow_inv_natCast_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 0 < k) :
    a ≤ b ^ ((k : ℝ)⁻¹) ↔ a ^ k ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [rpow_inv_natCast_pow hb hk] using pow_le_pow_left₀ ha h k
  · simpa [pow_rpow_inv_natCast ha hk] using
      Real.rpow_le_rpow (pow_nonneg ha k) h (inv_nonneg.mpr (Nat.cast_nonneg k))

private lemma prod_ite_mem_eq {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset α) (r : ℝ) (h : α → ℝ) :
    (∏ i : α, if i ∈ C then r else h i) = r ^ C.card * ∏ i ∈ Finset.univ \ C, h i := by
  rw [← Finset.prod_sdiff (Finset.subset_univ C), mul_comm]
  congr 1
  · calc
      (∏ i ∈ C, if i ∈ C then r else h i) = ∏ _i ∈ C, r :=
        Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      _ = r ^ C.card := by simp
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_sdiff] at hi
    simp [hi.2]

variable {K : Type*} [NormedField K] {n : ℕ}

/-- The norm of `(splitMonicPoly ξ).eval z` is the product `∏ j : Fin n, ‖z - ξ j‖`. -/
@[grind =]
theorem norm_eval_splitMonicPoly (ξ : Fin n → K) (z : K) :
    ‖(splitMonicPoly ξ).eval z‖ = ∏ j : Fin n, ‖z - ξ j‖ := by
  rw [eval_splitMonicPoly, norm_prod]

/-- For every valid root cluster `C ∈ pssValidClusters ξ j`, the exterior product
`∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖` is strictly positive. -/
theorem prod_norm_sub_pos_of_mem_pssValidClusters {ξ : Fin n → K} {j : Fin n}
    {C : Finset (Fin n)} (hC : C ∈ pssValidClusters ξ j) :
    0 < ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := by
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_sdiff] at hi
  exact norm_sub_pos_iff.mpr ((mem_pssValidClusters.mp hC).2 i hi.2).symm

/-- The Phong–Stein–Sturm radius `r_j(ξ; ε)` around the `j`-th root of `ξ : Fin n → K` at level
`ε`, defined as the minimum of `(ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((#C)⁻¹)` over all
valid root index clusters `C` containing `j`. -/
def pssRadius (ξ : Fin n → K) (ε : ℝ) (j : Fin n) : ℝ :=
  (pssValidClusters ξ j).inf' (pssValidClusters_nonempty ξ j) fun C ↦
    (ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((C.card : ℝ)⁻¹)

/-- Unfolding identity for `pssRadius`. -/
theorem pssRadius_def (ξ : Fin n → K) (ε : ℝ) (j : Fin n) :
    pssRadius ξ ε j =
      (pssValidClusters ξ j).inf' (pssValidClusters_nonempty ξ j) fun C ↦
        (ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((C.card : ℝ)⁻¹) := rfl

/-- `pssRadius ξ ε j` is bounded above by the cluster expression for any
`C ∈ pssValidClusters ξ j`. -/
theorem pssRadius_le_of_mem_pssValidClusters {ξ : Fin n → K} (ε : ℝ) {j : Fin n}
    {C : Finset (Fin n)} (hC : C ∈ pssValidClusters ξ j) :
    pssRadius ξ ε j ≤ (ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((C.card : ℝ)⁻¹) :=
  Finset.inf'_le _ hC

/-- `pssRadius ξ ε j` is bounded above by `(ε / ∏ i ∉ C, ‖ξ j - ξ i‖) ^ ((#C)⁻¹)` for any index
cluster `C` containing `j` and all copies of `ξ j`. -/
theorem pssRadius_le_cluster {ξ : Fin n → K} (ε : ℝ) {j : Fin n} {C : Finset (Fin n)}
    (hj : j ∈ C) (hne : ∀ i, i ∉ C → ξ i ≠ ξ j) :
    pssRadius ξ ε j ≤ (ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((C.card : ℝ)⁻¹) :=
  pssRadius_le_of_mem_pssValidClusters ε (mem_pssValidClusters.mpr ⟨hj, hne⟩)

/-- Characterization of lower bounds on `pssRadius ξ ε j`. -/
theorem le_pssRadius_iff {ξ : Fin n → K} {ε r : ℝ} {j : Fin n} :
    r ≤ pssRadius ξ ε j ↔
      ∀ C ∈ pssValidClusters ξ j,
        r ≤ (ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((C.card : ℝ)⁻¹) :=
  Finset.le_inf'_iff _ _

/-- Existence of a valid root cluster `C` achieving the minimum in `pssRadius ξ ε j`. -/
theorem exists_mem_pssValidClusters_eq_pssRadius (ξ : Fin n → K) (ε : ℝ) (j : Fin n) :
    ∃ C ∈ pssValidClusters ξ j,
      pssRadius ξ ε j = (ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((C.card : ℝ)⁻¹) := by
  obtain ⟨C, hC, hEq⟩ := Finset.exists_mem_eq_inf' (pssValidClusters_nonempty ξ j) fun C ↦
    (ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((C.card : ℝ)⁻¹)
  exact ⟨C, hC, hEq⟩

@[simp, grind =]
theorem pssRadius_zero (ξ : Fin n → K) (j : Fin n) : pssRadius ξ 0 j = 0 := by
  obtain ⟨C, hC, hEq⟩ := exists_mem_pssValidClusters_eq_pssRadius ξ 0 j
  have hc0 : ((C.card : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (card_pos_of_mem_pssValidClusters hC).ne')
  rw [hEq, zero_div, Real.zero_rpow hc0]

/-- For `0 ≤ ε`, the Phong–Stein–Sturm radius `pssRadius ξ ε j` is nonnegative. -/
theorem pssRadius_nonneg (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) :
    0 ≤ pssRadius ξ ε j :=
  le_pssRadius_iff.mpr fun _ hC ↦
    Real.rpow_nonneg (div_nonneg hε (prod_norm_sub_pos_of_mem_pssValidClusters hC).le) _

/-- For `0 < ε`, the Phong–Stein–Sturm radius `pssRadius ξ ε j` is strictly positive. -/
theorem pssRadius_pos (ξ : Fin n → K) {ε : ℝ} (hε : 0 < ε) (j : Fin n) :
    0 < pssRadius ξ ε j :=
  (Finset.lt_inf'_iff _).mpr fun _ hC ↦
    Real.rpow_pos_of_pos (div_pos hε (prod_norm_sub_pos_of_mem_pssValidClusters hC)) _

/-- Monotonicity of `pssRadius ξ ε j` in the level parameter `ε ≥ 0`. -/
theorem pssRadius_mono (ξ : Fin n → K) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂) (j : Fin n) :
    pssRadius ξ ε₁ j ≤ pssRadius ξ ε₂ j := by
  refine le_pssRadius_iff.mpr fun C hC ↦ (pssRadius_le_of_mem_pssValidClusters ε₁ hC).trans ?_
  have hP : 0 < ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := prod_norm_sub_pos_of_mem_pssValidClusters hC
  exact Real.rpow_le_rpow (div_nonneg hε₁ hP.le) (div_le_div_of_nonneg_right h hP.le)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Coarse-scale upper bound `pssRadius ξ ε j ≤ ε ^ (n⁻¹)` obtained by testing the full root
cluster `C = Finset.univ`. -/
theorem pssRadius_le_rpow_inv (ξ : Fin n → K) (ε : ℝ) (j : Fin n) :
    pssRadius ξ ε j ≤ ε ^ ((n : ℝ)⁻¹) := by
  simpa using pssRadius_le_of_mem_pssValidClusters ε (univ_mem_pssValidClusters ξ j)

/-- For `0 ≤ ε ≤ 1`, every Phong–Stein–Sturm radius satisfies `pssRadius ξ ε j ≤ 1`. -/
theorem pssRadius_le_one (ξ : Fin n → K) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (j : Fin n) :
    pssRadius ξ ε j ≤ 1 :=
  (pssRadius_le_rpow_inv ξ ε j).trans <|
    (Real.rpow_le_rpow hε₀ hε₁ (inv_nonneg.mpr (Nat.cast_nonneg n))).trans (by simp)

/-- Invariance of `pssRadius` under any transformation preserving pairwise distances from `ξ j`
(such as isometric field extensions or translations). -/
theorem pssRadius_congr_norm {L : Type*} [NormedField L] {ξ : Fin n → K} {ξ' : Fin n → L}
    {j : Fin n} (h : ∀ i : Fin n, ‖ξ' j - ξ' i‖ = ‖ξ j - ξ i‖) (ε : ℝ) :
    pssRadius ξ' ε j = pssRadius ξ ε j := by
  have hclusters : pssValidClusters ξ' j = pssValidClusters ξ j := by
    ext C
    simp only [mem_pssValidClusters]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    rw [ne_comm (a := ξ' i), ← norm_sub_pos_iff, h i, norm_sub_pos_iff, ne_comm]
  apply le_antisymm
  · refine le_pssRadius_iff.mpr fun C hC ↦ ?_
    have hC' : C ∈ pssValidClusters ξ' j := hclusters ▸ hC
    have hprod : (∏ i ∈ Finset.univ \ C, ‖ξ' j - ξ' i‖) = ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ :=
      Finset.prod_congr rfl fun i _ ↦ h i
    exact hprod ▸ pssRadius_le_of_mem_pssValidClusters ε hC'
  · refine le_pssRadius_iff.mpr fun C hC' ↦ ?_
    have hC : C ∈ pssValidClusters ξ j := hclusters ▸ hC'
    have hprod : (∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) = ∏ i ∈ Finset.univ \ C, ‖ξ' j - ξ' i‖ :=
      Finset.prod_congr rfl fun i _ ↦ (h i).symm
    exact hprod ▸ pssRadius_le_of_mem_pssValidClusters ε hC

/-- Lower dilation bound `lam ^ (n⁻¹) * pssRadius ξ ε j ≤ pssRadius ξ (lam * ε) j` for `0 ≤ ε`
and `1 ≤ lam`. -/
theorem rpow_inv_mul_pssRadius_le (ξ : Fin n → K) {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 1 ≤ lam)
    (j : Fin n) :
    lam ^ ((n : ℝ)⁻¹) * pssRadius ξ ε j ≤ pssRadius ξ (lam * ε) j := by
  refine le_pssRadius_iff.mpr fun C hC ↦ ?_
  have hP : 0 < ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := prod_norm_sub_pos_of_mem_pssValidClusters hC
  have hc_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (card_pos_of_mem_pssValidClusters hC)
  have hc_le : (C.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card (Finset.subset_univ C)).trans_eq (Fintype.card_fin n)
  rw [mul_div_assoc, Real.mul_rpow (by linarith) (div_nonneg hε hP.le)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hlam (inv_anti₀ hc_pos hc_le))
    (pssRadius_le_of_mem_pssValidClusters ε hC) (pssRadius_nonneg ξ hε j)
    (Real.rpow_nonneg (by linarith) _)

/-- Upper dilation bound `pssRadius ξ (lam * ε) j ≤ lam * pssRadius ξ ε j` for `0 ≤ ε` and
`1 ≤ lam`. -/
theorem pssRadius_mul_le (ξ : Fin n → K) {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 1 ≤ lam) (j : Fin n) :
    pssRadius ξ (lam * ε) j ≤ lam * pssRadius ξ ε j := by
  obtain ⟨C, hC, hEq⟩ := exists_mem_pssValidClusters_eq_pssRadius ξ ε j
  have hP : 0 < ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := prod_norm_sub_pos_of_mem_pssValidClusters hC
  have hc_one : (1 : ℝ) ≤ C.card := by
    exact_mod_cast Nat.succ_le_of_lt (card_pos_of_mem_pssValidClusters hC)
  calc
    pssRadius ξ (lam * ε) j
      ≤ (lam * ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ^ ((C.card : ℝ)⁻¹) :=
        pssRadius_le_of_mem_pssValidClusters (lam * ε) hC
    _ = lam ^ ((C.card : ℝ)⁻¹) * pssRadius ξ ε j := by
        rw [mul_div_assoc, Real.mul_rpow (by linarith) (div_nonneg hε hP.le), ← hEq]
    _ ≤ lam * pssRadius ξ ε j := by
        refine mul_le_mul_of_nonneg_right ?_ (pssRadius_nonneg ξ hε j)
        simpa using Real.rpow_le_rpow_of_exponent_le hlam (inv_le_one_of_one_le₀ hc_one)

/-- The `lam`-dilated self-referential root cluster
`{i : Fin n | ‖ξ j - ξ i‖ ≤ lam * pssRadius ξ ε j}` around the `j`-th root of `ξ`. -/
def pssSelfCluster (ξ : Fin n → K) (ε lam : ℝ) (j : Fin n) : Finset (Fin n) :=
  @Finset.filter _ (fun i : Fin n ↦ ‖ξ j - ξ i‖ ≤ lam * pssRadius ξ ε j)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Unfolding identity for `pssSelfCluster`. -/
theorem pssSelfCluster_def (ξ : Fin n → K) (ε lam : ℝ) (j : Fin n) :
    pssSelfCluster ξ ε lam j =
      @Finset.filter _ (fun i : Fin n ↦ ‖ξ j - ξ i‖ ≤ lam * pssRadius ξ ε j)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp, grind =]
theorem mem_pssSelfCluster {ξ : Fin n → K} {ε lam : ℝ} {j i : Fin n} :
    i ∈ pssSelfCluster ξ ε lam j ↔ ‖ξ j - ξ i‖ ≤ lam * pssRadius ξ ε j := by
  simp [pssSelfCluster]

/-- The Phong–Stein–Sturm self-referential root cluster
`{i : Fin n | ‖ξ j - ξ i‖ ≤ pssRadius ξ ε j}` around the `j`-th root of `ξ`. -/
def pssCluster (ξ : Fin n → K) (ε : ℝ) (j : Fin n) : Finset (Fin n) :=
  pssSelfCluster ξ ε 1 j

/-- Unfolding identity for `pssCluster`. -/
theorem pssCluster_def (ξ : Fin n → K) (ε : ℝ) (j : Fin n) :
    pssCluster ξ ε j = pssSelfCluster ξ ε 1 j := rfl

@[simp, grind =]
theorem mem_pssCluster {ξ : Fin n → K} {ε : ℝ} {j i : Fin n} :
    i ∈ pssCluster ξ ε j ↔ ‖ξ j - ξ i‖ ≤ pssRadius ξ ε j := by
  simp [pssCluster]

/-- For `0 ≤ ε` and `0 ≤ lam`, the center index `j` belongs to `pssSelfCluster ξ ε lam j`. -/
theorem self_mem_pssSelfCluster (ξ : Fin n → K) {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam)
    (j : Fin n) : j ∈ pssSelfCluster ξ ε lam j := by
  rw [mem_pssSelfCluster, sub_self, norm_zero]
  exact mul_nonneg hlam (pssRadius_nonneg ξ hε j)

/-- For `0 ≤ ε`, the center index `j` belongs to `pssCluster ξ ε j`. -/
theorem self_mem_pssCluster (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) :
    j ∈ pssCluster ξ ε j := by
  simpa [pssCluster] using self_mem_pssSelfCluster ξ hε zero_le_one j

/-- For `0 ≤ ε` and `0 ≤ lam`, `pssSelfCluster ξ ε lam j` is a valid root cluster around `j`. -/
theorem pssSelfCluster_mem_pssValidClusters (ξ : Fin n → K) {ε lam : ℝ} (hε : 0 ≤ ε)
    (hlam : 0 ≤ lam) (j : Fin n) :
    pssSelfCluster ξ ε lam j ∈ pssValidClusters ξ j := by
  rw [mem_pssValidClusters]
  refine ⟨self_mem_pssSelfCluster ξ hε hlam j, fun i hi hEq ↦ hi ?_⟩
  rw [mem_pssSelfCluster, hEq, sub_self, norm_zero]
  exact mul_nonneg hlam (pssRadius_nonneg ξ hε j)

/-- For `0 ≤ ε`, `pssCluster ξ ε j` is a valid root cluster around `j`. -/
theorem pssCluster_mem_pssValidClusters (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) :
    pssCluster ξ ε j ∈ pssValidClusters ξ j :=
  pssSelfCluster_mem_pssValidClusters ξ hε zero_le_one j

/-- Invariance of `pssSelfCluster` under norm-preserving maps from `ξ j`. -/
theorem pssSelfCluster_congr_norm {L : Type*} [NormedField L] {ξ : Fin n → K} {ξ' : Fin n → L}
    {j : Fin n} (h : ∀ i : Fin n, ‖ξ' j - ξ' i‖ = ‖ξ j - ξ i‖) (ε lam : ℝ) :
    pssSelfCluster ξ' ε lam j = pssSelfCluster ξ ε lam j := by
  ext i
  simp [h i, pssRadius_congr_norm h ε]

/-- Invariance of `pssCluster` under norm-preserving maps from `ξ j`. -/
theorem pssCluster_congr_norm {L : Type*} [NormedField L] {ξ : Fin n → K} {ξ' : Fin n → L}
    {j : Fin n} (h : ∀ i : Fin n, ‖ξ' j - ξ' i‖ = ‖ξ j - ξ i‖) (ε : ℝ) :
    pssCluster ξ' ε j = pssCluster ξ ε j :=
  pssSelfCluster_congr_norm h ε 1

/-- Lower `lam`-self-referential inequality in cleared-exponent form:
`r_j ^ #C_{j, lam} * ∏_{i ∉ C_{j, lam}} ‖ξ j - ξ i‖ ≤ ε`. -/
theorem pssRadius_pow_mul_prod_selfCluster_le (ξ : Fin n → K) {ε lam : ℝ} (hε : 0 ≤ ε)
    (hlam : 0 ≤ lam) (j : Fin n) :
    pssRadius ξ ε j ^ (pssSelfCluster ξ ε lam j).card *
        (∏ i ∈ Finset.univ \ pssSelfCluster ξ ε lam j, ‖ξ j - ξ i‖) ≤ ε := by
  have hmem := pssSelfCluster_mem_pssValidClusters ξ hε hlam j
  have hP := prod_norm_sub_pos_of_mem_pssValidClusters hmem
  have hc := card_pos_of_mem_pssValidClusters hmem
  exact (le_div_iff₀ hP).mp <|
    (le_rpow_inv_natCast_iff (pssRadius_nonneg ξ hε j) (div_nonneg hε hP.le) hc).mp
      (pssRadius_le_of_mem_pssValidClusters ε hmem)

/-- Upper `lam`-self-referential inequality in cleared-exponent form: for `0 ≤ ε` and `1 ≤ lam`,
`ε ≤ (lam * r_j) ^ #C_{j, lam} * ∏_{i ∉ C_{j, lam}} ‖ξ j - ξ i‖`. -/
theorem le_mul_pssRadius_pow_mul_prod_selfCluster (ξ : Fin n → K) {ε lam : ℝ} (hε : 0 ≤ ε)
    (hlam : 1 ≤ lam) (j : Fin n) :
    ε ≤ (lam * pssRadius ξ ε j) ^ (pssSelfCluster ξ ε lam j).card *
        (∏ i ∈ Finset.univ \ pssSelfCluster ξ ε lam j, ‖ξ j - ξ i‖) := by
  obtain ⟨C, hC, hEq⟩ := exists_mem_pssValidClusters_eq_pssRadius ξ ε j
  have hr : 0 ≤ pssRadius ξ ε j := pssRadius_nonneg ξ hε j
  have hP : 0 < ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := prod_norm_sub_pos_of_mem_pssValidClusters hC
  have hc : 0 < C.card := card_pos_of_mem_pssValidClusters hC
  have hpow : pssRadius ξ ε j ^ C.card = ε / ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := by
    rw [hEq, rpow_inv_natCast_pow (div_nonneg hε hP.le) hc]
  have hε_eq : ε = pssRadius ξ ε j ^ C.card * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ :=
    ((eq_div_iff hP.ne').mp hpow).symm
  calc
    ε = ∏ i : Fin n, if i ∈ C then pssRadius ξ ε j else ‖ξ j - ξ i‖ :=
        hε_eq.trans (prod_ite_mem_eq C (pssRadius ξ ε j) (fun i ↦ ‖ξ j - ξ i‖)).symm
    _ ≤ ∏ i : Fin n,
          if i ∈ pssSelfCluster ξ ε lam j then lam * pssRadius ξ ε j else ‖ξ j - ξ i‖ := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · by_cases hi : i ∈ C <;> simp [hi, hr]
        · have hr_le : pssRadius ξ ε j ≤ lam * pssRadius ξ ε j := le_mul_of_one_le_left hr hlam
          by_cases hiC : i ∈ C <;> by_cases hiL : i ∈ pssSelfCluster ξ ε lam j
          · simp [hiC, hiL, hr_le]
          · have hgt : lam * pssRadius ξ ε j < ‖ξ j - ξ i‖ :=
              not_le.mp (hiL ∘ mem_pssSelfCluster.mpr)
            simp [hiC, hiL, hr_le.trans hgt.le]
          · simp [hiC, hiL, mem_pssSelfCluster.mp hiL]
          · simp [hiC, hiL]
    _ = (lam * pssRadius ξ ε j) ^ (pssSelfCluster ξ ε lam j).card *
          (∏ i ∈ Finset.univ \ pssSelfCluster ξ ε lam j, ‖ξ j - ξ i‖) :=
        prod_ite_mem_eq _ _ _

/-- Lower `lam`-self-referential bound: for `0 ≤ ε` and `0 ≤ lam`,
`pssRadius ξ ε j ≤ (ε / ∏ i ∉ C_{j, lam}, ‖ξ j - ξ i‖) ^ ((#C_{j, lam})⁻¹)`. -/
theorem pssRadius_le_selfCluster_term (ξ : Fin n → K) {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam)
    (j : Fin n) :
    pssRadius ξ ε j ≤
      (ε / ∏ i ∈ Finset.univ \ pssSelfCluster ξ ε lam j, ‖ξ j - ξ i‖) ^
        (((pssSelfCluster ξ ε lam j).card : ℝ)⁻¹) :=
  pssRadius_le_of_mem_pssValidClusters ε (pssSelfCluster_mem_pssValidClusters ξ hε hlam j)

/-- Upper `lam`-self-referential bound: for `0 ≤ ε` and `1 ≤ lam`,
`(ε / ∏ i ∉ C_{j, lam}, ‖ξ j - ξ i‖) ^ ((#C_{j, lam})⁻¹) ≤ lam * pssRadius ξ ε j`. -/
theorem selfCluster_term_le_mul_pssRadius (ξ : Fin n → K) {ε lam : ℝ} (hε : 0 ≤ ε)
    (hlam : 1 ≤ lam) (j : Fin n) :
    (ε / ∏ i ∈ Finset.univ \ pssSelfCluster ξ ε lam j, ‖ξ j - ξ i‖) ^
        (((pssSelfCluster ξ ε lam j).card : ℝ)⁻¹) ≤
      lam * pssRadius ξ ε j := by
  have hmem := pssSelfCluster_mem_pssValidClusters ξ hε (zero_le_one.trans hlam) j
  have hP := prod_norm_sub_pos_of_mem_pssValidClusters hmem
  have hc := card_pos_of_mem_pssValidClusters hmem
  rw [rpow_inv_natCast_le_iff (mul_nonneg (zero_le_one.trans hlam) (pssRadius_nonneg ξ hε j))
    (div_nonneg hε hP.le) hc, div_le_iff₀ hP]
  exact le_mul_pssRadius_pow_mul_prod_selfCluster ξ hε hlam j

/-- Exact self-referential formula for the Phong–Stein–Sturm radii (`lam = 1`): for `0 ≤ ε`,
`pssRadius ξ ε j = (ε / ∏ i ∉ pssCluster ξ ε j, ‖ξ j - ξ i‖) ^ ((#(pssCluster ξ ε j))⁻¹)`. -/
theorem pssRadius_eq_pssCluster_term (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) :
    pssRadius ξ ε j =
      (ε / ∏ i ∈ Finset.univ \ pssCluster ξ ε j, ‖ξ j - ξ i‖) ^
        (((pssCluster ξ ε j).card : ℝ)⁻¹) := by
  apply le_antisymm
  · exact pssRadius_le_selfCluster_term ξ hε zero_le_one j
  · simpa [pssCluster] using selfCluster_term_le_mul_pssRadius ξ hε le_rfl j

/-- Cleared-exponent form of the exact self-referential formula for `pssRadius ξ ε j`:
`pssRadius ξ ε j ^ #(pssCluster ξ ε j) * ∏ i ∉ pssCluster ξ ε j, ‖ξ j - ξ i‖ = ε`. -/
theorem pssRadius_pow_mul_prod_eq (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) :
    pssRadius ξ ε j ^ (pssCluster ξ ε j).card *
        (∏ i ∈ Finset.univ \ pssCluster ξ ε j, ‖ξ j - ξ i‖) = ε := by
  apply le_antisymm
  · exact pssRadius_pow_mul_prod_selfCluster_le ξ hε zero_le_one j
  · simpa [pssCluster] using le_mul_pssRadius_pow_mul_prod_selfCluster ξ hε le_rfl j

end PssRadii

/-! ### 3. Phong–Stein–Sturm sublevel set decompositions -/

section SublevelDecomposition

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}

/-- Over any ultrametric normed field, if `‖z - ξ j‖ ≤ pssRadius ξ ε j` and `0 ≤ ε`, then
`‖(splitMonicPoly ξ).eval z‖ ≤ ε`. -/
theorem norm_eval_splitMonicPoly_le_of_norm_sub_le_pssRadius (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε)
    {j : Fin n} {z : K} (hz : ‖z - ξ j‖ ≤ pssRadius ξ ε j) :
    ‖(splitMonicPoly ξ).eval z‖ ≤ ε := by
  rw [norm_eval_splitMonicPoly, ← pssRadius_pow_mul_prod_eq ξ hε j,
    ← prod_ite_mem_eq (pssCluster ξ ε j) (pssRadius ξ ε j) (fun i ↦ ‖ξ j - ξ i‖)]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have htri : ‖z - ξ i‖ ≤ max ‖z - ξ j‖ ‖ξ j - ξ i‖ := by
    simpa [sub_add_sub_cancel] using IsUltrametricDist.norm_add_le_max (z - ξ j) (ξ j - ξ i)
  by_cases hi : i ∈ pssCluster ξ ε j
  · simp [hi, htri.trans (max_le hz (mem_pssCluster.mp hi))]
  · have hgt : pssRadius ξ ε j < ‖ξ j - ξ i‖ := not_le.mp (hi ∘ mem_pssCluster.mpr)
    simp [hi, htri.trans (max_le (hz.trans hgt.le) le_rfl)]

/-- Over any ultrametric normed field and `1 ≤ n`, the polynomial sublevel set
`{z : K | ‖(splitMonicPoly ξ).eval z‖ ≤ ε}` (`0 ≤ ε`) is the union of the closed balls
`Metric.closedBall (ξ j) (pssRadius ξ ε j)`. -/
theorem splitMonicPoly_sublevel_eq_iUnion_closedBall (hn : 1 ≤ n) (ξ : Fin n → K) {ε : ℝ}
    (hε : 0 ≤ ε) :
    {z : K | ‖(splitMonicPoly ξ).eval z‖ ≤ ε} =
      ⋃ j : Fin n, Metric.closedBall (ξ j) (pssRadius ξ ε j) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm]
  refine ⟨fun hz ↦ ?_, fun ⟨j, hj⟩ ↦ norm_eval_splitMonicPoly_le_of_norm_sub_le_pssRadius ξ hε hj⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n ↦ ‖z - ξ i‖) hne
  refine ⟨j, ?_⟩
  let ρ := ‖z - ξ j‖
  let r := pssRadius ξ ε j
  let C := pssCluster ξ ε j
  have hmem : C ∈ pssValidClusters ξ j := pssCluster_mem_pssValidClusters ξ hε j
  have hP : 0 < ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := prod_norm_sub_pos_of_mem_pssValidClusters hmem
  have hc : 0 < C.card := card_pos_of_mem_pssValidClusters hmem
  have hprod_le : ρ ^ C.card * (∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ≤ r ^ C.card *
      (∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) := by
    rw [pssRadius_pow_mul_prod_eq ξ hε j, ← prod_ite_mem_eq C ρ (fun i ↦ ‖ξ j - ξ i‖)]
    refine (Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)).trans
      (norm_eval_splitMonicPoly ξ z ▸ hz)
    · by_cases hi : i ∈ C <;> simp [hi, ρ]
    · by_cases hi : i ∈ C
      · simp [hi, ρ, hj_min i (Finset.mem_univ i)]
      · have htri : ‖ξ j - ξ i‖ ≤ max ρ ‖z - ξ i‖ := by
          have h1 : ‖(ξ j - z) + (z - ξ i)‖ ≤ max ‖ξ j - z‖ ‖z - ξ i‖ :=
            IsUltrametricDist.norm_add_le_max _ _
          simpa [sub_add_sub_cancel, norm_sub_rev, ρ] using h1
        simp [hi, htri.trans_eq (max_eq_right (hj_min i (Finset.mem_univ i)))]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (pssRadius_nonneg ξ hε j) hc.ne').mp
    (le_of_mul_le_mul_right hprod_le hP)

/-- Ultrametric Phong–Stein–Sturm sublevel set decomposition on the unit ball: for `1 ≤ n`,
roots `ξ` in the unit ball `‖ξ j‖ ≤ 1`, and `0 ≤ ε ≤ 1`,
`{z : K | ‖z‖ ≤ 1 ∧ ‖(splitMonicPoly ξ).eval z‖ ≤ ε} = ⋃ j, {z | ‖z - ξ j‖ ≤ pssRadius ξ ε j}`. -/
theorem splitMonicPoly_unitSublevel_eq_iUnion (hn : 1 ≤ n) {ξ : Fin n → K}
    (hξ : ∀ j : Fin n, ‖ξ j‖ ≤ 1) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    {z : K | ‖z‖ ≤ 1 ∧ ‖(splitMonicPoly ξ).eval z‖ ≤ ε} =
      ⋃ j : Fin n, {z : K | ‖z - ξ j‖ ≤ pssRadius ξ ε j} := by
  have hfull := splitMonicPoly_sublevel_eq_iUnion_closedBall hn ξ hε₀
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun ⟨_, hz⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨?_, ?_⟩⟩
  · have hz' : z ∈ ⋃ j : Fin n, Metric.closedBall (ξ j) (pssRadius ξ ε j) := hfull ▸ hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz'
  · have hr1 : pssRadius ξ ε j ≤ 1 := pssRadius_le_one ξ hε₀ hε₁ j
    have htri : ‖z‖ ≤ max ‖z - ξ j‖ ‖ξ j‖ := by
      simpa [sub_add_cancel] using IsUltrametricDist.norm_add_le_max (z - ξ j) (ξ j)
    exact htri.trans (max_le (hj.trans hr1) (hξ j))
  · exact norm_eval_splitMonicPoly_le_of_norm_sub_le_pssRadius ξ hε₀ hj

end Ultrametric

section GeneralNormedField

variable {K : Type*} [NormedField K] {n : ℕ}

/-- Kowalski–Wright inner ball-union inclusion over any normed field: for `0 ≤ ε`, every closed
ball `Metric.closedBall (ξ j) (((2 : ℝ) ^ n)⁻¹ * pssRadius ξ ε j)` is contained in the sublevel
set `{z : K | ‖(splitMonicPoly ξ).eval z‖ ≤ ε}`. -/
theorem iUnion_closedBall_pssRadius_subset_sublevel (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) :
    (⋃ j : Fin n, Metric.closedBall (ξ j) (((2 : ℝ) ^ n)⁻¹ * pssRadius ξ ε j)) ⊆
      {z : K | ‖(splitMonicPoly ξ).eval z‖ ≤ ε} := by
  intro z hz
  simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm] at hz
  obtain ⟨j, hjz⟩ := hz
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
  let r := pssRadius ξ ε j
  let C := pssCluster ξ ε j
  have hr : 0 ≤ r := pssRadius_nonneg ξ hε j
  have hjC : j ∈ C := self_mem_pssCluster ξ hε j
  have hc1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨j, hjC⟩
  have hcn : C.card ≤ n :=
    (Finset.card_le_card (Finset.subset_univ C)).trans_eq (Fintype.card_fin n)
  have hz_le_r : ‖z - ξ j‖ ≤ r :=
    hjz.trans (mul_le_of_le_one_left hr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
  have h_in_C : ∏ i ∈ C, ‖z - ξ i‖ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (C.card - 1) * r ^ C.card := by
    rw [← Finset.mul_prod_erase C _ hjC]
    have herase : ∏ i ∈ C.erase j, ‖z - ξ i‖ ≤ (2 * r) ^ (C.card - 1) := by
      rw [← Finset.card_erase_of_mem hjC, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
      have hiC : i ∈ C := Finset.mem_of_mem_erase hi
      have htri : ‖z - ξ i‖ ≤ ‖z - ξ j‖ + ‖ξ j - ξ i‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - ξ j) (ξ j - ξ i)
      linarith [mem_pssCluster.mp hiC]
    calc
      ‖z - ξ j‖ * ∏ i ∈ C.erase j, ‖z - ξ i‖
        ≤ (((2 : ℝ) ^ n)⁻¹ * r) * (2 * r) ^ (C.card - 1) :=
          mul_le_mul hjz herase (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (C.card - 1) * (r * r ^ (C.card - 1)) := by
          rw [mul_pow]; ring
      _ = ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (C.card - 1) * r ^ C.card := by
          rw [← pow_succ', Nat.sub_add_cancel hc1]
  have h_out_C : ∏ i ∈ Finset.univ \ C, ‖z - ξ i‖ ≤
      (2 : ℝ) ^ (n - C.card) * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := by
    have hcard_sdiff : (Finset.univ \ C).card = n - C.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_sdiff, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
    rw [Finset.mem_sdiff] at hi
    have hgt : r < ‖ξ j - ξ i‖ := not_le.mp (hi.2 ∘ mem_pssCluster.mpr)
    have htri : ‖z - ξ i‖ ≤ ‖z - ξ j‖ + ‖ξ j - ξ i‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - ξ j) (ξ j - ξ i)
    linarith
  simp only [Set.mem_ofPred_eq, norm_eval_splitMonicPoly]
  rw [← Finset.prod_sdiff (Finset.subset_univ C), mul_comm]
  calc
    (∏ i ∈ C, ‖z - ξ i‖) * (∏ i ∈ Finset.univ \ C, ‖z - ξ i‖)
      ≤ (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (C.card - 1) * r ^ C.card) *
          ((2 : ℝ) ^ (n - C.card) * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) :=
        mul_le_mul h_in_C h_out_C (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (C.card - 1) * (2 : ℝ) ^ (n - C.card)) *
          (r ^ C.card * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) := by ring
    _ = 2⁻¹ * ε := by
        rw [← pow_add, show C.card - 1 + (n - C.card) = n - 1 by omega,
          pssRadius_pow_mul_prod_eq ξ hε j]
        have h2pow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [h2pow]
        field_simp
    _ ≤ ε := by linarith

/-- Kowalski–Wright outer ball-union inclusion over any normed field: for `1 ≤ n` and `0 ≤ ε`,
the sublevel set `{z : K | ‖(splitMonicPoly ξ).eval z‖ ≤ ε}` is contained in the union of the
closed balls `Metric.closedBall (ξ j) ((2 : ℝ) ^ n * pssRadius ξ ε j)`. -/
theorem sublevel_subset_iUnion_closedBall_pssRadius (hn : 1 ≤ n) (ξ : Fin n → K) {ε : ℝ}
    (hε : 0 ≤ ε) :
    {z : K | ‖(splitMonicPoly ξ).eval z‖ ≤ ε} ⊆
      ⋃ j : Fin n, Metric.closedBall (ξ j) ((2 : ℝ) ^ n * pssRadius ξ ε j) := by
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz
  simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n ↦ ‖z - ξ i‖) hne
  refine ⟨j, ?_⟩
  let ρ := ‖z - ξ j‖
  let r := pssRadius ξ ε j
  let C := pssCluster ξ ε j
  have hr : 0 ≤ r := pssRadius_nonneg ξ hε j
  have hmem : C ∈ pssValidClusters ξ j := pssCluster_mem_pssValidClusters ξ hε j
  have hP : 0 < ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := prod_norm_sub_pos_of_mem_pssValidClusters hmem
  have hc : 0 < C.card := card_pos_of_mem_pssValidClusters hmem
  have hconst : (2⁻¹ : ℝ) ^ n = ∏ _i : Fin n, (2⁻¹ : ℝ) := by simp
  have hprod_half : (2⁻¹ : ℝ) ^ n * (ρ ^ C.card * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) ≤
      r ^ C.card * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := by
    rw [pssRadius_pow_mul_prod_eq ξ hε j, ← prod_ite_mem_eq C ρ (fun i ↦ ‖ξ j - ξ i‖),
      hconst, ← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)).trans
      (norm_eval_splitMonicPoly ξ z ▸ hz)
    · by_cases hi : i ∈ C <;> simp [hi, ρ]
    · by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        linarith [hj_min i (Finset.mem_univ i), norm_nonneg (z - ξ j)]
      · simp only [hi, ↓reduceIte]
        have htri : ‖ξ j - ξ i‖ ≤ ρ + ‖z - ξ i‖ := by
          simpa [sub_add_sub_cancel, norm_sub_rev, ρ] using norm_add_le (ξ j - z) (z - ξ i)
        linarith [hj_min i (Finset.mem_univ i)]
  have hprod_le : ρ ^ C.card * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ ≤
      ((2 : ℝ) ^ n * r) ^ C.card * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ := by
    have hmul : ρ ^ C.card * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖ ≤
        (2 : ℝ) ^ n * (r ^ C.card * ∏ i ∈ Finset.univ \ C, ‖ξ j - ξ i‖) := by
      have h1 := mul_le_mul_of_nonneg_left hprod_half (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul] at h1
    refine hmul.trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by norm_num)) hc.ne')
      (mul_nonneg (pow_nonneg hr _) hP.le)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by positivity) hr) hc.ne').mp
    (le_of_mul_le_mul_right hprod_le hP)

end GeneralNormedField

end SublevelDecomposition

end

end Papers.arxiv_2203_13644
