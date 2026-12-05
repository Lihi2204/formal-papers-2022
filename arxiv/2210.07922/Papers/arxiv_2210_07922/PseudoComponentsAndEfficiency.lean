module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haosheng Jiang, Jiali Chen, and Chongqi
   Zhang (listed in arXiv metadata as Hao-sheng Jiang, Jia-li Chen, Chong-qi Zhang), "Constructing
   K-optimal designs for different Scheffe models", arXiv:2210.07922v1 (template.tex),
   https://arxiv.org/abs/2210.07922. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated, adapted, and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2210_07922.FirstOrderKOptimal
public import Papers.arxiv_2210_07922.SecondOrderBlock

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pseudo-Component Transformations, Restricted Mixture Experiments, and Efficiency

Formalization of Sections 4–5 and the full-simplex counterexample to Lemma 3.5 / Theorem 3.6 from
Haosheng Jiang, Jiali Chen, and Chongqi Zhang, *Constructing $K$-optimal designs for different
Scheffé models* (`arXiv:2210.07922v1`, `template.tex`,
lines 509–655), proved under standard Lean axioms:

1. **Lower- and upper-bound pseudo-component transformations** (, lines 509–542):
   bijections `lowerPseudoEquiv` and `upperPseudoEquiv` onto `↥(stdSimplexSet q)`, upper-dominance
   collapse `boxRestrictedSimplex_eq_upperRestrictedSimplex`, affine regression-vector
   transformation matrices `scheffe1LowerPseudoMatrix`, `scheffe2LowerPseudoMatrix`,
   `scheffe1UpperPseudoMatrix`, `scheffe2UpperPseudoMatrix`, and Fisher information matrix
   congruences.
2. **Color photographic dispersion mixture experiment** (, Table 2, lines 543–624):
   exact pushforward design `photoDispersionOptimalDesign`, support and weights on the six
   box-restricted support points, and verification of the discriminant misprint on line 590.
3. **$D$-efficiency and $K$-efficiency comparisons** (, lines 626–655):
   definitions `dEfficiency` and `kEfficiency`, nonnegativity and $K$-optimality upper bound,
   closed-form determinant `det_scheffe2InfoBlockMatrix_three`, and exact $q = 3$ efficiency bounds
   $0.9995 < \mathrm{Eff}_D < 0.9996$ and $0.9998 < \mathrm{Eff}_K < 0.9999$.
4. **Full-simplex counterexample to Lemma 3.5 / Theorem 3.6**:
   `scheffe2OptimalDesign_three_not_kOptimal_on_full_simplex` proves that mixing `1/100` mass at the
   centroid `(1/3, 1/3, 1/3)` into `scheffe2OptimalDesign 3` strictly lowers `l2CondNumber` on
   `↥(stdSimplexSet 3)`.

## Main declarations

* `lowerRestrictedSimplex`, `lowerPseudoMap`, `lowerPseudoInv`, `lowerPseudoEquiv`,
  `scheffe1LowerPseudoMatrix`, `scheffe2LowerPseudoMatrix`,
  `infoMatrix_scheffe1Map_lowerPseudo_map`, `infoMatrix_scheffe2Map_lowerPseudo_map`.
* `upperRestrictedSimplex`, `boxRestrictedSimplex`, `upperPseudoMap`, `upperPseudoInv`,
  `upperPseudoEquiv`, `boxRestrictedSimplex_eq_upperRestrictedSimplex`,
  `scheffe1UpperPseudoMatrix`, `scheffe2UpperPseudoMatrix`,
  `infoMatrix_scheffe1Map_upperPseudo_map`, `infoMatrix_scheffe2Map_upperPseudo_map`.
* `photoDispersionL`, `photoDispersionU`, `photoDispersion_box_eq_upper`,
  `photoDispersionOptimalDesign`, `photoDispersionOptimalDesign_support_and_weights`,
  `photoDispersion_disc_erratum`.
* `dEfficiency`, `kEfficiency`, `dEfficiency_nonneg`, `kEfficiency_nonneg`,
  `kEfficiency_le_one_of_isLocallyKOptimal`, `scheffe2ThreeDOptimalDesign`,
  `det_scheffe2InfoBlockMatrix_three`, `dEfficiency_scheffe2_three`, `kEfficiency_scheffe2_three`.
* `scheffe2OptimalDesign_three_not_kOptimal_on_full_simplex`.

## Source correspondence

-  (`template.tex` lines 509–542): `lowerRestrictedSimplex`, `lowerPseudoMap`,
  `lowerPseudoInv`, `lowerPseudoEquiv`, `scheffe1LowerPseudoMatrix`,
  `scheffe2LowerPseudoMatrix`, `upperRestrictedSimplex`, `boxRestrictedSimplex`, `upperPseudoMap`,
  `upperPseudoInv`, `upperPseudoEquiv`, `boxRestrictedSimplex_eq_upperRestrictedSimplex`,
  `scheffe1UpperPseudoMatrix`, `scheffe2UpperPseudoMatrix`.
- , Table 2 (`template.tex` lines 543–624): `photoDispersionL`,
  `photoDispersionU`, `photoDispersion_box_eq_upper`, `photoDispersionOptimalDesign`,
  `photoDispersionOptimalDesign_support_and_weights`, `photoDispersion_disc_erratum`.
-  (`template.tex` lines 626–655): `dEfficiency`, `kEfficiency`,
  `dEfficiency_nonneg`, `kEfficiency_nonneg`, `kEfficiency_le_one_of_isLocallyKOptimal`,
  `scheffe2ThreeDOptimalDesign`, `det_scheffe2InfoBlockMatrix_three`,
  `dEfficiency_scheffe2_three`, `kEfficiency_scheffe2_three`.
- Lemma 3.5 / Theorem 3.6 (`template.tex` lines 371–399):
  `scheffe2OptimalDesign_three_not_kOptimal_on_full_simplex`.

## Formalization Notes

1. **Example 4.1 discriminant (`template.tex` line 590)**: Line 590 prints
   $\frac{2313}{4}r_2^2 - 24r_2 + 64$ instead of $\frac{585}{4}r_2^2 - 24r_2 + 64$
   (`photoDispersion_disc_erratum`).
2. **Lemma 3.5 / Theorem 3.6 (`template.tex` lines 371–399)**: On the full simplex $S^2$, adding
   centroid mass `(1 / 100) • δ_{(1/3, 1/3, 1/3)}` strictly reduces the spectral condition number
   below `scheffe2OptimalDesign 3` (`scheffe2OptimalDesign_three_not_kOptimal_on_full_simplex`).
-/

public section

open scoped BigOperators InnerProductSpace Matrix
open ProbabilityTheory

namespace Papers.arxiv_2210_07922

/-! ### 1. Lower-Bound and Upper-Bound Pseudo-Component Transformations -/

section LowerPseudoComponents

/-- Subsimplex of `↥(stdSimplexSet q)` bounded below componentwise by `L : Fin q → ℝ`. -/
@[expose] def lowerRestrictedSimplex (q : ℕ) (L : Fin q → ℝ) : Set ↥(stdSimplexSet q) :=
  {x | ∀ i : Fin q, L i ≤ x.1 i}

theorem lowerRestrictedSimplex_def (q : ℕ) (L : Fin q → ℝ) :
    lowerRestrictedSimplex q L = {x | ∀ i : Fin q, L i ≤ x.1 i} := rfl

@[simp, grind =] theorem mem_lowerRestrictedSimplex_iff {q : ℕ} {L : Fin q → ℝ}
    {x : ↥(stdSimplexSet q)} :
    x ∈ lowerRestrictedSimplex q L ↔ ∀ i : Fin q, L i ≤ x.1 i := Iff.rfl

/-- Forward lower-bound pseudo-component coordinate map `x ↦ (x_i - L_i) / (1 - ∑ j, L_j)`. -/
@[expose] noncomputable def lowerPseudoMap {q : ℕ} (L : Fin q → ℝ) (x : Fin q → ℝ) (i : Fin q) :
    ℝ :=
  (x i - L i) / (1 - ∑ j : Fin q, L j)

theorem lowerPseudoMap_def {q : ℕ} (L : Fin q → ℝ) (x : Fin q → ℝ) :
    lowerPseudoMap L x = fun i ↦ (x i - L i) / (1 - ∑ j : Fin q, L j) := rfl

@[simp, grind =] theorem lowerPseudoMap_apply {q : ℕ} (L : Fin q → ℝ) (x : Fin q → ℝ) (i : Fin q) :
    lowerPseudoMap L x i = (x i - L i) / (1 - ∑ j : Fin q, L j) := rfl

/-- Inverse lower-bound pseudo-component coordinate map `z ↦ L_i + (1 - ∑ j, L_j) * z_i`. -/
@[expose] noncomputable def lowerPseudoInv {q : ℕ} (L : Fin q → ℝ) (z : Fin q → ℝ) (i : Fin q) :
    ℝ :=
  L i + (1 - ∑ j : Fin q, L j) * z i

theorem lowerPseudoInv_def {q : ℕ} (L : Fin q → ℝ) (z : Fin q → ℝ) :
    lowerPseudoInv L z = fun i ↦ L i + (1 - ∑ j : Fin q, L j) * z i := rfl

@[simp, grind =] theorem lowerPseudoInv_apply {q : ℕ} (L : Fin q → ℝ) (z : Fin q → ℝ) (i : Fin q) :
    lowerPseudoInv L z i = L i + (1 - ∑ j : Fin q, L j) * z i := rfl

/-- Bijection between the lower-bounded mixture subsimplex `↥(lowerRestrictedSimplex q L)` and the
standard simplex `↥(stdSimplexSet q)`. -/
noncomputable def lowerPseudoEquiv {q : ℕ} (L : Fin q → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hL1 : ∑ i, L i < 1) :
    ↥(lowerRestrictedSimplex q L) ≃ ↥(stdSimplexSet q) where
  toFun x := ⟨lowerPseudoMap L x.1.1, by
    have hs_pos : 0 < 1 - ∑ j : Fin q, L j := sub_pos.mpr hL1
    rw [mem_stdSimplexSet_iff]
    refine ⟨fun i ↦ div_nonneg (sub_nonneg.mpr (x.2 i)) hs_pos.le, ?_⟩
    simp only [lowerPseudoMap_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
      stdSimplexSet_coe_sum]
    exact div_self hs_pos.ne'⟩
  invFun z :=
    ⟨⟨lowerPseudoInv L z.1, by
      have hs_pos : 0 < 1 - ∑ j : Fin q, L j := sub_pos.mpr hL1
      rw [mem_stdSimplexSet_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [lowerPseudoInv_apply]
        linarith [hL0 i, mul_nonneg hs_pos.le (stdSimplexSet_coe_nonneg z i)]
      · simp only [lowerPseudoInv_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
          stdSimplexSet_coe_sum, mul_one]
        ring⟩, fun i ↦ by
      have hs_pos : 0 < 1 - ∑ j : Fin q, L j := sub_pos.mpr hL1
      dsimp only
      rw [lowerPseudoInv_apply]
      linarith [mul_nonneg hs_pos.le (stdSimplexSet_coe_nonneg z i)]⟩
  left_inv x := by
    have hs0 : 1 - ∑ j : Fin q, L j ≠ 0 := (sub_pos.mpr hL1).ne'
    ext i
    simp only [lowerPseudoMap_apply, lowerPseudoInv_apply, mul_div_cancel₀ _ hs0, add_sub_cancel]
  right_inv z := by
    have hs0 : 1 - ∑ j : Fin q, L j ≠ 0 := (sub_pos.mpr hL1).ne'
    ext i
    simp only [lowerPseudoMap_apply, lowerPseudoInv_apply, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hs0]

@[simp, grind =] theorem lowerPseudoEquiv_apply_coe {q : ℕ} (L : Fin q → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hL1 : ∑ i, L i < 1) (x : ↥(lowerRestrictedSimplex q L)) :
    (lowerPseudoEquiv L hL0 hL1 x).1 = lowerPseudoMap L x.1.1 := by
  simp [lowerPseudoEquiv]

@[simp, grind =] theorem lowerPseudoEquiv_symm_apply_coe {q : ℕ} (L : Fin q → ℝ)
    (hL0 : ∀ i, 0 ≤ L i) (hL1 : ∑ i, L i < 1) (z : ↥(stdSimplexSet q)) :
    ((lowerPseudoEquiv L hL0 hL1).symm z).1.1 = lowerPseudoInv L z.1 := by
  simp [lowerPseudoEquiv]

/-- Linear transformation matrix mapping `scheffe1Map q z` to
`scheffe1Map q (lowerPseudoInv L z)` for `z ∈ stdSimplexSet q`. -/
@[expose] noncomputable def scheffe1LowerPseudoMatrix {q : ℕ} (L : Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ L i + if i = j then 1 - ∑ k : Fin q, L k else 0

theorem scheffe1LowerPseudoMatrix_def {q : ℕ} (L : Fin q → ℝ) :
    scheffe1LowerPseudoMatrix L =
      Matrix.of fun i j ↦ L i + if i = j then 1 - ∑ k : Fin q, L k else 0 := rfl

@[simp, grind =] theorem scheffe1LowerPseudoMatrix_apply {q : ℕ} (L : Fin q → ℝ) (i j : Fin q) :
    scheffe1LowerPseudoMatrix L i j = L i + if i = j then 1 - ∑ k : Fin q, L k else 0 := rfl

/-- Equivariance of `scheffe1Map q` under `lowerPseudoInv L` on `stdSimplexSet q`. -/
theorem scheffe1Map_lowerPseudoInv {q : ℕ} (L : Fin q → ℝ) {z : Fin q → ℝ}
    (hz : z ∈ stdSimplexSet q) :
    scheffe1Map q (lowerPseudoInv L z) = scheffe1LowerPseudoMatrix L *ᵥ scheffe1Map q z := by
  ext i
  simp only [scheffe1Map_apply, lowerPseudoInv_apply, Matrix.mulVec, dotProduct,
    scheffe1LowerPseudoMatrix_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_eq_one_of_mem_stdSimplexSet hz, mul_one]
  congr 1
  rw [show (∑ j : Fin q, (if i = j then 1 - ∑ k : Fin q, L k else 0) * z j) =
      (1 - ∑ k : Fin q, L k) * z i from by
    rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]]

/-- Fisher information matrix congruence for `scheffe1Map q` under lower-bound pseudo-component
pushforward. -/
theorem infoMatrix_scheffe1Map_lowerPseudo_map {q : ℕ} {L : Fin q → ℝ} (hL0 : ∀ i, 0 ≤ L i)
    (hL1 : ∑ i, L i < 1) (ξ : DiscreteDesign ↥(stdSimplexSet q)) :
    infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1)
        (ξ.map fun z ↦ ((lowerPseudoEquiv L hL0 hL1).symm z).1) =
      scheffe1LowerPseudoMatrix L *
        infoMatrix (fun z : ↥(stdSimplexSet q) ↦ scheffe1Map q z.1) ξ *
        (scheffe1LowerPseudoMatrix L)ᵀ :=
  infoMatrix_map_of_mulVec ξ fun z ↦ by
    rw [lowerPseudoEquiv_symm_apply_coe]
    exact scheffe1Map_lowerPseudoInv L z.2

/-- Linear transformation matrix mapping `scheffe2Map q z` to
`scheffe2Map q (lowerPseudoInv L z)` for `z ∈ stdSimplexSet q`. -/
@[expose] noncomputable def scheffe2LowerPseudoMatrix {q : ℕ} (L : Fin q → ℝ) :
    Matrix (Scheffe2Idx q) (Scheffe2Idx q) ℝ :=
  let s := 1 - ∑ k : Fin q, L k
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ L i + if i = j then s else 0)
    0
    (Matrix.of fun p j ↦
      L p.1.1 * L p.1.2 +
        s * ((if j = p.1.2 then L p.1.1 else 0) + (if j = p.1.1 then L p.1.2 else 0)))
    ((s ^ 2) • 1)

theorem scheffe2LowerPseudoMatrix_def {q : ℕ} (L : Fin q → ℝ) :
    scheffe2LowerPseudoMatrix L =
      let s := 1 - ∑ k : Fin q, L k
      Matrix.fromBlocks
        (Matrix.of fun i j ↦ L i + if i = j then s else 0)
        0
        (Matrix.of fun p j ↦
          L p.1.1 * L p.1.2 +
            s * ((if j = p.1.2 then L p.1.1 else 0) + (if j = p.1.1 then L p.1.2 else 0)))
        ((s ^ 2) • 1) := rfl

/-- Equivariance of `scheffe2Map q` under `lowerPseudoInv L` on `stdSimplexSet q`. -/
theorem scheffe2Map_lowerPseudoInv {q : ℕ} (L : Fin q → ℝ) {z : Fin q → ℝ}
    (hz : z ∈ stdSimplexSet q) :
    scheffe2Map q (lowerPseudoInv L z) = scheffe2LowerPseudoMatrix L *ᵥ scheffe2Map q z := by
  have hsum : ∑ j : Fin q, z j = 1 := sum_eq_one_of_mem_stdSimplexSet hz
  ext (i | p)
  · simp only [scheffe2Map_inl, lowerPseudoInv_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, scheffe2LowerPseudoMatrix_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum, mul_one]
    congr 1
    rw [show (∑ j : Fin q, (if i = j then 1 - ∑ k : Fin q, L k else 0) * z j) =
        (1 - ∑ j : Fin q, L j) * z i from by
      rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]]
  · simp only [scheffe2Map_inr, lowerPseudoInv_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, scheffe2LowerPseudoMatrix_def, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    simp_rw [scheffe2Map_inl]
    have hlin : (∑ j : Fin q, (L p.1.1 * L p.1.2 +
        (1 - ∑ j : Fin q, L j) *
          ((if j = p.1.2 then L p.1.1 else 0) + (if j = p.1.1 then L p.1.2 else 0))) * z j) =
        L p.1.1 * L p.1.2 + (1 - ∑ j : Fin q, L j) * (L p.1.1 * z p.1.2 + L p.1.2 * z p.1.1) := by
      simp_rw [mul_add (1 - ∑ j : Fin q, L j), add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum, mul_one]
      congr 1
      rw [show (∑ j : Fin q, (1 - ∑ j : Fin q, L j) * (if j = p.1.2 then L p.1.1 else 0) * z j) =
          (1 - ∑ j : Fin q, L j) * (L p.1.1 * z p.1.2) from by
        rw [Finset.sum_eq_single p.1.2] <;> simp +contextual [mul_assoc],
        show (∑ j : Fin q, (1 - ∑ j : Fin q, L j) * (if j = p.1.1 then L p.1.2 else 0) * z j) =
          (1 - ∑ j : Fin q, L j) * (L p.1.2 * z p.1.1) from by
        rw [Finset.sum_eq_single p.1.1] <;> simp +contextual [mul_assoc]]
    have hquad : (∑ r : PairIdx q, ((1 - ∑ j : Fin q, L j) ^ 2 * if p = r then (1 : ℝ) else 0) *
        (z r.1.1 * z r.1.2)) = (1 - ∑ j : Fin q, L j) ^ 2 * (z p.1.1 * z p.1.2) := by
      rw [Finset.sum_eq_single p] <;> simp +contextual [eq_comm]
    rw [hlin, hquad]
    ring

/-- Fisher information matrix congruence for `scheffe2Map q` under lower-bound pseudo-component
pushforward. -/
theorem infoMatrix_scheffe2Map_lowerPseudo_map {q : ℕ} {L : Fin q → ℝ} (hL0 : ∀ i, 0 ≤ L i)
    (hL1 : ∑ i, L i < 1) (ξ : DiscreteDesign ↥(stdSimplexSet q)) :
    infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
        (ξ.map fun z ↦ ((lowerPseudoEquiv L hL0 hL1).symm z).1) =
      scheffe2LowerPseudoMatrix L *
        infoMatrix (fun z : ↥(stdSimplexSet q) ↦ scheffe2Map q z.1) ξ *
        (scheffe2LowerPseudoMatrix L)ᵀ :=
  infoMatrix_map_of_mulVec ξ fun z ↦ by
    rw [lowerPseudoEquiv_symm_apply_coe]
    exact scheffe2Map_lowerPseudoInv L z.2

end LowerPseudoComponents

section UpperPseudoComponents

/-- Subsimplex of `↥(stdSimplexSet q)` bounded above componentwise by `U : Fin q → ℝ`. -/
@[expose] def upperRestrictedSimplex (q : ℕ) (U : Fin q → ℝ) : Set ↥(stdSimplexSet q) :=
  {x | ∀ i : Fin q, x.1 i ≤ U i}

theorem upperRestrictedSimplex_def (q : ℕ) (U : Fin q → ℝ) :
    upperRestrictedSimplex q U = {x | ∀ i : Fin q, x.1 i ≤ U i} := rfl

@[simp, grind =] theorem mem_upperRestrictedSimplex_iff {q : ℕ} {U : Fin q → ℝ}
    {x : ↥(stdSimplexSet q)} :
    x ∈ upperRestrictedSimplex q U ↔ ∀ i : Fin q, x.1 i ≤ U i := Iff.rfl

/-- Box-constrained mixture region `{x ∈ S^{q-1} | ∀ i, L_i ≤ x_i ≤ U_i}`. -/
@[expose] def boxRestrictedSimplex (q : ℕ) (L U : Fin q → ℝ) : Set ↥(stdSimplexSet q) :=
  {x | ∀ i : Fin q, L i ≤ x.1 i ∧ x.1 i ≤ U i}

theorem boxRestrictedSimplex_def (q : ℕ) (L U : Fin q → ℝ) :
    boxRestrictedSimplex q L U = {x | ∀ i : Fin q, L i ≤ x.1 i ∧ x.1 i ≤ U i} := rfl

@[simp, grind =] theorem mem_boxRestrictedSimplex_iff {q : ℕ} {L U : Fin q → ℝ}
    {x : ↥(stdSimplexSet q)} :
    x ∈ boxRestrictedSimplex q L U ↔ ∀ i : Fin q, L i ≤ x.1 i ∧ x.1 i ≤ U i := Iff.rfl

/-- When every lower bound satisfies `L_i ≤ U_i - (∑ j, U_j - 1)`, the upper bounds automatically
enforce the lower bounds on `stdSimplexSet q`. -/
theorem boxRestrictedSimplex_eq_upperRestrictedSimplex {q : ℕ} {L U : Fin q → ℝ}
    (hLU : ∀ i : Fin q, L i ≤ U i - (∑ j : Fin q, U j - 1)) :
    boxRestrictedSimplex q L U = upperRestrictedSimplex q U := by
  ext x
  refine ⟨fun hx i ↦ (hx i).2, fun hx i ↦ ⟨?_, hx i⟩⟩
  have hsum_x : x.1 i + ∑ j ∈ Finset.univ.erase i, x.1 j = 1 := by
    rw [Finset.add_sum_erase Finset.univ x.1 (Finset.mem_univ i), stdSimplexSet_coe_sum]
  have hsum_U : U i + ∑ j ∈ Finset.univ.erase i, U j = ∑ j : Fin q, U j :=
    Finset.add_sum_erase Finset.univ U (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, x.1 j ≤ ∑ j ∈ Finset.univ.erase i, U j :=
    Finset.sum_le_sum fun j _ ↦ hx j
  linarith [hLU i]

/-- Forward upper-bound pseudo-component coordinate map `x ↦ (U_i - x_i) / (∑ j, U_j - 1)`. -/
@[expose] noncomputable def upperPseudoMap {q : ℕ} (U : Fin q → ℝ) (x : Fin q → ℝ) (i : Fin q) :
    ℝ :=
  (U i - x i) / (∑ j : Fin q, U j - 1)

theorem upperPseudoMap_def {q : ℕ} (U : Fin q → ℝ) (x : Fin q → ℝ) :
    upperPseudoMap U x = fun i ↦ (U i - x i) / (∑ j : Fin q, U j - 1) := rfl

@[simp, grind =] theorem upperPseudoMap_apply {q : ℕ} (U : Fin q → ℝ) (x : Fin q → ℝ) (i : Fin q) :
    upperPseudoMap U x i = (U i - x i) / (∑ j : Fin q, U j - 1) := rfl

/-- Inverse upper-bound pseudo-component coordinate map `z ↦ U_i - (∑ j, U_j - 1) * z_i`. -/
@[expose] noncomputable def upperPseudoInv {q : ℕ} (U : Fin q → ℝ) (z : Fin q → ℝ) (i : Fin q) :
    ℝ :=
  U i - (∑ j : Fin q, U j - 1) * z i

theorem upperPseudoInv_def {q : ℕ} (U : Fin q → ℝ) (z : Fin q → ℝ) :
    upperPseudoInv U z = fun i ↦ U i - (∑ j : Fin q, U j - 1) * z i := rfl

@[simp, grind =] theorem upperPseudoInv_apply {q : ℕ} (U : Fin q → ℝ) (z : Fin q → ℝ) (i : Fin q) :
    upperPseudoInv U z i = U i - (∑ j : Fin q, U j - 1) * z i := rfl

/-- Bijection between the upper-bounded mixture subsimplex `↥(upperRestrictedSimplex q U)` and the
standard simplex `↥(stdSimplexSet q)`. -/
noncomputable def upperPseudoEquiv {q : ℕ} (U : Fin q → ℝ) (hU1 : 1 < ∑ i, U i)
    (hU_nonneg : ∀ i, ∑ j, U j - 1 ≤ U i) :
    ↥(upperRestrictedSimplex q U) ≃ ↥(stdSimplexSet q) where
  toFun x := ⟨upperPseudoMap U x.1.1, by
    have hs_pos : 0 < ∑ j : Fin q, U j - 1 := sub_pos.mpr hU1
    rw [mem_stdSimplexSet_iff]
    refine ⟨fun i ↦ div_nonneg (sub_nonneg.mpr (x.2 i)) hs_pos.le, ?_⟩
    simp only [upperPseudoMap_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
      stdSimplexSet_coe_sum]
    exact div_self hs_pos.ne'⟩
  invFun z :=
    ⟨⟨upperPseudoInv U z.1, by
      have hs_pos : 0 < ∑ j : Fin q, U j - 1 := sub_pos.mpr hU1
      rw [mem_stdSimplexSet_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [upperPseudoInv_apply]
        have hmul : (∑ j : Fin q, U j - 1) * z.1 i ≤ ∑ j : Fin q, U j - 1 :=
          mul_le_of_le_one_right hs_pos.le (stdSimplexSet_coe_le_one z i)
        linarith [hU_nonneg i]
      · simp only [upperPseudoInv_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
          stdSimplexSet_coe_sum, mul_one]
        ring⟩, fun i ↦ by
      have hs_pos : 0 < ∑ j : Fin q, U j - 1 := sub_pos.mpr hU1
      dsimp only
      rw [upperPseudoInv_apply]
      linarith [mul_nonneg hs_pos.le (stdSimplexSet_coe_nonneg z i)]⟩
  left_inv x := by
    have hs0 : ∑ j : Fin q, U j - 1 ≠ 0 := (sub_pos.mpr hU1).ne'
    ext i
    simp only [upperPseudoMap_apply, upperPseudoInv_apply, mul_div_cancel₀ _ hs0, sub_sub_cancel]
  right_inv z := by
    have hs0 : ∑ j : Fin q, U j - 1 ≠ 0 := (sub_pos.mpr hU1).ne'
    ext i
    simp only [upperPseudoMap_apply, upperPseudoInv_apply, sub_sub_cancel,
      mul_div_cancel_left₀ _ hs0]

@[simp, grind =] theorem upperPseudoEquiv_apply_coe {q : ℕ} (U : Fin q → ℝ) (hU1 : 1 < ∑ i, U i)
    (hU_nonneg : ∀ i, ∑ j, U j - 1 ≤ U i) (x : ↥(upperRestrictedSimplex q U)) :
    (upperPseudoEquiv U hU1 hU_nonneg x).1 = upperPseudoMap U x.1.1 := by
  simp [upperPseudoEquiv]

@[simp, grind =] theorem upperPseudoEquiv_symm_apply_coe {q : ℕ} (U : Fin q → ℝ)
    (hU1 : 1 < ∑ i, U i) (hU_nonneg : ∀ i, ∑ j, U j - 1 ≤ U i) (z : ↥(stdSimplexSet q)) :
    ((upperPseudoEquiv U hU1 hU_nonneg).symm z).1.1 = upperPseudoInv U z.1 := by
  simp [upperPseudoEquiv]

/-- Linear transformation matrix mapping `scheffe1Map q z` to
`scheffe1Map q (upperPseudoInv U z)` for `z ∈ stdSimplexSet q`. -/
@[expose] noncomputable def scheffe1UpperPseudoMatrix {q : ℕ} (U : Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ U i - if i = j then ∑ k : Fin q, U k - 1 else 0

theorem scheffe1UpperPseudoMatrix_def {q : ℕ} (U : Fin q → ℝ) :
    scheffe1UpperPseudoMatrix U =
      Matrix.of fun i j ↦ U i - if i = j then ∑ k : Fin q, U k - 1 else 0 := rfl

@[simp, grind =] theorem scheffe1UpperPseudoMatrix_apply {q : ℕ} (U : Fin q → ℝ) (i j : Fin q) :
    scheffe1UpperPseudoMatrix U i j = U i - if i = j then ∑ k : Fin q, U k - 1 else 0 := rfl

/-- Equivariance of `scheffe1Map q` under `upperPseudoInv U` on `stdSimplexSet q`. -/
theorem scheffe1Map_upperPseudoInv {q : ℕ} (U : Fin q → ℝ) {z : Fin q → ℝ}
    (hz : z ∈ stdSimplexSet q) :
    scheffe1Map q (upperPseudoInv U z) = scheffe1UpperPseudoMatrix U *ᵥ scheffe1Map q z := by
  ext i
  simp only [scheffe1Map_apply, upperPseudoInv_apply, Matrix.mulVec, dotProduct,
    scheffe1UpperPseudoMatrix_apply]
  have h1 : (∑ j : Fin q, (U i - if i = j then ∑ k : Fin q, U k - 1 else 0) * z j) =
      (∑ j : Fin q, U i * z j) -
        ∑ j : Fin q, (if i = j then ∑ k : Fin q, U k - 1 else 0) * z j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h2 : (∑ j : Fin q, (if i = j then ∑ k : Fin q, U k - 1 else 0) * z j) =
      (∑ k : Fin q, U k - 1) * z i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Ne.symm hbi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2, ← Finset.mul_sum, sum_eq_one_of_mem_stdSimplexSet hz, mul_one]

/-- Fisher information matrix congruence for `scheffe1Map q` under upper-bound pseudo-component
pushforward. -/
theorem infoMatrix_scheffe1Map_upperPseudo_map {q : ℕ} {U : Fin q → ℝ} (hU1 : 1 < ∑ i, U i)
    (hU_nonneg : ∀ i, ∑ j, U j - 1 ≤ U i) (ξ : DiscreteDesign ↥(stdSimplexSet q)) :
    infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe1Map q x.1)
        (ξ.map fun z ↦ ((upperPseudoEquiv U hU1 hU_nonneg).symm z).1) =
      scheffe1UpperPseudoMatrix U *
        infoMatrix (fun z : ↥(stdSimplexSet q) ↦ scheffe1Map q z.1) ξ *
        (scheffe1UpperPseudoMatrix U)ᵀ :=
  infoMatrix_map_of_mulVec ξ fun z ↦ by
    rw [upperPseudoEquiv_symm_apply_coe]
    exact scheffe1Map_upperPseudoInv U z.2

/-- Linear transformation matrix mapping `scheffe2Map q z` to
`scheffe2Map q (upperPseudoInv U z)` for `z ∈ stdSimplexSet q`. -/
@[expose] noncomputable def scheffe2UpperPseudoMatrix {q : ℕ} (U : Fin q → ℝ) :
    Matrix (Scheffe2Idx q) (Scheffe2Idx q) ℝ :=
  let s := ∑ k : Fin q, U k - 1
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ U i - if i = j then s else 0)
    0
    (Matrix.of fun p j ↦
      U p.1.1 * U p.1.2 -
        s * ((if j = p.1.2 then U p.1.1 else 0) + (if j = p.1.1 then U p.1.2 else 0)))
    ((s ^ 2) • 1)

theorem scheffe2UpperPseudoMatrix_def {q : ℕ} (U : Fin q → ℝ) :
    scheffe2UpperPseudoMatrix U =
      let s := ∑ k : Fin q, U k - 1
      Matrix.fromBlocks
        (Matrix.of fun i j ↦ U i - if i = j then s else 0)
        0
        (Matrix.of fun p j ↦
          U p.1.1 * U p.1.2 -
            s * ((if j = p.1.2 then U p.1.1 else 0) + (if j = p.1.1 then U p.1.2 else 0)))
        ((s ^ 2) • 1) := rfl

/-- Equivariance of `scheffe2Map q` under `upperPseudoInv U` on `stdSimplexSet q`. -/
theorem scheffe2Map_upperPseudoInv {q : ℕ} (U : Fin q → ℝ) {z : Fin q → ℝ}
    (hz : z ∈ stdSimplexSet q) :
    scheffe2Map q (upperPseudoInv U z) = scheffe2UpperPseudoMatrix U *ᵥ scheffe2Map q z := by
  have hsum : ∑ j : Fin q, z j = 1 := sum_eq_one_of_mem_stdSimplexSet hz
  ext (i | p)
  · simp only [scheffe2Map_inl, upperPseudoInv_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, scheffe2UpperPseudoMatrix_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, mul_one]
    have hdiag : (∑ j : Fin q, (if i = j then ∑ k : Fin q, U k - 1 else 0) * z j) =
        (∑ j : Fin q, U j - 1) * z i := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
    rw [hdiag]
    ring
  · simp only [scheffe2Map_inl, scheffe2Map_inr, upperPseudoInv_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, scheffe2UpperPseudoMatrix_def, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hA : (∑ j : Fin q, U p.1.1 * U p.1.2 * z j) = U p.1.1 * U p.1.2 := by
      rw [← Finset.mul_sum, hsum, mul_one]
    have hB : (∑ j : Fin q, (∑ j : Fin q, U j - 1) *
        (if j = p.1.2 then U p.1.1 else 0) * z j) =
        (∑ j : Fin q, U j - 1) * (U p.1.1 * z p.1.2) := by
      rw [Finset.sum_eq_single p.1.2] <;> simp +contextual [mul_assoc]
    have hC : (∑ j : Fin q, (∑ j : Fin q, U j - 1) *
        (if j = p.1.1 then U p.1.2 else 0) * z j) =
        (∑ j : Fin q, U j - 1) * (U p.1.2 * z p.1.1) := by
      rw [Finset.sum_eq_single p.1.1] <;> simp +contextual [mul_assoc]
    have hlin : (∑ j : Fin q, (U p.1.1 * U p.1.2 -
        (∑ j : Fin q, U j - 1) *
          ((if j = p.1.2 then U p.1.1 else 0) + (if j = p.1.1 then U p.1.2 else 0))) * z j) =
        U p.1.1 * U p.1.2 - (∑ j : Fin q, U j - 1) * (U p.1.1 * z p.1.2 + U p.1.2 * z p.1.1) := by
      have hsplit : (∑ j : Fin q, (U p.1.1 * U p.1.2 -
          (∑ j : Fin q, U j - 1) *
            ((if j = p.1.2 then U p.1.1 else 0) + (if j = p.1.1 then U p.1.2 else 0))) * z j) =
          (∑ j : Fin q, U p.1.1 * U p.1.2 * z j) -
          ((∑ j : Fin q, (∑ j : Fin q, U j - 1) * (if j = p.1.2 then U p.1.1 else 0) * z j) +
           (∑ j : Fin q, (∑ j : Fin q, U j - 1) * (if j = p.1.1 then U p.1.2 else 0) * z j)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, hA, hB, hC]
      ring
    have hquad : (∑ r : PairIdx q, ((∑ j : Fin q, U j - 1) ^ 2 * if p = r then (1 : ℝ) else 0) *
        (z r.1.1 * z r.1.2)) = (∑ j : Fin q, U j - 1) ^ 2 * (z p.1.1 * z p.1.2) := by
      rw [Finset.sum_eq_single p] <;> simp +contextual [eq_comm]
    rw [hlin, hquad]
    ring

/-- Fisher information matrix congruence for `scheffe2Map q` under upper-bound pseudo-component
pushforward. -/
theorem infoMatrix_scheffe2Map_upperPseudo_map {q : ℕ} {U : Fin q → ℝ} (hU1 : 1 < ∑ i, U i)
    (hU_nonneg : ∀ i, ∑ j, U j - 1 ≤ U i) (ξ : DiscreteDesign ↥(stdSimplexSet q)) :
    infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
        (ξ.map fun z ↦ ((upperPseudoEquiv U hU1 hU_nonneg).symm z).1) =
      scheffe2UpperPseudoMatrix U *
        infoMatrix (fun z : ↥(stdSimplexSet q) ↦ scheffe2Map q z.1) ξ *
        (scheffe2UpperPseudoMatrix U)ᵀ :=
  infoMatrix_map_of_mulVec ξ fun z ↦ by
    rw [upperPseudoEquiv_symm_apply_coe]
    exact scheffe2Map_upperPseudoInv U z.2

end UpperPseudoComponents

/-! ### 2. Color Photographic Dispersion Mixture Experiment -/

section PhotoDispersionExample

/-- Component lower bounds `(0.08, 0, 0.15)` in the color photographic dispersion experiment. -/
@[expose] def photoDispersionL : Fin 3 → ℝ := ![0.08, 0, 0.15]

theorem photoDispersionL_def : photoDispersionL = ![0.08, 0, 0.15] := rfl

/-- Component upper bounds `(0.43, 0.35, 0.50)` in the color photographic dispersion experiment. -/
@[expose] def photoDispersionU : Fin 3 → ℝ := ![0.43, 0.35, 0.50]

theorem photoDispersionU_def : photoDispersionU = ![0.43, 0.35, 0.50] := rfl

private lemma photoDispersion_sum_U : ∑ j : Fin 3, photoDispersionU j = 1.28 := by
  simp [Fin.sum_univ_three, photoDispersionU]; norm_num

/-- The sum of the photographic dispersion upper bounds is strictly greater than `1`. -/
theorem photoDispersion_sum_U_gt_one : 1 < ∑ i : Fin 3, photoDispersionU i := by
  rw [photoDispersion_sum_U]; norm_num

/-- Each photographic dispersion upper bound is at least `∑ j, photoDispersionU j - 1`. -/
theorem photoDispersion_sum_U_sub_one_le (i : Fin 3) :
    ∑ j : Fin 3, photoDispersionU j - 1 ≤ photoDispersionU i := by
  rw [photoDispersion_sum_U]; fin_cases i <;> simp [photoDispersionU] <;> norm_num

/-- In the photographic dispersion experiment, the upper bounds alone determine the constrained
simplex region (`boxRestrictedSimplex = upperRestrictedSimplex`). -/
theorem photoDispersion_box_eq_upper :
    boxRestrictedSimplex 3 photoDispersionL photoDispersionU =
      upperRestrictedSimplex 3 photoDispersionU := by
  refine boxRestrictedSimplex_eq_upperRestrictedSimplex fun i ↦ ?_
  rw [photoDispersion_sum_U]
  fin_cases i <;> simp [photoDispersionL, photoDispersionU] <;> norm_num

/-- Optimal second-order Scheffé design for the color photographic dispersion experiment, obtained
by pulling `scheffe2OptimalDesign 3` back through `upperPseudoEquiv`. -/
@[expose] noncomputable def photoDispersionOptimalDesign : DiscreteDesign ↥(stdSimplexSet 3) :=
  (scheffe2OptimalDesign 3).map fun z : ↥(stdSimplexSet 3) ↦
    ((upperPseudoEquiv photoDispersionU photoDispersion_sum_U_gt_one
      photoDispersion_sum_U_sub_one_le).symm z).1

theorem photoDispersionOptimalDesign_def :
    photoDispersionOptimalDesign =
      (scheffe2OptimalDesign 3).map fun z : ↥(stdSimplexSet 3) ↦
        ((upperPseudoEquiv photoDispersionU photoDispersion_sum_U_gt_one
          photoDispersion_sum_U_sub_one_le).symm z).1 := rfl

private lemma map_apply_of_injective {X Y : Type*} {σ : X → Y} (hσ : Function.Injective σ)
    (ξ : DiscreteDesign X) (z : X) : ξ.map σ (σ z) = ξ z := by
  classical
  rw [DiscreteDesign.map_apply]
  by_cases hz : z ∈ ξ.support
  · rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hxz
      have hne : σ x ≠ σ z := fun h ↦ hxz (hσ h)
      simp [hne]
    · intro hnot; exact (hnot hz).elim
  · have hz0 : ξ z = 0 := by by_contra hne; exact hz (ξ.mem_support_iff.mpr hne)
    rw [hz0]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hxz : x = z
      · subst hxz; simp [hz0]
      · have hne : σ x ≠ σ z := fun h ↦ hxz (hσ h)
        simp [hne]

/-- `photoDispersionOptimalDesign` is supported inside the photographic dispersion box region
and assigns weight `17 / 99` to `(0.43, 0.35, 0.22)`, `(0.43, 0.07, 0.50)`, `(0.15, 0.35, 0.50)`
and weight `16 / 99` to `(0.43, 0.21, 0.36)`, `(0.29, 0.35, 0.36)`, `(0.29, 0.21, 0.50)`. -/
theorem photoDispersionOptimalDesign_support_and_weights :
    (∀ x ∈ photoDispersionOptimalDesign.support,
      x ∈ boxRestrictedSimplex 3 photoDispersionL photoDispersionU) ∧
      (∃ (x₁ x₂ x₃ x₄ x₅ x₆ : ↥(stdSimplexSet 3)),
        x₁.1 = ![0.43, 0.35, 0.22] ∧ photoDispersionOptimalDesign x₁ = 17 / 99 ∧
        x₂.1 = ![0.43, 0.07, 0.50] ∧ photoDispersionOptimalDesign x₂ = 17 / 99 ∧
        x₃.1 = ![0.15, 0.35, 0.50] ∧ photoDispersionOptimalDesign x₃ = 17 / 99 ∧
        x₄.1 = ![0.43, 0.21, 0.36] ∧ photoDispersionOptimalDesign x₄ = 16 / 99 ∧
        x₅.1 = ![0.29, 0.35, 0.36] ∧ photoDispersionOptimalDesign x₅ = 16 / 99 ∧
        x₆.1 = ![0.29, 0.21, 0.50] ∧ photoDispersionOptimalDesign x₆ = 16 / 99) := by
  classical
  let e := (upperPseudoEquiv photoDispersionU photoDispersion_sum_U_gt_one
    photoDispersion_sum_U_sub_one_le).symm
  let σ : ↥(stdSimplexSet 3) → ↥(stdSimplexSet 3) := fun z ↦ (e z).1
  have hσ_inj : Function.Injective σ :=
    Subtype.val_injective.comp e.injective
  have hsupp : ∀ x ∈ photoDispersionOptimalDesign.support,
      x ∈ boxRestrictedSimplex 3 photoDispersionL photoDispersionU := by
    intro x hx
    rw [photoDispersion_box_eq_upper]
    have hx' := DiscreteDesign.map_support_subset σ (scheffe2OptimalDesign 3) hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx'
    exact (e z).2
  have hr1 : scheffe2OptimalDesign 3 (simplexVertex 3 0) = 17 / 99 ∧
      scheffe2OptimalDesign 3 (simplexVertex 3 1) = 17 / 99 ∧
      scheffe2OptimalDesign 3 (simplexVertex 3 2) = 17 / 99 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [scheffe2OptimalDesign_apply_simplexVertex, scheffe2OptR1_def]; norm_num
  let p₀₁ : PairIdx 3 := ⟨(0, 1), by decide⟩
  let p₀₂ : PairIdx 3 := ⟨(0, 2), by decide⟩
  let p₁₂ : PairIdx 3 := ⟨(1, 2), by decide⟩
  have hr2 : scheffe2OptimalDesign 3 (simplexMidpoint 3 p₀₁) = 16 / 99 ∧
      scheffe2OptimalDesign 3 (simplexMidpoint 3 p₀₂) = 16 / 99 ∧
      scheffe2OptimalDesign 3 (simplexMidpoint 3 p₁₂) = 16 / 99 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [scheffe2OptimalDesign_apply_simplexMidpoint, scheffe2OptR2_def]; norm_num
  have hcoord : ∀ (z : ↥(stdSimplexSet 3)) (v : Fin 3 → ℝ),
      (∀ i : Fin 3, upperPseudoInv photoDispersionU z.1 i = v i) → (σ z).1 = v := by
    intro z v hv
    ext i
    dsimp only [σ, e]
    rw [upperPseudoEquiv_symm_apply_coe]
    exact hv i
  refine ⟨hsupp, σ (simplexVertex 3 2), σ (simplexVertex 3 1), σ (simplexVertex 3 0),
    σ (simplexMidpoint 3 p₁₂), σ (simplexMidpoint 3 p₀₂), σ (simplexMidpoint 3 p₀₁),
    ?_, (map_apply_of_injective hσ_inj _ _).trans hr1.2.2,
    ?_, (map_apply_of_injective hσ_inj _ _).trans hr1.2.1,
    ?_, (map_apply_of_injective hσ_inj _ _).trans hr1.1,
    ?_, (map_apply_of_injective hσ_inj _ _).trans hr2.2.2,
    ?_, (map_apply_of_injective hσ_inj _ _).trans hr2.2.1,
    ?_, (map_apply_of_injective hσ_inj _ _).trans hr2.1⟩
  · refine hcoord _ _ fun i ↦ ?_
    simp only [upperPseudoInv_apply, photoDispersion_sum_U, simplexVertex_apply]
    fin_cases i <;> simp [photoDispersionU]; norm_num
  · refine hcoord _ _ fun i ↦ ?_
    simp only [upperPseudoInv_apply, photoDispersion_sum_U, simplexVertex_apply]
    fin_cases i <;> simp [photoDispersionU]; norm_num
  · refine hcoord _ _ fun i ↦ ?_
    simp only [upperPseudoInv_apply, photoDispersion_sum_U, simplexVertex_apply]
    fin_cases i <;> simp [photoDispersionU]; norm_num
  · refine hcoord _ _ fun i ↦ ?_
    simp only [upperPseudoInv_apply, photoDispersion_sum_U, simplexMidpoint_apply, p₁₂]
    fin_cases i <;> simp [photoDispersionU] <;> norm_num
  · refine hcoord _ _ fun i ↦ ?_
    simp only [upperPseudoInv_apply, photoDispersion_sum_U, simplexMidpoint_apply, p₀₂]
    fin_cases i <;> simp [photoDispersionU] <;> norm_num
  · refine hcoord _ _ fun i ↦ ?_
    simp only [upperPseudoInv_apply, photoDispersion_sum_U, simplexMidpoint_apply, p₀₁]
    fin_cases i <;> simp [photoDispersionU] <;> norm_num

/-- Exact `q = 3` discriminant `scheffe2Disc 3 r₂ = (585 / 4) * r₂ ^ 2 - 24 * r₂ + 64`, contrasting
with the printed coefficient `2313 / 4` in `template.tex` line 590 at `r₂ = 16 / 99`. -/
theorem photoDispersion_disc_erratum :
    (∀ r₂ : ℝ, scheffe2Disc 3 r₂ = (585 / 4) * r₂ ^ 2 - 24 * r₂ + 64) ∧
      scheffe2Disc 3 (16 / 99) ≠ (2313 / 4) * (16 / 99 : ℝ) ^ 2 - 24 * (16 / 99) + 64 := by
  refine ⟨fun r₂ ↦ ?_, ?_⟩
  · rw [scheffe2Disc_def]; norm_num
  · rw [scheffe2Disc_def]; norm_num

end PhotoDispersionExample

/-! ### 3. $D$-Efficiency and $K$-Efficiency Comparisons -/

section Efficiency

/-- Relative $D$-efficiency `(\det M(\xi_K) / \det M(\xi_D))^{1/p}` of a design `ξ_K` against a
reference design `ξ_D` for a `p`-parameter linear model `f : X → ι → ℝ`. -/
@[expose] noncomputable def dEfficiency {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ_K ξ_D : DiscreteDesign X) : ℝ :=
  ((infoMatrix f ξ_K).det / (infoMatrix f ξ_D).det) ^ ((1 : ℝ) / (Fintype.card ι : ℝ))

theorem dEfficiency_def {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ_K ξ_D : DiscreteDesign X) :
    dEfficiency f ξ_K ξ_D =
      ((infoMatrix f ξ_K).det / (infoMatrix f ξ_D).det) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) := rfl

/-- Relative $K$-efficiency `(\kappa_2(M(\xi_K)) / \kappa_2(M(\xi_D)))^{1/p}` of a design `ξ_D`
against a reference design `ξ_K` for a `p`-parameter linear model `f : X → ι → ℝ`. -/
@[expose] noncomputable def kEfficiency {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ_D ξ_K : DiscreteDesign X) : ℝ :=
  ((infoMatrix f ξ_K).l2CondNumber / (infoMatrix f ξ_D).l2CondNumber) ^
    ((1 : ℝ) / (Fintype.card ι : ℝ))

theorem kEfficiency_def {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ_D ξ_K : DiscreteDesign X) :
    kEfficiency f ξ_D ξ_K =
      ((infoMatrix f ξ_K).l2CondNumber / (infoMatrix f ξ_D).l2CondNumber) ^
        ((1 : ℝ) / (Fintype.card ι : ℝ)) := rfl

/-- Relative $D$-efficiency `dEfficiency f ξ_K ξ_D` is always nonnegative. -/
theorem dEfficiency_nonneg {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ_K ξ_D : DiscreteDesign X) :
    0 ≤ dEfficiency f ξ_K ξ_D :=
  Real.rpow_nonneg
    (div_nonneg (infoMatrix_posSemidef f ξ_K).det_nonneg (infoMatrix_posSemidef f ξ_D).det_nonneg) _

/-- Relative $K$-efficiency `kEfficiency f ξ_D ξ_K` is always nonnegative. -/
theorem kEfficiency_nonneg {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ_D ξ_K : DiscreteDesign X) :
    0 ≤ kEfficiency f ξ_D ξ_K :=
  Real.rpow_nonneg
    (div_nonneg (Matrix.l2CondNumber_nonneg _) (Matrix.l2CondNumber_nonneg _)) _

/-- Whenever `ξ_K` is locally $K$-optimal and `infoMatrix f ξ_D` is positive definite, the
relative $K$-efficiency `kEfficiency f ξ_D ξ_K` is at most `1`. -/
theorem kEfficiency_le_one_of_isLocallyKOptimal {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : X → ι → ℝ} {ξ_D ξ_K : DiscreteDesign X}
    (hopt : IsLocallyKOptimal f ξ_K) (hD : (infoMatrix f ξ_D).PosDef) :
    kEfficiency f ξ_D ξ_K ≤ 1 := by
  by_cases hι : Nonempty ι
  · let _ : Nonempty ι := hι
    have hD_pos : 0 < (infoMatrix f ξ_D).l2CondNumber :=
      lt_of_lt_of_le zero_lt_one (Matrix.one_le_l2CondNumber hD.isUnit)
    have hratio_nn : 0 ≤ (infoMatrix f ξ_K).l2CondNumber / (infoMatrix f ξ_D).l2CondNumber :=
      div_nonneg (Matrix.l2CondNumber_nonneg _) hD_pos.le
    have hratio_le : (infoMatrix f ξ_K).l2CondNumber / (infoMatrix f ξ_D).l2CondNumber ≤ 1 :=
      (div_le_one hD_pos).mpr (hopt.2 ξ_D hD)
    exact Real.rpow_le_one hratio_nn hratio_le (div_nonneg zero_le_one (Nat.cast_nonneg _))
  · rw [not_nonempty_iff] at hι
    rw [kEfficiency_def, Fintype.card_eq_zero]
    simp

/-- Uniform 6-point `{3, 2}`-lattice $D$-optimal design assigning weight `1 / 6` to each vertex and
edge midpoint of `stdSimplexSet 3`. -/
@[expose] noncomputable def scheffe2ThreeDOptimalDesign : DiscreteDesign ↥(stdSimplexSet 3) :=
  scheffe2SymmDesign 3 (1 / 6) (1 / 6) (by norm_num) (by norm_num)
    (by rw [card_pairIdx_cast]; norm_num)

theorem scheffe2ThreeDOptimalDesign_def :
    scheffe2ThreeDOptimalDesign =
      scheffe2SymmDesign 3 (1 / 6) (1 / 6) (by norm_num) (by norm_num)
        (by rw [card_pairIdx_cast]; norm_num) := rfl

private lemma sum_pairIdx_three (g : PairIdx 3 → ℝ) :
    (∑ p : PairIdx 3, g p) =
      g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(1, 2), by decide⟩ := by
  have hu : (Finset.univ : Finset (PairIdx 3)) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by
    ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp
  rw [hu]; simp [add_assoc]

/-- Exact determinant `r₁ ^ 3 * (r₂ / 16) ^ 3` of the `6 × 6` symmetric second-order Scheffé
information matrix `scheffe2InfoBlockMatrix 3 r₁ r₂` for all `r₁, r₂ : ℝ`. -/
theorem det_scheffe2InfoBlockMatrix_three (r₁ r₂ : ℝ) :
    (scheffe2InfoBlockMatrix 3 r₁ r₂).det = r₁ ^ 3 * (r₂ / 16) ^ 3 := by
  let L₀ : Matrix (Scheffe2Idx 3) (Scheffe2Idx 3) ℝ :=
    Matrix.fromBlocks 1 0 ((-2 : ℝ) • scheffe2M2 3) 1
  have hL₀_det : L₀.det = 1 := by
    dsimp only [L₀]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hmul : scheffe2InfoBlockMatrix 3 r₁ r₂ * L₀ =
      Matrix.fromBlocks (r₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ((r₂ / 8) • (scheffe2M2 3)ᵀ)
        0 ((r₂ / 16) • (1 : Matrix (PairIdx 3) (PairIdx 3) ℝ)) := by
    ext (i | p) (j | p')
    · simp only [L₀, Matrix.mul_apply, Fintype.sum_sum_type, scheffe2InfoBlockMatrix_inl_inl,
        scheffe2InfoBlockMatrix_inl_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply, Matrix.smul_apply, scheffe2M2_apply, smul_eq_mul,
        Fin.sum_univ_three, sum_pairIdx_three]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · simp only [L₀, Matrix.mul_apply, Fintype.sum_sum_type, scheffe2InfoBlockMatrix_inl_inl,
        scheffe2InfoBlockMatrix_inl_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.smul_apply,
        Matrix.transpose_apply, scheffe2M2_apply, Matrix.one_apply, smul_eq_mul, sum_pairIdx_three]
      fin_cases i <;> rcases p' with ⟨⟨a, b⟩, hab⟩ <;>
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp
    · simp only [L₀, Matrix.mul_apply, Fintype.sum_sum_type, scheffe2InfoBlockMatrix_inr_inl,
        scheffe2InfoBlockMatrix_inr_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply, Matrix.smul_apply, scheffe2M2_apply, Matrix.zero_apply, smul_eq_mul,
        Fin.sum_univ_three, sum_pairIdx_three]
      rcases p with ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | (fin_cases j <;> simp <;> ring)
    · simp only [L₀, Matrix.mul_apply, Fintype.sum_sum_type, scheffe2InfoBlockMatrix_inr_inl,
        scheffe2InfoBlockMatrix_inr_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, sum_pairIdx_three]
      rcases p with ⟨⟨a, b⟩, hab⟩; rcases p' with ⟨⟨c, d⟩, hcd⟩
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
        (fin_cases c <;> fin_cases d <;> first | exact absurd hcd (by decide) | simp)
  have hprod : (scheffe2InfoBlockMatrix 3 r₁ r₂ * L₀).det = r₁ ^ 3 * (r₂ / 16) ^ 3 := by
    rw [hmul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul,
      Matrix.det_one, Matrix.det_one, Fintype.card_fin, card_pairIdx]
    norm_num
  rw [Matrix.det_mul, hL₀_det, mul_one] at hprod
  exact hprod

private lemma sqrt_1088_bounds :
    (32984 / 1000 : ℝ) < Real.sqrt 1088 ∧ Real.sqrt 1088 < 32985 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32984 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32985 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_41_bounds :
    (6403 / 1000 : ℝ) < Real.sqrt 41 ∧ Real.sqrt 41 < 6404 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6403 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6404 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma l2CondNumber_scheffe2OptimalDesign_three :
    (infoMatrix (fun x : ↥(stdSimplexSet 3) ↦ scheffe2Map 3 x.1)
      (scheffe2OptimalDesign 3)).l2CondNumber = 33 + Real.sqrt 1088 := by
  rw [scheffe2OptimalDesign_def, infoMatrix_scheffe2SymmDesign,
    l2CondNumber_scheffe2InfoBlockMatrix (by decide) (scheffe2OptR1_pos 3) (scheffe2OptR2_pos 3)
      (scheffe2OptR1_R2_sum_eq_one 3),
    scheffe2LambdaMax_def, scheffe2LambdaMin_def]
  have hdisc : scheffe2Disc 3 (scheffe2OptR2 3) = (8 / 33 : ℝ) ^ 2 * 1088 := by
    rw [scheffe2Disc_def, scheffe2OptR2_def]; norm_num
  have hsqrt : Real.sqrt (scheffe2Disc 3 (scheffe2OptR2 3)) = (8 / 33 : ℝ) * Real.sqrt 1088 := by
    rw [hdisc, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hr2 : ((3 : ℕ) : ℝ) / 2 * scheffe2OptR2 3 + 8 = (8 / 33 : ℝ) * 34 := by
    rw [scheffe2OptR2_def]; norm_num
  have hsq1088 : Real.sqrt 1088 ^ 2 = 1088 := Real.sq_sqrt (by norm_num)
  have hden_ne : -((8 / 33 : ℝ) * Real.sqrt 1088) + (8 / 33 : ℝ) * 34 ≠ 0 := by
    linarith [sqrt_1088_bounds.2]
  rw [hsqrt, add_assoc, add_assoc, hr2,
    div_div_div_cancel_right₀ (by norm_num : (16 * ((3 : ℕ) : ℝ)) ≠ 0),
    div_eq_iff hden_ne]
  linear_combination (8 / 33 : ℝ) * hsq1088

private lemma l2CondNumber_scheffe2ThreeDOptimalDesign :
    (infoMatrix (fun x : ↥(stdSimplexSet 3) ↦ scheffe2Map 3 x.1)
      scheffe2ThreeDOptimalDesign).l2CondNumber = (1057 + 165 * Real.sqrt 41) / 32 := by
  rw [scheffe2ThreeDOptimalDesign_def, infoMatrix_scheffe2SymmDesign,
    l2CondNumber_scheffe2InfoBlockMatrix (by decide) (by norm_num) (by norm_num)
      (by rw [card_pairIdx_cast]; norm_num),
    scheffe2LambdaMax_def, scheffe2LambdaMin_def]
  have hdisc : scheffe2Disc 3 (1 / 6) = (5 / 4 : ℝ) ^ 2 * 41 := by
    rw [scheffe2Disc_def]; norm_num
  have hsqrt : Real.sqrt (scheffe2Disc 3 (1 / 6)) = (5 / 4 : ℝ) * Real.sqrt 41 := by
    rw [hdisc, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hnum_eq : 5 / 4 * Real.sqrt 41 + ((3 : ℕ) : ℝ) / 2 * (1 / 6) + 8 =
      (33 + 5 * Real.sqrt 41) / 4 := by push_cast; ring
  have hden_eq : -(5 / 4 * Real.sqrt 41) + ((3 : ℕ) : ℝ) / 2 * (1 / 6) + 8 =
      (33 - 5 * Real.sqrt 41) / 4 := by push_cast; ring
  have hden_pos : 0 < (33 - 5 * Real.sqrt 41) / 4 := by linarith [sqrt_41_bounds.2]
  rw [hsqrt, div_div_div_cancel_right₀ (by norm_num : (16 * ((3 : ℕ) : ℝ)) ≠ 0),
    hnum_eq, hden_eq, div_eq_iff hden_pos.ne']
  linear_combination (825 / 128 : ℝ) * hsq41

/-- For `q = 3` (`p = 6`), the relative $D$-efficiency of `scheffe2OptimalDesign 3` with respect
to `scheffe2ThreeDOptimalDesign` equals `(1088 / 1089) ^ (1 / 2)` and lies strictly in
`(0.9995, 0.9996)`. -/
theorem dEfficiency_scheffe2_three :
    let f3 : ↥(stdSimplexSet 3) → Scheffe2Idx 3 → ℝ := fun x ↦ scheffe2Map 3 x.1
    dEfficiency f3 (scheffe2OptimalDesign 3) scheffe2ThreeDOptimalDesign =
        (1088 / 1089 : ℝ) ^ ((1 : ℝ) / 2) ∧
      (0.9995 : ℝ) < dEfficiency f3 (scheffe2OptimalDesign 3) scheffe2ThreeDOptimalDesign ∧
      dEfficiency f3 (scheffe2OptimalDesign 3) scheffe2ThreeDOptimalDesign < 0.9996 := by
  intro f3
  have hcard : (Fintype.card (Scheffe2Idx 3) : ℝ) = 6 := by
    rw [card_scheffe2Idx]; norm_num
  have hdetK : (infoMatrix f3 (scheffe2OptimalDesign 3)).det =
      (17 / 99 : ℝ) ^ 3 * (1 / 99) ^ 3 := by
    dsimp only [f3]
    rw [scheffe2OptimalDesign_def, infoMatrix_scheffe2SymmDesign,
      det_scheffe2InfoBlockMatrix_three, scheffe2OptR1_def, scheffe2OptR2_def]
    norm_num
  have hdetD : (infoMatrix f3 scheffe2ThreeDOptimalDesign).det =
      (1 / 6 : ℝ) ^ 3 * (1 / 96) ^ 3 := by
    dsimp only [f3]
    rw [scheffe2ThreeDOptimalDesign_def, infoMatrix_scheffe2SymmDesign,
      det_scheffe2InfoBlockMatrix_three]
    norm_num
  have hratio : (infoMatrix f3 (scheffe2OptimalDesign 3)).det /
      (infoMatrix f3 scheffe2ThreeDOptimalDesign).det = (1088 / 1089 : ℝ) ^ (3 : ℝ) := by
    rw [hdetK, hdetD]; norm_num
  have heff : dEfficiency f3 (scheffe2OptimalDesign 3) scheffe2ThreeDOptimalDesign =
      (1088 / 1089 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [dEfficiency_def, hcard, hratio, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨heff, ?_, ?_⟩
  · rw [heff, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.9995)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [heff, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.9996)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- For `q = 3` (`p = 6`), the relative $K$-efficiency of `scheffe2ThreeDOptimalDesign` with
respect to `scheffe2OptimalDesign 3` lies strictly in `(0.9998, 0.9999)`. -/
theorem kEfficiency_scheffe2_three :
    let f3 : ↥(stdSimplexSet 3) → Scheffe2Idx 3 → ℝ := fun x ↦ scheffe2Map 3 x.1
    (0.9998 : ℝ) < kEfficiency f3 scheffe2ThreeDOptimalDesign (scheffe2OptimalDesign 3) ∧
      kEfficiency f3 scheffe2ThreeDOptimalDesign (scheffe2OptimalDesign 3) < 0.9999 := by
  intro f3
  have hcard : (Fintype.card (Scheffe2Idx 3) : ℝ) = 6 := by
    rw [card_scheffe2Idx]; norm_num
  have hK : (infoMatrix f3 (scheffe2OptimalDesign 3)).l2CondNumber = 33 + Real.sqrt 1088 :=
    l2CondNumber_scheffe2OptimalDesign_three
  have hD : (infoMatrix f3 scheffe2ThreeDOptimalDesign).l2CondNumber =
      (1057 + 165 * Real.sqrt 41) / 32 :=
    l2CondNumber_scheffe2ThreeDOptimalDesign
  obtain ⟨h1088_lo, h1088_hi⟩ := sqrt_1088_bounds
  obtain ⟨h41_lo, h41_hi⟩ := sqrt_41_bounds
  have hD_pos : 0 < (infoMatrix f3 scheffe2ThreeDOptimalDesign).l2CondNumber := by
    rw [hD]; linarith
  have hK_nn : 0 ≤ (infoMatrix f3 (scheffe2OptimalDesign 3)).l2CondNumber := by
    rw [hK]; linarith
  have hratio_lo : (0.9998 : ℝ) ^ (6 : ℝ) <
      (infoMatrix f3 (scheffe2OptimalDesign 3)).l2CondNumber /
        (infoMatrix f3 scheffe2ThreeDOptimalDesign).l2CondNumber := by
    rw [lt_div_iff₀ hD_pos, hK, hD]
    nlinarith
  have hratio_hi : (infoMatrix f3 (scheffe2OptimalDesign 3)).l2CondNumber /
      (infoMatrix f3 scheffe2ThreeDOptimalDesign).l2CondNumber < (0.9999 : ℝ) ^ (6 : ℝ) := by
    rw [div_lt_iff₀ hD_pos, hK, hD]
    nlinarith
  rw [kEfficiency_def, hcard]
  refine ⟨?_, ?_⟩
  · have h := Real.rpow_lt_rpow (by norm_num) hratio_lo (by norm_num : (0 : ℝ) < 1 / 6)
    rwa [← Real.rpow_mul (by norm_num), show (6 : ℝ) * (1 / 6) = 1 by norm_num,
      Real.rpow_one] at h
  · have h := Real.rpow_lt_rpow (div_nonneg hK_nn hD_pos.le) hratio_hi
      (by norm_num : (0 : ℝ) < 1 / 6)
    rwa [← Real.rpow_mul (by norm_num), show (6 : ℝ) * (1 / 6) = 1 by norm_num,
      Real.rpow_one] at h

end Efficiency

/-! ### 4. Full-Simplex Counterexample for $q = 3$ -/

section CentroidCounterexample

private lemma scheffe2Map_simplexCentroid_three :
    scheffe2Map 3 (simplexCentroid 3).1 =
      Sum.elim (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (fun _ : PairIdx 3 ↦ (1 / 9 : ℝ)) := by
  ext (i | p) <;> simp [simplexCentroid_apply]; norm_num

private lemma inner_scheffe2Map_simplexCentroid_three (w : EuclideanSpace ℝ (Scheffe2Idx 3)) :
    ⟪w, WithLp.toLp 2 (scheffe2Map 3 (simplexCentroid 3).1)⟫_ℝ =
      (1 / 3 : ℝ) * ∑ i : Fin 3, w (Sum.inl i) +
        (1 / 9 : ℝ) * ∑ p : PairIdx 3, w (Sum.inr p) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    scheffe2Map_simplexCentroid_three, WithLp.ofLp_toLp, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

private lemma norm_sq_scheffe2Map_simplexCentroid_three :
    ‖WithLp.toLp 2 (scheffe2Map 3 (simplexCentroid 3).1)‖ ^ 2 = 10 / 27 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [Finset.sum_const, card_pairIdx]
  norm_num

private lemma centroid_mix_par_lower_bound (α β : ℝ) :
    let w_par : EuclideanSpace ℝ (Scheffe2Idx 3) :=
      WithLp.toLp 2 (Sum.elim (fun _ : Fin 3 ↦ α) (fun _ : PairIdx 3 ↦ β))
    (13 / 2500 : ℝ) * ‖w_par‖ ^ 2 ≤
      (99 / 100 : ℝ) *
        ⟪w_par, (scheffe2InfoBlockMatrix 3 (scheffe2OptR1 3) (scheffe2OptR2 3)).toEuclideanLin
          w_par⟫_ℝ +
      (1 / 100 : ℝ) * ⟪w_par, WithLp.toLp 2 (scheffe2Map 3 (simplexCentroid 3).1)⟫_ℝ ^ 2 := by
  intro w_par
  have hnorm : ‖w_par‖ ^ 2 = 3 * α ^ 2 + 3 * β ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp [w_par, Finset.sum_const, card_pairIdx, Real.norm_eq_abs, sq_abs]
  have hquad : ⟪w_par,
      (scheffe2InfoBlockMatrix 3 (scheffe2OptR1 3) (scheffe2OptR2 3)).toEuclideanLin w_par⟫_ℝ =
      α ^ 2 + (8 / 33 : ℝ) * α * β + (1 / 33 : ℝ) * β ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    dsimp only [w_par]
    rw [WithLp.ofLp_toLp, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      scheffe2InfoBlockMatrix_inl_inl, scheffe2InfoBlockMatrix_inl_inr,
      scheffe2InfoBlockMatrix_inr_inl, scheffe2InfoBlockMatrix_inr_inr, Matrix.mulVec]
    rw [scheffe2OptR1_def, scheffe2OptR2_def]
    norm_num [Fin.sum_univ_three, sum_pairIdx_three]
    ring
  have hcent : ⟪w_par, WithLp.toLp 2 (scheffe2Map 3 (simplexCentroid 3).1)⟫_ℝ = α + β / 3 := by
    rw [inner_scheffe2Map_simplexCentroid_three]
    simp [w_par, Finset.sum_const, card_pairIdx]
    ring
  rw [hnorm, hquad, hcent]
  nlinarith [sq_nonneg (2775 * α + 349 * β)]

private lemma centroid_mix_perp_lower_bound {x : Fin 3 → ℝ} (hx : ∑ i : Fin 3, x i = 0)
    (y : PairIdx 3 → ℝ) :
    let w_perp : EuclideanSpace ℝ (Scheffe2Idx 3) := WithLp.toLp 2 (Sum.elim x y)
    (13 / 2500 : ℝ) * ‖w_perp‖ ^ 2 ≤
      (99 / 100 : ℝ) *
        ⟪w_perp, (scheffe2InfoBlockMatrix 3 (scheffe2OptR1 3) (scheffe2OptR2 3)).toEuclideanLin
          w_perp⟫_ℝ := by
  intro w_perp
  have hnorm : ‖w_perp‖ ^ 2 = (∑ i : Fin 3, x i ^ 2) + ∑ p : PairIdx 3, y p ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp [w_perp, Real.norm_eq_abs, sq_abs]
  have hquad : ⟪w_perp,
      (scheffe2InfoBlockMatrix 3 (scheffe2OptR1 3) (scheffe2OptR2 3)).toEuclideanLin w_perp⟫_ℝ =
      (7 / 33 : ℝ) * (∑ i : Fin 3, x i ^ 2) +
        (4 / 99 : ℝ) * (∑ p : PairIdx 3, y p * (x p.1.1 + x p.1.2)) +
        (1 / 99 : ℝ) * (∑ p : PairIdx 3, y p ^ 2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    dsimp only [w_perp]
    rw [WithLp.ofLp_toLp, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      scheffe2InfoBlockMatrix_inl_inl, scheffe2InfoBlockMatrix_inl_inr,
      scheffe2InfoBlockMatrix_inr_inl, scheffe2InfoBlockMatrix_inr_inr, Matrix.mulVec]
    rw [scheffe2OptR1_def, scheffe2OptR2_def]
    norm_num [Fin.sum_univ_three, sum_pairIdx_three]
    have hx0 : x 0 + x 1 + x 2 = 0 := by simpa [Fin.sum_univ_three] using hx
    linear_combination (4 / 99 : ℝ) * (x 0 + x 1 + x 2) * hx0
  have hcross_sq : (∑ p : PairIdx 3, y p * (x p.1.1 + x p.1.2)) ^ 2 ≤
      (∑ p : PairIdx 3, y p ^ 2) * ∑ i : Fin 3, x i ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (fun p ↦ x p.1.1 + x p.1.2)
    have hpair_eq : (∑ p : PairIdx 3, (x p.1.1 + x p.1.2) ^ 2) = ∑ i : Fin 3, x i ^ 2 := by
      have hx0 : x 0 + x 1 + x 2 = 0 := by simpa [Fin.sum_univ_three] using hx
      have h2 := two_mul_scheffe2CrossSum 3 x
      rw [scheffe2CrossSum_def, Fin.sum_univ_three, Fin.sum_univ_three, hx0] at h2
      have hexp : (∑ p : PairIdx 3, (x p.1.1 + x p.1.2) ^ 2) =
          (∑ p : PairIdx 3, (x p.1.1 ^ 2 + x p.1.2 ^ 2)) +
            2 * ∑ p : PairIdx 3, x p.1.1 * x p.1.2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      have hdiag : (∑ p : PairIdx 3, (x p.1.1 ^ 2 + x p.1.2 ^ 2)) =
          2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        rw [sum_pairIdx_three]; dsimp; ring
      rw [hexp, hdiag, Fin.sum_univ_three]; linarith
    rwa [hpair_eq] at hcs
  rw [hnorm, hquad]
  set Sx := ∑ i : Fin 3, x i ^ 2
  set Sy := ∑ p : PairIdx 3, y p ^ 2
  set C := ∑ p : PairIdx 3, y p * (x p.1.1 + x p.1.2)
  have hSy : 0 ≤ Sy := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg (25 * C + 6 * Sy)]

/-- On the full simplex `↥(stdSimplexSet 3)`, mixing `1 / 100` mass at the centroid
`(1/3, 1/3, 1/3)` into `scheffe2OptimalDesign 3` yields a positive-definite information matrix
with strictly smaller spectral condition number, refuting global $K$-optimality of
`scheffe2OptimalDesign 3` on `↥(stdSimplexSet 3)`. -/
theorem scheffe2OptimalDesign_three_not_kOptimal_on_full_simplex :
    let f3 : ↥(stdSimplexSet 3) → Scheffe2Idx 3 → ℝ := fun x ↦ scheffe2Map 3 x.1
    let ξ_cent : DiscreteDesign ↥(stdSimplexSet 3) :=
      DiscreteDesign.mix (scheffe2OptimalDesign 3) (DiscreteDesign.dirac (simplexCentroid 3))
        (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (1 / 100 : ℝ) ≤ 1)
    (infoMatrix f3 ξ_cent).PosDef ∧
      (infoMatrix f3 ξ_cent).l2CondNumber <
        (infoMatrix f3 (scheffe2OptimalDesign 3)).l2CondNumber ∧
      ¬ IsLocallyKOptimal f3 (scheffe2OptimalDesign 3) := by
  intro f3 ξ_cent
  let M₀ : Matrix (Scheffe2Idx 3) (Scheffe2Idx 3) ℝ :=
    scheffe2InfoBlockMatrix 3 (scheffe2OptR1 3) (scheffe2OptR2 3)
  have hM_cent : infoMatrix f3 ξ_cent =
      (99 / 100 : ℝ) • M₀ + (1 / 100 : ℝ) • elemInfoMatrix (f3 (simplexCentroid 3)) := by
    dsimp only [ξ_cent, M₀, f3]
    rw [infoMatrix_mix, infoMatrix_dirac, scheffe2OptimalDesign_def, infoMatrix_scheffe2SymmDesign]
    norm_num
  have hquad_cent : ∀ w : EuclideanSpace ℝ (Scheffe2Idx 3),
      ⟪w, (infoMatrix f3 ξ_cent).toEuclideanLin w⟫_ℝ =
        (99 / 100 : ℝ) * ⟪w, M₀.toEuclideanLin w⟫_ℝ +
          (1 / 100 : ℝ) * ⟪w, WithLp.toLp 2 (f3 (simplexCentroid 3))⟫_ℝ ^ 2 := fun w ↦ by
    rw [hM_cent, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      dotProduct_elemInfoMatrix_mulVec, dotProduct_comm]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hlow : ∀ w : EuclideanSpace ℝ (Scheffe2Idx 3),
      (13 / 2500 : ℝ) * ‖w‖ ^ 2 ≤ ⟪w, (infoMatrix f3 ξ_cent).toEuclideanLin w⟫_ℝ := by
    intro w
    let α : ℝ := (∑ i : Fin 3, w (Sum.inl i)) / 3
    let β : ℝ := (∑ p : PairIdx 3, w (Sum.inr p)) / 3
    let w_par : EuclideanSpace ℝ (Scheffe2Idx 3) :=
      WithLp.toLp 2 (Sum.elim (fun _ : Fin 3 ↦ α) (fun _ : PairIdx 3 ↦ β))
    let w_perp : EuclideanSpace ℝ (Scheffe2Idx 3) :=
      WithLp.toLp 2 (Sum.elim (fun i ↦ w (Sum.inl i) - α) (fun p ↦ w (Sum.inr p) - β))
    have hx_sum : ∑ i : Fin 3, (w (Sum.inl i) - α) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, α]; ring
    have hy_sum : ∑ p : PairIdx 3, (w (Sum.inr p) - β) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_pairIdx,
        nsmul_eq_mul, β]; norm_num; ring
    have hw_eq : w = w_par + w_perp := by ext (i | p) <;> simp [w_par, w_perp]
    have horth : ∀ u v : ℝ,
        ⟪WithLp.toLp 2 (Sum.elim (fun _ : Fin 3 ↦ u) (fun _ : PairIdx 3 ↦ v)), w_perp⟫_ℝ = 0 := by
      intro u v; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      dsimp only [w_perp]; simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        ← Finset.mul_sum, hx_sum, hy_sum, mul_zero, add_zero]
    have hnorm_split : ‖w‖ ^ 2 = ‖w_par‖ ^ 2 + ‖w_perp‖ ^ 2 := by
      rw [hw_eq, norm_add_sq_real, horth α β, mul_zero, add_zero]
    have horth_M₀ : ⟪w_perp, M₀.toEuclideanLin w_par⟫_ℝ = 0 := by
      dsimp only [M₀, w_par]
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      have hconst : scheffe2InfoBlockMatrix 3 (scheffe2OptR1 3) (scheffe2OptR2 3) *ᵥ
          Sum.elim (fun _ : Fin 3 ↦ α) (fun _ : PairIdx 3 ↦ β) =
          Sum.elim (fun _ : Fin 3 ↦ α / 3 + 2 * (scheffe2OptR2 3) / 8 * β)
            (fun _ : PairIdx 3 ↦ (scheffe2OptR2 3) / 4 * α + (scheffe2OptR2 3) / 16 * β) := by
        ext (i | p)
        · simp only [Sum.elim_inl]
          fin_cases i <;>
            · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, scheffe2OptR1_def,
                scheffe2OptR2_def, Fin.sum_univ_three, sum_pairIdx_three]
              ring
        · simp only [Sum.elim_inr]
          rcases p with ⟨⟨a, b⟩, hab⟩
          fin_cases a <;> fin_cases b <;>
            first | exact absurd hab (by decide) |
              (simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, scheffe2OptR2_def,
                Fin.sum_univ_three]; ring)
      rw [hconst, real_inner_comm]
      exact horth _ _
    have hsymm_M₀ : ⟪w_par, M₀.toEuclideanLin w_perp⟫_ℝ = ⟪w_perp, M₀.toEuclideanLin w_par⟫_ℝ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (scheffe2InfoBlockMatrix_isHermitian 3 (scheffe2OptR1 3) (scheffe2OptR2 3))
        w_par w_perp).symm.trans (real_inner_comm _ _)
    have hquad_M₀ : ⟪w, M₀.toEuclideanLin w⟫_ℝ =
        ⟪w_par, M₀.toEuclideanLin w_par⟫_ℝ + ⟪w_perp, M₀.toEuclideanLin w_perp⟫_ℝ := by
      rw [hw_eq, map_add, inner_add_left, inner_add_right, inner_add_right, horth_M₀, hsymm_M₀,
        horth_M₀]
      ring
    have hcent_par : ⟪w, WithLp.toLp 2 (f3 (simplexCentroid 3))⟫_ℝ =
        ⟪w_par, WithLp.toLp 2 (f3 (simplexCentroid 3))⟫_ℝ := by
      dsimp only [f3]
      rw [inner_scheffe2Map_simplexCentroid_three, inner_scheffe2Map_simplexCentroid_three]
      have h1 : ∑ i : Fin 3, w (Sum.inl i) = ∑ i : Fin 3, w_par (Sum.inl i) := by
        simp [w_par, α, Finset.sum_const, nsmul_eq_mul]; ring
      have h2 : ∑ p : PairIdx 3, w (Sum.inr p) = ∑ p : PairIdx 3, w_par (Sum.inr p) := by
        simp [w_par, β, Finset.sum_const, card_pairIdx, nsmul_eq_mul]; ring
      rw [h1, h2]
    rw [hquad_cent, hquad_M₀, hcent_par, hnorm_split]
    have hpar := centroid_mix_par_lower_bound α β
    have hperp := centroid_mix_perp_lower_bound hx_sum (fun p ↦ w (Sum.inr p) - β)
    dsimp only [M₀, f3] at hpar hperp ⊢
    linarith
  have hpos_cent : (infoMatrix f3 ξ_cent).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨infoMatrix_isHermitian f3 ξ_cent, fun {v} hv ↦ ?_⟩
    let w : EuclideanSpace ℝ (Scheffe2Idx 3) := WithLp.toLp 2 v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv (by simpa [w] using congrArg WithLp.ofLp h0)
    have hinner : ⟪w, (infoMatrix f3 ξ_cent).toEuclideanLin w⟫_ℝ =
        star v ⬝ᵥ (infoMatrix f3 ξ_cent *ᵥ v) := by
      simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [← hinner]
    exact (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))).trans_le (hlow w)
  let L_cent : ℝ := (99 / 100 : ℝ) * scheffe2LambdaMax 3 (scheffe2OptR2 3) + 1 / 270
  have hhigh : ∀ w : EuclideanSpace ℝ (Scheffe2Idx 3),
      ⟪w, (infoMatrix f3 ξ_cent).toEuclideanLin w⟫_ℝ ≤ L_cent * ‖w‖ ^ 2 := by
    intro w
    rw [hquad_cent]
    have hM₀_up : ⟪w, M₀.toEuclideanLin w⟫_ℝ ≤
        scheffe2LambdaMax 3 (scheffe2OptR2 3) * ‖w‖ ^ 2 :=
      (rayleigh_scheffe2InfoBlockMatrix (by decide) (scheffe2OptR1_pos 3) (scheffe2OptR2_pos 3)
        (scheffe2OptR1_R2_sum_eq_one 3) w).2
    have hcs : ⟪w, WithLp.toLp 2 (f3 (simplexCentroid 3))⟫_ℝ ^ 2 ≤ (10 / 27 : ℝ) * ‖w‖ ^ 2 := by
      have habs : |⟪w, WithLp.toLp 2 (f3 (simplexCentroid 3))⟫_ℝ| ≤
          ‖w‖ * ‖WithLp.toLp 2 (f3 (simplexCentroid 3))‖ := abs_real_inner_le_norm _ _
      calc
        ⟪w, WithLp.toLp 2 (f3 (simplexCentroid 3))⟫_ℝ ^ 2
          = |⟪w, WithLp.toLp 2 (f3 (simplexCentroid 3))⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖w‖ * ‖WithLp.toLp 2 (f3 (simplexCentroid 3))‖) ^ 2 := by
            rw [sq_le_sq, abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact habs
        _ = ‖WithLp.toLp 2 (f3 (simplexCentroid 3))‖ ^ 2 * ‖w‖ ^ 2 := by ring
        _ = (10 / 27 : ℝ) * ‖w‖ ^ 2 := by
            dsimp only [f3]; rw [norm_sq_scheffe2Map_simplexCentroid_three]
    dsimp only [L_cent]
    linarith
  let _ : Nonempty (Scheffe2Idx 3) := ⟨Sum.inl 0⟩
  have hcond_cent_le : (infoMatrix f3 ξ_cent).l2CondNumber ≤ L_cent / (13 / 2500 : ℝ) :=
    l2CondNumber_le_of_rayleigh hpos_cent (by norm_num) fun w ↦ ⟨hlow w, hhigh w⟩
  have hL_cent_eq : L_cent = (34 + Real.sqrt 1088) / 200 + 1 / 270 := by
    dsimp only [L_cent]
    rw [scheffe2LambdaMax_def]
    have hdisc : scheffe2Disc 3 (scheffe2OptR2 3) = (8 / 33 : ℝ) ^ 2 * 1088 := by
      rw [scheffe2Disc_def, scheffe2OptR2_def]; norm_num
    have hsqrt : Real.sqrt (scheffe2Disc 3 (scheffe2OptR2 3)) = (8 / 33 : ℝ) * Real.sqrt 1088 := by
      rw [hdisc, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsqrt, scheffe2OptR2_def]
    ring
  obtain ⟨h1088_lo, h1088_hi⟩ := sqrt_1088_bounds
  have hstrict : (infoMatrix f3 ξ_cent).l2CondNumber <
      (infoMatrix f3 (scheffe2OptimalDesign 3)).l2CondNumber := by
    rw [l2CondNumber_scheffe2OptimalDesign_three]
    have hnum : L_cent / (13 / 2500 : ℝ) < 33 + Real.sqrt 1088 := by
      rw [hL_cent_eq]; linarith
    exact hcond_cent_le.trans_lt hnum
  exact ⟨hpos_cent, hstrict, fun hopt ↦ not_lt_of_ge (hopt.2 ξ_cent hpos_cent) hstrict⟩

end CentroidCounterexample

end Papers.arxiv_2210_07922
