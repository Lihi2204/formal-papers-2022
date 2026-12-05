module

/- Source paper attribution (adapted work):
   Adapted from: Slava Naprienko, "Integrability of the Six-Vertex Model and the Yang-Baxter
   Groupoid", arXiv:2210.14883 (v1), https://arxiv.org/abs/2210.14883.
   Copyright (c) 2022 Slava Naprienko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import «Papers».arxiv_2210_14883.CommutativeFamilies
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Algebra.TemperleyLieb.Basic

/-!
# Affine Quantum Group, Five-Vertex, Temperley-Lieb, and ASM Specializations

This module formalizes the four families of specializations of the maximal commutative
parametrizations $R^{\mathrm{cf}}_{q_1, q_2; \beta}$ and $R^{\mathrm{ff}}_{q_1, q_2; \beta}$
(`arXiv:2210.14883v1`, Section 3, Examples 3.3–3.6) under standard Lean axioms:
1. Affine quantum group $U_q(\widehat{\mathfrak{sl}}(2))$ evaluation $R$-matrix `SixVertex.rMatSl2`
   and affine quantum supergroup $U_q(\widehat{\mathfrak{sl}}(1|1))$ evaluation $R$-matrix
   `SixVertex.rMatSl11`, together with their multiplicative parametrized Yang-Baxter equations
   (`SixVertex.isParametrizedSolution_rMatSl2`, `SixVertex.isParametrizedSolution_rMatSl11`).
2. Five-vertex degenerations `SixVertex.rMatCFFiveB1`, `SixVertex.rMatCFFiveB2`,
   `SixVertex.rMatFFFiveB1`, `SixVertex.rMatFFFiveB2`, their general nonzero-$q$ and $(1,0)/(0,-1)$
   degeneration links to `rMatCF` / `rMatFF` at $q_1 = 0$ or $q_2 = 0$, five-vertex
   classification, and parametrized Yang-Baxter equations on $(K^\times)^3$.
3. Temperley-Lieb decomposition of $R^{\mathrm{cf}}_q(z_1, z_2)$ (`SixVertex.temperleyLiebMat`,
   `SixVertex.rMatCF_eq_smul_one_add_smul_temperleyLiebMat`), triple-tensor relations, the
   $n$-site Temperley-Lieb algebra representation `SixVertex.tlOp` / `SixVertex.tlRep` on
   `SixVertex.SpinChainSpace n K`, and the spin-chain embedding `SixVertex.rMatCF_spinChainOp`.
4. Alternating sign matrix specialization at a primitive cube root of $-1$
   (`SixVertex.rMatCF_primitiveCubeRootNegOne`, `SixVertex.zeta3Complex`,
   `SixVertex.rMatCF_zeta3Complex`, `SixVertex.proj_rMatCF_zeta3Complex_eq`).

## Main declarations

* `SixVertex.rMatSl2`, `SixVertex.rMatSl11`, `SixVertex.isParametrizedSolution_rMatSl2`,
  `SixVertex.isParametrizedSolution_rMatSl11`.
* `SixVertex.rMatCFFiveB1`, `SixVertex.rMatCFFiveB2`, `SixVertex.rMatFFFiveB1`,
  `SixVertex.rMatFFFiveB2`, `SixVertex.inv_smul_rMatCF_zero_right_eq_fiveB1`,
  `SixVertex.neg_inv_smul_rMatCF_zero_left_eq_fiveB2`,
  `SixVertex.inv_smul_rMatFF_zero_right_eq_fiveB1`,
  `SixVertex.neg_inv_smul_rMatFF_zero_left_eq_fiveB2`,
  `SixVertex.isParametrizedSolution_rMatCFFiveB1`,
  `SixVertex.isParametrizedSolution_rMatCFFiveB2`, `SixVertex.isParametrizedSolution_rMatFFFiveB1`,
  `SixVertex.isParametrizedSolution_rMatFFFiveB2`.
* `SixVertex.temperleyLiebMat`, `SixVertex.rMatCF_eq_smul_one_add_smul_temperleyLiebMat`,
  `SixVertex.SpinChainSpace`, `SixVertex.tlOp`, `SixVertex.tlOp_sq`,
  `SixVertex.tlOp_braid_left`, `SixVertex.tlOp_braid_right`, `SixVertex.tlOp_comm_of_sep`,
  `SixVertex.tlRep`, `SixVertex.tlRep_e`, `SixVertex.spinChainTwoSiteOp`,
  `SixVertex.rMatCF_spinChainOp`, `SixVertex.rMatCF_spinChainOp_eq_linear`,
  `SixVertex.rMatCF_spinChainOp_eq_tlRep_crossing`, `SixVertex.rMatCF_spinChainOp_mem_range_tlRep`,
  `SixVertex.tlOp_two_zero_ne_zero`.
* `SixVertex.rMatCF_primitiveCubeRootNegOne`, `SixVertex.zeta3Complex`,
  `SixVertex.zeta3Complex_ne_neg_one`, `SixVertex.rMatCF_zeta3Complex`,
  `SixVertex.not_isUnit_ofWeights_allOnes`, `SixVertex.not_isUnit_rMatCF_zeta3Complex`,
  `SixVertex.proj_rMatCF_zeta3Complex_eq`, `SixVertex.proj_matToEnd_rMatCF_zeta3Complex_eq`.

## Source correspondence

* Section 3, Example 3.3 (`\label{example:quantumgroups}`, lines 444–466):
  `SixVertex.rMatSl2`, `SixVertex.rMatSl11`, `SixVertex.isParametrizedSolution_rMatSl2`,
  `SixVertex.isParametrizedSolution_rMatSl11`.
* Section 3, Example 3.4 (`\label{example:fivevertex}`, lines 468–500):
  `SixVertex.rMatCFFiveB1`, `SixVertex.rMatCFFiveB2`, `SixVertex.rMatFFFiveB1`,
  `SixVertex.rMatFFFiveB2`, `SixVertex.inv_smul_rMatCF_zero_right_eq_fiveB1`,
  `SixVertex.neg_inv_smul_rMatCF_zero_left_eq_fiveB2`,
  `SixVertex.inv_smul_rMatFF_zero_right_eq_fiveB1`,
  `SixVertex.neg_inv_smul_rMatFF_zero_left_eq_fiveB2`, and their parametrized Yang-Baxter
  equations.
* Section 3, Example 3.5 (lines 502–526): `SixVertex.temperleyLiebMat`,
  `SixVertex.rMatCF_eq_smul_one_add_smul_temperleyLiebMat`, `SixVertex.SpinChainSpace`,
  `SixVertex.tlOp`, `SixVertex.tlOp_sq`, `SixVertex.tlOp_braid_left`,
  `SixVertex.tlOp_braid_right`, `SixVertex.tlOp_comm_of_sep`, `SixVertex.tlRep`,
  `SixVertex.tlRep_e`, `SixVertex.spinChainTwoSiteOp`, `SixVertex.rMatCF_spinChainOp`,
  `SixVertex.rMatCF_spinChainOp_eq_linear`, `SixVertex.rMatCF_spinChainOp_eq_tlRep_crossing`,
  `SixVertex.rMatCF_spinChainOp_mem_range_tlRep`, `SixVertex.tlOp_two_zero_ne_zero`.
* Section 3, Example 3.6 (lines 528–539):
  `SixVertex.rMatCF_primitiveCubeRootNegOne`, `SixVertex.zeta3Complex`,
  `SixVertex.zeta3Complex_ne_neg_one`, `SixVertex.rMatCF_zeta3Complex`,
  `SixVertex.proj_rMatCF_zeta3Complex_eq`, `SixVertex.proj_matToEnd_rMatCF_zeta3Complex_eq`.

## Formalization notes

* Section 3, Example 3.4, lines 471–496 (`arXiv:2210.14883v1`): the labels $b_1 = 0$ and $b_2 = 0$
  on the four five-vertex matrices are swapped relative to the matrix entries (in
  $R^{\mathrm{cf}, b_1=0}_\beta$, the $(2, 1)$ entry $b_2$ vanishes while $b_1 = (z_1 - z_2)\beta$,
  and conversely in $R^{\mathrm{cf}, b_2=0}_\beta$, $b_1 = 0$ while $b_2 = (z_1 - z_2)\beta$).
* Section 3, Example 3.5, line 519 (`arXiv:2210.14883v1`): prints $E_k^2 = -(q_1 + q_2) E_k$
  instead of $E_k^2 = -(q + q^{-1}) E_k$ after setting $q_1 = q$, $q_2 = q^{-1}$ on line 503 and
  $\delta = -(q + q^{-1})$ on line 517; formalized with $\delta = -(q + q^{-1})$ in
  `SixVertex.tlOp_sq` and `SixVertex.tlRep`.
* Section 3, Example 3.6, line 529 (`arXiv:2210.14883v1`): prints $b = q^{-1}$ for the twist
  parameter $\beta = q^{-1}$. Moreover, the resulting all-ones ASM matrix `ofWeights 1 1 1 1 1 1`
  has vanishing central minor ($1 \cdot 1 - 1 \cdot 1 = 0$) and is singular
  (`SixVertex.not_isUnit_ofWeights_allOnes`, `SixVertex.not_isUnit_rMatCF_zeta3Complex`), so
  projective equality holds in $\mathbb{P}(\mathrm{Mat}_4(\mathbb{C}))$ and
  $\mathbb{P}(\mathrm{End}_{\mathbb{C}}(\mathbb{C}^2 \otimes \mathbb{C}^2))$
  (`SixVertex.proj_rMatCF_zeta3Complex_eq`, `SixVertex.proj_matToEnd_rMatCF_zeta3Complex_eq`)
  rather than in $\mathrm{PGL}_4(\mathbb{C})$.
-/

open scoped MatrixGroups TensorProduct

@[expose] public section

namespace Papers.arxiv_2210_14883.SixVertex

open Papers.arxiv_2210_14883.YangBaxter

/-! ### 1. Affine Quantum Group $U_q(\widehat{\mathfrak{sl}}(2))$ and
Supergroup $U_q(\widehat{\mathfrak{sl}}(1|1))$ $R$-Matrices -/

section QuantumGroups

variable {K : Type*} [Field K]

/-- Evaluation $R$-matrix $R^{\mathrm{cf}}_q(z) = R^{\mathrm{cf}}_{q, q^{-1}; 1}(z, z^{-1}, 1)$
for the affine quantum group $U_q(\widehat{\mathfrak{sl}}(2))$ (Example 3.3). -/
def rMatSl2 (q z : Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  rMatCF q.1 (q⁻¹).1 1 (z, z⁻¹, 1)

/-- Evaluation $R$-matrix $R^{\mathrm{ff}}_q(z) = R^{\mathrm{ff}}_{q, q^{-1}; 1}(z, z^{-1}, 1)$
for the affine quantum supergroup $U_q(\widehat{\mathfrak{sl}}(1|1))$ (Example 3.3). -/
def rMatSl11 (q z : Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  rMatFF q.1 (q⁻¹).1 1 (z, z⁻¹, 1)

theorem rMatSl2_eq_ofWeights (q z : Kˣ) :
    rMatSl2 q z = ofWeights
      (q.1 * z.1 - (q⁻¹).1 * (z⁻¹).1)
      (q.1 * z.1 - (q⁻¹).1 * (z⁻¹).1)
      (q.1 * (z.1 - (z⁻¹).1))
      ((q⁻¹).1 * (z.1 - (z⁻¹).1))
      (z.1 * (q.1 - (q⁻¹).1))
      ((z⁻¹).1 * (q.1 - (q⁻¹).1)) := by
  simp [rMatSl2, rMatCF_def]

theorem rMatSl11_eq_ofWeights (q z : Kˣ) :
    rMatSl11 q z = ofWeights
      (q.1 * z.1 - (q⁻¹).1 * (z⁻¹).1)
      (q.1 * (z⁻¹).1 - (q⁻¹).1 * z.1)
      (q.1 * (z.1 - (z⁻¹).1))
      ((q⁻¹).1 * (z.1 - (z⁻¹).1))
      (z.1 * (q.1 - (q⁻¹).1))
      ((z⁻¹).1 * (q.1 - (q⁻¹).1)) := by
  simp [rMatSl11, rMatFF_def]

theorem isConstantField_rMatSl2 (q z : Kˣ) : IsConstantField (rMatSl2 q z) :=
  isConstantField_rMatCF ..

theorem isFreeFermionic_rMatSl11 (q z : Kˣ)
    (ha1 : q.1 * z.1 - (q⁻¹).1 * (z⁻¹).1 ≠ 0)
    (ha2 : q.1 * (z⁻¹).1 - (q⁻¹).1 * z.1 ≠ 0) :
    IsFreeFermionic (rMatSl11 q z) := by
  apply isFreeFermionic_rMatFF
  · simpa [Units.val_inv_eq_inv_val] using ha1
  · simpa [Units.val_inv_eq_inv_val] using ha2

/-- Multiplicative parametrized Yang-Baxter equation for $R^{\mathrm{cf}}_q(z)$ on $K^\times$. -/
theorem isParametrizedSolution_rMatSl2 (q : Kˣ) :
    IsParametrizedSolution (fun z : Kˣ ↦ matToEnd K (rMatSl2 q z)) := by
  intro z₁ z₂
  have h := isParametrizedSolution_rMatCF q.1 (q⁻¹).1 (1 : Kˣ) (z₁, z₁⁻¹, 1) (z₂, z₂⁻¹, 1)
  simpa [rMatSl2, mul_inv, mul_comm] using h

/-- Multiplicative parametrized Yang-Baxter equation for $R^{\mathrm{ff}}_q(z)$ on $K^\times$. -/
theorem isParametrizedSolution_rMatSl11 (q : Kˣ) :
    IsParametrizedSolution (fun z : Kˣ ↦ matToEnd K (rMatSl11 q z)) := by
  intro z₁ z₂
  have h := isParametrizedSolution_rMatFF q.1 (q⁻¹).1 (1 : Kˣ) (z₁, z₁⁻¹, 1) (z₂, z₂⁻¹, 1)
  simpa [rMatSl11, mul_inv, mul_comm] using h

end QuantumGroups

/-! ### 2. Five-Vertex Degenerations -/

section FiveVertexDegenerations

variable {K : Type*} [Field K]

/-- Constant-field five-vertex matrix with upper off-diagonal weight $(z_1 - z_2)\beta$ and lower
off-diagonal weight $0$ (Example 3.4, $q_2 = 0$ degeneration). -/
def rMatCFFiveB1 (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights g.1.1 g.1.1 ((g.1.1 - g.2.1.1) * β.1) 0
    (g.1.1 * g.2.2.1) (g.2.1.1 * (g.2.2⁻¹).1)

/-- Constant-field five-vertex matrix with upper off-diagonal weight $0$ and lower off-diagonal
weight $(z_1 - z_2)\beta$ (Example 3.4, $q_1 = 0$ degeneration). -/
def rMatCFFiveB2 (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights g.2.1.1 g.2.1.1 0 ((g.1.1 - g.2.1.1) * β.1)
    (g.1.1 * g.2.2.1) (g.2.1.1 * (g.2.2⁻¹).1)

/-- Free-fermionic five-vertex matrix with upper off-diagonal weight $(z_1 - z_2)\beta$ and lower
off-diagonal weight $0$ (Example 3.4, $q_2 = 0$ degeneration). -/
def rMatFFFiveB1 (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights g.1.1 g.2.1.1 ((g.1.1 - g.2.1.1) * β.1) 0
    (g.1.1 * g.2.2.1) (g.2.1.1 * (g.2.2⁻¹).1)

/-- Free-fermionic five-vertex matrix with upper off-diagonal weight $0$ and lower off-diagonal
weight $(z_1 - z_2)\beta$ (Example 3.4, $q_1 = 0$ degeneration). -/
def rMatFFFiveB2 (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights g.2.1.1 g.1.1 0 ((g.1.1 - g.2.1.1) * β.1)
    (g.1.1 * g.2.2.1) (g.2.1.1 * (g.2.2⁻¹).1)

/-- `rMatCFFiveB1` coincides with `rMatCF 1 0 β`. -/
theorem rMatCF_one_zero_eq_fiveB1 (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    rMatCF (1 : K) 0 β g = rMatCFFiveB1 β g := by
  simp [rMatCF_def, rMatCFFiveB1]

/-- `rMatCFFiveB2` coincides with `rMatCF 0 (-1) (-β)⁻¹`. -/
theorem rMatCF_zero_neg_one_eq_fiveB2 (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    rMatCF (0 : K) (-1) (-β)⁻¹ g = rMatCFFiveB2 β g := by
  simp only [rMatCF_def, rMatCFFiveB2, zero_mul, zero_sub, neg_mul, one_mul, mul_one, neg_neg,
    inv_inv, Units.val_neg]
  congr 1; ring

/-- `rMatFFFiveB1` coincides with `rMatFF 1 0 β`. -/
theorem rMatFF_one_zero_eq_fiveB1 (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    rMatFF (1 : K) 0 β g = rMatFFFiveB1 β g := by
  simp [rMatFF_def, rMatFFFiveB1]

/-- `rMatFFFiveB2` coincides with `rMatFF 0 (-1) (-β)⁻¹`. -/
theorem rMatFF_zero_neg_one_eq_fiveB2 (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    rMatFF (0 : K) (-1) (-β)⁻¹ g = rMatFFFiveB2 β g := by
  simp only [rMatFF_def, rMatFFFiveB2, zero_mul, zero_sub, neg_mul, one_mul, mul_one, neg_neg,
    inv_inv, Units.val_neg]
  congr 1; ring

/-- After rescaling by $q_1^{-1}$ for any $q_1 \neq 0$, `rMatCF q₁ 0 β g` equals `rMatCFFiveB1 β g`
(Example 3.4, `ybgroupoid.tex` line 469). -/
theorem inv_smul_rMatCF_zero_right_eq_fiveB1 {q₁ : K} (hq1 : q₁ ≠ 0) (β : Kˣ)
    (g : Kˣ × Kˣ × Kˣ) :
    q₁⁻¹ • rMatCF q₁ 0 β g = rMatCFFiveB1 β g := by
  rw [rMatCF_def, ofWeights_smul, rMatCFFiveB1]
  simp only [zero_mul, sub_zero, mul_zero]
  congr 1 <;> field_simp [hq1]

/-- After rescaling by $-q_2^{-1}$ for any $q_2 \neq 0$, `rMatCF 0 q₂ (-β)⁻¹ g` equals
`rMatCFFiveB2 β g` (Example 3.4, `ybgroupoid.tex` line 469). -/
theorem neg_inv_smul_rMatCF_zero_left_eq_fiveB2 {q₂ : K} (hq2 : q₂ ≠ 0) (β : Kˣ)
    (g : Kˣ × Kˣ × Kˣ) :
    (-q₂⁻¹) • rMatCF 0 q₂ (-β)⁻¹ g = rMatCFFiveB2 β g := by
  rw [rMatCF_def, ofWeights_smul, rMatCFFiveB2]
  simp only [zero_mul, zero_sub, mul_zero, inv_inv, Units.val_neg]
  congr 1 <;> field_simp [hq2]

/-- After rescaling by $q_1^{-1}$ for any $q_1 \neq 0$, `rMatFF q₁ 0 β g` equals `rMatFFFiveB1 β g`
(Example 3.4, `ybgroupoid.tex` line 469). -/
theorem inv_smul_rMatFF_zero_right_eq_fiveB1 {q₁ : K} (hq1 : q₁ ≠ 0) (β : Kˣ)
    (g : Kˣ × Kˣ × Kˣ) :
    q₁⁻¹ • rMatFF q₁ 0 β g = rMatFFFiveB1 β g := by
  rw [rMatFF_def, ofWeights_smul, rMatFFFiveB1]
  simp only [zero_mul, sub_zero, mul_zero]
  congr 1 <;> field_simp [hq1]

/-- After rescaling by $-q_2^{-1}$ for any $q_2 \neq 0$, `rMatFF 0 q₂ (-β)⁻¹ g` equals
`rMatFFFiveB2 β g` (Example 3.4, `ybgroupoid.tex` line 469). -/
theorem neg_inv_smul_rMatFF_zero_left_eq_fiveB2 {q₂ : K} (hq2 : q₂ ≠ 0) (β : Kˣ)
    (g : Kˣ × Kˣ × Kˣ) :
    (-q₂⁻¹) • rMatFF 0 q₂ (-β)⁻¹ g = rMatFFFiveB2 β g := by
  rw [rMatFF_def, ofWeights_smul, rMatFFFiveB2]
  simp only [zero_mul, zero_sub, mul_zero, inv_inv, Units.val_neg]
  congr 1 <;> field_simp [hq2]

theorem isFiveVertex_rMatCFFiveB1 (β : Kˣ) {g : Kˣ × Kˣ × Kˣ} (hz : g.1.1 ≠ g.2.1.1) :
    IsFiveVertex (rMatCFFiveB1 β g) :=
  Or.inr ⟨mul_ne_zero (sub_ne_zero.mpr hz) β.ne_zero, rfl⟩

theorem isFiveVertex_rMatCFFiveB2 (β : Kˣ) {g : Kˣ × Kˣ × Kˣ} (hz : g.1.1 ≠ g.2.1.1) :
    IsFiveVertex (rMatCFFiveB2 β g) :=
  Or.inl ⟨rfl, mul_ne_zero (sub_ne_zero.mpr hz) β.ne_zero⟩

theorem isFiveVertex_rMatFFFiveB1 (β : Kˣ) {g : Kˣ × Kˣ × Kˣ} (hz : g.1.1 ≠ g.2.1.1) :
    IsFiveVertex (rMatFFFiveB1 β g) :=
  Or.inr ⟨mul_ne_zero (sub_ne_zero.mpr hz) β.ne_zero, rfl⟩

theorem isFiveVertex_rMatFFFiveB2 (β : Kˣ) {g : Kˣ × Kˣ × Kˣ} (hz : g.1.1 ≠ g.2.1.1) :
    IsFiveVertex (rMatFFFiveB2 β g) :=
  Or.inl ⟨rfl, mul_ne_zero (sub_ne_zero.mpr hz) β.ne_zero⟩

theorem isParametrizedSolution_rMatCFFiveB1 (β : Kˣ) :
    IsParametrizedSolution (fun g : Kˣ × Kˣ × Kˣ ↦ matToEnd K (rMatCFFiveB1 β g)) := by
  intro g h; simp_rw [← rMatCF_one_zero_eq_fiveB1]; exact isParametrizedSolution_rMatCF 1 0 β g h

theorem isParametrizedSolution_rMatCFFiveB2 (β : Kˣ) :
    IsParametrizedSolution (fun g : Kˣ × Kˣ × Kˣ ↦ matToEnd K (rMatCFFiveB2 β g)) := by
  intro g h
  simp_rw [← rMatCF_zero_neg_one_eq_fiveB2]
  exact isParametrizedSolution_rMatCF 0 (-1) (-β)⁻¹ g h

theorem isParametrizedSolution_rMatFFFiveB1 (β : Kˣ) :
    IsParametrizedSolution (fun g : Kˣ × Kˣ × Kˣ ↦ matToEnd K (rMatFFFiveB1 β g)) := by
  intro g h; simp_rw [← rMatFF_one_zero_eq_fiveB1]; exact isParametrizedSolution_rMatFF 1 0 β g h

theorem isParametrizedSolution_rMatFFFiveB2 (β : Kˣ) :
    IsParametrizedSolution (fun g : Kˣ × Kˣ × Kˣ ↦ matToEnd K (rMatFFFiveB2 β g)) := by
  intro g h
  simp_rw [← rMatFF_zero_neg_one_eq_fiveB2]
  exact isParametrizedSolution_rMatFF 0 (-1) (-β)⁻¹ g h

end FiveVertexDegenerations

/-! ### 3. Temperley-Lieb Algebra Representation on $V^{\otimes n}$ -/

section TemperleyLieb

variable {K : Type*} [Field K]

/-- Temperley-Lieb generator matrix $E$ from Example 3.5 with loop parameter
$\delta = -(q + q^{-1})$. -/
def temperleyLiebMat (q : Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights 0 0 q.1 (q⁻¹).1 (-(q⁻¹).1) (-q.1)

theorem temperleyLiebMat_def (q : Kˣ) :
    temperleyLiebMat q = ofWeights 0 0 q.1 (q⁻¹).1 (-(q⁻¹).1) (-q.1) := rfl

/-- Decomposition $R^{\mathrm{cf}}_q(z_1, z_2) = (q z_1 - q^{-1} z_2) I + (z_1 - z_2) E$ from
Example 3.5. -/
theorem rMatCF_eq_smul_one_add_smul_temperleyLiebMat (q z₁ z₂ : Kˣ) :
    rMatCF q.1 (q⁻¹).1 1 (z₁, z₂, 1) =
      (q.1 * z₁.1 - (q⁻¹).1 * z₂.1) • (1 : Matrix (Fin 4) (Fin 4) K) +
        (z₁.1 - z₂.1) • temperleyLiebMat q := by
  rw [rMatCF_def, temperleyLiebMat_def, ← ofWeights_one, ofWeights_smul, ofWeights_smul,
    ofWeights_add]
  congr 1 <;> simp <;> ring

/-- Quadratic Temperley-Lieb relation $E^2 = -(q + q^{-1}) E$ in $\mathrm{Mat}_4(K)$. -/
theorem temperleyLiebMat_mul_self (q : Kˣ) :
    temperleyLiebMat q * temperleyLiebMat q = (-(q.1 + (q⁻¹).1)) • temperleyLiebMat q := by
  rw [temperleyLiebMat_def, ofWeights_mul_ofWeights, ofWeights_smul]
  congr 1 <;> simp only [Units.val_inv_eq_inv_val] <;> field_simp [q.ne_zero] <;> ring

private lemma leg12_ofWeights_eq (a₁ a₂ b₁ b₂ c₁ c₂ : K) :
    leg12Mat (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) =
      Matrix.of fun i j : Fin 8 ↦
        if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then a₁
        else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then c₁
        else if (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 5) then b₁
        else if (i = 4 ∧ j = 2) ∨ (i = 5 ∧ j = 3) then b₂
        else if (i = 4 ∧ j = 4) ∨ (i = 5 ∧ j = 5) then c₂
        else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then a₂
        else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma leg23_ofWeights_eq (a₁ a₂ b₁ b₂ c₁ c₂ : K) :
    leg23Mat (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) =
      Matrix.of fun i j : Fin 8 ↦
        if (i = 0 ∧ j = 0) ∨ (i = 4 ∧ j = 4) then a₁
        else if (i = 1 ∧ j = 1) ∨ (i = 5 ∧ j = 5) then c₁
        else if (i = 1 ∧ j = 2) ∨ (i = 5 ∧ j = 6) then b₁
        else if (i = 2 ∧ j = 1) ∨ (i = 6 ∧ j = 5) then b₂
        else if (i = 2 ∧ j = 2) ∨ (i = 6 ∧ j = 6) then c₂
        else if (i = 3 ∧ j = 3) ∨ (i = 7 ∧ j = 7) then a₂
        else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma forall_fin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ j : Fin 8, P j := by
  intro j; fin_cases j <;> assumption

/-- Triple-tensor Temperley-Lieb relation $E_1 E_2 E_1 = E_1$ on $(K^2 \otimes K^2) \otimes K^2$. -/
theorem temperleyLieb_leg12_leg23_leg12 (q : Kˣ) :
    leg12AlgHom (matToEnd K (temperleyLiebMat q)) *
      leg23AlgHom (matToEnd K (temperleyLiebMat q)) *
      leg12AlgHom (matToEnd K (temperleyLiebMat q)) =
    leg12AlgHom (matToEnd K (temperleyLiebMat q)) := by
  apply (mat8ToEnd3 K).symm.injective
  rw [← mat8ToEnd3_leg12Mat, ← mat8ToEnd3_leg23Mat, ← map_mul, ← map_mul,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
    temperleyLiebMat_def, leg12_ofWeights_eq, leg23_ofWeights_eq]
  ext i j
  revert i j
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.of_apply,
      Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, Units.val_inv_eq_inv_val]
     first
     | done
     | simp only [neg_mul, mul_neg, neg_neg,
         mul_inv_cancel₀ q.ne_zero, inv_mul_cancel₀ q.ne_zero, one_mul])

/-- Triple-tensor Temperley-Lieb relation $E_2 E_1 E_2 = E_2$ on $(K^2 \otimes K^2) \otimes K^2$. -/
theorem temperleyLieb_leg23_leg12_leg23 (q : Kˣ) :
    leg23AlgHom (matToEnd K (temperleyLiebMat q)) *
      leg12AlgHom (matToEnd K (temperleyLiebMat q)) *
      leg23AlgHom (matToEnd K (temperleyLiebMat q)) =
    leg23AlgHom (matToEnd K (temperleyLiebMat q)) := by
  apply (mat8ToEnd3 K).symm.injective
  rw [← mat8ToEnd3_leg12Mat, ← mat8ToEnd3_leg23Mat, ← map_mul, ← map_mul,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
    temperleyLiebMat_def, leg12_ofWeights_eq, leg23_ofWeights_eq]
  ext i j
  revert i j
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.of_apply,
      Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, Units.val_inv_eq_inv_val]
     first
     | done
     | simp only [neg_mul, mul_neg, neg_neg,
         mul_inv_cancel₀ q.ne_zero, inv_mul_cancel₀ q.ne_zero, one_mul])

/-- Coordinate space of the $n$-fold tensor product $V^{\otimes n}$ for $V = K^2$, indexed by
spin configurations $\sigma : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$. -/
abbrev SpinChainSpace (n : ℕ) (K : Type*) := (Fin n → Fin 2) → K

/-- Update two sites `i₁` and `i₂` of a spin configuration $\sigma : \mathrm{Fin}\,n \to
\mathrm{Fin}\,2$. -/
def upd2 {n : ℕ} (i₁ i₂ : Fin n) (a b : Fin 2) (σ : Fin n → Fin 2) : Fin n → Fin 2 :=
  Function.update (Function.update σ i₂ b) i₁ a

/-- Nearest-neighbor Temperley-Lieb operator $E_k$ acting on tensor factors $k$ and $k + 1$ of
$V^{\otimes n}$ ($k + 1 < n$) and by the identity on all other factors (Example 3.5). -/
noncomputable def tlOp (q : Kˣ) (n k : ℕ) (hk : k + 1 < n) :
    Module.End K (SpinChainSpace n K) :=
  let i₁ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let i₂ : Fin n := ⟨k + 1, hk⟩
  { toFun := fun ψ σ ↦
      ∑ p : Fin 2 × Fin 2,
        temperleyLiebMat q (finProdFinEquiv (σ i₁, σ i₂)) (finProdFinEquiv p) *
          ψ (upd2 i₁ i₂ p.1 p.2 σ)
    map_add' := fun ψ₁ ψ₂ ↦ by
      ext σ; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c ψ ↦ by
      ext σ
      simp only [Nat.reduceMul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring }

private lemma upd2_eq_self {n : ℕ} {i₁ i₂ : Fin n} (σ : Fin n → Fin 2) :
    upd2 i₁ i₂ (σ i₁) (σ i₂) σ = σ := by
  ext m
  simp only [upd2, Function.update_apply]
  split_ifs with h1 h2
  · exact h1 ▸ rfl
  · exact h2 ▸ rfl
  · rfl

private lemma upd2_upd2 {n : ℕ} {i₁ i₂ : Fin n} (a b a' b' : Fin 2)
    (σ : Fin n → Fin 2) :
    upd2 i₁ i₂ a' b' (upd2 i₁ i₂ a b σ) = upd2 i₁ i₂ a' b' σ := by
  ext m
  simp only [upd2, Function.update_apply]
  split_ifs <;> rfl

private lemma upd2_apply_left {n : ℕ} {i₁ i₂ : Fin n} (a b : Fin 2) (σ : Fin n → Fin 2) :
    upd2 i₁ i₂ a b σ i₁ = a := by simp [upd2]

private lemma upd2_apply_right {n : ℕ} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (a b : Fin 2)
    (σ : Fin n → Fin 2) :
    upd2 i₁ i₂ a b σ i₂ = b := by simp [upd2, Ne.symm hne]

private lemma upd2_apply_other {n : ℕ} {i₁ i₂ m : Fin n} (h1 : m ≠ i₁) (h2 : m ≠ i₂)
    (a b : Fin 2) (σ : Fin n → Fin 2) :
    upd2 i₁ i₂ a b σ m = σ m := by simp [upd2, h1, h2]

private lemma upd2_comm_of_disjoint {n : ℕ} {i₁ i₂ j₁ j₂ : Fin n}
    (h11 : i₁ ≠ j₁) (h12 : i₁ ≠ j₂) (h21 : i₂ ≠ j₁) (h22 : i₂ ≠ j₂)
    (a b c d : Fin 2) (σ : Fin n → Fin 2) :
    upd2 i₁ i₂ a b (upd2 j₁ j₂ c d σ) = upd2 j₁ j₂ c d (upd2 i₁ i₂ a b σ) := by
  ext m
  simp only [upd2, Function.update_apply]
  split_ifs <;> subst_vars <;> first | rfl | contradiction

/-- Example 3.5, Relation (1): $E_k^2 = -(q + q^{-1}) E_k$ on $V^{\otimes n}$. -/
theorem tlOp_sq (q : Kˣ) (n k : ℕ) (hk : k + 1 < n) :
    tlOp q n k hk * tlOp q n k hk = (-(q.1 + (q⁻¹).1)) • tlOp q n k hk := by
  have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k))
  have hsq := temperleyLiebMat_mul_self q
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  rw [mul_apply_eq_comp]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, tlOp,
    LinearMap.coe_mk, AddHom.coe_mk, upd2_apply_left, upd2_apply_right hne, upd2_upd2]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hentry : ∑ p : Fin 2 × Fin 2,
      temperleyLiebMat q (finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩))
          (finProdFinEquiv p) *
        temperleyLiebMat q (finProdFinEquiv p) (finProdFinEquiv r) =
      (-(q.1 + (q⁻¹).1)) *
        temperleyLiebMat q (finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩))
          (finProdFinEquiv r) := by
    have hmat := congrFun
      (congrFun hsq (finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩)))
      (finProdFinEquiv r)
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      ← Fintype.sum_equiv (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)
        (fun p : Fin 2 × Fin 2 ↦ temperleyLiebMat q
            (finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩)) (finProdFinEquiv p) *
          temperleyLiebMat q (finProdFinEquiv p) (finProdFinEquiv r))
        (fun x : Fin 4 ↦ temperleyLiebMat q
            (finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩)) x *
          temperleyLiebMat q x (finProdFinEquiv r))
        (fun _ ↦ rfl)] at hmat
    exact hmat
  calc ∑ p : Fin 2 × Fin 2,
        temperleyLiebMat q (finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩))
            (finProdFinEquiv p) *
          (temperleyLiebMat q (finProdFinEquiv p) (finProdFinEquiv r) *
            ψ (upd2 ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ r.1 r.2 σ))
      = (∑ p : Fin 2 × Fin 2,
          temperleyLiebMat q (finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩))
              (finProdFinEquiv p) *
            temperleyLiebMat q (finProdFinEquiv p) (finProdFinEquiv r)) *
          ψ (upd2 ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ r.1 r.2 σ) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = -(q.1 + (q⁻¹).1) *
          (temperleyLiebMat q (finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩))
              (finProdFinEquiv r) *
            ψ (upd2 ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ r.1 r.2 σ)) := by rw [hentry]; ring

private def upd3 {n : ℕ} (i₁ i₂ i₃ : Fin n) (a b c : Fin 2) (σ : Fin n → Fin 2) :
    Fin n → Fin 2 :=
  Function.update (Function.update (Function.update σ i₃ c) i₂ b) i₁ a

private lemma upd2_12_23_12_eq_upd3 {n : ℕ} {i₁ i₂ i₃ : Fin n}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (a₁ b₁ b₂ c₂ a₃ b₃ : Fin 2) (σ : Fin n → Fin 2) :
    upd2 i₁ i₂ a₃ b₃ (upd2 i₂ i₃ b₂ c₂ (upd2 i₁ i₂ a₁ b₁ σ)) = upd3 i₁ i₂ i₃ a₃ b₃ c₂ σ := by
  ext m
  simp only [upd2, upd3, Function.update_apply]
  split_ifs <;> subst_vars <;> rfl

private lemma upd2_23_12_23_eq_upd3 {n : ℕ} {i₁ i₂ i₃ : Fin n}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (b₁ c₁ a₂ b₂ b₃ c₃ : Fin 2) (σ : Fin n → Fin 2) :
    upd2 i₂ i₃ b₃ c₃ (upd2 i₁ i₂ a₂ b₂ (upd2 i₂ i₃ b₁ c₁ σ)) = upd3 i₁ i₂ i₃ a₂ b₃ c₃ σ := by
  ext m
  simp only [upd2, upd3, Function.update_apply]
  split_ifs <;> subst_vars <;> first | rfl | contradiction

private lemma upd3_right_eq_upd2 {n : ℕ} {i₁ i₂ i₃ : Fin n}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (a b : Fin 2) (σ : Fin n → Fin 2) :
    upd3 i₁ i₂ i₃ a b (σ i₃) σ = upd2 i₁ i₂ a b σ := by
  ext m
  simp only [upd2, upd3, Function.update_apply]
  split_ifs <;> subst_vars <;> rfl

private lemma upd3_left_eq_upd2 {n : ℕ} {i₁ i₂ i₃ : Fin n}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (b c : Fin 2) (σ : Fin n → Fin 2) :
    upd3 i₁ i₂ i₃ (σ i₁) b c σ = upd2 i₂ i₃ b c σ := by
  ext m
  simp only [upd2, upd3, Function.update_apply]
  split_ifs <;> subst_vars <;> first | rfl | contradiction

private lemma leg12Mat_triple (M : Matrix (Fin 4) (Fin 4) K) (x₁ x₂ x₃ y₁ y₂ y₃ : Fin 2) :
    leg12Mat M (finProdFinEquiv (finProdFinEquiv (x₁, x₂), x₃))
      (finProdFinEquiv (finProdFinEquiv (y₁, y₂), y₃)) =
    if x₃ = y₃ then M (finProdFinEquiv (x₁, x₂)) (finProdFinEquiv (y₁, y₂)) else 0 := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;>
    fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y₃ <;> rfl

private lemma leg23Mat_triple (M : Matrix (Fin 4) (Fin 4) K) (x₁ x₂ x₃ y₁ y₂ y₃ : Fin 2) :
    leg23Mat M (finProdFinEquiv (finProdFinEquiv (x₁, x₂), x₃))
      (finProdFinEquiv (finProdFinEquiv (y₁, y₂), y₃)) =
    if x₁ = y₁ then M (finProdFinEquiv (x₂, x₃)) (finProdFinEquiv (y₂, y₃)) else 0 := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;>
    fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y₃ <;> rfl

private lemma sum2_comm (f : Fin 2 → Fin 2 → K) :
    (∑ x : Fin 2, ∑ y : Fin 2, f x y) = ∑ y : Fin 2, ∑ x : Fin 2, f x y :=
  Finset.sum_comm

private lemma sum_fin8_triple (f : Fin 8 → K) :
    ∑ k : Fin 8, f k =
      ∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
        f (finProdFinEquiv (finProdFinEquiv (x, y), z)) := by
  have h000 : (finProdFinEquiv
      (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2)) : Fin 8) = 0 := by decide
  have h001 : (finProdFinEquiv
      (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)), (1 : Fin 2)) : Fin 8) = 1 := by decide
  have h010 : (finProdFinEquiv
      (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)), (0 : Fin 2)) : Fin 8) = 2 := by decide
  have h011 : (finProdFinEquiv
      (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)), (1 : Fin 2)) : Fin 8) = 3 := by decide
  have h100 : (finProdFinEquiv
      (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)), (0 : Fin 2)) : Fin 8) = 4 := by decide
  have h101 : (finProdFinEquiv
      (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)), (1 : Fin 2)) : Fin 8) = 5 := by decide
  have h110 : (finProdFinEquiv
      (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)), (0 : Fin 2)) : Fin 8) = 6 := by decide
  have h111 : (finProdFinEquiv
      (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)), (1 : Fin 2)) : Fin 8) = 7 := by decide
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two,
    h000, h001, h010, h011, h100, h101, h110, h111]
  ring

private lemma sum2_ite_const (p : Prop) [Decidable p] (f : Fin 2 → K) :
    (∑ x : Fin 2, if p then f x else 0) = if p then ∑ x : Fin 2, f x else 0 := by
  split_ifs <;> simp

private lemma sum2_ite_eq_right (a : Fin 2) (f : Fin 2 → K) :
    (∑ x : Fin 2, if a = x then f x else 0) = f a := by
  fin_cases a <;> simp

private lemma sum2_ite_eq_left (a : Fin 2) (f : Fin 2 → K) :
    (∑ x : Fin 2, if x = a then f x else 0) = f a := by
  fin_cases a <;> simp

private def applyLocal8 (M : Matrix (Fin 8) (Fin 8) K) (n k : ℕ) (hk : k + 2 < n)
    (ψ : SpinChainSpace n K) (σ : Fin n → Fin 2) : K :=
  let i₁ : Fin n := ⟨k, by omega⟩
  let i₂ : Fin n := ⟨k + 1, by omega⟩
  let i₃ : Fin n := ⟨k + 2, hk⟩
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
    M (finProdFinEquiv (finProdFinEquiv (σ i₁, σ i₂), σ i₃))
      (finProdFinEquiv (finProdFinEquiv (a, b), c)) *
      ψ (upd3 i₁ i₂ i₃ a b c σ)

private lemma applyLocal8_eq (lhs : K) (M : Matrix (Fin 8) (Fin 8) K) (n k : ℕ) (hk : k + 2 < n)
    (ψ : SpinChainSpace n K) (σ : Fin n → Fin 2)
    (hf : ∀ (i₁ i₂ i₃ : Fin n),
      i₁ = ⟨k, by omega⟩ → i₂ = ⟨k + 1, by omega⟩ → i₃ = ⟨k + 2, hk⟩ →
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      lhs = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        M (finProdFinEquiv (finProdFinEquiv (σ i₁, σ i₂), σ i₃))
          (finProdFinEquiv (finProdFinEquiv (a, b), c)) *
          ψ (upd3 i₁ i₂ i₃ a b c σ)) :
    lhs = applyLocal8 M n k hk ψ σ :=
  hf ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ rfl rfl rfl
    (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))

private lemma tlOp_triple_expand (q : Kˣ) (n k : ℕ) (hk : k + 2 < n) (ψ : SpinChainSpace n K)
    (σ : Fin n → Fin 2) :
    (tlOp q n k (by omega) * tlOp q n (k + 1) hk * tlOp q n k (by omega)) ψ σ =
      applyLocal8 (leg12Mat (temperleyLiebMat q) * leg23Mat (temperleyLiebMat q) *
        leg12Mat (temperleyLiebMat q)) n k hk ψ σ := by
  refine applyLocal8_eq _ _ n k hk ψ σ fun i₁ i₂ i₃ hi₁ hi₂ hi₃ h12 h13 h23 ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  dsimp only [tlOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hi₁, ← hi₂, ← hi₃]
  change ∑ p₃ : Fin 2 × Fin 2,
      temperleyLiebMat q (finProdFinEquiv (σ i₁, σ i₂)) (finProdFinEquiv p₃) *
        (∑ p₂ : Fin 2 × Fin 2,
          temperleyLiebMat q
              (finProdFinEquiv (upd2 i₁ i₂ p₃.1 p₃.2 σ i₂, upd2 i₁ i₂ p₃.1 p₃.2 σ i₃))
              (finProdFinEquiv p₂) *
            (∑ p₁ : Fin 2 × Fin 2,
              temperleyLiebMat q
                  (finProdFinEquiv
                    (upd2 i₂ i₃ p₂.1 p₂.2 (upd2 i₁ i₂ p₃.1 p₃.2 σ) i₁,
                      upd2 i₂ i₃ p₂.1 p₂.2 (upd2 i₁ i₂ p₃.1 p₃.2 σ) i₂))
                  (finProdFinEquiv p₁) *
                ψ (upd2 i₁ i₂ p₁.1 p₁.2 (upd2 i₂ i₃ p₂.1 p₂.2 (upd2 i₁ i₂ p₃.1 p₃.2 σ))))) = _
  simp only [upd2_apply_left, upd2_apply_right h12,
    upd2_apply_other h13.symm h23.symm, upd2_apply_other h12 h13,
    upd2_12_23_12_eq_upd3 h12 h13 h23, Fintype.sum_prod_type]
  set e : Fin 4 → Fin 4 → K := fun i j ↦ temperleyLiebMat q i j
  have hE : temperleyLiebMat q = Matrix.of e := by ext i j; rfl
  rw [hE]
  simp only [Matrix.mul_apply, sum_fin8_triple, leg12Mat_triple, leg23Mat_triple,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₁, 2, x₂, 2, x₃, 2, y₁, 2, y₂]; rw [sum2_ite_eq_right]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₁, 2, x₂, 2, x₃]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₁, 2, x₂, 2, x₃, 2, y₂]
    rw [sum2_ite_const, sum2_ite_eq_left]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₁, 2, x₂]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₁, 2, x₂, 2, y₂]; rw [sum2_ite_eq_left]
  conv_rhs =>
    enter [2, a, 2, b]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, a]; rw [sum2_comm (K := K)]
  conv_rhs =>
    rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁, 2, a, 2, b]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁, 2, a]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁, 2, y₂, 2, a, 2, b]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁, 2, y₂, 2, a]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁, 2, y₂]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁, 2, y₂, 2, x₂, 2, a]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁, 2, y₂, 2, x₂]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₁]; rw [sum2_comm (K := K)]
  simp only [mul_assoc]

private lemma tlOp_triple_expand' (q : Kˣ) (n k : ℕ) (hk : k + 2 < n) (ψ : SpinChainSpace n K)
    (σ : Fin n → Fin 2) :
    (tlOp q n (k + 1) hk * tlOp q n k (by omega) * tlOp q n (k + 1) hk) ψ σ =
      applyLocal8 (leg23Mat (temperleyLiebMat q) * leg12Mat (temperleyLiebMat q) *
        leg23Mat (temperleyLiebMat q)) n k hk ψ σ := by
  refine applyLocal8_eq _ _ n k hk ψ σ fun i₁ i₂ i₃ hi₁ hi₂ hi₃ h12 h13 h23 ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  dsimp only [tlOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hi₁, ← hi₂, ← hi₃]
  change ∑ p₃ : Fin 2 × Fin 2,
      temperleyLiebMat q (finProdFinEquiv (σ i₂, σ i₃)) (finProdFinEquiv p₃) *
        (∑ p₂ : Fin 2 × Fin 2,
          temperleyLiebMat q
              (finProdFinEquiv (upd2 i₂ i₃ p₃.1 p₃.2 σ i₁, upd2 i₂ i₃ p₃.1 p₃.2 σ i₂))
              (finProdFinEquiv p₂) *
            (∑ p₁ : Fin 2 × Fin 2,
              temperleyLiebMat q
                  (finProdFinEquiv
                    (upd2 i₁ i₂ p₂.1 p₂.2 (upd2 i₂ i₃ p₃.1 p₃.2 σ) i₂,
                      upd2 i₁ i₂ p₂.1 p₂.2 (upd2 i₂ i₃ p₃.1 p₃.2 σ) i₃))
                  (finProdFinEquiv p₁) *
                ψ (upd2 i₂ i₃ p₁.1 p₁.2 (upd2 i₁ i₂ p₂.1 p₂.2 (upd2 i₂ i₃ p₃.1 p₃.2 σ))))) = _
  simp only [upd2_apply_left, upd2_apply_right h12, upd2_apply_right h23,
    upd2_apply_other h13.symm h23.symm, upd2_apply_other h12 h13,
    upd2_23_12_23_eq_upd3 h12 h13 h23, Fintype.sum_prod_type]
  set e : Fin 4 → Fin 4 → K := fun i j ↦ temperleyLiebMat q i j
  have hE : temperleyLiebMat q = Matrix.of e := by ext i j; rfl
  rw [hE]
  simp only [Matrix.mul_apply, sum_fin8_triple, leg12Mat_triple, leg23Mat_triple,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₁, 2, x₂, 2, x₃, 2, y₁, 2, y₂]
    rw [sum2_ite_const, sum2_ite_const, sum2_ite_eq_left]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₁, 2, x₂, 2, x₃]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₁, 2, x₂, 2, x₃, 2, y₂]; rw [sum2_ite_eq_right]
  conv_rhs =>
    enter [2, a, 2, b, 2, c]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₂]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₂, 2, x₃]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, a, 2, b, 2, c, 2, x₂, 2, x₃, 2, y₂]; rw [sum2_ite_eq_left]
  conv_rhs =>
    enter [2, a, 2, b]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, a]; rw [sum2_comm (K := K)]
  conv_rhs =>
    rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₂, 2, a, 2, b]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₂, 2, a]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₂]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₂, 2, y₃, 2, a, 2, b]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₂, 2, y₃, 2, a]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, y₂, 2, y₃, 2, a, 2, x₂]; rw [sum2_comm (K := K)]
  conv_rhs =>
    rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, x₁]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, x₁, 2, x₂]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, x₁, 2, x₂, 2, x₃, 2, x]; rw [sum2_comm (K := K)]
  conv_rhs =>
    enter [2, x]; rw [sum2_comm (K := K)]
  conv_rhs =>
    rw [sum2_comm (K := K)]
  simp only [mul_assoc]

private lemma tlOp_single_expand_left (q : Kˣ) (n k : ℕ) (hk : k + 2 < n) (ψ : SpinChainSpace n K)
    (σ : Fin n → Fin 2) :
    tlOp q n k (by omega) ψ σ = applyLocal8 (leg12Mat (temperleyLiebMat q)) n k hk ψ σ := by
  refine applyLocal8_eq _ _ n k hk ψ σ fun i₁ i₂ i₃ hi₁ hi₂ hi₃ h12 h13 h23 ↦ ?_
  dsimp only [tlOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hi₁, ← hi₂, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (σ i₃)]
  · rw [upd3_right_eq_upd2 h12 h13 h23]
    simp [leg12Mat_def]
  · intro c _ hc; simp [leg12Mat_def, Ne.symm hc]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma tlOp_single_expand_right (q : Kˣ) (n k : ℕ) (hk : k + 2 < n) (ψ : SpinChainSpace n K)
    (σ : Fin n → Fin 2) :
    tlOp q n (k + 1) hk ψ σ = applyLocal8 (leg23Mat (temperleyLiebMat q)) n k hk ψ σ := by
  refine applyLocal8_eq _ _ n k hk ψ σ fun i₁ i₂ i₃ hi₁ hi₂ hi₃ h12 h13 h23 ↦ ?_
  dsimp only [tlOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hi₂, ← hi₃, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single (σ i₁)]
  · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [upd3_left_eq_upd2 h12 h13 h23]
    simp [leg23Mat_def, split3]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    simp [leg23Mat_def, split3, Ne.symm ha]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Example 3.5, Relation (2): $E_k E_{k+1} E_k = E_k$ on $V^{\otimes n}$ ($k + 2 < n$). -/
theorem tlOp_braid_left (q : Kˣ) (n k : ℕ) (hk : k + 2 < n) :
    tlOp q n k (by omega) * tlOp q n (k + 1) hk * tlOp q n k (by omega) =
      tlOp q n k (by omega) := by
  have hmat : leg12Mat (temperleyLiebMat q) * leg23Mat (temperleyLiebMat q) *
      leg12Mat (temperleyLiebMat q) = leg12Mat (temperleyLiebMat q) := by
    apply (mat8ToEnd3 K).injective
    rw [map_mul, map_mul, mat8ToEnd3_leg12Mat, mat8ToEnd3_leg23Mat]
    exact temperleyLieb_leg12_leg23_leg12 q
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  rw [tlOp_triple_expand q n k hk, tlOp_single_expand_left q n k hk, hmat]

/-- Example 3.5, Relation (3): $E_{k+1} E_k E_{k+1} = E_{k+1}$ on $V^{\otimes n}$ ($k + 2 < n$). -/
theorem tlOp_braid_right (q : Kˣ) (n k : ℕ) (hk : k + 2 < n) :
    tlOp q n (k + 1) hk * tlOp q n k (by omega) * tlOp q n (k + 1) hk =
      tlOp q n (k + 1) hk := by
  have hmat : leg23Mat (temperleyLiebMat q) * leg12Mat (temperleyLiebMat q) *
      leg23Mat (temperleyLiebMat q) = leg23Mat (temperleyLiebMat q) := by
    apply (mat8ToEnd3 K).injective
    rw [map_mul, map_mul, mat8ToEnd3_leg12Mat, mat8ToEnd3_leg23Mat]
    exact temperleyLieb_leg23_leg12_leg23 q
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  rw [tlOp_triple_expand' q n k hk, tlOp_single_expand_right q n k hk, hmat]

/-- Example 3.5, Relation (4): $E_i E_j = E_j E_i$ on $V^{\otimes n}$ when $i + 1 < j$
(i.e. $|i - j| > 1$). -/
theorem tlOp_comm_of_sep (q : Kˣ) (n i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 1 < j) :
    tlOp q n i hi * tlOp q n j hj = tlOp q n j hj * tlOp q n i hi := by
  have h11 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have h12 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨j + 1, hj⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have h21 : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have h22 : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨j + 1, hj⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [tlOp, LinearMap.coe_mk, AddHom.coe_mk,
    upd2_apply_other h11 h12, upd2_apply_other h21 h22,
    upd2_apply_other h11.symm h21.symm, upd2_apply_other h12.symm h22.symm,
    upd2_comm_of_disjoint h11 h12 h21 h22]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Algebra representation of the Temperley-Lieb algebra
`TauCeti.TemperleyLieb K (-(q + q⁻¹)) n` on `SpinChainSpace n K`, sending the $k$-th generator
$e_k$ to `tlOp q n k _` (Example 3.5, `ybgroupoid.tex` lines 517–523). -/
noncomputable def tlRep (q : Kˣ) (n : ℕ) :
    TauCeti.TemperleyLieb K (-(q.1 + (q⁻¹).1)) n →ₐ[K] Module.End K (SpinChainSpace n K) :=
  TauCeti.TemperleyLieb.lift
    (fun k : Fin (n - 1) ↦ tlOp q n k.1 (Nat.add_lt_of_lt_sub k.2))
    (fun k ↦ tlOp_sq q n k.1 (Nat.add_lt_of_lt_sub k.2))
    (fun {i j} h ↦ by
      rcases h with hij | hji
      · have hk2 : i.1 + 2 < n := by
          have := Nat.add_lt_of_lt_sub j.2
          omega
        have htl : tlOp q n j.1 (Nat.add_lt_of_lt_sub j.2) = tlOp q n (i.1 + 1) hk2 := by
          congr 1; exact hij.symm
        rw [htl]
        exact tlOp_braid_left q n i.1 hk2
      · have hk2 : j.1 + 2 < n := by
          have := Nat.add_lt_of_lt_sub i.2
          omega
        have htl : tlOp q n i.1 (Nat.add_lt_of_lt_sub i.2) = tlOp q n (j.1 + 1) hk2 := by
          congr 1; exact hji.symm
        rw [htl]
        exact tlOp_braid_right q n j.1 hk2)
    (fun {i j} h ↦ by
      rcases h with hij | hji
      · exact tlOp_comm_of_sep q n i.1 j.1 _ _ (by omega)
      · exact (tlOp_comm_of_sep q n j.1 i.1 _ _ (by omega)).symm)

@[simp, grind =] theorem tlRep_e (q : Kˣ) (n : ℕ) (k : Fin (n - 1)) :
    tlRep q n (TauCeti.TemperleyLieb.e (-(q.1 + (q⁻¹).1)) k) =
      tlOp q n k.1 (Nat.add_lt_of_lt_sub k.2) :=
  TauCeti.TemperleyLieb.lift_e _ _ _ _ k

/-- Nearest-neighbor operator on `SpinChainSpace n K` acting by a $4 \times 4$ matrix `M` on
sites $k$ and $k + 1$ ($k + 1 < n$) and by the identity on all other sites. -/
noncomputable def spinChainTwoSiteOp (M : Matrix (Fin 4) (Fin 4) K) (n k : ℕ) (hk : k + 1 < n) :
    Module.End K (SpinChainSpace n K) :=
  let i₁ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let i₂ : Fin n := ⟨k + 1, hk⟩
  { toFun := fun ψ σ ↦
      ∑ p : Fin 2 × Fin 2,
        M (finProdFinEquiv (σ i₁, σ i₂)) (finProdFinEquiv p) *
          ψ (upd2 i₁ i₂ p.1 p.2 σ)
    map_add' := fun ψ₁ ψ₂ ↦ by
      ext σ; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c ψ ↦ by
      ext σ
      simp only [Nat.reduceMul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring }

theorem spinChainTwoSiteOp_temperleyLiebMat (q : Kˣ) (n k : ℕ) (hk : k + 1 < n) :
    spinChainTwoSiteOp (temperleyLiebMat q) n k hk = tlOp q n k hk := rfl

theorem spinChainTwoSiteOp_one (n k : ℕ) (hk : k + 1 < n) :
    spinChainTwoSiteOp (1 : Matrix (Fin 4) (Fin 4) K) n k hk = 1 := by
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  dsimp only [spinChainTwoSiteOp, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
  rw [Finset.sum_eq_single (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩)]
  · simp [upd2_eq_self]
  · intro p _ hp
    have hneq : finProdFinEquiv (σ ⟨k, Nat.lt_of_succ_lt hk⟩, σ ⟨k + 1, hk⟩) ≠
        finProdFinEquiv p := fun h ↦ hp (finProdFinEquiv.injective h).symm
    simp [hneq]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

theorem spinChainTwoSiteOp_add (M N : Matrix (Fin 4) (Fin 4) K) (n k : ℕ) (hk : k + 1 < n) :
    spinChainTwoSiteOp (M + N) n k hk =
      spinChainTwoSiteOp M n k hk + spinChainTwoSiteOp N n k hk := by
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  dsimp only [spinChainTwoSiteOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    Pi.add_apply]
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem spinChainTwoSiteOp_smul (c : K) (M : Matrix (Fin 4) (Fin 4) K) (n k : ℕ)
    (hk : k + 1 < n) :
    spinChainTwoSiteOp (c • M) n k hk = c • spinChainTwoSiteOp M n k hk := by
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  dsimp only [spinChainTwoSiteOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Two-site spin-chain operator $(R^{\mathrm{cf}}_q(z_1, z_2))_k$ acting on sites $k$ and $k + 1$
of $V^{\otimes n}$ (Example 3.5, `ybgroupoid.tex` line 525). -/
noncomputable def rMatCF_spinChainOp (q z₁ z₂ : Kˣ) (n k : ℕ) (hk : k + 1 < n) :
    Module.End K (SpinChainSpace n K) :=
  spinChainTwoSiteOp (rMatCF q.1 (q⁻¹).1 1 (z₁, z₂, 1)) n k hk

/-- Linear expansion $(R^{\mathrm{cf}}_q(z_1, z_2))_k = (q z_1 - q^{-1} z_2) I + (z_1 - z_2) E_k$
on `SpinChainSpace n K` (Example 3.5). -/
theorem rMatCF_spinChainOp_eq_linear (q z₁ z₂ : Kˣ) (n k : ℕ) (hk : k + 1 < n) :
    rMatCF_spinChainOp q z₁ z₂ n k hk =
      (q.1 * z₁.1 - (q⁻¹).1 * z₂.1) • (1 : Module.End K (SpinChainSpace n K)) +
        (z₁.1 - z₂.1) • tlOp q n k hk := by
  rw [rMatCF_spinChainOp, rMatCF_eq_smul_one_add_smul_temperleyLiebMat,
    spinChainTwoSiteOp_add, spinChainTwoSiteOp_smul, spinChainTwoSiteOp_smul,
    spinChainTwoSiteOp_one, spinChainTwoSiteOp_temperleyLiebMat]

/-- Image of the Kauffman-bracket crossing in `TauCeti.TemperleyLieb` under `tlRep q n` equals
`rMatCF_spinChainOp q z₁ z₂ n k _` (Example 3.5, `ybgroupoid.tex` line 525). -/
theorem rMatCF_spinChainOp_eq_tlRep_crossing (q z₁ z₂ : Kˣ) (n : ℕ) (k : Fin (n - 1)) :
    rMatCF_spinChainOp q z₁ z₂ n k.1 (Nat.add_lt_of_lt_sub k.2) =
      tlRep q n (TauCeti.TemperleyLieb.crossing (-(q.1 + (q⁻¹).1))
        (q.1 * z₁.1 - (q⁻¹).1 * z₂.1) (z₁.1 - z₂.1) k) := by
  rw [rMatCF_spinChainOp_eq_linear, TauCeti.TemperleyLieb.crossing_def,
    map_add, map_smul, map_smul, map_one, tlRep_e]

/-- Every two-site operator $(R^{\mathrm{cf}}_q(z_1, z_2))_k$ lies in the image of the
Temperley-Lieb algebra representation `tlRep q n` (Example 3.5, `ybgroupoid.tex` line 525). -/
theorem rMatCF_spinChainOp_mem_range_tlRep (q z₁ z₂ : Kˣ) (n : ℕ) (k : Fin (n - 1)) :
    rMatCF_spinChainOp q z₁ z₂ n k.1 (Nat.add_lt_of_lt_sub k.2) ∈ (tlRep q n).range :=
  ⟨_, (rMatCF_spinChainOp_eq_tlRep_crossing q z₁ z₂ n k).symm⟩

/-- Non-vacuity witness over $\mathbb{C}$: the two-site Temperley-Lieb operator `tlOp 1 2 0 _` is
nonzero. -/
theorem tlOp_two_zero_ne_zero : tlOp (1 : ℂˣ) 2 0 (by omega) ≠ 0 := by
  intro h0
  let ψ : SpinChainSpace 2 ℂ := fun σ ↦ if σ 0 = 0 ∧ σ 1 = 1 then 1 else 0
  let σ₀ : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  have heval := congrFun (congrArg DFunLike.coe h0) ψ
  have heval' := congrFun heval σ₀
  dsimp only [tlOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply] at heval'
  have hs0 : σ₀ ⟨0, by omega⟩ = 0 := rfl
  have hs1 : σ₀ ⟨0 + 1, by omega⟩ = 1 := rfl
  have h00 : ψ (upd2 ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ 0 0 σ₀) = 0 := by simp [ψ, upd2]
  have h01 : ψ (upd2 ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ 0 1 σ₀) = 1 := by simp [ψ, upd2]
  have h10 : ψ (upd2 ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ 1 0 σ₀) = 0 := by simp [ψ, upd2]
  have h11 : ψ (upd2 ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ 1 1 σ₀) = 0 := by simp [ψ, upd2]
  have hidx : (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) : Fin 4) = 1 := by decide
  have ht : temperleyLiebMat (1 : ℂˣ) 1 1 = -1 := by simp [temperleyLiebMat_def, ofWeights]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    hs0, hs1, hidx, h00, h01, h10, h11, ht] at heval'
  norm_num at heval'

end TemperleyLieb

/-! ### 4. Alternating Sign Matrix Specialization -/

section AlternatingSignMatrix

/-- Example 3.6: when $\zeta \in K^\times$ satisfies $\zeta^2 - \zeta + 1 = 0$ (so $\zeta^3 = -1$),
specializing $q_1 = \zeta$, $q_2 = \zeta^{-1}$, $\beta = \zeta^{-1}$, $z_1 = \zeta$,
$z_2 = \zeta^{-1}$, $w = \zeta^{-1}$ yields $(2 \zeta - 1) \cdot \mathrm{ofWeights}(1,1,1,1,1,1)$,
the all-ones six-vertex matrix used in alternating sign matrix enumeration. -/
theorem rMatCF_primitiveCubeRootNegOne {K : Type*} [Field K] {ζ : Kˣ}
    (hζ : ζ.1 ^ 2 - ζ.1 + 1 = 0) :
    rMatCF ζ.1 (ζ⁻¹).1 ζ⁻¹ (ζ, ζ⁻¹, ζ⁻¹) =
      (2 * ζ.1 - 1) • ofWeights 1 1 1 1 1 1 := by
  have hinv : (ζ⁻¹).1 = 1 - ζ.1 := by
    apply mul_left_cancel₀ ζ.ne_zero
    rw [ζ.mul_inv]; linear_combination hζ
  have hζ2 : ζ.1 ^ 2 = ζ.1 - 1 := by linear_combination hζ
  have hζ3 : ζ.1 ^ 3 = -1 := by linear_combination (ζ.1 + 1) * hζ
  rw [rMatCF_def, ofWeights_smul]
  simp only [inv_inv, mul_one]
  congr 1 <;> rw [hinv] <;> ring_nf <;> simp only [hζ2, hζ3] <;> ring

/-- Concrete complex primitive cube root of $-1$,
$\zeta_3 = (1 + i\sqrt{3})/2 \in \mathbb{C}^\times$. -/
noncomputable def zeta3Complex : ℂˣ :=
  Units.mk0 ((1 + Complex.I * Real.sqrt 3) / 2) (by
    intro h0
    have him : ((1 + Complex.I * Real.sqrt 3) / 2).im = 0 := by rw [h0]; simp
    simp [Complex.add_im, Complex.mul_im] at him)

theorem zeta3Complex_quad : zeta3Complex.1 ^ 2 - zeta3Complex.1 + 1 = 0 := by
  simp only [zeta3Complex, Units.val_mk0]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linear_combination (-(1 / 4 : ℂ)) * hsq + ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_sq

theorem zeta3Complex_cube : zeta3Complex.1 ^ 3 = -1 := by
  linear_combination (zeta3Complex.1 + 1) * zeta3Complex_quad

theorem zeta3Complex_ne_neg_one : zeta3Complex.1 ≠ -1 := by
  simp only [zeta3Complex, Units.val_mk0]
  intro h0
  have him : ((1 + Complex.I * Real.sqrt 3) / 2).im = (-1 : ℂ).im := by rw [h0]
  simp [Complex.add_im, Complex.mul_im] at him

theorem two_mul_zeta3Complex_sub_one_ne_zero : 2 * zeta3Complex.1 - 1 ≠ 0 := by
  simp only [zeta3Complex, Units.val_mk0]
  intro h0
  have him : (2 * ((1 + Complex.I * Real.sqrt 3) / 2) - 1).im = 0 := by rw [h0]; simp
  simp [Complex.mul_im] at him

/-- Specialization of `rMatCF` at `zeta3Complex` equals $(2 \zeta_3 - 1)$ times the all-ones
six-vertex ASM matrix (Example 3.6). -/
theorem rMatCF_zeta3Complex :
    rMatCF zeta3Complex.1 (zeta3Complex⁻¹).1 zeta3Complex⁻¹
      (zeta3Complex, zeta3Complex⁻¹, zeta3Complex⁻¹) =
      (2 * zeta3Complex.1 - 1) • ofWeights 1 1 1 1 1 1 :=
  rMatCF_primitiveCubeRootNegOne zeta3Complex_quad

theorem ofWeights_allOnes_ne_zero : ofWeights (1 : ℂ) 1 1 1 1 1 ≠ 0 := by
  intro h0
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 0) h0
  simp [ofWeights] at h00

theorem rMatCF_zeta3Complex_ne_zero :
    rMatCF zeta3Complex.1 (zeta3Complex⁻¹).1 zeta3Complex⁻¹
      (zeta3Complex, zeta3Complex⁻¹, zeta3Complex⁻¹) ≠ 0 := by
  rw [rMatCF_zeta3Complex]
  exact smul_ne_zero two_mul_zeta3Complex_sub_one_ne_zero ofWeights_allOnes_ne_zero

/-- The all-ones ASM matrix `ofWeights 1 1 1 1 1 1` has vanishing central minor
$1 \cdot 1 - 1 \cdot 1 = 0$, so it is singular and has no lift to $\mathrm{GL}_4(\mathbb{C})$ or
$\mathrm{PGL}_4(\mathbb{C})$. -/
theorem not_isUnit_ofWeights_allOnes : ¬ IsUnit (ofWeights (1 : ℂ) 1 1 1 1 1) := by
  rw [isUnit_ofWeights_iff]
  simp

/-- Consequently, `rMatCF` at `zeta3Complex` is also singular and has no lift to
$\mathrm{GL}_4(\mathbb{C})$ or $\mathrm{PGL}_4(\mathbb{C})$. -/
theorem not_isUnit_rMatCF_zeta3Complex :
    ¬ IsUnit (rMatCF zeta3Complex.1 (zeta3Complex⁻¹).1 zeta3Complex⁻¹
      (zeta3Complex, zeta3Complex⁻¹, zeta3Complex⁻¹)) := by
  rw [rMatCF_zeta3Complex, ofWeights_smul, isUnit_ofWeights_iff]
  simp

/-- Projective equality in $\mathbb{P}(\mathrm{Mat}_4(\mathbb{C}))$ between `rMatCF` at
`zeta3Complex` and the all-ones ASM matrix `ofWeights 1 1 1 1 1 1` (Example 3.6). -/
theorem proj_rMatCF_zeta3Complex_eq :
    Projectivization.mk ℂ
      (rMatCF zeta3Complex.1 (zeta3Complex⁻¹).1 zeta3Complex⁻¹
        (zeta3Complex, zeta3Complex⁻¹, zeta3Complex⁻¹))
      rMatCF_zeta3Complex_ne_zero =
    Projectivization.mk ℂ (ofWeights (1 : ℂ) 1 1 1 1 1) ofWeights_allOnes_ne_zero := by
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (2 * zeta3Complex.1 - 1) two_mul_zeta3Complex_sub_one_ne_zero, ?_⟩
  exact rMatCF_zeta3Complex.symm

/-- Projective equality in $\mathbb{P}(\mathrm{End}_{\mathbb{C}}(\mathbb{C}^2 \otimes
\mathbb{C}^2))$ between `matToEnd ℂ (rMatCF ...)` at `zeta3Complex` and `matToEnd ℂ
(ofWeights 1 1 1 1 1 1)` (Example 3.6). -/
theorem proj_matToEnd_rMatCF_zeta3Complex_eq :
    Projectivization.mk ℂ
      (matToEnd ℂ (rMatCF zeta3Complex.1 (zeta3Complex⁻¹).1 zeta3Complex⁻¹
        (zeta3Complex, zeta3Complex⁻¹, zeta3Complex⁻¹)))
      (fun h ↦ rMatCF_zeta3Complex_ne_zero
        ((matToEnd ℂ).injective (h.trans (map_zero (matToEnd ℂ)).symm))) =
    Projectivization.mk ℂ (matToEnd ℂ (ofWeights (1 : ℂ) 1 1 1 1 1))
      (fun h ↦ ofWeights_allOnes_ne_zero
        ((matToEnd ℂ).injective (h.trans (map_zero (matToEnd ℂ)).symm))) := by
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (2 * zeta3Complex.1 - 1) two_mul_zeta3Complex_sub_one_ne_zero, ?_⟩
  change (2 * zeta3Complex.1 - 1) • matToEnd ℂ (ofWeights (1 : ℂ) 1 1 1 1 1) = _
  rw [← _root_.map_smul, ← rMatCF_zeta3Complex]

end AlternatingSignMatrix

end Papers.arxiv_2210_14883.SixVertex
