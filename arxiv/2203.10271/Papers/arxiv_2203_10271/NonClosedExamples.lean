module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V Gorbatsevich, "On maximal
   extensions of nilpotent Lie algebras", arXiv:2203.10271, https://arxiv.org/abs/2203.10271.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2203_10271.Defs

import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Non-Closed Real Counterexamples in $\mathfrak{sl}_2(\mathbb{R})$ and $\mathbb{R}^2$

This module formalizes the two concrete counterexamples over $\mathbb{R}$ from
V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie algebras* (`arXiv:2203.10271v1`),
illustrating the failure of conjugacy of maximal toric subalgebras and uniqueness of maximal
solvable extensions over non-algebraically-closed fields:

1. **Non-conjugate maximal toric subalgebras in $\mathfrak{sl}_2(\mathbb{R})$** (`main.tex`,
   introduction): the compact 1-dimensional toric subalgebra $\mathfrak{so}(2)$ spanned by
   $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and the split 1-dimensional toric
   subalgebra spanned by $H = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ are both maximal
   toric Lie subalgebras of $\mathfrak{sl}_2(\mathbb{R})$, yet no Lie algebra automorphism of
   $\mathfrak{sl}_2(\mathbb{R})$ maps one onto the other.
2. **Non-isomorphic maximal solvable extensions of $\mathbb{R}^2$** (`main.tex`, Section 3,
   counterexample to Šnobl's conjecture over $\mathbb{R}$): the two 4-dimensional semidirect
   products $\mathbb{R}^2 \rtimes (\mathfrak{so}(2) \oplus \mathbb{R})$ and
   $\mathbb{R}^2 \rtimes \mathfrak{d}_2(\mathbb{R})$ are both solvable extensions of
   $\mathbb{R}^2$ of maximal possible dimension `4` (hence both dimension-maximal and
   inclusion-maximal), yet they are non-isomorphic as real Lie algebras.

## Main declarations

* `Papers.arxiv_2203_10271.sl2R`, `Papers.arxiv_2203_10271.so2ToricSl2`,
  `Papers.arxiv_2203_10271.splitToricSl2`: $\mathfrak{sl}_2(\mathbb{R})$ and its compact and
  split 1-dimensional toric Lie subalgebras.
* `Papers.arxiv_2203_10271.isToricSubalgebra_so2ToricSl2`,
  `Papers.arxiv_2203_10271.isToricSubalgebra_splitToricSl2`,
  `Papers.arxiv_2203_10271.maximal_so2ToricSl2`,
  `Papers.arxiv_2203_10271.maximal_splitToricSl2`,
  `Papers.arxiv_2203_10271.not_exists_lieEquiv_map_splitToric_eq_so2Toric`: toricity,
  maximality, and non-conjugacy in $\mathfrak{sl}_2(\mathbb{R})$.
* `Papers.arxiv_2203_10271.R2`, `Papers.arxiv_2203_10271.compToricDerivR2`,
  `Papers.arxiv_2203_10271.splitToricDerivR2`, `Papers.arxiv_2203_10271.r2CompExtension`,
  `Papers.arxiv_2203_10271.r2SplitExtension`: the 2-dimensional abelian Lie algebra
  $\mathbb{R}^2$, the compact and split 2-dimensional toric derivation subalgebras, and the two
  4-dimensional solvable extensions.
* `Papers.arxiv_2203_10271.finrank_le_four_of_isSolvableExtension_r2`,
  `Papers.arxiv_2203_10271.isDimensionMaximalSolvableExtension_r2CompExtension`,
  `Papers.arxiv_2203_10271.isDimensionMaximalSolvableExtension_r2SplitExtension`,
  `Papers.arxiv_2203_10271.isEmpty_lieEquiv_r2Comp_r2Split`: sharp dimension bound `4`,
  maximality, and non-isomorphism of the two extensions of $\mathbb{R}^2$.

## Source correspondence

* Introduction of Gorbatsevich (`arXiv:2203.10271v1`): non-conjugate compact and split
  1-dimensional toric subalgebras of $\mathfrak{sl}_2(\mathbb{R})$.
* Section 3 of Gorbatsevich (`arXiv:2203.10271v1`): non-isomorphic maximal solvable extensions
  $(\mathfrak{so}(2) \oplus \mathbb{R}) + \mathbb{R}^2$ and $\mathbb{R}^2 + \mathbb{R}^2$ of
  $N = \mathbb{R}^2$ over $\mathbb{R}$.

## Formalization Notes

None for the examples formalized in this module.
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra Matrix Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private Lie-subalgebra and semisimplicity helpers -/

private def spanSingletonLieSubalgebra (K : Type*) {L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (v : L) : LieSubalgebra K L where
  toSubmodule := K ∙ v
  lie_mem' := by
    rintro _ _ hx hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact (K ∙ v).zero_mem

private theorem isLieAbelian_spanSingleton (K : Type*) {L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (v : L) : IsLieAbelian (spanSingletonLieSubalgebra K v) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.2
  change ⁅(x : L), (y : L)⁆ = 0
  rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

private def spanPairLieSubalgebra (K : Type*) {L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (u v : L) (huv : ⁅u, v⁆ = 0) : LieSubalgebra K L where
  toSubmodule := Submodule.span K ({u, v} : Set L)
  lie_mem' := by
    rintro _ _ hx hy
    obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hy
    have hvu : ⁅v, u⁆ = 0 := by rw [← lie_skew, huv, neg_zero]
    have hbr : ⁅a₁ • u + b₁ • v, a₂ • u + b₂ • v⁆ = 0 := by
      rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, lie_smul, lie_smul,
        smul_lie, smul_lie, lie_smul, lie_smul, lie_self, lie_self, huv, hvu]; simp
    rw [hbr]; exact (Submodule.span K ({u, v} : Set L)).zero_mem

private theorem isLieAbelian_spanPair (K : Type*) {L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (u v : L) (huv : ⁅u, v⁆ = 0) :
    IsLieAbelian (spanPairLieSubalgebra K u v huv) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  obtain ⟨a₁, b₁, hx⟩ := Submodule.mem_span_pair.mp x.2
  obtain ⟨a₂, b₂, hy⟩ := Submodule.mem_span_pair.mp y.2
  have hvu : ⁅v, u⁆ = 0 := by rw [← lie_skew, huv, neg_zero]
  change ⁅(x : L), (y : L)⁆ = 0
  rw [← hx, ← hy, add_lie, lie_add, lie_add, smul_lie, smul_lie, lie_smul, lie_smul,
    smul_lie, smul_lie, lie_smul, lie_smul, lie_self, lie_self, huv, hvu]; simp

private theorem finrank_spanPair (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {u v : L} (huv : ⁅u, v⁆ = 0) (hli : LinearIndependent K ![u, v]) :
    Module.finrank K (spanPairLieSubalgebra K u v huv) = 2 := by
  have hrange : Set.range ![u, v] = ({u, v} : Set L) := by ext x; simp [or_comm]
  change Module.finrank K (Submodule.span K ({u, v} : Set L)) = 2
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private theorem isNilpotent_of_isLieAbelian (K : Type*) {L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (hAb : IsLieAbelian L) : LieRing.IsNilpotent L := by
  change LieModule.IsNilpotent L L
  rw [LieModule.isNilpotent_iff K L L]; refine ⟨1, eq_bot_iff.mpr ?_⟩
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lie_le_iff]
  exact fun x _ y _ ↦ by simp [hAb.trivial]

private theorem isSemisimple_of_cube_add_smul_eq_zero {M : Type*} [AddCommGroup M]
    [Module ℝ M] (f : Module.End ℝ M) (c : ℝ) (hc : c ≠ 0)
    (hf : f ^ 3 + c • f = 0) : f.IsSemisimple := by
  let p : ℝ[X] := X ^ 3 + C c * X
  have hdeg : (C c * X : ℝ[X]).natDegree < (X ^ 3 : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]; exact lt_of_le_of_lt natDegree_mul_le (by simp)
  have hp_monic : p.Monic := by simpa [p] using (monic_X_pow 3).add_of_left (degree_lt_degree hdeg)
  have hp : Squarefree p := by
    rintro d ⟨q, hq⟩
    have hd0 : d ≠ 0 := fun h ↦ hp_monic.ne_zero (by rw [h, zero_mul, zero_mul] at hq; exact hq)
    have hq0 : q ≠ 0 := fun h ↦ hp_monic.ne_zero (by rw [h, mul_zero] at hq; exact hq)
    have hdeg3 : p.natDegree = 3 := by
      rw [← natDegree_X_pow (R := ℝ) 3]; exact natDegree_add_eq_left_of_natDegree_lt hdeg
    have hdeg_eq : 3 = 2 * d.natDegree + q.natDegree := by
      rw [← hdeg3, hq, natDegree_mul (mul_ne_zero hd0 hd0) hq0, natDegree_mul hd0 hd0]; ring
    by_cases hd_deg : d.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hd_deg] at hd0 ⊢
      exact isUnit_C.mpr ((C_ne_zero.mp hd0).isUnit)
    · exfalso
      have hd1 : d.natDegree = 1 := by omega
      let r : ℝ := -d.coeff 0 / d.coeff 1
      have hd1_ne : d.coeff 1 ≠ 0 := by rw [← hd1]; exact leadingCoeff_ne_zero.mpr hd0
      have hdr : d.eval r = 0 := by
        rw [eval_eq_sum_range, hd1, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, r]; field_simp; ring
      have hpr : p.eval r = 0 := by rw [hq, eval_mul, eval_mul, hdr, zero_mul, zero_mul]
      have hderiv : derivative p = d * (2 * derivative d * q + d * derivative q) := by
        rw [hq, derivative_mul, derivative_mul]; ring
      have hdp : (derivative p).eval r = 0 := by rw [hderiv, eval_mul, hdr, zero_mul]
      have hp_eval : r ^ 3 + c * r = 0 := by simpa [p] using hpr
      have hdp_eval : 3 * r ^ 2 + c = 0 := by
        have h := hdp; simp only [p, derivative_add, derivative_X_pow, Nat.cast_ofNat,
          derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add,
          eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
        norm_num at h; linarith
      have h2cr : 2 * c * r = 0 := by
        have h1 : 3 * (r ^ 3 + c * r) - r * (3 * r ^ 2 + c) = 0 := by rw [hp_eval, hdp_eval]; ring
        linarith
      have hr0 : r = 0 := (mul_eq_zero.mp h2cr).resolve_left (mul_ne_zero two_ne_zero hc)
      rw [hr0] at hdp_eval; norm_num at hdp_eval; exact hc hdp_eval
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp ?_
  have haev : aeval f p = f ^ 3 + c • f := by simp [p, Algebra.smul_def]
  rw [haev, hf]

/-! ### 1. Non-conjugate maximal toric subalgebras in $\mathfrak{sl}_2(\mathbb{R})$ -/

/-- The 3-dimensional real simple Lie algebra $\mathfrak{sl}_2(\mathbb{R})$ of traceless
$2 \times 2$ real matrices. -/
abbrev sl2R := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

private theorem trace_of_mem_sl2 (x : sl2R) : x.1 0 0 + x.1 1 1 = 0 := by
  simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using
    LieAlgebra.SpecialLinear.mem_sl_iff.mp x.2

/-- The skew-symmetric generator $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ of
$\mathfrak{so}(2) \subset \mathfrak{sl}_2(\mathbb{R})$. -/
def sl2J : sl2R := ⟨!![(0 : ℝ), 1; -1, 0],
  LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two])⟩

/-- The diagonal generator $H = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ of the split
Cartan subalgebra of $\mathfrak{sl}_2(\mathbb{R})$. -/
def sl2H : sl2R := ⟨!![(1 : ℝ), 0; 0, -1],
  LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two])⟩

/-- The symmetric off-diagonal element $K = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of
$\mathfrak{sl}_2(\mathbb{R})$. -/
def sl2K : sl2R := ⟨!![(0 : ℝ), 1; 1, 0],
  LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two])⟩

/-- The upper-triangular root vector $E = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ of
$\mathfrak{sl}_2(\mathbb{R})$. -/
def sl2E : sl2R := ⟨!![(0 : ℝ), 1; 0, 0],
  LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two])⟩

private theorem sl2_ext {x y : sl2R}
    (h00 : x.1 0 0 = y.1 0 0) (h01 : x.1 0 1 = y.1 0 1) (h10 : x.1 1 0 = y.1 1 0) :
    x = y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact h00
  · exact h01
  · exact h10
  · have hx := trace_of_mem_sl2 x; have hy := trace_of_mem_sl2 y; linarith

private theorem sl2J_ne_zero : sl2J ≠ 0 := fun h ↦ by
  have h01 := congrArg (fun x : sl2R ↦ x.1 0 1) h; norm_num [sl2J] at h01

private theorem sl2H_ne_zero : sl2H ≠ 0 := fun h ↦ by
  have h00 := congrArg (fun x : sl2R ↦ x.1 0 0) h; norm_num [sl2H] at h00

private theorem sl2E_ne_zero : sl2E ≠ 0 := fun h ↦ by
  have h01 := congrArg (fun x : sl2R ↦ x.1 0 1) h; norm_num [sl2E] at h01

private theorem bracket_sl2J_sl2H : ⁅sl2J, sl2H⁆ = (-2 : ℝ) • sl2K := by
  apply sl2_ext <;> simp [Ring.lie_def, sl2J, sl2H, sl2K] <;> norm_num

private theorem bracket_sl2J_sl2K : ⁅sl2J, sl2K⁆ = (2 : ℝ) • sl2H := by
  apply sl2_ext <;> simp [Ring.lie_def, sl2J, sl2H, sl2K]; norm_num

private theorem bracket_sl2H_sl2K : ⁅sl2H, sl2K⁆ = (2 : ℝ) • sl2J := by
  apply sl2_ext <;> simp [Ring.lie_def, sl2J, sl2H, sl2K] <;> norm_num

private theorem bracket_sl2H_sl2E : ⁅sl2H, sl2E⁆ = (2 : ℝ) • sl2E := by
  apply sl2_ext <;> simp [Ring.lie_def, sl2H, sl2E]; norm_num

private theorem sl2_decomp (x : sl2R) :
    x = ((x.1 0 1 - x.1 1 0) / 2) • sl2J + (x.1 0 0) • sl2H +
      ((x.1 0 1 + x.1 1 0) / 2) • sl2K := by
  apply sl2_ext <;> simp [sl2J, sl2H, sl2K] <;> ring

private theorem ad_sl2J_cube :
    (LieAlgebra.ad ℝ sl2R sl2J) ^ 3 + (4 : ℝ) • LieAlgebra.ad ℝ sl2R sl2J = 0 := by
  ext x i j
  have had : ∀ y : sl2R,
      ((LieAlgebra.ad ℝ sl2R sl2J) ^ 3 + (4 : ℝ) • LieAlgebra.ad ℝ sl2R sl2J) y =
        ⁅sl2J, ⁅sl2J, ⁅sl2J, y⁆⁆⁆ + (4 : ℝ) • ⁅sl2J, y⁆ := fun y ↦ by
    simp [pow_succ', mul_apply_eq_comp]
  rw [had x]; conv_lhs => rw [sl2_decomp x]
  simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, bracket_sl2J_sl2H,
    bracket_sl2J_sl2K, smul_smul]
  fin_cases i <;> fin_cases j <;> simp [sl2H, sl2K] <;> ring

private theorem ad_sl2H_cube :
    (LieAlgebra.ad ℝ sl2R sl2H) ^ 3 + (-4 : ℝ) • LieAlgebra.ad ℝ sl2R sl2H = 0 := by
  ext x i j
  have had : ∀ y : sl2R,
      ((LieAlgebra.ad ℝ sl2R sl2H) ^ 3 + (-4 : ℝ) • LieAlgebra.ad ℝ sl2R sl2H) y =
        ⁅sl2H, ⁅sl2H, ⁅sl2H, y⁆⁆⁆ + (-4 : ℝ) • ⁅sl2H, y⁆ := fun y ↦ by
    simp [pow_succ', mul_apply_eq_comp]
  rw [had x]
  have hHJ : ⁅sl2H, sl2J⁆ = (2 : ℝ) • sl2K := by
    rw [← lie_skew, bracket_sl2J_sl2H, neg_smul, neg_neg]
  conv_lhs => rw [sl2_decomp x]
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, hHJ,
    bracket_sl2H_sl2K, smul_smul]
  fin_cases i <;> fin_cases j <;> simp [sl2J, sl2K] <;> ring

/-- The compact 1-dimensional toric subalgebra
$\mathfrak{so}(2) \subset \mathfrak{sl}_2(\mathbb{R})$
spanned by $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def so2ToricSl2 : LieSubalgebra ℝ sl2R := spanSingletonLieSubalgebra ℝ sl2J

/-- The split 1-dimensional toric subalgebra of $\mathfrak{sl}_2(\mathbb{R})$ spanned by
$H = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def splitToricSl2 : LieSubalgebra ℝ sl2R := spanSingletonLieSubalgebra ℝ sl2H

/-- The compact toric subalgebra `so2ToricSl2` has dimension `1`. -/
theorem finrank_so2ToricSl2 : Module.finrank ℝ so2ToricSl2 = 1 :=
  finrank_span_singleton sl2J_ne_zero

/-- The split toric subalgebra `splitToricSl2` has dimension `1`. -/
theorem finrank_splitToricSl2 : Module.finrank ℝ splitToricSl2 = 1 :=
  finrank_span_singleton sl2H_ne_zero

/-- `so2ToricSl2` is a toric Lie subalgebra of $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem isToricSubalgebra_so2ToricSl2 : IsToricSubalgebra ℝ sl2R so2ToricSl2 := by
  refine ⟨isLieAbelian_spanSingleton ℝ sl2J, fun x hx ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx; rw [map_smul]
  exact Module.End.IsSemisimple_smul t
    (isSemisimple_of_cube_add_smul_eq_zero _ 4 (by norm_num) ad_sl2J_cube)

/-- `splitToricSl2` is a toric Lie subalgebra of $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem isToricSubalgebra_splitToricSl2 : IsToricSubalgebra ℝ sl2R splitToricSl2 := by
  refine ⟨isLieAbelian_spanSingleton ℝ sl2H, fun x hx ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx; rw [map_smul]
  exact Module.End.IsSemisimple_smul t
    (isSemisimple_of_cube_add_smul_eq_zero _ (-4) (by norm_num) ad_sl2H_cube)

/-- `so2ToricSl2` is maximal among toric Lie subalgebras of $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem maximal_so2ToricSl2 {T : LieSubalgebra ℝ sl2R}
    (hT : IsToricSubalgebra ℝ sl2R T) (hle : so2ToricSl2 ≤ T) : T = so2ToricSl2 := by
  refine le_antisymm (fun x hx ↦ ?_) hle
  have hcomm : ⁅sl2J, x⁆ = 0 :=
    Subtype.ext_iff.mp (hT.1.trivial ⟨sl2J, hle (Submodule.mem_span_singleton_self sl2J)⟩ ⟨x, hx⟩)
  rw [sl2_decomp x] at hcomm
  simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, bracket_sl2J_sl2H,
    bracket_sl2J_sl2K, smul_smul] at hcomm
  have h00 := congrArg (fun z : sl2R ↦ z.1 0 0) hcomm
  have h01 := congrArg (fun z : sl2R ↦ z.1 0 1) hcomm
  simp [sl2H, sl2K] at h00 h01
  rw [sl2_decomp x]
  have hx00 : x.1 0 0 = 0 := by linarith
  have hx01 : x.1 0 1 + x.1 1 0 = 0 := by linarith
  rw [hx00, hx01]; simp only [zero_div, zero_smul, add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨(x.1 0 1 - x.1 1 0) / 2, rfl⟩

/-- `splitToricSl2` is maximal among toric Lie subalgebras of $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem maximal_splitToricSl2 {T : LieSubalgebra ℝ sl2R}
    (hT : IsToricSubalgebra ℝ sl2R T) (hle : splitToricSl2 ≤ T) : T = splitToricSl2 := by
  refine le_antisymm (fun x hx ↦ ?_) hle
  have hcomm : ⁅sl2H, x⁆ = 0 :=
    Subtype.ext_iff.mp (hT.1.trivial ⟨sl2H, hle (Submodule.mem_span_singleton_self sl2H)⟩ ⟨x, hx⟩)
  have hHJ : ⁅sl2H, sl2J⁆ = (2 : ℝ) • sl2K := by
    rw [← lie_skew, bracket_sl2J_sl2H, neg_smul, neg_neg]
  rw [sl2_decomp x] at hcomm
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, hHJ,
    bracket_sl2H_sl2K, smul_smul] at hcomm
  have h01 := congrArg (fun z : sl2R ↦ z.1 0 1) hcomm
  have h10 := congrArg (fun z : sl2R ↦ z.1 1 0) hcomm
  simp [sl2J, sl2K] at h01 h10
  rw [sl2_decomp x]
  have hxsub : x.1 0 1 - x.1 1 0 = 0 := by linarith
  have hxadd : x.1 0 1 + x.1 1 0 = 0 := by linarith
  rw [hxsub, hxadd]; simp only [zero_div, zero_smul, zero_add, add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨x.1 0 0, rfl⟩

/-- No Lie algebra automorphism of $\mathfrak{sl}_2(\mathbb{R})$ maps `splitToricSl2` onto
`so2ToricSl2`. -/
theorem not_exists_lieEquiv_map_splitToric_eq_so2Toric :
    ¬ ∃ φ : sl2R ≃ₗ⁅ℝ⁆ sl2R, splitToricSl2.map φ.toLieHom = so2ToricSl2 := by
  rintro ⟨φ, hmap⟩
  have hHmem : φ sl2H ∈ so2ToricSl2 := by
    rw [← hmap]; exact (LieSubalgebra.mem_map φ.toLieHom splitToricSl2 (φ sl2H)).mpr
      ⟨sl2H, Submodule.mem_span_singleton_self sl2H, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hHmem
  have hEig : c • ⁅sl2J, φ sl2E⁆ = (2 : ℝ) • φ sl2E := by
    rw [← smul_lie, hc, ← φ.map_lie, bracket_sl2H_sl2E, map_smul]
  have hE_symm : (φ sl2E).1 0 1 = (φ sl2E).1 1 0 := by
    have h01 : c * ⁅sl2J, φ sl2E⁆.1 0 1 = 2 * (φ sl2E).1 0 1 :=
      congrArg (fun z : sl2R ↦ z.1 0 1) hEig
    have h10 : c * ⁅sl2J, φ sl2E⁆.1 1 0 = 2 * (φ sl2E).1 1 0 :=
      congrArg (fun z : sl2R ↦ z.1 1 0) hEig
    have hsk : ⁅sl2J, φ sl2E⁆.1 0 1 - ⁅sl2J, φ sl2E⁆.1 1 0 = 0 := by
      simp [Ring.lie_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, sl2J]
      ring
    linear_combination (-h01 + h10 + c * hsk) / 2
  have hJ_sq : ⁅sl2J, ⁅sl2J, φ sl2E⁆⁆ = (-4 : ℝ) • φ sl2E := by
    have htr := trace_of_mem_sl2 (φ sl2E)
    apply sl2_ext <;>
      simp [Ring.lie_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, sl2J] <;>
      linarith
  have hEig2 : (-4 * c ^ 2) • φ sl2E = (4 : ℝ) • φ sl2E := by
    calc
      (-4 * c ^ 2) • φ sl2E = c ^ 2 • ((-4 : ℝ) • φ sl2E) := by rw [smul_smul]; ring_nf
      _ = c ^ 2 • ⁅sl2J, ⁅sl2J, φ sl2E⁆⁆ := by rw [hJ_sq]
      _ = c • ⁅sl2J, c • ⁅sl2J, φ sl2E⁆⁆ := by rw [lie_smul, smul_smul]; ring_nf
      _ = c • ⁅sl2J, (2 : ℝ) • φ sl2E⁆ := by rw [hEig]
      _ = (2 : ℝ) • (c • ⁅sl2J, φ sl2E⁆) := by rw [lie_smul, smul_comm]
      _ = (4 : ℝ) • φ sl2E := by rw [hEig, smul_smul]; norm_num
  have hφE_ne : φ sl2E ≠ 0 := fun h ↦ sl2E_ne_zero (φ.injective (by simpa using h))
  have hcoeff : (-4 * c ^ 2 - 4) • φ sl2E = 0 := by rw [sub_smul, hEig2, sub_self]
  have hsc := (smul_eq_zero.mp hcoeff).resolve_right hφE_ne
  nlinarith [sq_nonneg c]

/-! ### 2. Non-isomorphic maximal solvable extensions of $\mathbb{R}^2$ over $\mathbb{R}$ -/

/-- The 2-dimensional abelian real Lie algebra $\mathbb{R}^2 = \mathrm{Fin}\,2 \to \mathbb{R}$. -/
abbrev R2 := Fin 2 → ℝ

private theorem bracket_r2_zero (x y : R2) : ⁅x, y⁆ = 0 := by
  ext i; change x i * y i - y i * x i = 0; ring

private theorem toLin'_apply_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) (u : R2) (i : Fin 2) :
    Matrix.toLin' M u i = M i 0 * u 0 + M i 1 * u 1 := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The canonical Lie algebra isomorphism identifying $2 \times 2$ real matrices with derivations
of the abelian Lie algebra $\mathbb{R}^2$. -/
@[expose]
def matrixDerivEquivR2 : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieDerivation ℝ R2 R2 where
  toFun M :=
    { toLinearMap := Matrix.toLin' M
      leibniz' := fun x y ↦ by
        rw [bracket_r2_zero x y, map_zero, bracket_r2_zero y _, bracket_r2_zero x _, sub_zero] }
  invFun D := LinearMap.toMatrix' D.toLinearMap
  map_add' M N := LieDerivation.ext fun v ↦ by
    change Matrix.toLin' (M + N) v = Matrix.toLin' M v + Matrix.toLin' N v
    rw [map_add, LinearMap.add_apply]
  map_smul' c M := LieDerivation.ext fun v ↦ by
    change Matrix.toLin' (c • M) v = c • Matrix.toLin' M v
    rw [map_smul, LinearMap.smul_apply]
  map_lie' {M N} := LieDerivation.ext fun v ↦ by
    rw [LieDerivation.commutator_apply]
    change Matrix.toLin' (M * N - N * M) v =
      Matrix.toLin' M (Matrix.toLin' N v) - Matrix.toLin' N (Matrix.toLin' M v)
    rw [map_sub, LinearMap.sub_apply, Matrix.toLin'_mul, Matrix.toLin'_mul,
      LinearMap.comp_apply, LinearMap.comp_apply]
  left_inv M := Matrix.toLin'.symm_apply_apply M
  right_inv D := LieDerivation.ext fun v ↦
    LinearMap.congr_fun (Matrix.toLin'.apply_symm_apply D.toLinearMap) v

@[simp]
theorem matrixDerivEquivR2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : R2) :
    (matrixDerivEquivR2 M : LieDerivation ℝ R2 R2) v = Matrix.toLin' M v := rfl

private def matI2 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 1]
private def matJ2 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; -1, 0]
private def matE11 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]
private def matE22 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 0, 1]

private theorem toLin'_matI2_apply (u : R2) (i : Fin 2) : Matrix.toLin' matI2 u i = u i := by
  fin_cases i <;> simp [toLin'_apply_fin2, matI2]

private theorem toLin'_matJ2_apply (u : R2) (i : Fin 2) :
    Matrix.toLin' matJ2 u i = ![u 1, -u 0] i := by
  fin_cases i <;> simp [toLin'_apply_fin2, matJ2]

private theorem toLin'_matE11_apply (u : R2) (i : Fin 2) :
    Matrix.toLin' matE11 u i = ![u 0, 0] i := by
  fin_cases i <;> simp [toLin'_apply_fin2, matE11]

private theorem toLin'_matE22_apply (u : R2) (i : Fin 2) :
    Matrix.toLin' matE22 u i = ![0, u 1] i := by
  fin_cases i <;> simp [toLin'_apply_fin2, matE22]

private theorem bracket_derivI2_derivJ2 :
    ⁅matrixDerivEquivR2 matI2, matrixDerivEquivR2 matJ2⁆ = 0 := by
  rw [← matrixDerivEquivR2.map_lie]
  have h0 : ⁅matI2, matJ2⁆ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, matI2, matJ2]
  rw [h0, map_zero]

private theorem bracket_derivE11_derivE22 :
    ⁅matrixDerivEquivR2 matE11, matrixDerivEquivR2 matE22⁆ = 0 := by
  rw [← matrixDerivEquivR2.map_lie]
  have h0 : ⁅matE11, matE22⁆ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, matE11, matE22]
  rw [h0, map_zero]

/-- The 2-dimensional compact toric subalgebra $\mathfrak{so}(2) \oplus \mathbb{R} I_2$ of
$\mathrm{Der}(\mathbb{R}^2)$. -/
def compToricDerivR2 : LieSubalgebra ℝ (LieDerivation ℝ R2 R2) :=
  spanPairLieSubalgebra ℝ (matrixDerivEquivR2 matI2) (matrixDerivEquivR2 matJ2)
    bracket_derivI2_derivJ2

/-- The 2-dimensional split toric subalgebra of diagonal derivations of $\mathbb{R}^2$. -/
def splitToricDerivR2 : LieSubalgebra ℝ (LieDerivation ℝ R2 R2) :=
  spanPairLieSubalgebra ℝ (matrixDerivEquivR2 matE11) (matrixDerivEquivR2 matE22)
    bracket_derivE11_derivE22

/-- `compToricDerivR2` has dimension `2`. -/
theorem finrank_compToricDerivR2 : Module.finrank ℝ compToricDerivR2 = 2 := by
  refine finrank_spanPair ℝ bracket_derivI2_derivJ2 ?_
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h00 := congrFun (DFunLike.congr_fun hg ![1, 0]) 0
  have h01 := congrFun (DFunLike.congr_fun hg ![1, 0]) 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LieDerivation.coe_add, LieDerivation.coe_smul, Pi.add_apply, Pi.smul_apply,
    matrixDerivEquivR2_apply, toLin'_matI2_apply, toLin'_matJ2_apply, LieDerivation.coe_zero,
    Pi.zero_apply, smul_eq_mul] at h00 h01
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- `splitToricDerivR2` has dimension `2`. -/
theorem finrank_splitToricDerivR2 : Module.finrank ℝ splitToricDerivR2 = 2 := by
  refine finrank_spanPair ℝ bracket_derivE11_derivE22 ?_
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h00 := congrFun (DFunLike.congr_fun hg ![1, 0]) 0
  have h11 := congrFun (DFunLike.congr_fun hg ![0, 1]) 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LieDerivation.coe_add, LieDerivation.coe_smul, Pi.add_apply, Pi.smul_apply,
    matrixDerivEquivR2_apply, toLin'_matE11_apply, toLin'_matE22_apply, LieDerivation.coe_zero,
    Pi.zero_apply, smul_eq_mul] at h00 h11
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- The 4-dimensional solvable extension $\mathbb{R}^2 \rtimes (\mathfrak{so}(2) \oplus \mathbb{R})$
of $\mathbb{R}^2$. -/
abbrev r2CompExtension := R2 ⋊⁅compToricDerivR2.incl⁆ compToricDerivR2

/-- The 4-dimensional split solvable extension $\mathbb{R}^2 \rtimes \mathfrak{d}_2(\mathbb{R})$
of $\mathbb{R}^2$. -/
abbrev r2SplitExtension := R2 ⋊⁅splitToricDerivR2.incl⁆ splitToricDerivR2

/-- `r2CompExtension` has dimension `4`. -/
theorem finrank_r2CompExtension : Module.finrank ℝ r2CompExtension = 4 := by
  rw [(LieAlgebra.SemiDirectSum.toProdl compToricDerivR2.incl).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Fintype.card_fin, finrank_compToricDerivR2]

/-- `r2SplitExtension` has dimension `4`. -/
theorem finrank_r2SplitExtension : Module.finrank ℝ r2SplitExtension = 4 := by
  rw [(LieAlgebra.SemiDirectSum.toProdl splitToricDerivR2.incl).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Fintype.card_fin, finrank_splitToricDerivR2]

private theorem projr_ker_isNilpotent_semiDirect_r2
    {T : LieSubalgebra ℝ (LieDerivation ℝ R2 R2)} :
    LieRing.IsNilpotent ↥(LieAlgebra.SemiDirectSum.projr T.incl).ker := by
  refine isNilpotent_of_isLieAbelian ℝ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
  have ha0 : a.right = 0 := ha; have hb0 : b.right = 0 := hb
  apply LieAlgebra.SemiDirectSum.ext
  · change ⁅a.left, b.left⁆ + (T.incl a.right) b.left - (T.incl b.right) a.left = 0
    simp [ha0, hb0, bracket_r2_zero]
  · change ⁅a.right, b.right⁆ = 0; rw [ha0, zero_lie]

private theorem nilradical_right_eq_zero_of_semiDirect_r2
    {T : LieSubalgebra ℝ (LieDerivation ℝ R2 R2)}
    (hNil : ∀ d ∈ T, IsNilpotent (d : R2 →ₗ[ℝ] R2) → d = 0)
    {z : R2 ⋊⁅T.incl⁆ T} (hz : z ∈ TauCeti.LieAlgebra.nilradical ℝ (R2 ⋊⁅T.incl⁆ T)) :
    z.right = 0 := by
  let L := R2 ⋊⁅T.incl⁆ T
  obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hz
  have had_pow : ∀ (m : ℕ) (u : R2),
      (((LieAlgebra.ad ℝ L z : Module.End ℝ L) ^ m) (LieAlgebra.SemiDirectSum.inl T.incl u)) =
        LieAlgebra.SemiDirectSum.inl T.incl
          ((((z.right : LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) ^ m) u) := by
    intro m; induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u; rw [pow_succ', mul_apply_eq_comp, ih u, LieAlgebra.ad_apply]
      apply LieAlgebra.SemiDirectSum.ext
      · change ⁅z.left, (((z.right : LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) ^ m) u⁆ +
          (T.incl z.right) ((((z.right : LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) ^ m) u) -
          (T.incl 0) z.left =
          (((z.right : LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) ^ (m + 1)) u
        rw [map_zero, LieDerivation.coe_zero, Pi.zero_apply, sub_zero,
          bracket_r2_zero, zero_add, pow_succ', mul_apply_eq_comp]; rfl
      · change ⁅z.right, (0 : T)⁆ = 0; rw [lie_zero]
  refine Subtype.ext (hNil z.right.1 z.right.2 ⟨k, LinearMap.ext fun u ↦ ?_⟩)
  have h0 := LinearMap.congr_fun hk (LieAlgebra.SemiDirectSum.inl T.incl u)
  rw [had_pow k u, LinearMap.zero_apply] at h0
  exact congrArg LieAlgebra.SemiDirectSum.left h0

private theorem isSolvableExtension_semiDirect_r2 {T : LieSubalgebra ℝ (LieDerivation ℝ R2 R2)}
    (hT : IsLieAbelian T) (hfinT : Module.Finite ℝ T)
    (hNil : ∀ d ∈ T, IsNilpotent (d : R2 →ₗ[ℝ] R2) → d = 0) :
    IsSolvableExtension ℝ R2 (R2 ⋊⁅T.incl⁆ T) := by
  let L := R2 ⋊⁅T.incl⁆ T
  have hfinL : Module.Finite ℝ L :=
    Module.Finite.equiv (LieAlgebra.SemiDirectSum.toProdl T.incl).symm
  have hsol : LieAlgebra.IsSolvable L := by
    rw [LieAlgebra.isSolvable_iff ℝ]; refine ⟨2, ?_⟩
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, eq_bot_iff, LieSubmodule.lie_le_iff]
    have hder1 : ∀ z ∈ ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆, z.right = 0 := by
      intro z hz
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
      change (LieAlgebra.SemiDirectSum.projr T.incl) z = 0
      refine Submodule.span_induction (p := fun w _ ↦ (LieAlgebra.SemiDirectSum.projr T.incl) w = 0)
        ?_ (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun t _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
      rintro _ ⟨a, -, b, -, rfl⟩; exact hT.trivial a.right b.right
    intro x hx y hy
    have hx0 : x.right = 0 := hder1 x hx; have hy0 : y.right = 0 := hder1 y hy
    apply LieAlgebra.SemiDirectSum.ext
    · change ⁅x.left, y.left⁆ + (T.incl x.right) y.left - (T.incl y.right) x.left = 0
      simp [hx0, hy0, bracket_r2_zero]
    · change ⁅x.right, y.right⁆ = 0; rw [hx0, zero_lie]
  refine ⟨⟨hfinL, ⟨?_⟩⟩, hsol⟩
  let I : LieIdeal ℝ L := (LieAlgebra.SemiDirectSum.projr T.incl).ker
  have hI_eq : I = TauCeti.LieAlgebra.nilradical ℝ L := le_antisymm
    (LieIdeal.le_nilradical ℝ L I projr_ker_isNilpotent_semiDirect_r2)
    (fun _ hz ↦ nilradical_right_eq_zero_of_semiDirect_r2 hNil hz)
  exact
    { toFun := fun z ↦ z.1.left
      invFun := fun u ↦ ⟨LieAlgebra.SemiDirectSum.inl T.incl u,
        (SetLike.ext_iff.mp hI_eq _).mp rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {z₁ z₂} ↦ by
        have hz₁ : z₁.1.right = 0 := (SetLike.ext_iff.mp hI_eq z₁.1).mpr z₁.2
        have hz₂ : z₂.1.right = 0 := (SetLike.ext_iff.mp hI_eq z₂.1).mpr z₂.2
        change ⁅z₁.1.left, z₂.1.left⁆ + (T.incl z₁.1.right) z₂.1.left -
          (T.incl z₂.1.right) z₁.1.left = ⁅z₁.1.left, z₂.1.left⁆
        simp [hz₁, hz₂]
      left_inv := fun ⟨⟨l, r⟩, hr⟩ ↦ by
        have hr0 : r = 0 := (SetLike.ext_iff.mp hI_eq ⟨l, r⟩).mpr hr
        subst hr0; rfl
      right_inv := fun _ ↦ rfl }

private theorem compToricDerivR2_eq_zero_of_isNilpotent {d : LieDerivation ℝ R2 R2}
    (hd : d ∈ compToricDerivR2) (hnil : IsNilpotent (d : R2 →ₗ[ℝ] R2)) : d = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hd
  have htr : LinearMap.trace ℝ R2
      ((a • matrixDerivEquivR2 matI2 + b • matrixDerivEquivR2 matJ2 :
        LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have ha0 : a = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2))] at htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_apply] at htr
    have h0 : ((a • matrixDerivEquivR2 matI2 + b • matrixDerivEquivR2 matJ2 :
        LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) (Pi.single 0 1) 0 = a := by
      change a • (matrixDerivEquivR2 matI2 (Pi.single 0 1)) 0 +
        b • (matrixDerivEquivR2 matJ2 (Pi.single 0 1)) 0 = a
      simp [matrixDerivEquivR2_apply, toLin'_matI2_apply, toLin'_matJ2_apply]
    have h1 : ((a • matrixDerivEquivR2 matI2 + b • matrixDerivEquivR2 matJ2 :
        LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) (Pi.single 1 1) 1 = a := by
      change a • (matrixDerivEquivR2 matI2 (Pi.single 1 1)) 1 +
        b • (matrixDerivEquivR2 matJ2 (Pi.single 1 1)) 1 = a
      simp [matrixDerivEquivR2_apply, toLin'_matI2_apply, toLin'_matJ2_apply]
    linarith
  subst ha0; simp only [zero_smul, zero_add] at hnil ⊢; obtain ⟨k, hk⟩ := hnil
  have hsq : ∀ u : R2,
      (((b • matrixDerivEquivR2 matJ2 : LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) ^ 2) u =
        (-b ^ 2) • u := by
    intro u; ext i; rw [sq, mul_apply_eq_comp]
    change b • (matrixDerivEquivR2 matJ2 (b • (matrixDerivEquivR2 matJ2 u))) i = (-b ^ 2) * u i
    simp only [Pi.smul_apply, matrixDerivEquivR2_apply, toLin'_matJ2_apply, smul_eq_mul]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
  have hpow : ∀ (m : ℕ) (u : R2),
      (((b • matrixDerivEquivR2 matJ2 : LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) ^ (2 * m)) u =
        ((-b ^ 2) ^ m) • u := by
    intro m; induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u; have hexp : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [hexp, pow_add, mul_apply_eq_comp, hsq, map_smul, ih, smul_smul]; simp [pow_succ']
  have h2k := LinearMap.congr_fun (congrArg (fun f : R2 →ₗ[ℝ] R2 ↦ f ^ 2) hk) ![1, 0]
  rw [zero_pow (by decide : 2 ≠ 0), ← pow_mul, mul_comm k 2, hpow k ![1, 0]] at h2k
  have h0 := congrFun h2k 0
  simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, LinearMap.zero_apply,
    Pi.zero_apply] at h0
  have hb0 : b = 0 := by nlinarith [eq_zero_of_pow_eq_zero h0]
  subst hb0; simp

private theorem splitToricDerivR2_eq_zero_of_isNilpotent {d : LieDerivation ℝ R2 R2}
    (hd : d ∈ splitToricDerivR2) (hnil : IsNilpotent (d : R2 →ₗ[ℝ] R2)) : d = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hd; obtain ⟨k, hk⟩ := hnil
  have hpow : ∀ (m : ℕ) (u : R2),
      (((a • matrixDerivEquivR2 matE11 + b • matrixDerivEquivR2 matE22 :
        LieDerivation ℝ R2 R2) : R2 →ₗ[ℝ] R2) ^ m) u = ![a ^ m * u 0, b ^ m * u 1] := by
    intro m; induction m with
    | zero => intro u; ext i; fin_cases i <;> simp
    | succ m ih =>
      intro u; rw [pow_succ', mul_apply_eq_comp, ih]; ext i
      change a • (matrixDerivEquivR2 matE11 (![a ^ m * u 0, b ^ m * u 1])) i +
        b • (matrixDerivEquivR2 matE22 (![a ^ m * u 0, b ^ m * u 1])) i =
        ![a ^ (m + 1) * u 0, b ^ (m + 1) * u 1] i
      simp only [matrixDerivEquivR2_apply, toLin'_matE11_apply, toLin'_matE22_apply, smul_eq_mul]
      fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, pow_succ'] <;> ring
  have h0 := LinearMap.congr_fun hk ![1, 0]; have h1 := LinearMap.congr_fun hk ![0, 1]
  rw [hpow k ![1, 0], LinearMap.zero_apply] at h0; rw [hpow k ![0, 1], LinearMap.zero_apply] at h1
  have ha0 : a = 0 := eq_zero_of_pow_eq_zero (by simpa using congrFun h0 0)
  have hb0 : b = 0 := eq_zero_of_pow_eq_zero (by simpa using congrFun h1 1)
  subst ha0; subst hb0; simp

/-- `r2CompExtension` is a 4-dimensional solvable extension of $\mathbb{R}^2$. -/
theorem isSolvableExtension_r2CompExtension : IsSolvableExtension ℝ R2 r2CompExtension :=
  isSolvableExtension_semiDirect_r2 (isLieAbelian_spanPair ℝ _ _ bracket_derivI2_derivJ2)
    (Module.finite_of_finrank_pos (by rw [finrank_compToricDerivR2]; norm_num))
    (fun _ hd ↦ compToricDerivR2_eq_zero_of_isNilpotent hd)

/-- `r2SplitExtension` is a 4-dimensional solvable extension of $\mathbb{R}^2$. -/
theorem isSolvableExtension_r2SplitExtension : IsSolvableExtension ℝ R2 r2SplitExtension :=
  isSolvableExtension_semiDirect_r2 (isLieAbelian_spanPair ℝ _ _ bracket_derivE11_derivE22)
    (Module.finite_of_finrank_pos (by rw [finrank_splitToricDerivR2]; norm_num))
    (fun _ hd ↦ splitToricDerivR2_eq_zero_of_isNilpotent hd)

private theorem finrank_le_two_of_commuting_matrix2 (A : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    (hcomm : ∀ X ∈ A, ∀ Y ∈ A, X * Y = Y * X) : Module.finrank ℝ A ≤ 2 := by
  by_contra hgt
  have hA3 : 3 ≤ Module.finrank ℝ A := by omega
  let trMap : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ := Matrix.traceLinearMap (Fin 2) ℝ ℝ
  let S : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := LinearMap.ker trMap
  have htr_surj : Function.Surjective trMap := fun r ↦ ⟨!![r, 0; 0, 0], by
    simp [trMap, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
  have hrk : Module.finrank ℝ (LinearMap.range trMap) = 1 := by
    rw [LinearMap.range_eq_top.mpr htr_surj, finrank_top, Module.finrank_self]
  have hnull : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
    rw [Module.finrank_matrix, Module.finrank_self]; norm_num
  have hS3 : Module.finrank ℝ S = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker trMap
    change Module.finrank ℝ (LinearMap.ker trMap) = 3; omega
  have hsup_le : Module.finrank ℝ ↥(A ⊔ S) ≤ 4 := by
    have hle := Submodule.finrank_le (A ⊔ S); rw [hnull] at hle; exact hle
  have hinf2 : 2 ≤ Module.finrank ℝ ↥(A ⊓ S) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A S; omega
  let b := Module.finBasis ℝ ↥(A ⊓ S)
  let i0 : Fin (Module.finrank ℝ ↥(A ⊓ S)) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ ↥(A ⊓ S)) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by simp [i0, i1] at h
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := (b i0).1
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := (b i1).1
  have htr1 : X₁ 0 0 + X₁ 1 1 = 0 := by
    simpa [S, trMap, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two] using (b i0).2.2
  have htr2 : X₂ 0 0 + X₂ 1 1 = 0 := by
    simpa [S, trMap, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two] using (b i1).2.2
  have hc12 : X₁ * X₂ = X₂ * X₁ := hcomm X₁ (b i0).2.1 X₂ (b i1).2.1
  have hc00 : X₁ 0 1 * X₂ 1 0 = X₂ 0 1 * X₁ 1 0 := by
    have h := congrFun (congrFun hc12 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have hc01 : X₁ 0 0 * X₂ 0 1 = X₂ 0 0 * X₁ 0 1 := by
    have h := congrFun (congrFun hc12 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination (h - X₁ 0 1 * htr2 + X₂ 0 1 * htr1) / 2
  have hc10 : X₁ 0 0 * X₂ 1 0 = X₂ 0 0 * X₁ 1 0 := by
    have h := congrFun (congrFun hc12 1) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination (-h - X₁ 1 0 * htr2 + X₂ 1 0 * htr1) / 2
  have hprop : ∃ t : ℝ, X₂ = t • X₁ := by
    by_cases ha : X₁ 0 0 ≠ 0
    · refine ⟨X₂ 0 0 / X₁ 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
      · exact (div_mul_cancel₀ _ ha).symm
      · rw [div_mul_eq_mul_div, ← hc01, mul_div_cancel_left₀ _ ha]
      · rw [div_mul_eq_mul_div, ← hc10, mul_div_cancel_left₀ _ ha]
      · have hd1 : X₁ 1 1 = -X₁ 0 0 := by linarith
        have hd2 : X₂ 1 1 = -X₂ 0 0 := by linarith
        rw [hd1, hd2, mul_neg, div_mul_cancel₀ _ ha]
    · push Not at ha
      have ha2 : X₂ 0 0 = 0 ∨ (X₁ 0 1 = 0 ∧ X₁ 1 0 = 0) := by
        rw [ha, zero_mul, zero_eq_mul] at hc01 hc10
        rcases hc01 with h20 | h101
        · exact Or.inl h20
        · rcases hc10 with h20 | h110
          · exact Or.inl h20
          · exact Or.inr ⟨h101, h110⟩
      rcases ha2 with ha2 | ⟨hb1, hc1⟩
      · by_cases hb : X₁ 0 1 ≠ 0
        · refine ⟨X₂ 0 1 / X₁ 0 1, ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
          · rw [ha, ha2, mul_zero]
          · exact (div_mul_cancel₀ _ hb).symm
          · rw [div_mul_eq_mul_div, ← hc00, mul_div_cancel_left₀ _ hb]
          · have hd1 : X₁ 1 1 = 0 := by linarith
            have hd2 : X₂ 1 1 = 0 := by linarith
            rw [hd1, hd2, mul_zero]
        · push Not at hb
          by_cases hc : X₁ 1 0 ≠ 0
          · refine ⟨X₂ 1 0 / X₁ 1 0, ?_⟩
            ext i j; fin_cases i <;> fin_cases j <;>
              simp only [Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
            · rw [ha, ha2, mul_zero]
            · rw [hb, zero_mul] at hc00
              have hb2 : X₂ 0 1 = 0 := (mul_eq_zero.mp hc00.symm).resolve_right hc
              rw [hb, hb2, mul_zero]
            · exact (div_mul_cancel₀ _ hc).symm
            · have hd1 : X₁ 1 1 = 0 := by linarith
              have hd2 : X₂ 1 1 = 0 := by linarith
              rw [hd1, hd2, mul_zero]
          · push Not at hc
            exfalso; apply b.ne_zero i0; ext i j
            fin_cases i <;> fin_cases j <;>
              simp only [Submodule.coe_zero, Matrix.zero_apply, Fin.zero_eta, Fin.mk_one] <;>
              linarith
      · exfalso; apply b.ne_zero i0; ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Submodule.coe_zero, Matrix.zero_apply, Fin.zero_eta, Fin.mk_one] <;>
          linarith
  obtain ⟨t, ht⟩ := hprop
  have hb_eq : b i1 = t • b i0 := Subtype.ext (show (b i1).1 = t • (b i0).1 from ht)
  have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
    (fun i ↦ if i = i1 then (1 : ℝ) else if i = i0 then -t else 0)
  have hsum : ∑ i, (if i = i1 then (1 : ℝ) else if i = i0 then -t else 0) • b i = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1)]
    have hdiff : ∑ i ∈ Finset.univ.erase i1,
        (if i = i1 then (1 : ℝ) else if i = i0 then -t else 0) • b i = (-t) • b i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [hi01]
      · intro i hi hi0; simp [Finset.ne_of_mem_erase hi, hi0]
      · intro hi0; exact False.elim (hi0 (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩))
    rw [hdiff]; simp only [↓reduceIte, one_smul, hb_eq]; module
  have h10 := hlin hsum i1; simp at h10

/-- Every real solvable extension of $\mathbb{R}^2$ has dimension at most `4`. -/
theorem finrank_le_four_of_isSolvableExtension_r2 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hExt : IsSolvableExtension ℝ R2 L) : Module.finrank ℝ L ≤ 4 := by
  obtain ⟨⟨hfinL, ⟨φ⟩⟩, hsolL⟩ := hExt
  let _ : FiniteDimensional ℝ L := hfinL
  let N := TauCeti.LieAlgebra.nilradical ℝ L
  have hAbN : IsLieAbelian N :=
    (lie_abelian_iff_equiv_lie_abelian φ).mpr ⟨fun x y ↦ bracket_r2_zero x y⟩
  let ρ : L →ₗ[ℝ] Module.End ℝ N := LieModule.toEnd ℝ L N
  have hker : LinearMap.ker ρ ≤ N.toSubmodule := by
    intro x hx; rw [LinearMap.mem_ker] at hx
    let J : LieIdeal ℝ L :=
      { toSubmodule := (ℝ ∙ x) ⊔ N.toSubmodule
        lie_mem := by
          intro y z hz
          obtain ⟨u, hu, n, hn, rfl⟩ := Submodule.mem_sup.mp hz
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu; rw [lie_add, lie_smul]
          have hyx : ⁅y, x⁆ ∈ N := TauCeti.derivedSeries_le_nilradical_of_isSolvable
            (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top x))
          exact Submodule.mem_sup_right (N.add_mem (N.smul_mem t hyx) (N.lie_mem hn)) }
    have hAbJ : IsLieAbelian J := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      obtain ⟨u₁, hu₁, n₁, hn₁, ha⟩ := Submodule.mem_sup.mp a.2
      obtain ⟨u₂, hu₂, n₂, hn₂, hb⟩ := Submodule.mem_sup.mp b.2
      obtain ⟨t₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨t₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hxn : ∀ m ∈ N, ⁅x, m⁆ = 0 := fun m hm ↦
        Subtype.ext_iff.mp (LinearMap.congr_fun hx ⟨m, hm⟩)
      have hnx : ∀ m ∈ N, ⁅m, x⁆ = 0 := fun m hm ↦ by rw [← lie_skew, hxn m hm, neg_zero]
      have hnn : ⁅n₁, n₂⁆ = 0 := Subtype.ext_iff.mp (hAbN.trivial ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩)
      change ⁅(a : L), (b : L)⁆ = 0
      rw [← ha, ← hb, add_lie, lie_add, lie_add, smul_lie, smul_lie, lie_smul, lie_smul,
        lie_self, hxn n₂ hn₂, hnx n₁ hn₁, hnn]; simp
    exact LieIdeal.le_nilradical ℝ L J (isNilpotent_of_isLieAbelian ℝ hAbJ)
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
  let ψ : L →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun x ↦ LinearMap.toMatrix'
        (φ.toLinearEquiv.toLinearMap ∘ₗ ρ x ∘ₗ φ.symm.toLinearEquiv.toLinearMap)
      map_add' := fun x y ↦ by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun t x ↦ by
        simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply] }
  have hker_ψ : LinearMap.ker ψ ≤ N.toSubmodule := by
    intro x hx; rw [LinearMap.mem_ker] at hx
    have hx' : (φ.toLinearEquiv.toLinearMap ∘ₗ ρ x ∘ₗ φ.symm.toLinearEquiv.toLinearMap) = 0 := by
      have h0 : Matrix.toLin' (ψ x) = 0 := by rw [hx, map_zero]
      simpa [ψ] using h0
    refine hker (LinearMap.mem_ker.mpr (LinearMap.ext fun n ↦ φ.injective ?_))
    have h0 := LinearMap.congr_fun hx' (φ n); simpa using h0
  have hcomm_ψ : ∀ X ∈ LinearMap.range ψ, ∀ Y ∈ LinearMap.range ψ, X * Y = Y * X := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    apply Matrix.toLin'.injective; refine LinearMap.ext fun u ↦ ?_
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_mul, LinearMap.comp_apply,
      Matrix.toLin'_toMatrix', LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv,
      φ.symm_apply_apply]
    congr 1; apply Subtype.ext
    change ⁅x, ⁅y, (φ.symm u : L)⁆⁆ = ⁅y, ⁅x, (φ.symm u : L)⁆⁆
    have hjac := leibniz_lie x y (φ.symm u : L)
    have hxyN : ⁅x, y⁆ ∈ N := TauCeti.derivedSeries_le_nilradical_of_isSolvable
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
    have htriv : ⁅⁅x, y⁆, (φ.symm u : L)⁆ = 0 :=
      Subtype.ext_iff.mp (hAbN.trivial ⟨⁅x, y⁆, hxyN⟩ (φ.symm u))
    rw [htriv, zero_add] at hjac; exact hjac
  have hrange_le : Module.finrank ℝ (LinearMap.range ψ) ≤ 2 :=
    finrank_le_two_of_commuting_matrix2 (LinearMap.range ψ) hcomm_ψ
  have hker_le : Module.finrank ℝ (LinearMap.ker ψ) ≤ 2 := by
    calc Module.finrank ℝ (LinearMap.ker ψ) ≤ Module.finrank ℝ N.toSubmodule :=
          Submodule.finrank_mono hker_ψ
      _ = Module.finrank ℝ R2 := φ.toLinearEquiv.finrank_eq
      _ = 2 := by rw [Module.finrank_pi, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ; omega

/-- `r2CompExtension` is a dimension-maximal solvable extension of $\mathbb{R}^2$. -/
theorem isDimensionMaximalSolvableExtension_r2CompExtension :
    IsDimensionMaximalSolvableExtension ℝ R2 r2CompExtension := by
  refine ⟨isSolvableExtension_r2CompExtension, fun L' _ _ hL' ↦ ?_⟩
  rw [finrank_r2CompExtension]; exact finrank_le_four_of_isSolvableExtension_r2 hL'

/-- `r2SplitExtension` is a dimension-maximal solvable extension of $\mathbb{R}^2$. -/
theorem isDimensionMaximalSolvableExtension_r2SplitExtension :
    IsDimensionMaximalSolvableExtension ℝ R2 r2SplitExtension := by
  refine ⟨isSolvableExtension_r2SplitExtension, fun L' _ _ hL' ↦ ?_⟩
  rw [finrank_r2SplitExtension]; exact finrank_le_four_of_isSolvableExtension_r2 hL'

/-- `r2CompExtension` is an inclusion-maximal solvable extension of $\mathbb{R}^2$. -/
theorem isInclusionMaximalSolvableExtension_r2CompExtension :
    IsInclusionMaximalSolvableExtension ℝ R2 r2CompExtension :=
  isDimensionMaximalSolvableExtension_r2CompExtension.isInclusionMaximalSolvableExtension

/-- `r2SplitExtension` is an inclusion-maximal solvable extension of $\mathbb{R}^2$. -/
theorem isInclusionMaximalSolvableExtension_r2SplitExtension :
    IsInclusionMaximalSolvableExtension ℝ R2 r2SplitExtension :=
  isDimensionMaximalSolvableExtension_r2SplitExtension.isInclusionMaximalSolvableExtension

/-- The two 4-dimensional maximal solvable extensions `r2CompExtension` and `r2SplitExtension`
of $\mathbb{R}^2$ are not isomorphic over $\mathbb{R}$. -/
theorem isEmpty_lieEquiv_r2Comp_r2Split :
    IsEmpty (r2CompExtension ≃ₗ⁅ℝ⁆ r2SplitExtension) := by
  refine ⟨fun e ↦ ?_⟩
  let x₀ : r2CompExtension := LieAlgebra.SemiDirectSum.inr compToricDerivR2.incl
    ⟨matrixDerivEquivR2 matJ2, Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩⟩
  let n₀ : r2CompExtension := LieAlgebra.SemiDirectSum.inl compToricDerivR2.incl ![1, 0]
  have hn₀_mem : n₀ ∈ TauCeti.LieAlgebra.nilradical ℝ r2CompExtension :=
    LieIdeal.le_nilradical ℝ r2CompExtension _ projr_ker_isNilpotent_semiDirect_r2 rfl
  have hcomp_one : ⁅x₀, n₀⁆ = LieAlgebra.SemiDirectSum.inl compToricDerivR2.incl ![0, -1] := by
    apply LieAlgebra.SemiDirectSum.ext
    · change ⁅(0 : R2), (![1, 0] : R2)⁆ + (matrixDerivEquivR2 matJ2) ![1, 0] -
        ((0 : compToricDerivR2) : LieDerivation ℝ R2 R2) 0 = ![0, -1]
      ext i
      simp only [bracket_r2_zero, zero_add, ZeroMemClass.coe_zero, LieDerivation.coe_zero,
        Pi.zero_apply, sub_zero, matrixDerivEquivR2_apply, toLin'_matJ2_apply]
      fin_cases i <;> simp
    · change ⁅(⟨matrixDerivEquivR2 matJ2, _⟩ : compToricDerivR2), (0 : compToricDerivR2)⁆ = 0
      rw [lie_zero]
  have hcomp_sq : ⁅x₀, ⁅x₀, n₀⁆⁆ = -n₀ := by
    rw [hcomp_one]; apply LieAlgebra.SemiDirectSum.ext
    · change ⁅(0 : R2), (![0, -1] : R2)⁆ + (matrixDerivEquivR2 matJ2) ![0, -1] -
        ((0 : compToricDerivR2) : LieDerivation ℝ R2 R2) 0 = -(![1, 0] : R2)
      ext i
      simp only [bracket_r2_zero, zero_add, ZeroMemClass.coe_zero, LieDerivation.coe_zero,
        Pi.zero_apply, sub_zero, matrixDerivEquivR2_apply, toLin'_matJ2_apply]
      fin_cases i <;> simp
    · change ⁅(⟨matrixDerivEquivR2 matJ2, _⟩ : compToricDerivR2), (0 : compToricDerivR2)⁆ = -0
      rw [lie_zero, neg_zero]
  have hen₀_mem : e n₀ ∈ TauCeti.LieAlgebra.nilradical ℝ r2SplitExtension :=
    TauCeti.LieAlgebra.nilradical_map_equiv ℝ r2CompExtension e ▸ LieIdeal.mem_map hn₀_mem
  have hen₀_right : (e n₀).right = 0 :=
    nilradical_right_eq_zero_of_semiDirect_r2
      (fun _ hd ↦ splitToricDerivR2_eq_zero_of_isNilpotent hd) hen₀_mem
  have hsplit_sq : ⁅e x₀, ⁅e x₀, e n₀⁆⁆ = -e n₀ := by
    rw [← e.map_lie, ← e.map_lie, hcomp_sq, map_neg]
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (e x₀).right.2
  have hleft := congrArg LieAlgebra.SemiDirectSum.left hsplit_sq
  change ⁅(e x₀).left, ⁅(e x₀).left, (e n₀).left⁆ +
      ((e x₀).right : LieDerivation ℝ R2 R2) (e n₀).left -
      ((e n₀).right : LieDerivation ℝ R2 R2) (e x₀).left⁆ +
    ((e x₀).right : LieDerivation ℝ R2 R2) (⁅(e x₀).left, (e n₀).left⁆ +
      ((e x₀).right : LieDerivation ℝ R2 R2) (e n₀).left -
      ((e n₀).right : LieDerivation ℝ R2 R2) (e x₀).left) -
    ((⁅(e x₀).right, (e n₀).right⁆ : splitToricDerivR2) : LieDerivation ℝ R2 R2) (e x₀).left =
    -(e n₀).left at hleft
  have hstep : ((e x₀).right : LieDerivation ℝ R2 R2) (e n₀).left =
      ![a * (e n₀).left 0, b * (e n₀).left 1] := by
    ext i
    simp only [← hab, LieDerivation.coe_add, LieDerivation.coe_smul, Pi.add_apply, Pi.smul_apply,
      matrixDerivEquivR2_apply, toLin'_matE11_apply, toLin'_matE22_apply, smul_eq_mul]
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> ring
  have hstep2 : ((e x₀).right : LieDerivation ℝ R2 R2)
      (((e x₀).right : LieDerivation ℝ R2 R2) (e n₀).left) =
      ![a ^ 2 * (e n₀).left 0, b ^ 2 * (e n₀).left 1] := by
    rw [hstep]; ext i
    simp only [← hab, LieDerivation.coe_add, LieDerivation.coe_smul, Pi.add_apply, Pi.smul_apply,
      matrixDerivEquivR2_apply, toLin'_matE11_apply, toLin'_matE22_apply, smul_eq_mul]
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> ring
  simp only [hen₀_right, lie_zero, ZeroMemClass.coe_zero, LieDerivation.coe_zero, Pi.zero_apply,
    sub_zero, bracket_r2_zero, zero_add, hstep2] at hleft
  have hcoord0 : a ^ 2 * (e n₀).left 0 = -(e n₀).left 0 := by simpa using congrFun hleft 0
  have hcoord1 : b ^ 2 * (e n₀).left 1 = -(e n₀).left 1 := by simpa using congrFun hleft 1
  have hen₀_left_ne : (e n₀).left ≠ 0 := by
    intro h0
    have hen₀_zero : e n₀ = 0 := LieAlgebra.SemiDirectSum.ext h0 hen₀_right
    have hn₀_zero : n₀ = 0 := e.injective
      (show e.toLieHom n₀ = e.toLieHom 0 by change e n₀ = e 0; rw [hen₀_zero, map_zero])
    have h10 := congrFun (congrArg LieAlgebra.SemiDirectSum.left hn₀_zero) 0
    change (![1, 0] : R2) 0 = (0 : R2) 0 at h10; norm_num at h10
  have hu0_or : (e n₀).left 0 ≠ 0 ∨ (e n₀).left 1 ≠ 0 := by
    by_contra! hall; apply hen₀_left_ne; ext i; fin_cases i
    · exact hall.1
    · exact hall.2
  rcases hu0_or with hu0 | hu1
  · have ha2 : a ^ 2 + 1 = 0 := mul_right_cancel₀ hu0 (by linear_combination hcoord0)
    nlinarith [sq_nonneg a]
  · have hb2 : b ^ 2 + 1 = 0 := mul_right_cancel₀ hu1 (by linear_combination hcoord1)
    nlinarith [sq_nonneg b]

end Papers.arxiv_2203_10271

end
