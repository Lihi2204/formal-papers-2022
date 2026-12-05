module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Matrix-Decay Lip-Seminorms and Weighted Schur Estimates

Formalizes the Chakraborty-style matrix-entry decay Lip-seminorm `basisDecayLip` on bounded and
compact operators over a Hilbert space equipped with an embedded orthonormal basis `f : ι ↪ ℕ`,
`e : HilbertBasis ι ℂ H`, together with finite-rank tail compression estimates, the weighted Schur
operator-norm bound, and compactness for $p > 1$ (`main.tex:125--130`).

## Main declarations

* `Papers.«arxiv-2211.04321».basisDecayLip`: matrix-entry weighted decay Lip-seminorm
  $\sup_{i, j} (f(i) + f(j) + 2)^p \lvert \langle T e_i, e_j \rangle \rvert$.
* `Papers.«arxiv-2211.04321».norm_sub_basisFinProj_le_basisDecayLip_mul_tsum`,
  `Papers.«arxiv-2211.04321».norm_le_basisDecayLip_mul_tsum`: weighted Schur tail and norm bounds.
* `Papers.«arxiv-2211.04321».isCompactOperator_of_basisDecayLip_lt_top`,
  `Papers.«arxiv-2211.04321».basisDecayLip_basisFinProj_lt_top`,
  `Papers.«arxiv-2211.04321».exists_norm_sub_basisFinProj_lt`: compactness and finite-rank
  approximation.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`):
* Decay Lip-seminorm $\tilde{L}$ on $\mathscr{K}(\mathcal{H})$ (`main.tex:125--130`), repaired
  without the invalid real-entry restriction (`main.tex:126`).

## Formalization notes

See `Papers/arxiv-2211.04321/README.md` (`## Formalization Notes`) and `ToeplitzCQMS.lean` for
the disproof and repair of the real-entry restriction at `main.tex:126`. All declarations in this
module depend only on standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex ContinuousLinearMap Filter Finset Function InnerProductSpace Metric Set
open scoped BigOperators CStarAlgebra ENNReal InnerProductSpace NNReal Topology

/-- Weighted matrix-entry decay Lip-seminorm associated to an embedded orthonormal basis
`f : ι ↪ ℕ`, `e : HilbertBasis ι ℂ H` and exponent `p : ℝ`:
$\sup_{i, j} (f(i) + f(j) + 2)^p \lvert \langle T e_i, e_j \rangle \rvert$. -/
def basisDecayLip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H) (p : ℝ) :
    CStarAlgebra.ExtendedLipSeminorm (H →L[ℂ] H) where
  toFun T := ⨆ (i : ι) (j : ι),
    ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖)
  map_zero' := by simp
  map_add_le' S T := by
    refine iSup₂_le fun i j ↦ ?_
    have hw : 0 ≤ ((f i : ℝ) + (f j : ℝ) + 2) ^ p := by positivity
    have hnorm : ‖⟪(S + T) (e i), e j⟫_ℂ‖ ≤ ‖⟪S (e i), e j⟫_ℂ‖ + ‖⟪T (e i), e j⟫_ℂ‖ := by
      rw [add_apply, inner_add_left]
      exact norm_add_le _ _
    have hS : ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪S (e i), e j⟫_ℂ‖) ≤
        ⨆ (i : ι) (j : ι),
          ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪S (e i), e j⟫_ℂ‖) :=
      le_iSup₂ (f := fun i' j' ↦
        ENNReal.ofReal (((f i' : ℝ) + (f j' : ℝ) + 2) ^ p * ‖⟪S (e i'), e j'⟫_ℂ‖)) i j
    have hT : ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖) ≤
        ⨆ (i : ι) (j : ι),
          ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖) :=
      le_iSup₂ (f := fun i' j' ↦
        ENNReal.ofReal (((f i' : ℝ) + (f j' : ℝ) + 2) ^ p * ‖⟪T (e i'), e j'⟫_ℂ‖)) i j
    calc ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪(S + T) (e i), e j⟫_ℂ‖)
        ≤ ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p *
            (‖⟪S (e i), e j⟫_ℂ‖ + ‖⟪T (e i), e j⟫_ℂ‖)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm hw)
      _ = ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪S (e i), e j⟫_ℂ‖) +
            ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖) := by
          rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := add_le_add hS hT
  map_smul_eq_mul' c T := by
    have hentry (i j : ι) :
        ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪(c • T) (e i), e j⟫_ℂ‖) =
          (‖c‖₊ : ℝ≥0∞) *
            ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖) := by
      rw [smul_apply, inner_smul_left, norm_mul, Complex.norm_conj,
        mul_left_comm, ENNReal.ofReal_mul (norm_nonneg c), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    simp_rw [hentry, ← ENNReal.mul_iSup]
  map_star' T := by
    have hstar (i j : ι) :
        ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪(star T) (e i), e j⟫_ℂ‖) =
          ENNReal.ofReal (((f j : ℝ) + (f i : ℝ) + 2) ^ p * ‖⟪T (e j), e i⟫_ℂ‖) := by
      have hadj : ⟪(star T) (e i), e j⟫_ℂ = ⟪e i, T (e j)⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left T (e j) (e i)
      rw [hadj, ← inner_conj_symm (T (e j)) (e i), Complex.norm_conj, add_comm (f i : ℝ) (f j : ℝ)]
    simp_rw [hstar]
    exact iSup_comm

@[simp, grind =]
theorem basisDecayLip_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H) (p : ℝ)
    (T : H →L[ℂ] H) :
    basisDecayLip f e p T =
      ⨆ (i : ι) (j : ι),
        ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖) := by
  rfl

theorem basisDecayLip_le_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H) (p : ℝ)
    (T : H →L[ℂ] H) (R : ℝ≥0) :
    basisDecayLip f e p T ≤ R ↔
      ∀ i j : ι, ((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖ ≤ R := by
  rw [basisDecayLip_apply]
  simp_rw [iSup_le_iff, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff R.coe_nonneg]

theorem inner_le_basisDecayLip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H) (p : ℝ)
    {T : H →L[ℂ] H} (hfin : basisDecayLip f e p T < ⊤) (i j : ι) :
    ‖⟪T (e i), e j⟫_ℂ‖ ≤ (basisDecayLip f e p T).toReal * (((f i : ℝ) + (f j : ℝ) + 2) ^ p)⁻¹ := by
  have hw : 0 < ((f i : ℝ) + (f j : ℝ) + 2) ^ p := by positivity
  have hle : ENNReal.ofReal (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖) ≤
      basisDecayLip f e p T := by
    rw [basisDecayLip_apply]
    exact le_trans
      (le_iSup (fun j' ↦ ENNReal.ofReal (((f i : ℝ) + (f j' : ℝ) + 2) ^ p * ‖⟪T (e i), e j'⟫_ℂ‖)) j)
      (le_iSup (fun i' ↦ ⨆ j' : ι,
        ENNReal.ofReal (((f i' : ℝ) + (f j' : ℝ) + 2) ^ p * ‖⟪T (e i'), e j'⟫_ℂ‖)) i)
  have hreal : ((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖ ≤
      (basisDecayLip f e p T).toReal := by
    simpa [ENNReal.toReal_ofReal (by positivity :
        0 ≤ ((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖)] using
      ENNReal.toReal_mono hfin.ne hle
  calc ‖⟪T (e i), e j⟫_ℂ‖
      = (((f i : ℝ) + (f j : ℝ) + 2) ^ p * ‖⟪T (e i), e j⟫_ℂ‖) *
          (((f i : ℝ) + (f j : ℝ) + 2) ^ p)⁻¹ := by
        rw [mul_comm (((f i : ℝ) + (f j : ℝ) + 2) ^ p), mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
    _ ≤ (basisDecayLip f e p T).toReal * (((f i : ℝ) + (f j : ℝ) + 2) ^ p)⁻¹ :=
        mul_le_mul_of_nonneg_right hreal (by positivity)

/-- Orthogonal projection onto the finite span of `{e k : k ∈ S}`. -/
def basisFinProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (e : HilbertBasis ι ℂ H) (S : Finset ι) : H →L[ℂ] H :=
  ∑ k ∈ S, InnerProductSpace.rankOne ℂ (e k) (e k)

@[simp, grind =]
theorem basisFinProj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (e : HilbertBasis ι ℂ H) (S : Finset ι) (x : H) :
    basisFinProj e S x = ∑ k ∈ S, ⟪e k, x⟫_ℂ • e k := by
  simp [basisFinProj, InnerProductSpace.rankOne_apply]

theorem basisFinProj_mem_compactTwoSidedIdeal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (e : HilbertBasis ι ℂ H)
    (S : Finset ι) :
    basisFinProj e S ∈ compactTwoSidedIdeal ℂ H := by
  change basisFinProj e S ∈ (compactTwoSidedIdeal ℂ H).toSubmodule
  refine Submodule.sum_mem _ fun k _ ↦ mem_compactTwoSidedIdeal_iff.mpr ?_
  let rk : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (e k) (e k)
  have hlin : IsCompactOperator (rk : H →ₗ[ℂ] H) := by
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall (rk : H →ₗ[ℂ] H) zero_lt_one]
    let img : Set H := (fun c : ℂ ↦ c • e k) '' closedBall (0 : ℂ) 1
    have himg_cpct : IsCompact img :=
      (isCompact_closedBall (0 : ℂ) 1).image (continuous_id.smul continuous_const)
    have hsub : rk '' closedBall 0 1 ⊆ img := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟪e k, x⟫_ℂ, ?_, (InnerProductSpace.rankOne_apply (e k) (e k) x).symm⟩
      rw [mem_closedBall_zero_iff]
      calc ‖⟪e k, x⟫_ℂ‖ ≤ ‖e k‖ * ‖x‖ := norm_inner_le_norm _ _
        _ = 1 * ‖x‖ := by rw [e.orthonormal.norm_eq_one k]
        _ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hx
    exact himg_cpct.of_isClosed_subset isClosed_closure
      (himg_cpct.isClosed.closure_subset_iff.mpr hsub)
  exact hlin

theorem inner_basisFinProj_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (e : HilbertBasis ι ℂ H) (S : Finset ι) (x y : H) :
    ⟪basisFinProj e S x, y⟫_ℂ = ⟪x, basisFinProj e S y⟫_ℂ := by
  simp only [basisFinProj_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem basisFinProj_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [DecidableEq ι] (e : HilbertBasis ι ℂ H) (S : Finset ι) (i : ι) :
    basisFinProj e S (e i) = if i ∈ S then e i else 0 := by
  rw [basisFinProj_apply]
  have hortho (k : ι) : ⟪e k, e i⟫_ℂ = if k = i then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp e.orthonormal k i
  simp_rw [hortho, ite_smul, one_smul, zero_smul]
  exact Finset.sum_ite_eq' S i e

theorem norm_basisFinProj_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (e : HilbertBasis ι ℂ H) (S : Finset ι) :
    ‖basisFinProj e S‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖basisFinProj e S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hinner : (⟪basisFinProj e S x, basisFinProj e S x⟫_ℂ).re =
        ∑ k ∈ S, ‖⟪e k, x⟫_ℂ‖ ^ 2 := by
      rw [basisFinProj_apply, sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [inner_smul_left, inner_sum]
      have hortho : ∑ j ∈ S, ⟪e k, ⟪e j, x⟫_ℂ • e j⟫_ℂ = ⟪e k, x⟫_ℂ := by
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k, mul_ite, mul_one,
          mul_zero]
        rw [Finset.sum_ite_eq]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [hortho, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hre : (⟪basisFinProj e S x, basisFinProj e S x⟫_ℂ).re = ‖basisFinProj e S x‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [← hre, hinner]
    exact Orthonormal.sum_inner_products_le x e.orthonormal
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem basisFinProj_comp_eq_sum_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (e : HilbertBasis ι ℂ H)
    (S : Finset ι) (T : H →L[ℂ] H) :
    basisFinProj e S * T * basisFinProj e S =
      ∑ i ∈ S, ∑ j ∈ S, ⟪e j, T (e i)⟫_ℂ • InnerProductSpace.rankOne ℂ (e j) (e i) := by
  ext x
  change basisFinProj e S (T (basisFinProj e S x)) =
    (∑ i ∈ S, ∑ j ∈ S, ⟪e j, T (e i)⟫_ℂ • InnerProductSpace.rankOne ℂ (e j) (e i)) x
  rw [basisFinProj_apply, basisFinProj_apply, map_sum]
  simp only [map_smul, inner_sum, inner_smul_right, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

theorem inner_sub_basisFinProj_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [DecidableEq ι] (e : HilbertBasis ι ℂ H) (S : Finset ι)
    (T : H →L[ℂ] H) (i j : ι) :
    ‖⟪(T - basisFinProj e S * T * basisFinProj e S) (e i), e j⟫_ℂ‖ =
      if i ∈ S ∧ j ∈ S then 0 else ‖⟪T (e i), e j⟫_ℂ‖ := by
  have hcomp : ⟪(basisFinProj e S * T * basisFinProj e S) (e i), e j⟫_ℂ =
      if i ∈ S ∧ j ∈ S then ⟪T (e i), e j⟫_ℂ else 0 := by
    change ⟪basisFinProj e S (T (basisFinProj e S (e i))), e j⟫_ℂ = _
    rw [inner_basisFinProj_left, basisFinProj_basis, basisFinProj_basis]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  rw [sub_apply, inner_sub_left, hcomp]
  split_ifs <;> simp

/-- Finite cutoff of `ι` along an embedding `f : ι ↪ ℕ`. -/
def basisCutoffFinset {ι : Type*} (f : ι ↪ ℕ) (N : ℕ) : Finset ι :=
  (Finset.range N).preimage f f.injective.injOn

@[simp, grind =]
theorem mem_basisCutoffFinset {ι : Type*} (f : ι ↪ ℕ) (N : ℕ) (k : ι) :
    k ∈ basisCutoffFinset f N ↔ f k < N := by
  simp [basisCutoffFinset]

private lemma tsum_norm_sq_repr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (e : HilbertBasis ι ℂ H) (x : H) :
    ∑' i : ι, ENNReal.ofReal ‖e.repr x i‖ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hhas : HasSum (fun i : ι ↦ ‖e.repr x i‖ ^ 2) (‖x‖ ^ 2) := by
    have h0 := (Complex.reCLM.hasSum (e.hasSum_inner_mul_inner x x))
    have hre1 : (Complex.reCLM ⟪x, x⟫_ℂ) = ‖x‖ ^ 2 := by
      simp [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [hre1] at h0
    refine h0.congr_fun fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.reCLM_apply, e.repr_apply_apply, ← inner_conj_symm (e i) x, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.norm_conj]
  rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _)]

private theorem opNorm_le_of_entry_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (e : HilbertBasis ι ℂ H)
    (S : H →L[ℂ] H) (w : ι → ι → ℝ) (hw_nonneg : ∀ i j, 0 ≤ w i j) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ i j, ‖⟪S (e i), e j⟫_ℂ‖ ≤ w i j)
    (hrow : ∀ i, ∑' j : ι, ENNReal.ofReal (w i j) ≤ ENNReal.ofReal M)
    (hcol : ∀ j, ∑' i : ι, ENNReal.ofReal (w i j) ≤ ENNReal.ofReal M) :
    ‖S‖ ≤ M := by
  have hxy (x y : H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖⟪S x, y⟫_ℂ‖ ≤ M := by
    have hSx : HasSum (fun i : ι ↦ starRingEnd ℂ (e.repr x i) * ⟪S (e i), y⟫_ℂ) ⟪S x, y⟫_ℂ := by
      let φy : H →+ ℂ :=
        { toFun := fun z ↦ ⟪z, y⟫_ℂ
          map_zero' := inner_zero_left y
          map_add' := fun a b ↦ inner_add_left a b y }
      have hφy : Continuous φy :=
        continuous_inner.comp (continuous_id.prodMk continuous_const)
      have h1 := ((e.hasSum_repr x).map S S.continuous).map φy hφy
      refine h1.congr_fun fun i ↦ ?_
      dsimp only [Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, φy]
      rw [map_smul, inner_smul_left]
    have hSiy (i : ι) : ENNReal.ofReal ‖⟪S (e i), y⟫_ℂ‖ ≤
        ∑' j : ι, ENNReal.ofReal ‖e.repr y j‖ * ENNReal.ofReal (w i j) := by
      let ψi : H →L[ℂ] ℂ := innerSL ℂ (S (e i))
      have h1 : HasSum (fun j : ι ↦ e.repr y j * ⟪S (e i), e j⟫_ℂ) ⟪S (e i), y⟫_ℂ := by
        have h := (e.hasSum_repr y).map ψi ψi.continuous
        refine h.congr_fun fun j ↦ ?_
        dsimp only [Function.comp_apply, ψi]
        rw [innerSL_apply_apply, inner_smul_right]
      have hsum_w : Summable (w i) := by
        have hne : ∑' j : ι, ENNReal.ofReal (w i j) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hrow i)
        simpa [ENNReal.toReal_ofReal (hw_nonneg i _)] using ENNReal.summable_toReal hne
      have hy_le (j : ι) : ‖e.repr y j‖ ≤ 1 := by
        rw [e.repr_apply_apply]
        calc ‖⟪e j, y⟫_ℂ‖ ≤ ‖e j‖ * ‖y‖ := norm_inner_le_norm _ _
          _ = 1 * ‖y‖ := by rw [e.orthonormal.norm_eq_one j]
          _ ≤ 1 := by linarith
      have hbd (j : ι) : ‖e.repr y j * ⟪S (e i), e j⟫_ℂ‖ ≤ w i j := by
        rw [norm_mul]
        calc ‖e.repr y j‖ * ‖⟪S (e i), e j⟫_ℂ‖
            ≤ 1 * w i j := mul_le_mul (hy_le j) (hw i j) (norm_nonneg _) zero_le_one
          _ = w i j := one_mul _
      have hsum_term : Summable (fun j : ι ↦ ‖e.repr y j * ⟪S (e i), e j⟫_ℂ‖) :=
        hsum_w.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
      have hsum_rhs : Summable (fun j : ι ↦ ‖e.repr y j‖ * w i j) :=
        hsum_w.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (hw_nonneg i j)) fun j ↦
          calc ‖e.repr y j‖ * w i j ≤ 1 * w i j :=
                mul_le_mul_of_nonneg_right (hy_le j) (hw_nonneg i j)
            _ = w i j := one_mul _
      have hreal : ‖⟪S (e i), y⟫_ℂ‖ ≤ ∑' j : ι, ‖e.repr y j‖ * w i j := by
        rw [← h1.tsum_eq]
        refine (norm_tsum_le_tsum_norm hsum_term).trans ?_
        refine hsum_term.tsum_le_tsum (fun j ↦ ?_) hsum_rhs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hw i j) (norm_nonneg _)
      calc ENNReal.ofReal ‖⟪S (e i), y⟫_ℂ‖
          ≤ ENNReal.ofReal (∑' j : ι, ‖e.repr y j‖ * w i j) := ENNReal.ofReal_le_ofReal hreal
        _ = ∑' j : ι, ENNReal.ofReal (‖e.repr y j‖ * w i j) :=
            ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (norm_nonneg _) (hw_nonneg i j))
              hsum_rhs
        _ = ∑' j : ι, ENNReal.ofReal ‖e.repr y j‖ * ENNReal.ofReal (w i j) :=
            tsum_congr fun j ↦ ENNReal.ofReal_mul (norm_nonneg _)
    let A : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal ‖e.repr x i‖
    let B : ι → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ‖e.repr y j‖
    let W : ι → ι → ℝ≥0∞ := fun i j ↦ ENNReal.ofReal (w i j)
    have hA_sq : ∑' i : ι, A i ^ 2 ≤ 1 := by
      calc ∑' i : ι, A i ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := tsum_norm_sq_repr e x
        _ ≤ ENNReal.ofReal (1 ^ 2) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2)
        _ = 1 := by norm_num
    have hB_sq : ∑' j : ι, B j ^ 2 ≤ 1 := by
      calc ∑' j : ι, B j ^ 2 = ENNReal.ofReal (‖y‖ ^ 2) := tsum_norm_sq_repr e y
        _ ≤ ENNReal.ofReal (1 ^ 2) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hy 2)
        _ = 1 := by norm_num
    have hschur : ∑' i : ι, A i * ∑' j : ι, B j * W i j ≤ ENNReal.ofReal M := by
      have h2 : 2 * ∑' i : ι, A i * ∑' j : ι, B j * W i j ≤ 2 * ENNReal.ofReal M := by
        calc 2 * ∑' i : ι, A i * ∑' j : ι, B j * W i j
            = ∑' i : ι, 2 * (A i * ∑' j : ι, B j * W i j) := by rw [ENNReal.tsum_mul_left]
          _ = ∑' i : ι, ∑' j : ι, (2 * A i * B j) * W i j := by
              refine tsum_congr fun i ↦ ?_
              rw [← mul_assoc, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun j ↦ by ring
          _ ≤ ∑' i : ι, ∑' j : ι, (A i ^ 2 * W i j + B j ^ 2 * W i j) := by
              refine tsum_le_tsum fun i ↦ tsum_le_tsum fun j ↦ ?_
              have hAB_real : 2 * ‖e.repr x i‖ * ‖e.repr y j‖ ≤
                  ‖e.repr x i‖ ^ 2 + ‖e.repr y j‖ ^ 2 :=
                two_mul_le_add_sq ‖e.repr x i‖ ‖e.repr y j‖
              have hAB : 2 * A i * B j ≤ A i ^ 2 + B j ^ 2 := by
                have hL : ENNReal.ofReal (2 * ‖e.repr x i‖ * ‖e.repr y j‖) = 2 * A i * B j := by
                  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
                    ENNReal.ofReal_ofNat]
                calc 2 * A i * B j
                    = ENNReal.ofReal (2 * ‖e.repr x i‖ * ‖e.repr y j‖) := hL.symm
                  _ ≤ ENNReal.ofReal (‖e.repr x i‖ ^ 2 + ‖e.repr y j‖ ^ 2) :=
                        ENNReal.ofReal_le_ofReal hAB_real
                  _ = A i ^ 2 + B j ^ 2 := by
                        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
                          ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
              calc (2 * A i * B j) * W i j ≤ (A i ^ 2 + B j ^ 2) * W i j :=
                    mul_le_mul' hAB le_rfl
                _ = A i ^ 2 * W i j + B j ^ 2 * W i j := add_mul _ _ _
          _ = (∑' i : ι, ∑' j : ι, A i ^ 2 * W i j) +
                (∑' i : ι, ∑' j : ι, B j ^ 2 * W i j) := by
              simp_rw [tsum_add]
          _ = (∑' i : ι, A i ^ 2 * ∑' j : ι, W i j) +
                (∑' j : ι, B j ^ 2 * ∑' i : ι, W i j) := by
              congr 1
              · refine tsum_congr fun i ↦ ENNReal.tsum_mul_left
              · rw [tsum_comm (f := fun i j ↦ B j ^ 2 * W i j)]
                refine tsum_congr fun j ↦ ENNReal.tsum_mul_left
          _ ≤ (∑' i : ι, A i ^ 2 * ENNReal.ofReal M) +
                (∑' j : ι, B j ^ 2 * ENNReal.ofReal M) := by
              refine add_le_add (tsum_le_tsum fun i ↦ ?_) (tsum_le_tsum fun j ↦ ?_)
              · have := hrow i; gcongr
              · have := hcol j; gcongr
          _ = (∑' i : ι, A i ^ 2) * ENNReal.ofReal M + (∑' j : ι, B j ^ 2) * ENNReal.ofReal M := by
              rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
          _ ≤ 1 * ENNReal.ofReal M + 1 * ENNReal.ofReal M := by gcongr
          _ = 2 * ENNReal.ofReal M := by ring
      exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2
    have hentry_le : ∑' i : ι, ENNReal.ofReal ‖starRingEnd ℂ (e.repr x i) * ⟪S (e i), y⟫_ℂ‖ ≤
        ENNReal.ofReal M := by
      refine le_trans (tsum_le_tsum fun i ↦ ?_) hschur
      rw [norm_mul, Complex.norm_conj, ENNReal.ofReal_mul (norm_nonneg _)]
      have hi := hSiy i
      gcongr
    have hsum_outer : Summable (fun i : ι ↦ ‖starRingEnd ℂ (e.repr x i) * ⟪S (e i), y⟫_ℂ‖) := by
      have hne : ∑' i : ι, ENNReal.ofReal ‖starRingEnd ℂ (e.repr x i) * ⟪S (e i), y⟫_ℂ‖ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hentry_le
      simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hne
    have htsum_real : ∑' i : ι, ‖starRingEnd ℂ (e.repr x i) * ⟪S (e i), y⟫_ℂ‖ ≤ M := by
      rw [← ENNReal.ofReal_le_ofReal_iff hM, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        hsum_outer]
      exact hentry_le
    rw [← hSx.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum_outer).trans htsum_real
  refine ContinuousLinearMap.opNorm_le_bound S hM fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hSx : S x = 0
  · rw [hSx, norm_zero]; positivity
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hSxpos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx
  let x' : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  let y' : H := ((‖S x‖⁻¹ : ℝ) : ℂ) • S x
  have hx' : ‖x'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
      inv_mul_cancel₀ hxpos.ne']
  have hy' : ‖y'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hSxpos.le),
      inv_mul_cancel₀ hSxpos.ne']
  have hbound := hxy x' y' hx' hy'
  have heq : ‖⟪S x', y'⟫_ℂ‖ = ‖x‖⁻¹ * ‖S x‖ := by
    have h1 : ⟪S x', y'⟫_ℂ = ((‖x‖⁻¹ * ‖S x‖ : ℝ) : ℂ) := by
      have hx's : S x' = ((‖x‖⁻¹ : ℝ) : ℂ) • S x := map_smul S ((‖x‖⁻¹ : ℝ) : ℂ) x
      have hy'd : y' = ((‖S x‖⁻¹ : ℝ) : ℂ) • S x := rfl
      rw [hx's, hy'd, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K]
      push_cast
      field_simp [hxpos.ne', hSxpos.ne']
      rfl
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq] at hbound
  calc ‖S x‖ = ‖x‖ * (‖x‖⁻¹ * ‖S x‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
    _ ≤ ‖x‖ * M := mul_le_mul_of_nonneg_left hbound hxpos.le
    _ = M * ‖x‖ := mul_comm _ _

theorem summable_add_two_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable (fun m : ℕ ↦ (((m : ℝ) + 2) ^ p)⁻¹) := by
  have h0 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  simpa [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).mpr h0

theorem tendsto_tsum_tail_rpow_inv {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ ↦ ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun k ↦ (((k : ℝ) + 2) ^ p)⁻¹
  have hg : Summable g := summable_add_two_rpow_inv hp
  have hlim : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, g k) - ∑ k ∈ Finset.range N, g k) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := ∑' k : ℕ, g k)).sub hg.hasSum.tendsto_sum_nat
    simpa only [sub_self] using ht
  refine hlim.congr fun N ↦ ?_
  have hsplit := hg.sum_add_tsum_nat_add N
  have heq : (fun m : ℕ ↦ g (m + N)) = fun m : ℕ ↦ (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹ := by
    ext m; simp [g, Nat.cast_add, add_assoc]
  rw [heq] at hsplit
  linarith

private lemma tsum_ofReal_tail_le {ι : Type*} (f : ι ↪ ℕ) {p : ℝ} (hp : 1 < p)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (i : ι) :
    ∑' j : ι, ENNReal.ofReal (if N ≤ f i ∨ N ≤ f j then
        R * (((f i : ℝ) + (f j : ℝ) + 2) ^ p)⁻¹ else 0) ≤
      ENNReal.ofReal (R * ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹) := by
  let S : Set ι := {j : ι | N ≤ f i ∨ N ≤ f j}
  have hsub :
      (∑' j : ι, ENNReal.ofReal (if N ≤ f i ∨ N ≤ f j then
          R * (((f i : ℝ) + (f j : ℝ) + 2) ^ p)⁻¹ else 0)) =
        ∑' j : S, ENNReal.ofReal (R * (((f i : ℝ) + (f j.1 : ℝ) + 2) ^ p)⁻¹) := by
    rw [← tsum_subtype_eq_of_support_subset (s := S) (fun j hj ↦ by
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hj
      by_contra hnot
      change ¬ (N ≤ f i ∨ N ≤ f j) at hnot
      have h0 : (if N ≤ f i ∨ N ≤ f j then
          R * (((f i : ℝ) + (f j : ℝ) + 2) ^ p)⁻¹ else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [h0] at hj
      exact lt_irrefl 0 hj)]
    refine tsum_congr fun j ↦ ?_
    congr 1
    split_ifs with h'
    · rfl
    · exact absurd j.2 h'
  rw [hsub]
  let κ : S → ℕ := fun j ↦ if N ≤ f i then f j.1 else f j.1 - N
  have hκ_inj : Function.Injective κ := by
    intro j₁ j₂ h
    dsimp [κ] at h
    by_cases hi : N ≤ f i
    · simp only [hi, ↓reduceIte] at h
      exact Subtype.ext (f.injective h)
    · simp only [hi, ↓reduceIte] at h
      have hj₁ : N ≤ f j₁.1 := (j₁.2).resolve_left hi
      have hj₂ : N ≤ f j₂.1 := (j₂.2).resolve_left hi
      exact Subtype.ext (f.injective (by omega))
  have hκ_le (j : S) : κ j + N ≤ f i + f j.1 := by
    dsimp [κ]
    by_cases hi : N ≤ f i
    · simp only [hi, ↓reduceIte]; omega
    · simp only [hi, ↓reduceIte]
      have hj : N ≤ f j.1 := (j.2).resolve_left hi
      omega
  have hterm_le (j : S) :
      ENNReal.ofReal (R * (((f i : ℝ) + (f j.1 : ℝ) + 2) ^ p)⁻¹) ≤
        ENNReal.ofReal (R * (((κ j : ℝ) + (N : ℝ) + 2) ^ p)⁻¹) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hR)
    have hκj := hκ_le j
    have hbase : (κ j : ℝ) + (N : ℝ) + 2 ≤ (f i : ℝ) + (f j.1 : ℝ) + 2 := by
      exact_mod_cast (show κ j + N + 2 ≤ f i + f j.1 + 2 by omega)
    have hpow : ((κ j : ℝ) + (N : ℝ) + 2) ^ p ≤ ((f i : ℝ) + (f j.1 : ℝ) + 2) ^ p :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    exact inv_anti₀ (by positivity) hpow
  have hsum_shift : Summable (fun m : ℕ ↦ (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹) := by
    simpa [Nat.cast_add, add_assoc] using
      (summable_nat_add_iff N).mpr (summable_add_two_rpow_inv hp)
  calc ∑' j : S, ENNReal.ofReal (R * (((f i : ℝ) + (f j.1 : ℝ) + 2) ^ p)⁻¹)
      ≤ ∑' j : S, ENNReal.ofReal (R * (((κ j : ℝ) + (N : ℝ) + 2) ^ p)⁻¹) :=
        tsum_le_tsum hterm_le
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (R * (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹) :=
        tsum_comp_le_tsum_of_injective hκ_inj
          (fun m : ℕ ↦ ENNReal.ofReal (R * (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹))
    _ = ENNReal.ofReal (∑' m : ℕ, R * (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_shift.mul_left R)).symm
    _ = ENNReal.ofReal (R * ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹) := by
        rw [tsum_mul_left]

/-- Tail finite-rank compression bound from `basisDecayLip` via the weighted Schur test. -/
theorem norm_sub_basisFinProj_le_basisDecayLip_mul_tsum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ)
    (e : HilbertBasis ι ℂ H) {p : ℝ} (hp : 1 < p) {T : H →L[ℂ] H}
    (hfin : basisDecayLip f e p T < ⊤) (N : ℕ) :
    ‖T - basisFinProj e (basisCutoffFinset f N) * T * basisFinProj e (basisCutoffFinset f N)‖ ≤
      (basisDecayLip f e p T).toReal * ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹ := by
  classical
  let R := (basisDecayLip f e p T).toReal
  let S := basisCutoffFinset f N
  let w : ι → ι → ℝ := fun i j ↦
    if N ≤ f i ∨ N ≤ f j then R * (((f i : ℝ) + (f j : ℝ) + 2) ^ p)⁻¹ else 0
  let M := R * ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹
  refine opNorm_le_of_entry_bound e (T - basisFinProj e S * T * basisFinProj e S) w
    (fun i j ↦ by dsimp [w]; split_ifs <;> positivity) M
    (mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ ↦ by positivity)) ?_ ?_ ?_
  · intro i j
    rw [inner_sub_basisFinProj_comp]
    dsimp [w]
    split_ifs with hij hor
    · positivity
    · positivity
    · exact inner_le_basisDecayLip f e p hfin i j
    · exfalso
      simp only [S, mem_basisCutoffFinset] at hij
      omega
  · intro i
    exact tsum_ofReal_tail_le f hp ENNReal.toReal_nonneg N i
  · intro j
    have hsym (i : ι) : w i j = if N ≤ f j ∨ N ≤ f i then
        R * (((f j : ℝ) + (f i : ℝ) + 2) ^ p)⁻¹ else 0 := by
      dsimp [w]
      split_ifs with h1 h2 h2
      · rw [add_comm (f i : ℝ) (f j : ℝ)]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    simp_rw [hsym]
    exact tsum_ofReal_tail_le f hp ENNReal.toReal_nonneg N j

/-- Operator norm bound from `basisDecayLip` via the weighted Schur test. -/
theorem norm_le_basisDecayLip_mul_tsum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H) {p : ℝ} (hp : 1 < p)
    {T : H →L[ℂ] H} (hfin : basisDecayLip f e p T < ⊤) :
    ‖T‖ ≤ (basisDecayLip f e p T).toReal * ∑' m : ℕ, (((m : ℝ) + 2) ^ p)⁻¹ := by
  have h := norm_sub_basisFinProj_le_basisDecayLip_mul_tsum f e hp hfin 0
  have hS : basisCutoffFinset f 0 = ∅ := by ext k; simp
  simpa [hS, basisFinProj] using h

/-- Finite `basisDecayLip` implies compactness for $p > 1$. -/
theorem isCompactOperator_of_basisDecayLip_lt_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ)
    (e : HilbertBasis ι ℂ H) {p : ℝ} (hp : 1 < p) {T : H →L[ℂ] H}
    (hfin : basisDecayLip f e p T < ⊤) :
    IsCompactOperator T := by
  let F : ℕ → H →L[ℂ] H := fun N ↦
    basisFinProj e (basisCutoffFinset f N) * T * basisFinProj e (basisCutoffFinset f N)
  have hcomp (N : ℕ) : IsCompactOperator (F N) := by
    rw [← mem_compactTwoSidedIdeal_iff]
    exact (compactTwoSidedIdeal ℂ H).mul_mem_right _ _
      ((compactTwoSidedIdeal ℂ H).mul_mem_right _ _
        (basisFinProj_mem_compactTwoSidedIdeal e (basisCutoffFinset f N)))
  have hlim : Tendsto F atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun N : ℕ ↦ (basisDecayLip f e p T).toReal *
        ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_sub_rev]
      exact norm_sub_basisFinProj_le_basisDecayLip_mul_tsum f e hp hfin N
    · simpa using (tendsto_tsum_tail_rpow_inv hp).const_mul (basisDecayLip f e p T).toReal
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hcomp)

/-- Every finite-rank compression `basisFinProj e S * T * basisFinProj e S` has finite
`basisDecayLip`. -/
theorem basisDecayLip_basisFinProj_lt_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ)
    (e : HilbertBasis ι ℂ H) (p : ℝ) (S : Finset ι) (T : H →L[ℂ] H) :
    basisDecayLip f e p (basisFinProj e S * T * basisFinProj e S) < ⊤ := by
  classical
  let g : ι → ι → ℝ := fun i' j' ↦ ((f i' : ℝ) + (f j' : ℝ) + 2) ^ p * ‖⟪T (e i'), e j'⟫_ℂ‖
  let R : ℝ≥0 := ∑ i ∈ S, ∑ j ∈ S, Real.toNNReal (g i j)
  refine lt_of_le_of_lt ((basisDecayLip_le_iff f e p _ R).mpr fun i j ↦ ?_) ENNReal.coe_lt_top
  have hcomp : ‖⟪(basisFinProj e S * T * basisFinProj e S) (e i), e j⟫_ℂ‖ =
      if i ∈ S ∧ j ∈ S then ‖⟪T (e i), e j⟫_ℂ‖ else 0 := by
    have h1 : ⟪(basisFinProj e S * T * basisFinProj e S) (e i), e j⟫_ℂ =
        if i ∈ S ∧ j ∈ S then ⟪T (e i), e j⟫_ℂ else 0 := by
      change ⟪basisFinProj e S (T (basisFinProj e S (e i))), e j⟫_ℂ = _
      rw [inner_basisFinProj_left, basisFinProj_basis, basisFinProj_basis]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    rw [h1]
    split_ifs <;> simp
  rw [hcomp]
  split_ifs with hij
  · have hle1 : g i j ≤ ∑ j' ∈ S, g i j' :=
      Finset.single_le_sum (f := fun j' ↦ g i j') (fun j' _ ↦ by dsimp [g]; positivity) hij.2
    have hle2 : ∑ j' ∈ S, g i j' ≤ (R : ℝ) := by
      have hR_eq : (R : ℝ) = ∑ i' ∈ S, ∑ j' ∈ S, g i' j' := by
        simp only [R, NNReal.coe_sum]
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        exact Real.coe_toNNReal (g i' j') (by dsimp [g]; positivity)
      rw [hR_eq]
      exact Finset.single_le_sum (f := fun i' ↦ ∑ j' ∈ S, g i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ by dsimp [g]; positivity) hij.1
    exact hle1.trans hle2
  · rw [mul_zero]
    exact R.coe_nonneg

/-- Norm approximation of arbitrary compact operators by finite-rank compressions
`basisFinProj e S * K * basisFinProj e S`. -/
theorem exists_norm_sub_basisFinProj_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (e : HilbertBasis ι ℂ H)
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ι, ‖K - basisFinProj e S * K * basisFinProj e S‖ < ε := by
  have approx_left {A : H →L[ℂ] H} (hA : IsCompactOperator A) {δ : ℝ} (hδ : 0 < δ) :
      ∃ S : Finset ι, ‖A - basisFinProj e S * A‖ ≤ δ := by
    have htb : TotallyBounded (A '' closedBall 0 1) :=
      (hA.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
    obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp htb (δ / 3) (by positivity)
    have hS (y : H) : ∃ S : Finset ι, ∀ S' : Finset ι, S ⊆ S' →
        ‖y - basisFinProj e S' y‖ < δ / 3 := by
      have hhas : HasSum (fun i : ι ↦ ⟪e i, y⟫_ℂ • e i) y := by
        simpa [e.repr_apply_apply] using e.hasSum_repr y
      have htend : Tendsto (fun S' : Finset ι ↦ basisFinProj e S' y) atTop (𝓝 y) := by
        have h' : Tendsto (fun S' : Finset ι ↦ ∑ k ∈ S', ⟪e k, y⟫_ℂ • e k) atTop (𝓝 y) := hhas
        refine h'.congr fun S' ↦ (basisFinProj_apply e S' y).symm
      have htend' : Tendsto (fun S' : Finset ι ↦ ‖y - basisFinProj e S' y‖) atTop (𝓝 0) := by
        simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp htend
      have hev := (htend'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3)))
      rw [eventually_atTop] at hev
      exact hev
    classical
    choose Sfn hSfn using hS
    let S : Finset ι := ht_fin.toFinset.biUnion Sfn
    refine ⟨S, ContinuousLinearMap.opNorm_le_bound _ hδ.le fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let x' : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hx' : x' ∈ closedBall (0 : H) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    obtain ⟨y, hy_mem, hy_dist⟩ := Set.mem_iUnion₂.mp (hcov ⟨x', hx', rfl⟩)
    have hy_lt1 : ‖A x' - y‖ < δ / 3 := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hy_dist
    have hy_lt2 : ‖y - A x'‖ < δ / 3 := by
      simpa [norm_sub_rev] using hy_lt1
    have hyS : ‖y - basisFinProj e S y‖ < δ / 3 :=
      hSfn y S (Finset.subset_biUnion_of_mem Sfn (ht_fin.mem_toFinset.mpr hy_mem))
    have hbound : ‖A x' - basisFinProj e S (A x')‖ ≤ δ := by
      calc ‖A x' - basisFinProj e S (A x')‖
          = ‖(A x' - y) + (y - basisFinProj e S y) +
              basisFinProj e S (y - A x')‖ := by
            rw [map_sub]; congr 1; abel
        _ ≤ ‖A x' - y‖ + ‖y - basisFinProj e S y‖ + ‖basisFinProj e S (y - A x')‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ δ / 3 + δ / 3 + 1 * (δ / 3) := by
            refine add_le_add (add_le_add hy_lt1.le hyS.le) ?_
            calc ‖basisFinProj e S (y - A x')‖
                  ≤ ‖basisFinProj e S‖ * ‖y - A x'‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ 1 * (δ / 3) :=
                    mul_le_mul (norm_basisFinProj_le_one e S) hy_lt2.le (norm_nonneg _) zero_le_one
        _ = δ := by ring
    have heq : (A - basisFinProj e S * A) x =
        ((‖x‖ : ℝ) : ℂ) • (A x' - basisFinProj e S (A x')) := by
      let c : ℂ := ((‖x‖ : ℝ) : ℂ)
      let ci : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
      have hx'eq : x = c • x' := by
        change x = c • (ci • x)
        rw [smul_smul, show c * ci = 1 by
          dsimp [c, ci]
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hxpos.ne', Complex.ofReal_one], one_smul]
      conv_lhs => rw [hx'eq]
      rw [sub_apply, mul_apply_eq_comp, map_smul, map_smul, map_smul, smul_sub]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hxpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hbound hxpos.le
  obtain ⟨S₁, hS₁⟩ := approx_left hK (by positivity : 0 < ε / 8)
  have hKadj : IsCompactOperator (ContinuousLinearMap.adjoint K) := hK.adjoint
  obtain ⟨S₂, hS₂⟩ := approx_left hKadj (by positivity : 0 < ε / 8)
  classical
  let S := S₁ ∪ S₂
  have hproj_sub {T' : H →L[ℂ] H} {S' : Finset ι} (hsub : S' ⊆ S) :
      T' - basisFinProj e S * T' = (1 - basisFinProj e S) * (T' - basisFinProj e S' * T') := by
    ext x
    have hidem : basisFinProj e S (basisFinProj e S' (T' x)) = basisFinProj e S' (T' x) := by
      rw [basisFinProj_apply, basisFinProj_apply]
      have hterm (k : ι) : ⟪e k, ∑ j ∈ S', ⟪e j, T' x⟫_ℂ • e j⟫_ℂ • e k =
          (if k ∈ S' then ⟪e k, T' x⟫_ℂ • e k else 0) := by
        rw [inner_sum]
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k, mul_ite, mul_one,
          mul_zero]
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_apply, one_apply_eq_self, sub_apply,
      mul_apply_eq_comp, map_sub, hidem]
    abel
  have hnorm_one_sub : ‖(1 : H →L[ℂ] H) - basisFinProj e S‖ ≤ 2 := by
    calc ‖(1 : H →L[ℂ] H) - basisFinProj e S‖
        ≤ ‖(1 : H →L[ℂ] H)‖ + ‖basisFinProj e S‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le (norm_basisFinProj_le_one e S)
      _ = 2 := by norm_num
  have hL : ‖K - basisFinProj e S * K‖ ≤ ε / 4 := by
    rw [hproj_sub Finset.subset_union_left]
    calc ‖(1 - basisFinProj e S) * (K - basisFinProj e S₁ * K)‖
        ≤ ‖1 - basisFinProj e S‖ * ‖K - basisFinProj e S₁ * K‖ := norm_mul_le _ _
      _ ≤ 2 * (ε / 8) := mul_le_mul hnorm_one_sub hS₁ (norm_nonneg _) (by positivity)
      _ = ε / 4 := by ring
  have hR : ‖K - K * basisFinProj e S‖ ≤ ε / 4 := by
    have hadjP : ContinuousLinearMap.adjoint (basisFinProj e S) = basisFinProj e S := by
      rw [ContinuousLinearMap.ext_iff]
      intro u
      refine ext_inner_right ℂ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_basisFinProj_left]
    have hnorm_adj : ‖K - K * basisFinProj e S‖ =
        ‖ContinuousLinearMap.adjoint K - basisFinProj e S * ContinuousLinearMap.adjoint K‖ := by
      have hadj_eq : star (K - K * basisFinProj e S) =
          ContinuousLinearMap.adjoint K - basisFinProj e S * ContinuousLinearMap.adjoint K := by
        rw [star_sub, star_mul]
        change ContinuousLinearMap.adjoint K -
          ContinuousLinearMap.adjoint (basisFinProj e S) * ContinuousLinearMap.adjoint K = _
        rw [hadjP]
      rw [← norm_star, hadj_eq]
    rw [hnorm_adj, hproj_sub Finset.subset_union_right]
    calc ‖(1 - basisFinProj e S) *
            (ContinuousLinearMap.adjoint K -
              basisFinProj e S₂ * ContinuousLinearMap.adjoint K)‖
        ≤ ‖1 - basisFinProj e S‖ *
            ‖ContinuousLinearMap.adjoint K -
              basisFinProj e S₂ * ContinuousLinearMap.adjoint K‖ := norm_mul_le _ _
      _ ≤ 2 * (ε / 8) := mul_le_mul hnorm_one_sub hS₂ (norm_nonneg _) (by positivity)
      _ = ε / 4 := by ring
  refine ⟨S, ?_⟩
  have hsplit : K - basisFinProj e S * K * basisFinProj e S =
      (K - basisFinProj e S * K) + basisFinProj e S * (K - K * basisFinProj e S) := by
    rw [mul_sub, mul_assoc]; abel
  calc ‖K - basisFinProj e S * K * basisFinProj e S‖
      ≤ ‖K - basisFinProj e S * K‖ + ‖basisFinProj e S * (K - K * basisFinProj e S)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ε / 4 + ‖basisFinProj e S‖ * ‖K - K * basisFinProj e S‖ :=
        add_le_add hL (norm_mul_le _ _)
    _ ≤ ε / 4 + 1 * (ε / 4) :=
        add_le_add le_rfl
          (mul_le_mul (norm_basisFinProj_le_one e S) hR (norm_nonneg _) zero_le_one)
    _ < ε := by linarith

end Papers.arxiv_2211_04321
