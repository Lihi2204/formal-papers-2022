module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Zawalski, "A concise formula for
   the Hessian determinant of a function parameterising a quadratic hypersurface",
   arXiv:2203.04082 (v1), https://arxiv.org/abs/2203.04082. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2203_04082.Defs
public import Papers.arxiv_2203_04082.MatrixAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Main Theorem: Hessian Determinant of a Quadratic Hypersurface Parameterisation

Proves Bartłomiej Zawalski's main theorem (`\thlabel{thm:01}`): for any $C^2$ function
$y : \Omega \to \mathbb{R}$ on an open subset $\Omega \subseteq \mathbb{R}^n$ satisfying
$\mathbf{v}(\mathbf{x})^\top \mathbf{Q} \mathbf{v}(\mathbf{x}) = 0$,
$$|\mp \mathbf{H}_y(\mathbf{x})| \cdot \Delta_y(\mathbf{x})^{n/2 + 1} =
  -|\mathbf{Q} + \mathbf{Q}^\top|.$$

## Main declarations

* `Papers.arxiv_2203_04082.quadBranchDeriv_pow_three_smul_hessianMatrix`: second-order implicit
  differentiation identity `w(x)^3 • H_y(x) = -hessianAlgebraicTerm Q x (y x)` over any complete
  nontrivially normed field `K` of characteristic zero.
* `Papers.arxiv_2203_04082.det_neg_hessianMatrix_mul_pow_eq`: polynomial-branch determinant
  identity `(-H_y(x)).det * w(x)^(n + 2) = -(Q + Qᵀ).det` valid for all `x ∈ Ω` (including where
  `w(x) = 0` or `d = 0`).
* `Papers.arxiv_2203_04082.det_hessianMatrix_mul_discriminant_rpow`: Zawalski's main theorem
  `((branchOppSign Q (y x) x) • hessianMatrix ℝ y x).det *
    (hypersurfaceDiscriminant Q x) ^ ((n : ℝ) / 2 + 1) = -(Q + Qᵀ).det`.
* `Papers.arxiv_2203_04082.det_sign_smul_hessianMatrix_mul_discriminant_rpow`: equivalent
  branch-quantified form for any sign `σ ∈ {-1, 1}` satisfying
  `quadBranchDeriv Q (y x) x = σ * √(Δ_y(x))`.
* `Papers.arxiv_2203_04082.unitSphere_semicircle_hessian_det_witness`,
  `paraboloid_zero_d_hessian_det_witness`: concrete non-vacuity checks on the unit circle
  (`n = 1`, `d = 1`) and parabola (`n = 1`, `d = 0`).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2203.04082v1`):
* Lines 45–53 (`\thlabel{thm:01}`, , ):
  `det_hessianMatrix_mul_discriminant_rpow`, `det_sign_smul_hessianMatrix_mul_discriminant_rpow`.
* Lines 72–201 (proof of Theorem 1):
  `quadBranchDeriv_pow_three_smul_hessianMatrix`, `det_neg_hessianMatrix_mul_pow_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_04082

open Filter Matrix Set Topology

/-! ### 1. Second-Order Implicit Differentiation on the Quadratic Hypersurface -/

section ImplicitDiff

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]

private def quadFormEval (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (y : (Fin n → K) → K) (x : Fin n → K) : K :=
  symPartD Q * (y x) ^ 2 + quadCoeffB Q x * y x + quadCoeffC Q x

omit [CharZero K] [CompleteSpace K] in
private lemma hasFDerivAt_dotProduct_const (v : Fin n → K) (x : Fin n → K) :
    HasFDerivAt (fun z : Fin n → K ↦ dotProduct v z)
      (∑ k : Fin n,
        v k • ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k) x := by
  convert HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K)
      k).hasFDerivAt.const_mul (v k) using 1
  funext z
  simp [dotProduct]

omit [CharZero K] [CompleteSpace K] in
private lemma hasFDerivAt_quadForm (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    {y : (Fin n → K) → K} {x : Fin n → K} (hy : DifferentiableAt K y x) :
    HasFDerivAt (quadFormEval Q y)
      ((quadBranchDeriv Q (y x) x) • fderiv K y x +
        ∑ k : Fin n,
          ((2 : K) * (mulVec (symPartA Q) x k + y x * symPartB Q k + symPartC Q k)) •
            ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k) x := by
  have hy' : HasFDerivAt y (fderiv K y x) x := hy.hasFDerivAt
  have hb_lin : HasFDerivAt (fun z : Fin n → K ↦ dotProduct (symPartB Q) z + symPartE Q)
      (∑ k : Fin n, symPartB Q k • ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x :=
    (hasFDerivAt_dotProduct_const (symPartB Q) x).add_const (symPartE Q)
  have hb : HasFDerivAt (quadCoeffB Q)
      ((2 : K) • ∑ k : Fin n, symPartB Q k •
        ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x := by
    have heq : quadCoeffB Q = fun z ↦ 2 * (dotProduct (symPartB Q) z + symPartE Q) :=
      funext (quadCoeffB_def Q)
    rw [heq]
    exact hb_lin.const_mul 2
  have hc_lin : HasFDerivAt (fun z : Fin n → K ↦ dotProduct (symPartC Q) z)
      (∑ k : Fin n, symPartC Q k • ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x :=
    hasFDerivAt_dotProduct_const (symPartC Q) x
  have hq_quad : HasFDerivAt (fun z : Fin n → K ↦ dotProduct z (mulVec (symPartA Q) z))
      (∑ k : Fin n, ((2 : K) * mulVec (symPartA Q) x k) •
        ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k) x := by
    have hsum_eq : (fun z : Fin n → K ↦ dotProduct z (mulVec (symPartA Q) z)) =
        fun z ↦ ∑ k : Fin n, ∑ l : Fin n, symPartA Q k l * (z k * z l) := by
      funext z
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_eq]
    have hterm : ∀ k l : Fin n,
        HasFDerivAt (fun z : Fin n → K ↦ symPartA Q k l * (z k * z l))
          ((symPartA Q k l * x l) • ContinuousLinearMap.proj (R := K) (ι := Fin n) k +
            (symPartA Q k l * x k) • ContinuousLinearMap.proj (R := K) (ι := Fin n) l) x := by
      intro k l
      have hk :
          HasFDerivAt (fun z : Fin n → K ↦ z k)
            (ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k) x :=
        (ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k).hasFDerivAt
      have hl :
          HasFDerivAt (fun z : Fin n → K ↦ z l)
            (ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) l) x :=
        (ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) l).hasFDerivAt
      convert (hk.mul hl).const_mul (symPartA Q k l) using 1
      ext u
      simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      HasFDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hterm k l
    have hsum_fn :
        (fun z : Fin n → K ↦ ∑ k, ∑ l, symPartA Q k l * (z k * z l)) =
          ∑ k : Fin n, ∑ l : Fin n, fun z : Fin n → K ↦ symPartA Q k l * (z k * z l) := by
      ext z
      simp
    rw [hsum_fn]
    refine hsum.congr_fderiv ?_
    ext u
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hswap :
        ∑ k : Fin n, ∑ l : Fin n, symPartA Q k l * x k * u l =
          ∑ k : Fin n, ∑ l : Fin n, symPartA Q k l * x l * u k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hsym : symPartA Q l k = symPartA Q k l :=
        congrFun (congrFun (symPartA_isSymm Q) k) l
      rw [hsym]
    simp only [Finset.sum_add_distrib, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hc : HasFDerivAt (quadCoeffC Q)
      ((∑ k : Fin n, ((2 : K) * mulVec (symPartA Q) x k) •
          ContinuousLinearMap.proj (R := K) (ι := Fin n) k) +
        (2 : K) • ∑ k : Fin n, symPartC Q k •
          ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x := by
    have heq : quadCoeffC Q =
        fun z ↦ dotProduct z (mulVec (symPartA Q) z) + 2 * dotProduct (symPartC Q) z + symPartF Q :=
      funext (quadCoeffC_def Q)
    rw [heq]
    exact (hq_quad.add (hc_lin.const_mul 2)).add_const (symPartF Q)
  have hy2 : HasFDerivAt (fun z ↦ symPartD Q * (y z) ^ 2)
      ((symPartD Q * (2 * y x)) • fderiv K y x) x := by
    have hsq : HasFDerivAt (fun z ↦ y z * y z) (y x • fderiv K y x + y x • fderiv K y x) x :=
      hy'.mul hy'
    have hsq' : (fun z ↦ symPartD Q * (y z) ^ 2) = (fun z ↦ symPartD Q * (y z * y z)) :=
      funext fun z ↦ by ring
    rw [hsq']
    convert hsq.const_mul (symPartD Q) using 1
    ext u
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have hby : HasFDerivAt (fun z ↦ quadCoeffB Q z * y z)
      (quadCoeffB Q x • fderiv K y x +
        y x • ((2 : K) • ∑ k : Fin n, symPartB Q k •
          ContinuousLinearMap.proj (R := K) (ι := Fin n) k)) x :=
    hb.mul hy'
  refine ((hy2.add hby).add hc).congr_fderiv ?_
  ext u
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    quadBranchDeriv_def, smul_eq_mul, Finset.mul_sum]
  have hrearr :
      symPartD Q * (2 * y x) * fderiv K y x u +
          (quadCoeffB Q x * fderiv K y x u + ∑ i : Fin n, y x * (2 * (symPartB Q i * u i))) +
        (∑ i : Fin n, 2 * (symPartA Q *ᵥ x) i * u i +
          ∑ i : Fin n, 2 * (symPartC Q i * u i)) =
      (symPartD Q * (2 * y x) * fderiv K y x u + quadCoeffB Q x * fderiv K y x u) +
        ((∑ i : Fin n, y x * (2 * (symPartB Q i * u i))) +
          ((∑ i : Fin n, 2 * (symPartA Q *ᵥ x) i * u i) +
            ∑ i : Fin n, 2 * (symPartC Q i * u i))) := by ring
  rw [hrearr, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)

omit [CompleteSpace K] in
private lemma first_order_implicit_eq (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    {Ω : Set (Fin n → K)} (hΩ : IsOpen Ω) {y : (Fin n → K) → K} (hy : ContDiffOn K 2 y Ω)
    (hQ : ∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0)
    {x₀ : Fin n → K} (hx₀ : x₀ ∈ Ω) (j : Fin n) :
    ∀ᶠ x in 𝓝 x₀,
      quadBranchDeriv Q (y x) x * fderiv K y x (Pi.single j 1) +
        (2 : K) * (mulVec (symPartA Q) x j + y x * symPartB Q j + symPartC Q j) = 0 := by
  filter_upwards [hΩ.mem_nhds hx₀] with x hx
  have hdiff : DifferentiableAt K y x :=
    (hy.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hzero : quadFormEval Q y =ᶠ[𝓝 x] 0 := by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    have hQz := hQ z hz
    rw [dotProduct_augmentedVec_mulVec_eq] at hQz
    exact hQz
  have hfd0 : fderiv K (quadFormEval Q y) x = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hzero, fderiv_zero, Pi.zero_apply]
  have hfd := (hasFDerivAt_quadForm Q hdiff).fderiv
  rw [hfd0] at hfd
  have happ := congrArg (fun L : (Fin n → K) →L[K] K ↦ L (Pi.single j 1)) hfd.symm
  simp only [zero_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at happ
  exact happ

omit [CompleteSpace K] in
/-- **Second-order implicit differentiation identity**: for a `C²` function `y : Ω → K` on an open
set `Ω ⊆ (Fin n → K)` satisfying `v(x)ᵀ Q v(x) = 0`, at every `x ∈ Ω`:
`w(x)^3 • hessianMatrix K y x = -hessianAlgebraicTerm Q x (y x)`. -/
theorem quadBranchDeriv_pow_three_smul_hessianMatrix
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    {Ω : Set (Fin n → K)} (hΩ : IsOpen Ω) {y : (Fin n → K) → K} (hy : ContDiffOn K 2 y Ω)
    (hQ : ∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0)
    {x : Fin n → K} (hx : x ∈ Ω) :
    quadBranchDeriv Q (y x) x ^ 3 • hessianMatrix K y x = -hessianAlgebraicTerm Q x (y x) := by
  have hy₂ : ContDiffAt K 2 y x := hy.contDiffAt (hΩ.mem_nhds hx)
  have hydiff : DifferentiableAt K y x :=
    hy₂.differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hfderiv_diff : DifferentiableAt K (fderiv K y) x :=
    (hy₂.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by decide : (1 : WithTop ℕ∞) ≠ 0)
  ext i j
  have hev := first_order_implicit_eq Q hΩ hy hQ hx j
  have hfd_zero :
      fderiv K (fun z ↦ quadBranchDeriv Q (y z) z * fderiv K y z (Pi.single j 1) +
        (2 : K) * (mulVec (symPartA Q) z j + y z * symPartB Q j + symPartC Q j)) x
        (Pi.single i 1) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hev]
    simp
  have hw_fd :
      HasFDerivAt (fun z ↦ quadBranchDeriv Q (y z) z)
        ((2 * symPartD Q) • fderiv K y x +
          (2 : K) • ∑ k : Fin n, symPartB Q k •
            ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x := by
    have hb_lin : HasFDerivAt (fun z : Fin n → K ↦ dotProduct (symPartB Q) z + symPartE Q)
        (∑ k : Fin n, symPartB Q k • ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x :=
      (hasFDerivAt_dotProduct_const (symPartB Q) x).add_const (symPartE Q)
    have h2 :
        HasFDerivAt (fun z ↦ 2 * symPartD Q * y z + 2 * (dotProduct (symPartB Q) z + symPartE Q))
          ((2 * symPartD Q) • fderiv K y x +
            (2 : K) • ∑ k : Fin n, symPartB Q k •
              ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x :=
      (hydiff.hasFDerivAt.const_mul (2 * symPartD Q)).add (hb_lin.const_mul 2)
    have heq : (fun z ↦ quadBranchDeriv Q (y z) z) =
        fun z ↦ 2 * symPartD Q * y z + 2 * (dotProduct (symPartB Q) z + symPartE Q) := by
      funext z
      rw [quadBranchDeriv_def, quadCoeffB_def]
    rw [heq]
    exact h2
  have hdy_fd :
      HasFDerivAt (fun z ↦ fderiv K y z (Pi.single j 1))
        ((ContinuousLinearMap.apply K K (Pi.single j 1)).comp (fderiv K (fderiv K y) x)) x := by
    convert (ContinuousLinearMap.apply K K (Pi.single j 1)).hasFDerivAt.comp x
      hfderiv_diff.hasFDerivAt using 1
    rfl
  have hg_fd :
      HasFDerivAt (fun z ↦ (2 : K) * (mulVec (symPartA Q) z j + y z * symPartB Q j + symPartC Q j))
        ((2 : K) • ((∑ k : Fin n, symPartA Q j k •
            ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k) +
          symPartB Q j • fderiv K y x)) x := by
    have hA_lin : HasFDerivAt (fun z : Fin n → K ↦ mulVec (symPartA Q) z j)
        (∑ k : Fin n, symPartA Q j k •
          ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k) x := by
      simpa only [mulVec, dotProduct] using
        hasFDerivAt_dotProduct_const (fun k ↦ symPartA Q j k) x
    have hyb : HasFDerivAt (fun z ↦ y z * symPartB Q j) (symPartB Q j • fderiv K y x) x := by
      simpa only [mul_comm] using hydiff.hasFDerivAt.const_mul (symPartB Q j)
    exact ((hA_lin.add hyb).add_const (symPartC Q j)).const_mul 2
  have htot_fd := (hw_fd.mul hdy_fd).add hg_fd
  have hfd_eq :
      fderiv K (fun z ↦ quadBranchDeriv Q (y z) z * fderiv K y z (Pi.single j 1) +
        (2 : K) * (mulVec (symPartA Q) z j + y z * symPartB Q j + symPartC Q j)) x =
      quadBranchDeriv Q (y x) x •
          ((ContinuousLinearMap.apply K K (Pi.single j 1)).comp (fderiv K (fderiv K y) x)) +
        fderiv K y x (Pi.single j 1) •
          ((2 * symPartD Q) • fderiv K y x +
            (2 : K) • ∑ k : Fin n, symPartB Q k •
              ContinuousLinearMap.proj (R := K) (ι := Fin n) k) +
        (2 : K) • ((∑ k : Fin n, symPartA Q j k •
            ContinuousLinearMap.proj (R := K) (ι := Fin n) k) +
          symPartB Q j • fderiv K y x) :=
    htot_fd.fderiv
  rw [hfd_eq] at hfd_zero
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hfd_zero
  have hsymA : symPartA Q j i = symPartA Q i j := by
    simpa using congrFun (congrFun (symPartA_isSymm Q) i) j
  have h1 := hev.self_of_nhds
  have hev_i := (first_order_implicit_eq Q hΩ hy hQ hx i).self_of_nhds
  let w : K := quadBranchDeriv Q (y x) x
  let gi : K := (2 : K) * (mulVec (symPartA Q) x i + y x * symPartB Q i + symPartC Q i)
  let gj : K := (2 : K) * (mulVec (symPartA Q) x j + y x * symPartB Q j + symPartC Q j)
  let dyi : K := fderiv K y x (Pi.single i 1)
  let dyj : K := fderiv K y x (Pi.single j 1)
  let Hij : K := hessianMatrix K y x i j
  have h1' : w * dyj + gj = 0 := h1
  have h2' : w * dyi + gi = 0 := hev_i
  have h3' :
      (2 * symPartD Q * dyi + 2 * symPartB Q i) * dyj +
        w * Hij + 2 * (symPartA Q i j + symPartB Q j * dyi) = 0 := by
    dsimp only [w, dyi, dyj, Hij]
    rw [← hsymA, hessianMatrix_apply]
    linear_combination hfd_zero
  simp only [Matrix.smul_apply, Matrix.neg_apply, hessianAlgebraicTerm_apply, smul_eq_mul]
  change w ^ 3 * Hij =
    -(2 * w ^ 2 * symPartA Q i j - 2 * w * (symPartB Q i * gj + gi * symPartB Q j) +
      2 * symPartD Q * gi * gj)
  linear_combination
    w ^ 2 * h3' -
      (2 * symPartD Q * w * dyi + 2 * w * symPartB Q i) * h1' -
      (2 * w * symPartB Q j - 2 * symPartD Q * gj) * h2'

/-! ### 2. Universal Polynomial-Branch Determinant Formula -/

omit [CompleteSpace K] in
private lemma det_add_transpose_eq_zero_of_quadBranchDeriv_eq_zero_nhds
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    {Ω : Set (Fin n → K)} (hΩ : IsOpen Ω) {y : (Fin n → K) → K} (hy : ContDiffOn K 2 y Ω)
    (hQ : ∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0)
    {x₀ : Fin n → K} (hx₀ : x₀ ∈ Ω)
    (hw_nhds : ∀ᶠ x in 𝓝 x₀, quadBranchDeriv Q (y x) x = 0) :
    (Q + Qᵀ).det = 0 := by
  by_cases hd : symPartD Q = 0
  · -- When `d = 0` and `2(bᵀ x + e) = 0` near `x₀`, `b = 0, e = 0`, and `xᵀ A x + 2 cᵀ x + f = 0`
    -- near `x₀` forces `A = 0, c = 0, f = 0`, so `Q + Qᵀ = 0`.
    have hb_ev : ∀ᶠ x in 𝓝 x₀, dotProduct (symPartB Q) x + symPartE Q = 0 := by
      filter_upwards [hw_nhds] with x hx
      rw [quadBranchDeriv_def, quadCoeffB_def] at hx
      simp only [hd, mul_zero, zero_mul, zero_add] at hx
      exact (mul_eq_zero.mp hx).resolve_left two_ne_zero
    have hb_zero : symPartB Q = 0 := by
      ext i
      have hfd : fderiv K (fun z : Fin n → K ↦ dotProduct (symPartB Q) z + symPartE Q) x₀
          (Pi.single i 1) = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hb_ev]
        simp
      have hb_fd : fderiv K (fun z : Fin n → K ↦ dotProduct (symPartB Q) z + symPartE Q) x₀ =
          ∑ k : Fin n, symPartB Q k • ContinuousLinearMap.proj (R := K) (ι := Fin n) k :=
        ((hasFDerivAt_dotProduct_const (symPartB Q) x₀).add_const (symPartE Q)).fderiv
      rw [hb_fd] at hfd
      simpa [Pi.single_apply] using hfd
    have he_zero : symPartE Q = 0 := by
      have h0 := hb_ev.self_of_nhds
      simpa [hb_zero] using h0
    have hc_ev : ∀ᶠ x in 𝓝 x₀, quadCoeffC Q x = 0 := by
      filter_upwards [hΩ.mem_nhds hx₀, hb_ev] with x hx hbx
      have hQx := hQ x hx
      rw [dotProduct_augmentedVec_mulVec_eq, quadCoeffB_def] at hQx
      simp only [hd, hbx, mul_zero, zero_mul, zero_add] at hQx
      exact hQx
    have hg_ev : ∀ᶠ x in 𝓝 x₀,
        (2 : K) • mulVec (symPartA Q) x + (2 : K) • symPartC Q = 0 := by
      filter_upwards [hΩ.mem_nhds hx₀, hw_nhds] with x hx hwx
      ext i
      have hzero : quadFormEval Q y =ᶠ[𝓝 x] 0 := by
        filter_upwards [hΩ.mem_nhds hx] with z hz
        have hQz := hQ z hz
        rw [dotProduct_augmentedVec_mulVec_eq] at hQz
        exact hQz
      have hdiff : DifferentiableAt K y x :=
        (hy.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)
      have hfd := (hasFDerivAt_quadForm Q hdiff).fderiv
      rw [Filter.EventuallyEq.fderiv_eq hzero, fderiv_zero, Pi.zero_apply] at hfd
      have hi := congrArg (fun L : (Fin n → K) →L[K] K ↦ L (Pi.single i 1)) hfd.symm
      simp only [zero_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hi
      rw [hwx, zero_mul, zero_add] at hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hb_zero, mul_zero,
        add_zero, smul_eq_mul] at hi ⊢
      linear_combination hi
    have hA_zero : symPartA Q = 0 := by
      ext i j
      have hcomp : ∀ᶠ z in 𝓝 x₀,
          ((2 : K) • mulVec (symPartA Q) z + (2 : K) • symPartC Q) i = 0 := by
        filter_upwards [hg_ev] with z hz
        exact congrFun hz i
      have hfd :
          fderiv K (fun z : Fin n → K ↦
              ((2 : K) • mulVec (symPartA Q) z + (2 : K) • symPartC Q) i) x₀
            (Pi.single j 1) = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hcomp]
        simp
      have hlin :
          HasFDerivAt (fun z : Fin n → K ↦
              ((2 : K) • mulVec (symPartA Q) z + (2 : K) • symPartC Q) i)
            ((2 : K) • ∑ k : Fin n, symPartA Q i k •
              ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x₀ := by
        have hA_lin : HasFDerivAt (fun z : Fin n → K ↦ mulVec (symPartA Q) z i)
            (∑ k : Fin n, symPartA Q i k •
              ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k) x₀ := by
          simpa only [mulVec, dotProduct] using
            hasFDerivAt_dotProduct_const (fun k ↦ symPartA Q i k) x₀
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (hA_lin.const_mul 2).add_const ((2 : K) • symPartC Q i)
      rw [hlin.fderiv] at hfd
      simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hfd
      exact (mul_eq_zero.mp hfd).resolve_left two_ne_zero
    have hc_zero : symPartC Q = 0 := by
      have h0 := hg_ev.self_of_nhds
      ext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hA_zero, Matrix.zero_mulVec,
        smul_eq_mul, mul_zero, zero_add] at hi
      exact (mul_eq_zero.mp hi).resolve_left two_ne_zero
    have hf_zero : symPartF Q = 0 := by
      have h0 := hc_ev.self_of_nhds
      rw [quadCoeffC_def] at h0
      simpa [hA_zero, hc_zero] using h0
    have hQzero : Q + Qᵀ = 0 := by
      ext r c
      refine Fin.lastCases ?_ (fun r' ↦ Fin.lastCases ?_ (fun r'' ↦ ?_) r') r
      · refine Fin.lastCases ?_ (fun c' ↦ Fin.lastCases ?_ (fun c'' ↦ ?_) c') c
        · have hf := congrArg (2 * ·) hf_zero
          rw [symPartF_def] at hf
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, mul_zero, two_mul]
            at hf ⊢
          exact hf
        · have he := congrArg (2 * ·) he_zero
          rw [symPartE_def] at he
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, mul_zero,
            mul_inv_cancel_left₀ (two_ne_zero (α := K)), add_comm] at he ⊢
          exact he
        · have hc := congrArg (2 * ·) (congrFun hc_zero c'')
          rw [symPartC_apply] at hc
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, Pi.zero_apply, mul_zero,
            mul_inv_cancel_left₀ (two_ne_zero (α := K)), add_comm] at hc ⊢
          exact hc
      · refine Fin.lastCases ?_ (fun c' ↦ Fin.lastCases ?_ (fun c'' ↦ ?_) c') c
        · have he := congrArg (2 * ·) he_zero
          rw [symPartE_def] at he
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, mul_zero,
            mul_inv_cancel_left₀ (two_ne_zero (α := K))] at he ⊢
          exact he
        · have hd' := congrArg (2 * ·) hd
          rw [symPartD_def] at hd'
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, mul_zero, two_mul]
            at hd' ⊢
          exact hd'
        · have hb := congrArg (2 * ·) (congrFun hb_zero c'')
          rw [symPartB_apply] at hb
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, Pi.zero_apply, mul_zero,
            mul_inv_cancel_left₀ (two_ne_zero (α := K)), add_comm] at hb ⊢
          exact hb
      · refine Fin.lastCases ?_ (fun c' ↦ Fin.lastCases ?_ (fun c'' ↦ ?_) c') c
        · have hc := congrArg (2 * ·) (congrFun hc_zero r'')
          rw [symPartC_apply] at hc
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, Pi.zero_apply, mul_zero,
            mul_inv_cancel_left₀ (two_ne_zero (α := K))] at hc ⊢
          exact hc
        · have hb := congrArg (2 * ·) (congrFun hb_zero r'')
          rw [symPartB_apply] at hb
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, Pi.zero_apply, mul_zero,
            mul_inv_cancel_left₀ (two_ne_zero (α := K))] at hb ⊢
          exact hb
        · have hA := congrArg (2 * ·) (congrFun (congrFun hA_zero r'') c'')
          rw [symPartA_apply] at hA
          simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, mul_zero,
            mul_inv_cancel_left₀ (two_ne_zero (α := K))] at hA ⊢
          exact hA
    rw [hQzero, Matrix.det_zero]
  · -- When `d ≠ 0` and `w(x) = 0` near `x₀`, `Δ_y(x) = w(x)^2 = 0` near `x₀`, so
    -- `Λ = 0`, `μ = 0`, `ν = 0`, making the last two rows of `Q + Qᵀ` proportional.
    have hdisc_ev : ∀ᶠ x in 𝓝 x₀, hypersurfaceDiscriminant Q x = 0 := by
      filter_upwards [hΩ.mem_nhds hx₀, hw_nhds] with x hx hwx
      rw [← quadBranchDeriv_sq_eq_hypersurfaceDiscriminant (hQ x hx), hwx, sq, mul_zero]
    have hgrad_disc_ev : ∀ᶠ x in 𝓝 x₀,
        (2 : K) • mulVec (discLambda Q) x - (2 : K) • discMu Q = 0 := by
      filter_upwards [hdisc_ev.eventually_nhds] with x hx
      ext i
      have hfd : fderiv K (hypersurfaceDiscriminant Q) x (Pi.single i 1) = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hx]
        simp
      have hdisc_fd :
          HasFDerivAt (hypersurfaceDiscriminant Q)
            ((-4 : K) • ∑ k : Fin n, ((2 : K) * mulVec (discLambda Q) x k) •
                ContinuousLinearMap.proj (R := K) (ι := Fin n) k +
              (8 : K) • ∑ k : Fin n, discMu Q k •
                ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x := by
        have hΛ_symm : (discLambda Q).IsSymm := by
          ext a b
          simp only [Matrix.transpose_apply, discLambda_apply]
          have hA := congrFun (congrFun (symPartA_isSymm Q) a) b
          simp only [Matrix.transpose_apply] at hA
          rw [hA]
          ring
        have hq :
            HasFDerivAt (fun z : Fin n → K ↦ dotProduct z (mulVec (discLambda Q) z))
              (∑ k : Fin n, ((2 : K) * mulVec (discLambda Q) x k) •
                ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k)
              x := by
          have hsum_eq : (fun z : Fin n → K ↦ dotProduct z (mulVec (discLambda Q) z)) =
              fun z ↦ ∑ k : Fin n, ∑ l : Fin n, discLambda Q k l * (z k * z l) := by
            funext z
            simp only [dotProduct, mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
          rw [hsum_eq]
          have hterm : ∀ k l : Fin n,
              HasFDerivAt (fun z : Fin n → K ↦ discLambda Q k l * (z k * z l))
                ((discLambda Q k l * x l) • ContinuousLinearMap.proj (R := K) (ι := Fin n) k +
                  (discLambda Q k l * x k) •
                    ContinuousLinearMap.proj (R := K) (ι := Fin n) l) x := by
            intro k l
            have hk :
                HasFDerivAt (fun z : Fin n → K ↦ z k)
                  (ContinuousLinearMap.proj (R := K) (ι := Fin n)
                    (φ := fun _ : Fin n ↦ K) k) x :=
              (ContinuousLinearMap.proj (R := K) (ι := Fin n)
                (φ := fun _ : Fin n ↦ K) k).hasFDerivAt
            have hl :
                HasFDerivAt (fun z : Fin n → K ↦ z l)
                  (ContinuousLinearMap.proj (R := K) (ι := Fin n)
                    (φ := fun _ : Fin n ↦ K) l) x :=
              (ContinuousLinearMap.proj (R := K) (ι := Fin n)
                (φ := fun _ : Fin n ↦ K) l).hasFDerivAt
            convert (hk.mul hl).const_mul (discLambda Q k l) using 1
            ext u
            simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
            ring
          have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
            HasFDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hterm k l
          have hsum_fn :
              (fun z : Fin n → K ↦ ∑ k, ∑ l, discLambda Q k l * (z k * z l)) =
                ∑ k : Fin n, ∑ l : Fin n, fun z : Fin n → K ↦ discLambda Q k l * (z k * z l) := by
            ext z
            simp
          rw [hsum_fn]
          refine hsum.congr_fderiv ?_
          ext u
          simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          have hswap :
              ∑ k : Fin n, ∑ l : Fin n, discLambda Q k l * x k * u l =
                ∑ k : Fin n, ∑ l : Fin n, discLambda Q k l * x l * u k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            have hs : discLambda Q l k = discLambda Q k l :=
              congrFun (congrFun hΛ_symm k) l
            rw [hs]
          simp only [Finset.sum_add_distrib, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [hswap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        have hm : HasFDerivAt (fun z : Fin n → K ↦ dotProduct (discMu Q) z)
            (∑ k : Fin n, discMu Q k • ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x :=
          hasFDerivAt_dotProduct_const (discMu Q) x
        have heq_fn : hypersurfaceDiscriminant Q =
            fun z ↦ -4 * dotProduct z (mulVec (discLambda Q) z) +
              8 * dotProduct (discMu Q) z - 4 * discNu Q :=
          funext (hypersurfaceDiscriminant_eq_quad Q)
        rw [heq_fn]
        simpa only [sub_eq_add_neg, Pi.add_apply] using
          ((hq.const_mul (-4)).add (hm.const_mul 8)).add_const (-(4 * discNu Q))
      rw [hdisc_fd.fderiv] at hfd
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hfd ⊢
      have h4 : (4 : K) ≠ 0 := by norm_num
      calc 2 * mulVec (discLambda Q) x i - 2 * discMu Q i
          = -(4 : K)⁻¹ * (-4 * (2 * mulVec (discLambda Q) x i) + 8 * discMu Q i) := by
            field_simp [h4]
            ring
        _ = 0 := by rw [hfd, mul_zero]
    have hΛ_zero : discLambda Q = 0 := by
      ext i j
      have hcomp : ∀ᶠ z in 𝓝 x₀,
          ((2 : K) • mulVec (discLambda Q) z - (2 : K) • discMu Q) i = 0 := by
        filter_upwards [hgrad_disc_ev] with z hz
        exact congrFun hz i
      have hfd : fderiv K (fun z : Fin n → K ↦
          ((2 : K) • mulVec (discLambda Q) z - (2 : K) • discMu Q) i) x₀ (Pi.single j 1) = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hcomp]
        simp
      have hlin : HasFDerivAt (fun z : Fin n → K ↦
          ((2 : K) • mulVec (discLambda Q) z - (2 : K) • discMu Q) i)
          ((2 : K) • ∑ k : Fin n, discLambda Q i k •
            ContinuousLinearMap.proj (R := K) (ι := Fin n) k) x₀ := by
        have hΛ_lin : HasFDerivAt (fun z : Fin n → K ↦ mulVec (discLambda Q) z i)
            (∑ k : Fin n, discLambda Q i k •
              ContinuousLinearMap.proj (R := K) (ι := Fin n) (φ := fun _ : Fin n ↦ K) k) x₀ := by
          simpa only [mulVec, dotProduct] using
            hasFDerivAt_dotProduct_const (fun k ↦ discLambda Q i k) x₀
        simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
          (hΛ_lin.const_mul 2).sub_const ((2 : K) • discMu Q i)
      rw [hlin.fderiv] at hfd
      simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hfd
      exact (mul_eq_zero.mp hfd).resolve_left two_ne_zero
    have hμ_zero : discMu Q = 0 := by
      have h0 := hgrad_disc_ev.self_of_nhds
      ext i
      have hi := congrFun h0 i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, hΛ_zero, Matrix.zero_mulVec,
        smul_eq_mul, mul_zero, zero_sub, neg_eq_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left two_ne_zero
    have hν_zero : discNu Q = 0 := by
      have h0 := hdisc_ev.self_of_nhds
      rw [hypersurfaceDiscriminant_eq_quad] at h0
      simp only [hΛ_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero, hμ_zero,
        zero_dotProduct, add_zero, zero_sub, neg_eq_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num : (4 : K) ≠ 0)
    -- Row `n + 1` of `Q + Qᵀ` equals `(e / d) •` row `n` of `Q + Qᵀ`.
    have hrow_ne : Fin.last (n + 1) ≠ (Fin.last n).castSucc := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have hrow_prop :
        (Q + Qᵀ) (Fin.last (n + 1)) =
          (symPartE Q * (symPartD Q)⁻¹) • (Q + Qᵀ) (Fin.last n).castSucc := by
      funext c
      simp only [Pi.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun c' ↦ Fin.lastCases ?_ (fun c'' ↦ ?_) c') c
      · rw [discNu_def] at hν_zero
        have hν : symPartD Q * symPartF Q = symPartE Q ^ 2 := sub_eq_zero.mp hν_zero
        have he : Q (Fin.last n).castSucc (Fin.last (n + 1)) +
            Q (Fin.last (n + 1)) (Fin.last n).castSucc = 2 * symPartE Q := by
          rw [symPartE_def, mul_inv_cancel_left₀ (two_ne_zero (α := K))]
        have hf : Q (Fin.last (n + 1)) (Fin.last (n + 1)) = symPartF Q := (symPartF_def Q).symm
        simp only [Matrix.add_apply, transpose_apply]
        rw [hf, he]
        calc symPartF Q + symPartF Q
            = (symPartD Q)⁻¹ * (2 * (symPartD Q * symPartF Q)) := by
              field_simp [hd]
              ring
          _ = (symPartD Q)⁻¹ * (2 * symPartE Q ^ 2) := by rw [hν]
          _ = symPartE Q * (symPartD Q)⁻¹ * (2 * symPartE Q) := by ring
      · have he : Q (Fin.last n).castSucc (Fin.last (n + 1)) +
            Q (Fin.last (n + 1)) (Fin.last n).castSucc = 2 * symPartE Q := by
          rw [symPartE_def, mul_inv_cancel_left₀ (two_ne_zero (α := K))]
        have hd_eq : Q (Fin.last n).castSucc (Fin.last n).castSucc = symPartD Q :=
          (symPartD_def Q).symm
        simp only [Matrix.add_apply, transpose_apply]
        rw [hd_eq, add_comm, he]
        field_simp [hd]
        ring
      · have hμc := congrFun hμ_zero c''
        rw [discMu_apply, Pi.zero_apply] at hμc
        have hμ : symPartE Q * symPartB Q c'' = symPartD Q * symPartC Q c'' := sub_eq_zero.mp hμc
        have hc : Q (Fin.last (n + 1)) c''.castSucc.castSucc +
            Q c''.castSucc.castSucc (Fin.last (n + 1)) = 2 * symPartC Q c'' := by
          rw [symPartC_apply, mul_inv_cancel_left₀ (two_ne_zero (α := K)), add_comm]
        have hb : Q (Fin.last n).castSucc c''.castSucc.castSucc +
            Q c''.castSucc.castSucc (Fin.last n).castSucc = 2 * symPartB Q c'' := by
          rw [symPartB_apply, mul_inv_cancel_left₀ (two_ne_zero (α := K)), add_comm]
        simp only [Matrix.add_apply, transpose_apply]
        rw [hc, hb]
        calc 2 * symPartC Q c''
            = (symPartD Q)⁻¹ * (2 * (symPartD Q * symPartC Q c'')) := by
              field_simp [hd]
          _ = (symPartD Q)⁻¹ * (2 * (symPartE Q * symPartB Q c'')) := by rw [← hμ]
          _ = symPartE Q * (symPartD Q)⁻¹ * (2 * symPartB Q c'') := by ring
    let M₀ : Matrix (Fin (n + 2)) (Fin (n + 2)) K :=
      (Q + Qᵀ).updateRow (Fin.last (n + 1))
        ((Q + Qᵀ) (Fin.last (n + 1)) + (-(symPartE Q * (symPartD Q)⁻¹)) •
          (Q + Qᵀ) (Fin.last n).castSucc)
    have hM₀_det : M₀.det = (Q + Qᵀ).det :=
      Matrix.det_updateRow_add_smul_self (Q + Qᵀ) hrow_ne (-(symPartE Q * (symPartD Q)⁻¹))
    have hM₀_row : M₀ (Fin.last (n + 1)) = 0 := by
      simp [M₀, hrow_prop]
    rw [← hM₀_det]
    exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last (n + 1)) fun c ↦ congrFun hM₀_row c

omit [CompleteSpace K] in
/-- **Universal polynomial-branch Hessian determinant formula**: over any nontrivially
normed field `K` of characteristic zero (`ℝ`, `ℂ`, etc.), for any `C²` function `y : Ω → K` on an
open set `Ω ⊆ (Fin n → K)` satisfying `v(x)ᵀ Q v(x) = 0`, at every `x ∈ Ω`:
`(-H_y(x)).det * w(x)^(n + 2) = -(Q + Qᵀ).det`. -/
theorem det_neg_hessianMatrix_mul_pow_eq
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    {Ω : Set (Fin n → K)} (hΩ : IsOpen Ω) {y : (Fin n → K) → K} (hy : ContDiffOn K 2 y Ω)
    (hQ : ∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0)
    {x : Fin n → K} (hx : x ∈ Ω) :
    (-hessianMatrix K y x).det * quadBranchDeriv Q (y x) x ^ (n + 2) = -(Q + Qᵀ).det := by
  by_cases hw : quadBranchDeriv Q (y x) x = 0
  · rw [hw, zero_pow (Nat.succ_ne_zero _), mul_zero]
    symm
    rw [neg_eq_zero]
    by_cases hint : ∀ᶠ z in 𝓝 x, quadBranchDeriv Q (y z) z = 0
    · exact det_add_transpose_eq_zero_of_quadBranchDeriv_eq_zero_nhds Q hΩ hy hQ hx hint
    · -- `x` lies in the closure of `{z ∈ Ω | w(z) ≠ 0}`, where the constant `(Q + Qᵀ).det`
      -- equals `-((-H_y(z)).det * w(z)^(n + 2)) → 0`.
      let S : Set (Fin n → K) := {z ∈ Ω | quadBranchDeriv Q (y z) z ≠ 0}
      have hx_cl : x ∈ closure S := by
        rw [mem_closure_iff_nhds]
        intro U hU
        by_contra hdisj
        rw [Set.not_nonempty_iff_eq_empty] at hdisj
        apply hint
        filter_upwards [hΩ.mem_nhds hx, hU] with z hzΩ hzU
        by_contra hne
        have hmem : z ∈ S ∩ U := ⟨⟨hzΩ, hne⟩, hzU⟩
        rw [Set.inter_comm, hdisj] at hmem
        exact hmem
      have hy₂ : ContDiffAt K 2 y x := hy.contDiffAt (hΩ.mem_nhds hx)
      have hcont_w : ContinuousAt (fun z ↦ quadBranchDeriv Q (y z) z) x := by
        have hyc : ContinuousAt y x := hy₂.continuousAt
        have hbc : Continuous (quadCoeffB Q) := by
          have hbeq : quadCoeffB Q = fun z ↦ 2 * (dotProduct (symPartB Q) z + symPartE Q) :=
            funext (quadCoeffB_def Q)
          rw [hbeq]
          unfold dotProduct
          fun_prop
        have hweq : (fun z ↦ quadBranchDeriv Q (y z) z) =
            fun z ↦ 2 * symPartD Q * y z + quadCoeffB Q z :=
          funext fun z ↦ quadBranchDeriv_def Q (y z) z
        rw [hweq]
        exact (continuousAt_const.mul hyc).add hbc.continuousAt
      have hcont_H : ContinuousAt (fun z ↦ (-hessianMatrix K y z).det) x := by
        have h2c : ContinuousAt (fderiv K (fderiv K y)) x :=
          ((hy₂.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
            (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
        have hentry : ∀ i j : Fin n, ContinuousAt (fun z ↦ (-hessianMatrix K y z) i j) x := by
          intro i j
          have h1 : ContinuousAt (fun z ↦ fderiv K (fderiv K y) z (Pi.single i 1)) x :=
            (ContinuousLinearMap.apply K ((Fin n → K) →L[K] K)
              (Pi.single i 1)).continuous.continuousAt.comp h2c
          have h2 :
              ContinuousAt (fun z ↦ fderiv K (fderiv K y) z (Pi.single i 1) (Pi.single j 1)) x :=
            (ContinuousLinearMap.apply K K (Pi.single j 1)).continuous.continuousAt.comp h1
          have heq_entry : (fun z ↦ (-hessianMatrix K y z) i j) =
              fun z ↦ -(fderiv K (fderiv K y) z (Pi.single i 1) (Pi.single j 1)) := by
            funext z
            rw [Matrix.neg_apply, hessianMatrix_apply]
          rw [heq_entry]
          exact h2.neg
        simp only [Matrix.det_apply]
        have hterm : ∀ σ : Equiv.Perm (Fin n),
            ContinuousAt
              (fun z ↦ Equiv.Perm.sign σ • ∏ i : Fin n, (-hessianMatrix K y z) (σ i) i) x := by
          intro σ
          refine ContinuousAt.const_smul ?_ _
          refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
          · simp only [Finset.prod_empty]
            exact continuousAt_const
          · intro i s hi ih
            simp only [Finset.prod_insert hi]
            exact (hentry (σ i) i).mul ih
        refine Finset.induction_on (Finset.univ : Finset (Equiv.Perm (Fin n))) ?_ ?_
        · simp only [Finset.sum_empty]
          exact continuousAt_const
        · intro σ s hσ ih
          simp only [Finset.sum_insert hσ]
          exact (hterm σ).add ih
      have hcont_lhs :
          ContinuousAt
            (fun z ↦ (-hessianMatrix K y z).det * quadBranchDeriv Q (y z) z ^ (n + 2)) x :=
        hcont_H.mul (hcont_w.pow (n + 2))
      have hlim_zero :
          Tendsto (fun z ↦ (-hessianMatrix K y z).det * quadBranchDeriv Q (y z) z ^ (n + 2))
            (𝓝[S] x) (𝓝 0) := by
        have h0 : (-hessianMatrix K y x).det * quadBranchDeriv Q (y x) x ^ (n + 2) = 0 := by
          rw [hw, zero_pow (Nat.succ_ne_zero _), mul_zero]
        rw [← h0]
        exact hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_const :
          Tendsto (fun z ↦ (-hessianMatrix K y z).det * quadBranchDeriv Q (y z) z ^ (n + 2))
            (𝓝[S] x) (𝓝 (-(Q + Qᵀ).det)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        symm
        -- For `z ∈ S`, `w(z) ≠ 0`, so the nonzero-branch algebraic argument applies at `z`.
        have himp := quadBranchDeriv_pow_three_smul_hessianMatrix Q hΩ hy hQ hz.1
        have hdet_imp :
            quadBranchDeriv Q (y z) z ^ (3 * n) * (hessianMatrix K y z).det =
              (-1 : K) ^ n * (hessianAlgebraicTerm Q z (y z)).det := by
          have hd := congrArg Matrix.det himp
          rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul, Matrix.det_neg,
            Fintype.card_fin] at hd
          exact hd
        have hcongr := det_hessianAlgebraicTerm_eq Q (hQ z hz.1) hz.2
        have hpoly :
            quadBranchDeriv Q (y z) z ^ (2 * n) *
              ((-hessianMatrix K y z).det * quadBranchDeriv Q (y z) z ^ (n + 2) +
                (Q + Qᵀ).det) = 0 := by
          rw [Matrix.det_neg, Fintype.card_fin]
          calc quadBranchDeriv Q (y z) z ^ (2 * n) *
                ((-1 : K) ^ n * (hessianMatrix K y z).det * quadBranchDeriv Q (y z) z ^ (n + 2) +
                  (Q + Qᵀ).det)
              = (-1 : K) ^ n *
                  (quadBranchDeriv Q (y z) z ^ (3 * n) * (hessianMatrix K y z).det) *
                  quadBranchDeriv Q (y z) z ^ 2 +
                quadBranchDeriv Q (y z) z ^ (2 * n) * (Q + Qᵀ).det := by
                have hp :
                    quadBranchDeriv Q (y z) z ^ (2 * n) * quadBranchDeriv Q (y z) z ^ (n + 2) =
                      quadBranchDeriv Q (y z) z ^ (3 * n) * quadBranchDeriv Q (y z) z ^ 2 := by
                  rw [← pow_add, ← pow_add]
                  congr 1
                  omega
                calc quadBranchDeriv Q (y z) z ^ (2 * n) *
                      ((-1 : K) ^ n * (hessianMatrix K y z).det *
                          quadBranchDeriv Q (y z) z ^ (n + 2) +
                        (Q + Qᵀ).det)
                    = (-1 : K) ^ n * (hessianMatrix K y z).det *
                        (quadBranchDeriv Q (y z) z ^ (2 * n) *
                          quadBranchDeriv Q (y z) z ^ (n + 2)) +
                        quadBranchDeriv Q (y z) z ^ (2 * n) * (Q + Qᵀ).det := by ring
                  _ = (-1 : K) ^ n * (hessianMatrix K y z).det *
                        (quadBranchDeriv Q (y z) z ^ (3 * n) * quadBranchDeriv Q (y z) z ^ 2) +
                        quadBranchDeriv Q (y z) z ^ (2 * n) * (Q + Qᵀ).det := by rw [hp]
                  _ = (-1 : K) ^ n *
                        (quadBranchDeriv Q (y z) z ^ (3 * n) * (hessianMatrix K y z).det) *
                        quadBranchDeriv Q (y z) z ^ 2 +
                        quadBranchDeriv Q (y z) z ^ (2 * n) * (Q + Qᵀ).det := by ring
            _ = (-1 : K) ^ n * ((-1 : K) ^ n * (hessianAlgebraicTerm Q z (y z)).det) *
                  quadBranchDeriv Q (y z) z ^ 2 +
                -(quadBranchDeriv Q (y z) z ^ 2 * (hessianAlgebraicTerm Q z (y z)).det) := by
                rw [hdet_imp, hcongr]
            _ = ((-1 : K) ^ n * (-1 : K) ^ n) *
                  (quadBranchDeriv Q (y z) z ^ 2 * (hessianAlgebraicTerm Q z (y z)).det) -
                quadBranchDeriv Q (y z) z ^ 2 * (hessianAlgebraicTerm Q z (y z)).det := by ring
            _ = 0 := by
                rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n), one_mul, sub_self]
        have hnz : quadBranchDeriv Q (y z) z ^ (2 * n) ≠ 0 := pow_ne_zero _ hz.2
        have hsum0 := (mul_eq_zero.mp hpoly).resolve_left hnz
        linear_combination hsum0
      have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
      have heq := tendsto_nhds_unique hlim_const hlim_zero
      linear_combination -heq
  · have himp := quadBranchDeriv_pow_three_smul_hessianMatrix Q hΩ hy hQ hx
    have hdet_imp :
        quadBranchDeriv Q (y x) x ^ (3 * n) * (hessianMatrix K y x).det =
          (-1 : K) ^ n * (hessianAlgebraicTerm Q x (y x)).det := by
      have hd := congrArg Matrix.det himp
      rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul, Matrix.det_neg, Fintype.card_fin] at hd
      exact hd
    have hcongr := det_hessianAlgebraicTerm_eq Q (hQ x hx) hw
    have hpoly :
        quadBranchDeriv Q (y x) x ^ (2 * n) *
          ((-hessianMatrix K y x).det * quadBranchDeriv Q (y x) x ^ (n + 2) +
            (Q + Qᵀ).det) = 0 := by
      rw [Matrix.det_neg, Fintype.card_fin]
      calc quadBranchDeriv Q (y x) x ^ (2 * n) *
            ((-1 : K) ^ n * (hessianMatrix K y x).det * quadBranchDeriv Q (y x) x ^ (n + 2) +
              (Q + Qᵀ).det)
          = (-1 : K) ^ n *
              (quadBranchDeriv Q (y x) x ^ (3 * n) * (hessianMatrix K y x).det) *
              quadBranchDeriv Q (y x) x ^ 2 +
            quadBranchDeriv Q (y x) x ^ (2 * n) * (Q + Qᵀ).det := by
            have hp :
                quadBranchDeriv Q (y x) x ^ (2 * n) * quadBranchDeriv Q (y x) x ^ (n + 2) =
                  quadBranchDeriv Q (y x) x ^ (3 * n) * quadBranchDeriv Q (y x) x ^ 2 := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
            calc quadBranchDeriv Q (y x) x ^ (2 * n) *
                  ((-1 : K) ^ n * (hessianMatrix K y x).det *
                      quadBranchDeriv Q (y x) x ^ (n + 2) +
                    (Q + Qᵀ).det)
                = (-1 : K) ^ n * (hessianMatrix K y x).det *
                    (quadBranchDeriv Q (y x) x ^ (2 * n) *
                      quadBranchDeriv Q (y x) x ^ (n + 2)) +
                    quadBranchDeriv Q (y x) x ^ (2 * n) * (Q + Qᵀ).det := by ring
              _ = (-1 : K) ^ n * (hessianMatrix K y x).det *
                    (quadBranchDeriv Q (y x) x ^ (3 * n) * quadBranchDeriv Q (y x) x ^ 2) +
                    quadBranchDeriv Q (y x) x ^ (2 * n) * (Q + Qᵀ).det := by rw [hp]
              _ = (-1 : K) ^ n *
                    (quadBranchDeriv Q (y x) x ^ (3 * n) * (hessianMatrix K y x).det) *
                    quadBranchDeriv Q (y x) x ^ 2 +
                    quadBranchDeriv Q (y x) x ^ (2 * n) * (Q + Qᵀ).det := by ring
        _ = (-1 : K) ^ n * ((-1 : K) ^ n * (hessianAlgebraicTerm Q x (y x)).det) *
              quadBranchDeriv Q (y x) x ^ 2 +
            -(quadBranchDeriv Q (y x) x ^ 2 * (hessianAlgebraicTerm Q x (y x)).det) := by
            rw [hdet_imp, hcongr]
        _ = ((-1 : K) ^ n * (-1 : K) ^ n) *
              (quadBranchDeriv Q (y x) x ^ 2 * (hessianAlgebraicTerm Q x (y x)).det) -
            quadBranchDeriv Q (y x) x ^ 2 * (hessianAlgebraicTerm Q x (y x)).det := by ring
        _ = 0 := by
            rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n), one_mul, sub_self]
    have hnz : quadBranchDeriv Q (y x) x ^ (2 * n) ≠ 0 := pow_ne_zero _ hw
    have hsum0 := (mul_eq_zero.mp hpoly).resolve_left hnz
    linear_combination hsum0

end ImplicitDiff

/-! ### 3. Main Theorem Over `ℝ` (`\thlabel{thm:01}`, ) -/

section RealMainTheorem

/-- **Zawalski's Main Theorem (`\thlabel{thm:01}`, )**: let
`y : (Fin n → ℝ) → ℝ` be a `C²` function on an open set `Ω ⊆ (Fin n → ℝ)` satisfying the
quadratic equation `v(x)ᵀ Q v(x) = 0` for all `x ∈ Ω`, where `v(x) = [x; y(x); 1]ᵀ` and
`Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`. Then at every `x ∈ Ω`,
`det (∓ H_y(x)) * Δ_y(x) ^ (n / 2 + 1) = -det (Q + Qᵀ)`, where `∓ = branchOppSign Q (y x) x`
is opposite to the square-root branch sign in `2 d y(x) + 2 (bᵀ x + e) = ± √Δ_y(x)`. -/
theorem det_hessianMatrix_mul_discriminant_rpow {n : ℕ}
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) {y : (Fin n → ℝ) → ℝ} (hy : ContDiffOn ℝ 2 y Ω)
    (hQ : ∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0)
    {x : Fin n → ℝ} (hx : x ∈ Ω) :
    ((branchOppSign Q (y x) x) • hessianMatrix ℝ y x).det *
        (hypersurfaceDiscriminant Q x) ^ ((n : ℝ) / 2 + 1) =
      -(Q + Qᵀ).det := by
  have hpoly := det_neg_hessianMatrix_mul_pow_eq Q hΩ hy hQ hx
  have hdisc_nonneg := hypersurfaceDiscriminant_nonneg (hQ x hx)
  have hbr := branchOppSign_mul_quadBranchDeriv (hQ x hx)
  set s : ℝ := branchOppSign Q (y x) x
  set w : ℝ := quadBranchDeriv Q (y x) x
  set Δ : ℝ := hypersurfaceDiscriminant Q x
  have hs_sq : s ^ 2 = 1 := branchOppSign_sq Q (y x) x
  have hw_eq : w = -s * Real.sqrt Δ := by
    calc w = 1 * w := (one_mul w).symm
      _ = s ^ 2 * w := by rw [hs_sq]
      _ = s * (s * w) := by ring
      _ = s * (-Real.sqrt Δ) := by rw [hbr]
      _ = -s * Real.sqrt Δ := by ring
  have hrpow : Δ ^ ((n : ℝ) / 2 + 1) = (Real.sqrt Δ) ^ (n + 2) := by
    have hexp : (n : ℝ) / 2 + 1 = ((n + 2 : ℕ) : ℝ) / 2 := by
      push_cast
      ring
    rw [hexp, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hdisc_nonneg]
    congr 1
    ring
  have hpow_s :
      (-s * Real.sqrt Δ) ^ (n + 2) = (-1 : ℝ) ^ n * s ^ n * (Real.sqrt Δ) ^ (n + 2) := by
    rw [mul_pow, neg_pow, pow_add (-1 : ℝ) n 2, pow_add s n 2, hs_sq]
    ring
  rw [Matrix.det_smul, Fintype.card_fin, hrpow]
  rw [Matrix.det_neg, Fintype.card_fin] at hpoly
  change (-1 : ℝ) ^ n * (hessianMatrix ℝ y x).det * w ^ (n + 2) = -(Q + Qᵀ).det at hpoly
  calc s ^ n * (hessianMatrix ℝ y x).det * (Real.sqrt Δ) ^ (n + 2)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (s ^ n * (hessianMatrix ℝ y x).det * (Real.sqrt Δ) ^ (n + 2)) := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n), one_mul]
    _ = (-1 : ℝ) ^ n * (hessianMatrix ℝ y x).det * ((-s * Real.sqrt Δ) ^ (n + 2)) := by
        rw [hpow_s]
        ring
    _ = -(Q + Qᵀ).det := by
        rw [← hw_eq]
        exact hpoly

/-- **Branch-quantified form of Zawalski's Main Theorem (`\thlabel{thm:01}`)**: for any sign
`σ ∈ ({-1, 1} : Set ℝ)` matching the square-root branch `quadBranchDeriv Q (y x) x = σ * √Δ_y(x)`
(so `y(x) = (-2(bᵀ x + e) + σ √Δ_y(x)) / (2 d)` when `d ≠ 0`),
`det ((-σ) • H_y(x)) * Δ_y(x) ^ (n / 2 + 1) = -det (Q + Qᵀ)`. -/
theorem det_sign_smul_hessianMatrix_mul_discriminant_rpow {n : ℕ}
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) {y : (Fin n → ℝ) → ℝ} (hy : ContDiffOn ℝ 2 y Ω)
    (hQ : ∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0)
    {x : Fin n → ℝ} (hx : x ∈ Ω) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (hbranch : quadBranchDeriv Q (y x) x = σ * Real.sqrt (hypersurfaceDiscriminant Q x)) :
    ((-σ) • hessianMatrix ℝ y x).det *
        (hypersurfaceDiscriminant Q x) ^ ((n : ℝ) / 2 + 1) =
      -(Q + Qᵀ).det := by
  by_cases hΔ : hypersurfaceDiscriminant Q x = 0
  · have hmain := det_hessianMatrix_mul_discriminant_rpow Q hΩ hy hQ hx
    rw [hΔ] at hmain ⊢
    have hexp : (n : ℝ) / 2 + 1 ≠ 0 := by positivity
    rw [Real.zero_rpow hexp, mul_zero] at hmain ⊢
    exact hmain
  · have hdisc_nonneg := hypersurfaceDiscriminant_nonneg (hQ x hx)
    have hsqrt_pos : 0 < Real.sqrt (hypersurfaceDiscriminant Q x) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hdisc_nonneg (Ne.symm hΔ))
    have hsign_eq : branchOppSign Q (y x) x = -σ := by
      rw [branchOppSign_def, hbranch]
      rcases hσ with rfl | rfl <;> split_ifs <;> linarith
    rw [← hsign_eq]
    exact det_hessianMatrix_mul_discriminant_rpow Q hΩ hy hQ hx

end RealMainTheorem

/-! ### 4. Concrete Non-Vacuity Witnesses on Non-Degenerate Hypersurfaces -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness (`n = 1`, upper semicircle `y(x) = √(1 - x₀²)` on `(-1, 1)`
with `Q = diag(1, 1, -1)`): both sides of Zawalski's formula evaluate to `8`. -/
theorem unitSphere_semicircle_hessian_det_witness :
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 2 then -1 else 1) else 0
    let Ω : Set (Fin 1 → ℝ) := {x | -1 < x 0 ∧ x 0 < 1}
    let y : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.sqrt (1 - (x 0) ^ 2)
    IsOpen Ω ∧ ContDiffOn ℝ 2 y Ω ∧
      (∀ x ∈ Ω, dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0) ∧
      -(Q + Qᵀ).det = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const (continuous_apply (0 : Fin 1))).inter
      (isOpen_lt (continuous_apply (0 : Fin 1)) continuous_const)
  · intro x hx
    have hpos : 1 - (x 0) ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hsub : ContDiffAt ℝ 2 (fun z : Fin 1 → ℝ ↦ (1 : ℝ) - (z 0) ^ 2) x :=
      (contDiffAt_const (𝕜 := ℝ) (c := (1 : ℝ))).sub
        ((contDiffAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 1 ↦ ℝ) (i := (0 : Fin 1)) x).pow 2)
    exact (hsub.sqrt hpos).contDiffWithinAt
  · intro x hx
    have hnonneg : 0 ≤ 1 - (x 0) ^ 2 := by nlinarith [hx.1, hx.2]
    rw [dotProduct_augmentedVec_mulVec_eq, quadCoeffB_def, quadCoeffC_def, symPartD_def,
      symPartE_def, symPartF_def]
    simp only [dotProduct, mulVec, symPartA_apply, symPartB_apply, symPartC_apply,
      Fin.sum_univ_one, Matrix.of_apply, Fin.isValue]
    rw [show Fin.last (1 + 1) = (2 : Fin 3) from rfl]
    norm_num
    rw [Real.sq_sqrt hnonneg]
    ring
  · rw [Matrix.det_fin_three]
    simp only [Matrix.add_apply, transpose_apply, Matrix.of_apply, Fin.isValue]
    norm_num

/-- Concrete witness with `d = 0` (`n = 1`, parabola `y(x) = (x₀)²` on `ℝ` with
`Q = ![![-1, 0, 0], ![0, 0, 1/2], ![0, 1/2, 0]]`): both sides evaluate to `-2`. -/
theorem paraboloid_zero_d_hessian_det_witness :
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -1
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (2 : ℝ)⁻¹
        else 0
    let y : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    ContDiffOn ℝ 2 y Set.univ ∧
      (∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)),
        dotProduct (augmentedVec x (y x)) (mulVec Q (augmentedVec x (y x))) = 0) ∧
      -(Q + Qᵀ).det = -2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 1 ↦ ℝ) (i := (0 : Fin 1))).pow 2).contDiffOn
  · intro x _
    rw [dotProduct_augmentedVec_mulVec_eq, quadCoeffB_def, quadCoeffC_def, symPartD_def,
      symPartE_def, symPartF_def]
    simp only [dotProduct, mulVec, symPartA_apply, symPartB_apply, symPartC_apply,
      Fin.sum_univ_one, Matrix.of_apply, Fin.isValue]
    rw [show Fin.last (1 + 1) = (2 : Fin 3) from rfl]
    norm_num
    ring
  · rw [Matrix.det_fin_three]
    simp only [Matrix.add_apply, transpose_apply, Matrix.of_apply, Fin.isValue]
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_2203_04082
