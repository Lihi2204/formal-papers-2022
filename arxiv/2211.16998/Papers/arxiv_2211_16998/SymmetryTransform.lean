module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric R. Anschuetz, Andreas Bauer, Bobak T.
   Kiani, Seth Lloyd, "Efficient classical algorithms for simulating symmetric quantum systems",
   arXiv:2211.16998, https://arxiv.org/abs/2211.16998, DOI:
   https://doi.org/10.22331/q-2023-11-28-1189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2211_16998.GeneralAlgorithms
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Symmetry Transform Operator, Trace Reduction, and Stability (Section 3)

This module proves the core properties of a `SymmetryTransformOperator B` (`V_{STO}`, Eq. (108))
used in Theorem 3 (`thm:sym_dyn`, `main.tex:171-208`) and Corollary 3 (`main.tex:258-272`):

* `SymmetryTransformOperator.matrix_isometry`: `V_{STO}ᴴ V_{STO} = 1`.
* `SymmetryTransformOperator.reducedState_isDensityMatrix`: `ρ̃ = Tr_p(V_{STO} ρ V_{STO}ᴴ)` is a
  density matrix whenever `ρ` is.
* `SymmetryTransformOperator.projectedOp_kronecker_mul_matrix`:
  `(Ã_{p_0} ⊗ I_p) V_{STO} = V_{STO} A` for every `A ∈ X`.
* `equivariantExpectation_eq_heisenberg_trace` (Eqs. (201)–(207)):
  `ℓ(ρ) = Tr(O U ρ Uᴴ) = Tr(M_{p_0} ρ̃)`.
* `SymmetryTransformOperator.opNorm_heisenbergOp_le`:
  `‖S.heisenbergOp O U‖ ≤ ‖(O : Matrix V V ℂ)‖` in the Euclidean `L2Operator` norm (`|O|_∞`).
* `exists_compact_sto`: Existence of a compact bitstring-encoded `V_{STO}` with
  `2^rIrrep ≤ 2 n_λ` and `2^rInternal ≤ 2 n_q`.
* `approx_sto_expectation_error`: Stability of `Tr(M_{p_0} ρ̃)` under approximate isometries
  `V_approx` (`‖V_approx - V_{STO}‖ ≤ η`).
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix BigOperators InnerProductSpace ComplexOrder Kronecker
open scoped Matrix.Norms.L2Operator
open Matrix Cslib.Quantum

section MatrixHelpers

/-- Euclidean `L2Operator` norm bound on `A.toEuclideanLin v`. -/
theorem norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin).trans
    LinearMap.toContinuousLinearMap A) v

/-- Characterizing an upper bound on the Euclidean `L2Operator` norm `‖A‖`. -/
theorem l2_opNorm_le_of_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ n, ‖A.toEuclideanLin v‖ ≤ C * ‖v‖) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

/-- Composition law for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Identity law for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℂ n) :
    (1 : Matrix n n ℂ).toEuclideanLin v = v := by
  ext i
  change ((1 : Matrix n n ℂ) *ᵥ v.ofLp) i = v.ofLp i
  simp

/-- Adjoint inner-product identity `⟪x, Aᴴ y⟫ = ⟪A x, y⟫` for `Matrix.toEuclideanLin`. -/
private theorem inner_toEuclideanLin_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ m) :
    ⟪x, Aᴴ.toEuclideanLin y⟫_ℂ = ⟪A.toEuclideanLin x, y⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Trace pairing `Tr(A |ψ⟩⟨ψ|) = ⟨ψ, A ψ⟩`. -/
theorem trace_mul_pureState {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℂ) (ψ : EuclideanSpace ℂ W) :
    (A * pureState ψ).trace = ⟪ψ, A.toEuclideanLin ψ⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_apply]
  change (∑ x : W, A u x * pureState ψ x u) = (A *ᵥ ψ.ofLp) u * (starRingEnd ℂ) (ψ.ofLp u)
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pureState_apply, Complex.star_def]
  ring

/-- Trace pairing `Tr(|ψ⟩⟨ψ| A) = ⟨ψ, A ψ⟩`. -/
private theorem trace_pureState_mul {W : Type*} [Fintype W] [DecidableEq W]
    (ψ : EuclideanSpace ℂ W) (A : Matrix W W ℂ) :
    (pureState ψ * A).trace = ⟪ψ, A.toEuclideanLin ψ⟫_ℂ := by
  rw [Matrix.trace_mul_comm, trace_mul_pureState]

/-- Spectral trace formula `Tr(A ρ) = ∑_i λ_i ⟨b_i, A b_i⟩` for any density matrix `ρ`. -/
theorem trace_mul_density_eq_sum_eigenvalues {W : Type*} [Fintype W] [DecidableEq W]
    {ρ : Matrix W W ℂ} (hρ : IsDensityMatrix ρ) (A : Matrix W W ℂ) :
    (A * ρ).trace =
      ∑ i : W, (hρ.posSemidef.isHermitian.eigenvalues i : ℂ) *
        ⟪hρ.posSemidef.isHermitian.eigenvectorBasis i,
          A.toEuclideanLin (hρ.posSemidef.isHermitian.eigenvectorBasis i)⟫_ℂ := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  set b := hH.eigenvectorBasis
  have hρ_sum : ρ = ∑ i : W, (hH.eigenvalues i : ℂ) • pureState (b i) := by
    ext x y
    rw [Matrix.sum_apply]
    have hx : ρ.toEuclideanLin (EuclideanSpace.single y (1 : ℂ)) =
        ∑ i : W, ((hH.eigenvalues i : ℂ) * ⟪b i, EuclideanSpace.single y (1 : ℂ)⟫_ℂ) • b i := by
      conv_lhs => rw [← b.sum_repr' (EuclideanSpace.single y (1 : ℂ))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hH.toEuclideanLin_eigenvectorBasis i, smul_smul, mul_comm]; rfl
    have hLHS : ρ x y = (ρ.toEuclideanLin (EuclideanSpace.single y (1 : ℂ))).ofLp x := by
      change ρ x y = (ρ *ᵥ (EuclideanSpace.single y (1 : ℂ)).ofLp) x
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
      · simp [EuclideanSpace.single]
      · intro u _ hu; simp [EuclideanSpace.single, hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hLHS, hx]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, pureState_apply, EuclideanSpace.inner_single_right, one_mul,
      ← Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => by ring
  conv_lhs => rw [hρ_sum]
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_pureState]

/-- Second-moment trace bound `Tr(A^2 ρ).re ≤ ‖A‖^2` for any Hermitian `A` and density matrix
`ρ`. -/
theorem trace_sq_mul_density_le {W : Type*} [Fintype W] [DecidableEq W]
    {ρ : Matrix W W ℂ} (hρ : IsDensityMatrix ρ)
    {A : Matrix W W ℂ} (hA : A.IsHermitian) :
    ((A * A) * ρ).trace.re ≤ ‖A‖ ^ 2 := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  set b := hH.eigenvectorBasis
  rw [trace_mul_density_eq_sum_eigenvalues hρ (A * A), Complex.re_sum]
  have hev_nn : ∀ i : W, 0 ≤ hH.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg
  have hev_sum : ∑ i : W, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hterm : ∀ i : W,
      ((hH.eigenvalues i : ℂ) * ⟪b i, (A * A).toEuclideanLin (b i)⟫_ℂ).re ≤
        hH.eigenvalues i * ‖A‖ ^ 2 := by
    intro i
    have hinner : ⟪b i, (A * A).toEuclideanLin (b i)⟫_ℂ =
        ((‖A.toEuclideanLin (b i)‖ ^ 2 : ℝ) : ℂ) := by
      have hadj : ⟪b i, (A * A).toEuclideanLin (b i)⟫_ℂ =
          ⟪A.toEuclideanLin (b i), A.toEuclideanLin (b i)⟫_ℂ := by
        rw [toEuclideanLin_mul_apply]
        have h1 := inner_toEuclideanLin_conjTranspose A (b i) (A.toEuclideanLin (b i))
        rw [hA.eq] at h1
        exact h1
      rw [hadj, inner_self_eq_norm_sq_to_K]
      simp
    rw [hinner, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_left ?_ (hev_nn i)
    have hle : ‖A.toEuclideanLin (b i)‖ ≤ ‖A‖ := by
      simpa [b.orthonormal.1 i] using norm_toEuclideanLin_le A (b i)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc
    (∑ i : W, ((hH.eigenvalues i : ℂ) * ⟪b i, (A * A).toEuclideanLin (b i)⟫_ℂ).re)
        ≤ ∑ i : W, hH.eigenvalues i * ‖A‖ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : W, hH.eigenvalues i) * ‖A‖ ^ 2 := by rw [Finset.sum_mul]
    _ = ‖A‖ ^ 2 := by rw [hev_sum, one_mul]

/-- Positivity of `Tr(|ψ⟩⟨ψ| ρ).re` for any density matrix `ρ` and vector `ψ`. -/
theorem trace_pureState_mul_density_re_nonneg {W : Type*} [Fintype W]
    {ρ : Matrix W W ℂ} (hρ : IsDensityMatrix ρ) (ψ : EuclideanSpace ℂ W) :
    0 ≤ (pureState ψ * ρ).trace.re := by
  classical
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  set b := hH.eigenvectorBasis
  rw [trace_mul_density_eq_sum_eigenvalues hρ (pureState ψ), Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hinner : ⟪b i, (pureState ψ).toEuclideanLin (b i)⟫_ℂ =
      ((‖⟪ψ, b i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hvec : (pureState ψ).toEuclideanLin (b i) = ⟪ψ, b i⟫_ℂ • ψ := by
      ext x
      change (pureState ψ *ᵥ (b i).ofLp) x = ⟪ψ, b i⟫_ℂ * ψ.ofLp x
      rw [Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [pureState_apply, RCLike.inner_apply, ← Complex.star_def]
      ring
    rw [hvec, inner_smul_right, ← inner_conj_symm (b i) ψ, Complex.mul_conj',
      Complex.ofReal_pow]
  rw [hinner, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hρ.posSemidef.eigenvalues_nonneg i) (sq_nonneg _)

end MatrixHelpers

section SymmetryTransformProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combined injective encoding `(λ, q_λ, p_λ) ↪ LQReg × PReg` of a symmetry transform operator. -/
def SymmetryTransformOperator.encAll {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) :
    (Σ l : B.Irrep, B.Internal l × B.Mult l) ↪ S.LQReg × S.PReg where
  toFun x := ((S.encIrrep x.1, S.encInternal x.1 x.2.1), S.encMult x.1 x.2.2)
  inj' := by
    rintro ⟨l₁, q₁, p₁⟩ ⟨l₂, q₂, p₂⟩ h
    have hl : l₁ = l₂ := S.encIrrep.injective (congrArg (fun z => z.1.1) h)
    subst hl
    have hq : q₁ = q₂ := (S.encInternal l₁).injective (congrArg (fun z => z.1.2) h)
    have hp : p₁ = p₂ := (S.encMult l₁).injective (congrArg Prod.snd h)
    subst hq; subst hp; rfl

/-- Evaluation lemma for `S.encAll`. -/
theorem SymmetryTransformOperator.encAll_apply {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B)
    (x : Σ l : B.Irrep, B.Internal l × B.Mult l) :
    S.encAll x = ((S.encIrrep x.1, S.encInternal x.1 x.2.1), S.encMult x.1 x.2.2) := by
  rfl

/-- Combined injective encoding `(λ, q_λ) ↪ LQReg` of sector and internal indices. -/
def SymmetryTransformOperator.encLQ {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) :
    (Σ l : B.Irrep, B.Internal l) ↪ S.LQReg where
  toFun x := (S.encIrrep x.1, S.encInternal x.1 x.2)
  inj' := by
    rintro ⟨l₁, q₁⟩ ⟨l₂, q₂⟩ h
    have hl : l₁ = l₂ := S.encIrrep.injective (congrArg Prod.fst h)
    subst hl
    have hq : q₁ = q₂ := (S.encInternal l₁).injective (congrArg Prod.snd h)
    subst hq; rfl

/-- Evaluation lemma for `S.encLQ`. -/
theorem SymmetryTransformOperator.encLQ_apply {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B)
    (x : Σ l : B.Irrep, B.Internal l) :
    S.encLQ x = (S.encIrrep x.1, S.encInternal x.1 x.2) := by
  rfl

/-- Evaluation of `S.matrix` at an encoded basis label. -/
theorem SymmetryTransformOperator.matrix_encAll {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B)
    (x : Σ l : B.Irrep, B.Internal l × B.Mult l) (v : V) :
    S.matrix (S.encAll x) v = star ((B.basis x).ofLp v) := by
  rw [S.matrix_apply, Finset.sum_eq_single x]
  · rw [S.encAll_apply]; simp
  · intro y _ hy
    have hne : S.encAll x ≠ S.encAll y := fun h => hy (S.encAll.injective h).symm
    change (if S.encAll x = S.encAll y then star ((B.basis y).ofLp v) else 0) = 0
    simp [hne]
  · intro hx; exact (hx (Finset.mem_univ _)).elim

/-- `S.matrix` vanishes outside the image of `S.encAll`. -/
theorem SymmetryTransformOperator.matrix_eq_zero_of_not_mem {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B)
    (r : S.LQReg × S.PReg) (hr : ∀ x, r ≠ S.encAll x) (v : V) :
    S.matrix r v = 0 := by
  rw [S.matrix_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  change (if r = S.encAll y then star ((B.basis y).ofLp v) else 0) = 0
  simp [hr y]

/-- `S.matrix` is an isometry: `V_{STO}ᴴ V_{STO} = 1` (Eq. (108)). -/
theorem SymmetryTransformOperator.matrix_isometry {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) :
    S.matrixᴴ * S.matrix = 1 := by
  ext v w
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ r : S.LQReg × S.PReg, S.matrixᴴ v r * S.matrix r w) =
        ∑ x : Σ l : B.Irrep, B.Internal l × B.Mult l,
          (B.basis x).ofLp v * star ((B.basis x).ofLp w) := by
    let img : Finset (S.LQReg × S.PReg) := Finset.univ.image S.encAll
    have hzero : ∀ r : S.LQReg × S.PReg, r ∉ img → S.matrixᴴ v r * S.matrix r w = 0 := by
      intro r hr
      have hne : ∀ x, r ≠ S.encAll x := by
        intro x hx; exact hr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx.symm⟩)
      rw [S.matrix_eq_zero_of_not_mem r hne w, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ img) (fun r _ hr => hzero r hr)]
    rw [Finset.sum_image (fun x _ y _ h => S.encAll.injective h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_apply, S.matrix_encAll, S.matrix_encAll, star_star]
  rw [hsum]
  let ev : EuclideanSpace ℂ V := EuclideanSpace.single v (1 : ℂ)
  let ew : EuclideanSpace ℂ V := EuclideanSpace.single w (1 : ℂ)
  have hev : ∀ x, ⟪ev, B.basis x⟫_ℂ = (B.basis x).ofLp v := fun x => by
    simp [ev, EuclideanSpace.inner_single_left]
  have hew : ∀ x, ⟪B.basis x, ew⟫_ℂ = star ((B.basis x).ofLp w) := fun x => by
    simp [ew, EuclideanSpace.inner_single_right]
  have hrepr : ew = ∑ x, ⟪B.basis x, ew⟫_ℂ • B.basis x := (B.basis.sum_repr' ew).symm
  have hinner : ⟪ev, ew⟫_ℂ = ∑ x, (B.basis x).ofLp v * star ((B.basis x).ofLp w) := by
    conv_lhs => rw [hrepr]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_smul_right, hev, hew, mul_comm]
  rw [← hinner]
  simp only [ev, ew, EuclideanSpace.inner_single_left]
  by_cases h : v = w
  · subst h; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, h]

/-- The reduced state `ρ̃ = Tr_p(V_{STO} ρ V_{STO}ᴴ)` of any density matrix is a density matrix. -/
theorem SymmetryTransformOperator.reducedState_isDensityMatrix
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} {B : BlockDiagBasis X}
    (S : SymmetryTransformOperator B) {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (S.reducedState ρ) := by
  rw [S.reducedState_eq]
  exact (hρ.conj_isometry S.matrix_isometry).partialTraceRight

/-- Entry formula for `S.projectedOp A` at encoded coordinates. -/
theorem SymmetryTransformOperator.projectedOp_encLQ {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (A : X)
    (l l' : B.Irrep) (q : B.Internal l) (q' : B.Internal l') :
    S.projectedOp A (S.encLQ ⟨l, q⟩) (S.encLQ ⟨l', q'⟩) =
      if h : l = l' then B.block A l q (h ▸ q') else 0 := by
  rw [S.projectedOp_apply, S.encLQ_apply, S.encLQ_apply]
  by_cases h : l = l'
  · subst h
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single q']
        · simp
        · intro q₂ _ hq₂
          have hne : S.encInternal l q' ≠ S.encInternal l q₂ :=
            fun heq => hq₂ ((S.encInternal l).injective heq).symm
          simp [hne]
        · intro hq'; exact (hq' (Finset.mem_univ _)).elim
      · intro q₁ _ hq₁
        refine Finset.sum_eq_zero fun q₂ _ => ?_
        have hne : S.encInternal l q ≠ S.encInternal l q₁ :=
          fun heq => hq₁ ((S.encInternal l).injective heq).symm
        simp [hne]
      · intro hq; exact (hq (Finset.mem_univ _)).elim
    · intro l₁ _ hl₁
      refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
      have hne : S.encIrrep l ≠ S.encIrrep l₁ := fun heq => hl₁ (S.encIrrep.injective heq).symm
      simp [hne]
    · intro hl; exact (hl (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun q₁ _ =>
      Finset.sum_eq_zero fun q₂ _ => ?_
    have hnot : ¬((S.encIrrep l, S.encInternal l q) = (S.encIrrep l₁, S.encInternal l₁ q₁) ∧
        (S.encIrrep l', S.encInternal l' q') = (S.encIrrep l₁, S.encInternal l₁ q₂)) := by
      rintro ⟨h1, h2⟩
      have hl1 : l = l₁ := S.encIrrep.injective (congrArg Prod.fst h1)
      have hl2 : l' = l₁ := S.encIrrep.injective (congrArg Prod.fst h2)
      exact h (hl1.trans hl2.symm)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-- `S.projectedOp A` vanishes when its row index is outside `range S.encLQ`. -/
theorem SymmetryTransformOperator.projectedOp_eq_zero_of_not_mem_left
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} {B : BlockDiagBasis X}
    (S : SymmetryTransformOperator B) (A : X)
    (r r' : S.LQReg) (hr : ∀ x, r ≠ S.encLQ x) :
    S.projectedOp A r r' = 0 := by
  rw [S.projectedOp_apply]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun q _ =>
    Finset.sum_eq_zero fun q' _ => ?_
  have hne : r ≠ (S.encIrrep l, S.encInternal l q) := hr ⟨l, q⟩
  simp [hne]

/-- `S.projectedOp A` vanishes when its column index is outside `range S.encLQ`. -/
theorem SymmetryTransformOperator.projectedOp_eq_zero_of_not_mem_right
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} {B : BlockDiagBasis X}
    (S : SymmetryTransformOperator B) (A : X)
    (r r' : S.LQReg) (hr' : ∀ x, r' ≠ S.encLQ x) :
    S.projectedOp A r r' = 0 := by
  rw [S.projectedOp_apply]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun q _ =>
    Finset.sum_eq_zero fun q' _ => ?_
  have hne : r' ≠ (S.encIrrep l, S.encInternal l q') := hr' ⟨l, q'⟩
  simp [hne]

/-- `S.projectedOp` preserves multiplication. -/
theorem SymmetryTransformOperator.projectedOp_mul {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (A₁ A₂ : X) :
    S.projectedOp (A₁ * A₂) = S.projectedOp A₁ * S.projectedOp A₂ := by
  ext r r'
  by_cases hr : ∃ x, r = S.encLQ x
  · rcases hr with ⟨⟨l, q⟩, rfl⟩
    by_cases hr' : ∃ y, r' = S.encLQ y
    · rcases hr' with ⟨⟨l', q'⟩, rfl⟩
      rw [Matrix.mul_apply, S.projectedOp_encLQ]
      let img : Finset S.LQReg := (Finset.univ : Finset (Σ l : B.Irrep, B.Internal l)).image S.encLQ
      have hzero : ∀ s : S.LQReg, s ∉ img →
          S.projectedOp A₁ (S.encLQ ⟨l, q⟩) s * S.projectedOp A₂ s (S.encLQ ⟨l', q'⟩) = 0 := by
        intro s hs
        have hne : ∀ z, s ≠ S.encLQ z := fun z hz =>
          hs (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz.symm⟩)
        rw [S.projectedOp_eq_zero_of_not_mem_right A₁ _ s hne, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ img) (fun s _ hs => hzero s hs)]
      rw [Finset.sum_image (fun x _ y _ h => S.encLQ.injective h), Fintype.sum_sigma]
      by_cases hl : l = l'
      · subst hl
        simp only [↓reduceDIte, B.block_mul, Matrix.mul_apply]
        rw [Finset.sum_eq_single l]
        · refine Finset.sum_congr rfl fun q'' _ => ?_
          rw [S.projectedOp_encLQ, S.projectedOp_encLQ]; simp
        · intro l₁ _ hl₁
          refine Finset.sum_eq_zero fun q'' _ => ?_
          rw [S.projectedOp_encLQ]; simp [Ne.symm hl₁]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hl, ↓reduceDIte]
        exact (Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun q'' _ => by
          rw [S.projectedOp_encLQ, S.projectedOp_encLQ]
          by_cases h1 : l = l₁
          · subst h1; simp [hl]
          · simp [h1]).symm
    · push Not at hr'
      rw [S.projectedOp_eq_zero_of_not_mem_right _ _ r' hr', Matrix.mul_apply]
      exact (Finset.sum_eq_zero fun s _ => by
        rw [S.projectedOp_eq_zero_of_not_mem_right A₂ s r' hr', mul_zero]).symm
  · push Not at hr
    rw [S.projectedOp_eq_zero_of_not_mem_left _ r _ hr, Matrix.mul_apply]
    exact (Finset.sum_eq_zero fun s _ => by
      rw [S.projectedOp_eq_zero_of_not_mem_left A₁ r s hr, zero_mul]).symm

/-- `S.projectedOp` preserves conjugate transpose. -/
theorem SymmetryTransformOperator.projectedOp_conjTranspose {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (A : X) :
    (S.projectedOp A)ᴴ = S.projectedOp (star A) := by
  ext r r'
  rw [Matrix.conjTranspose_apply]
  by_cases hr : ∃ x, r = S.encLQ x
  · rcases hr with ⟨⟨l, q⟩, rfl⟩
    by_cases hr' : ∃ y, r' = S.encLQ y
    · rcases hr' with ⟨⟨l', q'⟩, rfl⟩
      rw [S.projectedOp_encLQ, S.projectedOp_encLQ]
      by_cases hl : l = l'
      · subst hl
        simp only [↓reduceDIte]
        exact (congrFun (congrFun (B.block_conjTranspose A l) q) q').symm
      · simp [hl, Ne.symm hl]
    · push Not at hr'
      rw [S.projectedOp_eq_zero_of_not_mem_left A r' _ hr',
        S.projectedOp_eq_zero_of_not_mem_right _ _ r' hr', star_zero]
  · push Not at hr
    rw [S.projectedOp_eq_zero_of_not_mem_right A _ r hr,
      S.projectedOp_eq_zero_of_not_mem_left _ r _ hr, star_zero]

/-- `S.heisenbergOp O U` equals `S.projectedOp (star U * O * U)`. -/
theorem SymmetryTransformOperator.heisenbergOp_eq_projectedOp {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (O U : X) :
    S.heisenbergOp O U = S.projectedOp (star U * O * U) := by
  rw [S.heisenbergOp_eq, S.projectedOp_conjTranspose, ← S.projectedOp_mul, ← S.projectedOp_mul]

/-- `S.heisenbergOp O U` is Hermitian whenever `O` is Hermitian. -/
theorem SymmetryTransformOperator.heisenbergOp_isHermitian {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) {O U : X}
    (hO : (O : Matrix V V ℂ).IsHermitian) :
    (S.heisenbergOp O U).IsHermitian := by
  rw [Matrix.IsHermitian, S.heisenbergOp_eq_projectedOp, S.projectedOp_conjTranspose]
  congr 1
  apply Subtype.ext
  change ((U : Matrix V V ℂ)ᴴ * (O : Matrix V V ℂ) * (U : Matrix V V ℂ))ᴴ =
    (U : Matrix V V ℂ)ᴴ * (O : Matrix V V ℂ) * (U : Matrix V V ℂ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hO.eq, Matrix.mul_assoc]

/-- Intertwining property of `V_{STO}`: `(Ã_{p_0} ⊗ I_p) V_{STO} = V_{STO} A` for all `A ∈ X`. -/
theorem SymmetryTransformOperator.projectedOp_kronecker_mul_matrix
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} {B : BlockDiagBasis X}
    (S : SymmetryTransformOperator B) (A : X) :
    (S.projectedOp A ⊗ₖ (1 : Matrix S.PReg S.PReg ℂ)) * S.matrix =
      S.matrix * (A : Matrix V V ℂ) := by
  ext ⟨r_lq, r_p⟩ v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hLHS :
      (∑ s : S.LQReg × S.PReg,
          (S.projectedOp A ⊗ₖ (1 : Matrix S.PReg S.PReg ℂ)) (r_lq, r_p) s * S.matrix s v) =
        ∑ s_lq : S.LQReg, S.projectedOp A r_lq s_lq * S.matrix (s_lq, r_p) v := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s_lq _ => ?_
    rw [Finset.sum_eq_single r_p]
    · simp [Matrix.kroneckerMap_apply]
    · intro s_p _ hs_p
      simp [Matrix.kroneckerMap_apply, Ne.symm hs_p]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS]
  by_cases hr : ∃ x, (r_lq, r_p) = S.encAll x
  · rcases hr with ⟨⟨l, q, p⟩, hx⟩
    have hlq : r_lq = S.encLQ ⟨l, q⟩ := congrArg Prod.fst hx
    have hp : r_p = S.encMult l p := congrArg Prod.snd hx
    subst hlq; subst hp
    have hRHS :
        (∑ w : V, S.matrix (S.encAll ⟨l, q, p⟩) w * (A : Matrix V V ℂ) w v) =
          ∑ q' : B.Internal l,
            B.block A l q q' * star ((B.basis ⟨l, q', p⟩).ofLp v) := by
      let ev : EuclideanSpace ℂ V := EuclideanSpace.single v (1 : ℂ)
      have h1 :
          (∑ w : V, S.matrix (S.encAll ⟨l, q, p⟩) w * (A : Matrix V V ℂ) w v) =
            ⟪B.basis ⟨l, q, p⟩, (A : Matrix V V ℂ).toEuclideanLin ev⟫_ℂ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [S.matrix_encAll]
        have hAv : ((A : Matrix V V ℂ).toEuclideanLin ev).ofLp w = (A : Matrix V V ℂ) w v := by
          change ((A : Matrix V V ℂ) *ᵥ ev.ofLp) w = (A : Matrix V V ℂ) w v
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v]
          · simp [ev, EuclideanSpace.single]
          · intro u _ hu; simp [ev, EuclideanSpace.single, hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hAv, RCLike.inner_apply, ← Complex.star_def, mul_comm]
      rw [h1]
      have hrepr : ev = ∑ x, ⟪B.basis x, ev⟫_ℂ • B.basis x := (B.basis.sum_repr' ev).symm
      conv_lhs => rw [hrepr]
      rw [map_sum, inner_sum, Fintype.sum_sigma, Finset.sum_eq_single l]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [Finset.sum_eq_single p]
        · rw [map_smul, inner_smul_right, B.matrix_elem]
          simp only [↓reduceDIte, ↓reduceIte, ev, EuclideanSpace.inner_single_right,
            one_mul, ← Complex.star_def, mul_comm]
        · intro p' _ hp'
          rw [map_smul, inner_smul_right, B.matrix_elem]
          simp [Ne.symm hp']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro l' _ hl'
        refine Finset.sum_eq_zero fun qp _ => ?_
        rw [map_smul, inner_smul_right, B.matrix_elem]
        simp [Ne.symm hl']
      · intro h; exact (h (Finset.mem_univ _)).elim
    change (∑ s_lq : S.LQReg,
        S.projectedOp A (S.encLQ ⟨l, q⟩) s_lq * S.matrix (s_lq, S.encMult l p) v) =
      ∑ w : V, S.matrix (S.encAll ⟨l, q, p⟩) w * (A : Matrix V V ℂ) w v
    rw [hRHS]
    let img : Finset S.LQReg := (Finset.univ : Finset (Σ l : B.Irrep, B.Internal l)).image S.encLQ
    have hzero : ∀ s_lq : S.LQReg, s_lq ∉ img →
        S.projectedOp A (S.encLQ ⟨l, q⟩) s_lq * S.matrix (s_lq, S.encMult l p) v = 0 := by
      intro s_lq hs
      have hne : ∀ z, s_lq ≠ S.encLQ z := fun z hz =>
        hs (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz.symm⟩)
      rw [S.projectedOp_eq_zero_of_not_mem_right A _ s_lq hne, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ img) (fun s _ hs => hzero s hs)]
    rw [Finset.sum_image (fun x _ y _ h => S.encLQ.injective h), Fintype.sum_sigma]
    rw [Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun q' _ => ?_
      rw [S.projectedOp_encLQ]
      simp only [↓reduceDIte]
      have henc : (S.encLQ ⟨l, q'⟩, S.encMult l p) = S.encAll ⟨l, q', p⟩ := rfl
      rw [henc, S.matrix_encAll]
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [S.projectedOp_encLQ]; simp [Ne.symm hl']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · push Not at hr
    have hRHS : (∑ w : V, S.matrix (r_lq, r_p) w * (A : Matrix V V ℂ) w v) = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [S.matrix_eq_zero_of_not_mem _ hr w, zero_mul]
    rw [hRHS]
    refine Finset.sum_eq_zero fun s_lq _ => ?_
    by_cases h1 : ∃ x, r_lq = S.encLQ x
    · rcases h1 with ⟨⟨l, q⟩, rfl⟩
      by_cases h2 : ∃ y, s_lq = S.encLQ y
      · rcases h2 with ⟨⟨l', q'⟩, rfl⟩
        rw [S.projectedOp_encLQ]
        by_cases hl : l = l'
        · subst hl
          simp only [↓reduceDIte]
          have hnot : ∀ x, (S.encLQ ⟨l, q'⟩, r_p) ≠ S.encAll x := by
            rintro ⟨l₂, q₂, p₂⟩ heq
            have hl₂ : l = l₂ := S.encIrrep.injective (congrArg (fun z => z.1.1) heq)
            subst hl₂
            have hp₂ : r_p = S.encMult l p₂ := congrArg Prod.snd heq
            exact hr ⟨l, q, p₂⟩ (Prod.ext rfl hp₂)
          rw [S.matrix_eq_zero_of_not_mem _ hnot v, mul_zero]
        · simp [hl]
      · push Not at h2
        rw [S.projectedOp_eq_zero_of_not_mem_right A _ s_lq h2, zero_mul]
    · push Not at h1
      rw [S.projectedOp_eq_zero_of_not_mem_left A r_lq s_lq h1, zero_mul]

/-- **Equations (201)–(207) of `main.tex`**: Exact trace reduction of equivariant dynamics to the
`(λ, q)` register via `V_{STO}`:
`ℓ(ρ) = Tr(O U ρ Uᴴ) = Tr(M_{p_0} ρ̃)`. -/
theorem equivariantExpectation_eq_heisenberg_trace {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (O U : X) (ρ : Matrix V V ℂ) :
    equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ =
      (S.heisenbergOp O U * S.reducedState ρ).trace := by
  rw [equivariantExpectation_eq, S.reducedState_eq, ← trace_kronecker_one_mul,
    S.heisenbergOp_eq_projectedOp]
  have h1 :
      ((O : Matrix V V ℂ) * (U : Matrix V V ℂ) * ρ * (U : Matrix V V ℂ)ᴴ).trace =
        (((star U * O * U : X) : Matrix V V ℂ) * ρ).trace := by
    rw [Matrix.trace_mul_comm]
    congr 1
    change (U : Matrix V V ℂ)ᴴ * ((O : Matrix V V ℂ) * (U : Matrix V V ℂ) * ρ) =
      (U : Matrix V V ℂ)ᴴ * (O : Matrix V V ℂ) * (U : Matrix V V ℂ) * ρ
    simp only [Matrix.mul_assoc]
  rw [h1]
  have h2 :
      (((star U * O * U : X) : Matrix V V ℂ) * ρ).trace =
        (S.matrix * ((star U * O * U : X) : Matrix V V ℂ) * ρ * S.matrixᴴ).trace := by
    calc
      (((star U * O * U : X) : Matrix V V ℂ) * ρ).trace
          = ((S.matrixᴴ * S.matrix) * (((star U * O * U : X) : Matrix V V ℂ) * ρ)).trace := by
            rw [S.matrix_isometry, Matrix.one_mul]
      _ = (S.matrix * (((star U * O * U : X) : Matrix V V ℂ) * ρ) * S.matrixᴴ).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (S.matrix * ((star U * O * U : X) : Matrix V V ℂ) * ρ * S.matrixᴴ).trace := by
            simp only [Matrix.mul_assoc]
  rw [h2, ← S.projectedOp_kronecker_mul_matrix (star U * O * U)]
  congr 1
  simp only [Matrix.mul_assoc]

omit [DecidableEq V] in
/-- The expectation `Tr(O U ρ Uᴴ)` is real when `O` is Hermitian and `ρ` is positive
semidefinite. -/
theorem equivariantExpectation_im_eq_zero {O U ρ : Matrix V V ℂ}
    (hO : O.IsHermitian) (hρ : ρ.PosSemidef) :
    (equivariantExpectation O U ρ).im = 0 := by
  rw [equivariantExpectation_eq]
  have hconj : star (O * U * ρ * Uᴴ).trace = (O * U * ρ * Uᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hO.eq, hρ.isHermitian.eq]
    calc
      (U * (ρ * (Uᴴ * O))).trace = ((U * ρ * Uᴴ) * O).trace := by simp only [Matrix.mul_assoc]
      _ = (O * (U * ρ * Uᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (O * U * ρ * Uᴴ).trace := by simp only [Matrix.mul_assoc]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Operator-norm bound: `‖S.heisenbergOp O U‖ ≤ ‖(O : Matrix V V ℂ)‖` whenever `U ∈ X` is
unitary. -/
theorem SymmetryTransformOperator.opNorm_heisenbergOp_le {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) {O U : X}
    (hU : (U : Matrix V V ℂ) ∈ Matrix.unitaryGroup V ℂ) :
    ‖S.heisenbergOp O U‖ ≤ ‖(O : Matrix V V ℂ)‖ := by
  refine l2_opNorm_le_of_bound _ (norm_nonneg _) fun v => ?_
  let A : X := star U * O * U
  rw [S.heisenbergOp_eq_projectedOp]
  have hnorm_sq : ‖(S.projectedOp A).toEuclideanLin v‖ ^ 2 ≤
      ‖(O : Matrix V V ℂ)‖ ^ 2 * ‖v‖ ^ 2 := by
    let img : Finset S.LQReg := (Finset.univ : Finset (Σ l : B.Irrep, B.Internal l)).image S.encLQ
    have hvanish : ∀ r : S.LQReg, r ∉ img →
        ((S.projectedOp A).toEuclideanLin v).ofLp r = 0 := by
      intro r hr
      have hne : ∀ x, r ≠ S.encLQ x := fun x hx =>
        hr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx.symm⟩)
      change ((S.projectedOp A) *ᵥ v.ofLp) r = 0
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun s _ => by
        rw [S.projectedOp_eq_zero_of_not_mem_left A r s hne, zero_mul]
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ img) (fun r _ hr => by simp [hvanish r hr])]
    rw [Finset.sum_image (fun x _ y _ h => S.encLQ.injective h), Fintype.sum_sigma]
    have hsec : ∀ l : B.Irrep,
        (∑ q : B.Internal l, ‖((S.projectedOp A).toEuclideanLin v).ofLp (S.encLQ ⟨l, q⟩)‖ ^ 2) ≤
          ‖(O : Matrix V V ℂ)‖ ^ 2 *
            ∑ q : B.Internal l, ‖v.ofLp (S.encLQ ⟨l, q⟩)‖ ^ 2 := by
      intro l
      let p₀ : B.Mult l := Classical.arbitrary (B.Mult l)
      let vl : EuclideanSpace ℂ (B.Internal l) :=
        WithLp.toLp 2 (fun q => v.ofLp (S.encLQ ⟨l, q⟩))
      have hcoord : ∀ q : B.Internal l,
          ((S.projectedOp A).toEuclideanLin v).ofLp (S.encLQ ⟨l, q⟩) =
            ((B.block A l).toEuclideanLin vl).ofLp q := by
        intro q
        change ((S.projectedOp A) *ᵥ v.ofLp) (S.encLQ ⟨l, q⟩) = ((B.block A l) *ᵥ vl.ofLp) q
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        have hz2 : ∀ s : S.LQReg, s ∉ img →
            S.projectedOp A (S.encLQ ⟨l, q⟩) s * v.ofLp s = 0 := by
          intro s hs
          have hne : ∀ z, s ≠ S.encLQ z := fun z hz =>
            hs (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz.symm⟩)
          rw [S.projectedOp_eq_zero_of_not_mem_right A _ s hne, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ img) (fun s _ hs => hz2 s hs)]
        rw [Finset.sum_image (fun x _ y _ h => S.encLQ.injective h), Fintype.sum_sigma]
        rw [Finset.sum_eq_single l]
        · refine Finset.sum_congr rfl fun q' _ => ?_
          rw [S.projectedOp_encLQ]; simp [vl]
        · intro l' _ hl'
          refine Finset.sum_eq_zero fun q' _ => ?_
          rw [S.projectedOp_encLQ]; simp [Ne.symm hl']
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hcoord]
      rw [← EuclideanSpace.norm_sq_eq]
      have hvl_sq : (∑ q : B.Internal l, ‖v.ofLp (S.encLQ ⟨l, q⟩)‖ ^ 2) = ‖vl‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hvl_sq]
      have hblockA : B.block A l = (B.block U l)ᴴ * B.block O l * B.block U l := by
        simp only [A, B.block_mul, B.block_conjTranspose]
      have hUl : B.block U l ∈ Matrix.unitaryGroup (B.Internal l) ℂ :=
        B.block_mem_unitaryGroup hU l
      have hnorm_unit : ∀ (W : Matrix (B.Internal l) (B.Internal l) ℂ)
          (_ : W ∈ Matrix.unitaryGroup (B.Internal l) ℂ) (w : EuclideanSpace ℂ (B.Internal l)),
          ‖W.toEuclideanLin w‖ = ‖w‖ := by
        intro W hW w
        have hW1 : Wᴴ * W = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
        have hinner : ⟪W.toEuclideanLin w, W.toEuclideanLin w⟫_ℂ = ⟪w, w⟫_ℂ := by
          have hadj : ⟪W.toEuclideanLin w, W.toEuclideanLin w⟫_ℂ =
              ⟪w, (Wᴴ * W).toEuclideanLin w⟫_ℂ := by
            rw [toEuclideanLin_mul_apply]
            exact (inner_toEuclideanLin_conjTranspose W w _).symm
          rw [hadj, hW1, toEuclideanLin_one_apply]
        have hre := congrArg Complex.re hinner
        simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re] at hre
        nlinarith [norm_nonneg (W.toEuclideanLin w), norm_nonneg w]
      have hUlH : (B.block U l)ᴴ ∈ Matrix.unitaryGroup (B.Internal l) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUl
      have hle : ‖(B.block A l).toEuclideanLin vl‖ ≤ ‖(O : Matrix V V ℂ)‖ * ‖vl‖ := by
        rw [hblockA, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hnorm_unit _ hUlH _,
          ← B.norm_embedState l p₀, ← B.toEuclideanLin_embedState]
        calc
          ‖(O : Matrix V V ℂ).toEuclideanLin
              (B.embedState l p₀ ((B.block U l).toEuclideanLin vl))‖
              ≤ ‖(O : Matrix V V ℂ)‖ *
                  ‖B.embedState l p₀ ((B.block U l).toEuclideanLin vl)‖ :=
                norm_toEuclideanLin_le _ _
          _ = ‖(O : Matrix V V ℂ)‖ * ‖vl‖ := by
                rw [B.norm_embedState, hnorm_unit _ hUl vl]
      calc
        ‖(B.block A l).toEuclideanLin vl‖ ^ 2
            ≤ (‖(O : Matrix V V ℂ)‖ * ‖vl‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖(O : Matrix V V ℂ)‖ ^ 2 * ‖vl‖ ^ 2 := by ring
    calc
      (∑ l : B.Irrep, ∑ q : B.Internal l,
          ‖((S.projectedOp A).toEuclideanLin v).ofLp (S.encLQ ⟨l, q⟩)‖ ^ 2)
          ≤ ∑ l : B.Irrep,
              ‖(O : Matrix V V ℂ)‖ ^ 2 *
                ∑ q : B.Internal l, ‖v.ofLp (S.encLQ ⟨l, q⟩)‖ ^ 2 :=
            Finset.sum_le_sum fun l _ => hsec l
      _ = ‖(O : Matrix V V ℂ)‖ ^ 2 * ∑ r ∈ img, ‖v.ofLp r‖ ^ 2 := by
            rw [← Finset.mul_sum,
              ← Fintype.sum_sigma (f := fun x : Σ l : B.Irrep, B.Internal l =>
                ‖v.ofLp (S.encLQ x)‖ ^ 2),
              Finset.sum_image (fun x _ y _ h => S.encLQ.injective h)]
      _ ≤ ‖(O : Matrix V V ℂ)‖ ^ 2 * ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have hprod : (‖(O : Matrix V V ℂ)‖ * ‖v‖) ^ 2 = ‖(O : Matrix V V ℂ)‖ ^ 2 * ‖v‖ ^ 2 := by ring
  nlinarith [norm_nonneg ((S.projectedOp A).toEuclideanLin v),
    mul_nonneg (norm_nonneg (O : Matrix V V ℂ)) (norm_nonneg v), hnorm_sq, hprod]

/-- Existence of a compact qubit-register `SymmetryTransformOperator B` with `rIrrep = ⌈log₂ n_λ⌉`
and `rInternal = ⌈log₂ n_q⌉`, satisfying `2^rIrrep ≤ 2 n_λ` and `2^rInternal ≤ 2 n_q`. -/
theorem exists_compact_sto {X : StarSubalgebra ℂ (Matrix V V ℂ)} (B : BlockDiagBasis X)
    [Nonempty B.Irrep] :
    ∃ S : SymmetryTransformOperator B,
      2 ^ S.rIrrep ≤ 2 * B.numIrreps ∧ 2 ^ S.rInternal ≤ 2 * B.maxIrrepDim := by
  have hpow_le : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m ≤ 2 * m := by
    intro m hm
    refine ⟨(Nat.clog_le_iff_le_pow (by norm_num)).mp le_rfl, ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | hgt
    · simp
    · have hpos : 0 < Nat.clog 2 m := by
        by_contra h0
        have h0' : Nat.clog 2 m = 0 := by omega
        have hle := (Nat.clog_le_iff_le_pow (by norm_num)).mp (le_of_eq h0')
        omega
      have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
        by_contra hge
        push Not at hge
        have hc := Nat.clog_le_of_le_pow hge
        omega
      have hmul : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega
  let rI := Nat.clog 2 B.numIrreps
  let rQ := Nat.clog 2 B.maxIrrepDim
  let rP := Nat.clog 2 (Finset.univ.sup fun l : B.Irrep => Fintype.card (B.Mult l))
  have hI_pos : 1 ≤ B.numIrreps := by
    rw [B.numIrreps_eq]; exact Fintype.card_pos_iff.mpr inferInstance
  have hQ_pos : 1 ≤ B.maxIrrepDim := by
    obtain ⟨l₀⟩ := ‹Nonempty B.Irrep›
    exact (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (B.nonemptyInternal l₀))).trans
      (B.card_internal_le_maxIrrepDim l₀)
  have hP_pos : 1 ≤ Finset.univ.sup fun l : B.Irrep => Fintype.card (B.Mult l) := by
    obtain ⟨l₀⟩ := ‹Nonempty B.Irrep›
    exact (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (B.nonemptyMult l₀))).trans
      (Finset.le_sup (f := fun l : B.Irrep => Fintype.card (B.Mult l)) (Finset.mem_univ l₀))
  have hI := hpow_le _ hI_pos
  have hQ := hpow_le _ hQ_pos
  have hP := hpow_le _ hP_pos
  have hcard_bool : ∀ k : ℕ, Fintype.card (Fin k → Bool) = 2 ^ k := fun k => by simp
  have eI : Nonempty (B.Irrep ↪ (Fin rI → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by rw [hcard_bool, ← B.numIrreps_eq]; exact hI.1)
  have eQ : ∀ l : B.Irrep, Nonempty (B.Internal l ↪ (Fin rQ → Bool)) := fun l =>
    Function.Embedding.nonempty_of_card_le
      (by rw [hcard_bool]; exact (B.card_internal_le_maxIrrepDim l).trans hQ.1)
  have eP : ∀ l : B.Irrep, Nonempty (B.Mult l ↪ (Fin rP → Bool)) := fun l =>
    Function.Embedding.nonempty_of_card_le
      (by
        rw [hcard_bool]
        exact (Finset.le_sup (f := fun l : B.Irrep => Fintype.card (B.Mult l))
          (Finset.mem_univ l)).trans hP.1)
  exact ⟨⟨rI, rQ, rP, Classical.choice eI, fun l => Classical.choice (eQ l),
    fun l => Classical.choice (eP l)⟩, hI.2, hQ.2⟩

/-- Approximate symmetry transform stability (`main.tex:258`): if an approximate isometry
`V_approx` satisfies `‖V_approx - S.matrix‖ ≤ η` (with `V_approxᴴ V_approx = 1`), then the
reduced-state trace differs from `equivariantExpectation O U ρ` by at most `2 * η * ‖O‖`. -/
theorem approx_sto_expectation_error {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B)
    {O U : X} (hU : (U : Matrix V V ℂ) ∈ Matrix.unitaryGroup V ℂ)
    {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ)
    {V_approx : Matrix (S.LQReg × S.PReg) V ℂ} (hVa : V_approxᴴ * V_approx = 1)
    {η : ℝ} (hη : ‖V_approx - S.matrix‖ ≤ η) :
    ‖(S.heisenbergOp O U * partialTraceRight (V_approx * ρ * V_approxᴴ)).trace -
        equivariantExpectation (O : Matrix V V ℂ) (U : Matrix V V ℂ) ρ‖ ≤
      2 * η * ‖(O : Matrix V V ℂ)‖ := by
  rw [equivariantExpectation_eq_heisenberg_trace S O U ρ, S.reducedState_eq,
    ← trace_kronecker_one_mul, ← trace_kronecker_one_mul]
  let Mbig : Matrix (S.LQReg × S.PReg) (S.LQReg × S.PReg) ℂ :=
    S.heisenbergOp O U ⊗ₖ (1 : Matrix S.PReg S.PReg ℂ)
  have hMbig_norm : ‖Mbig‖ ≤ ‖(O : Matrix V V ℂ)‖ := by
    refine l2_opNorm_le_of_bound _ (norm_nonneg _) fun w => ?_
    have hsq : ‖Mbig.toEuclideanLin w‖ ^ 2 ≤ ‖S.heisenbergOp O U‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      have hcol : ∀ p : S.PReg,
          (∑ lq : S.LQReg, ‖(Mbig.toEuclideanLin w).ofLp (lq, p)‖ ^ 2) ≤
            ‖S.heisenbergOp O U‖ ^ 2 * ∑ lq : S.LQReg, ‖w.ofLp (lq, p)‖ ^ 2 := by
        intro p
        let wp : EuclideanSpace ℂ S.LQReg := WithLp.toLp 2 (fun lq => w.ofLp (lq, p))
        have hc : ∀ lq : S.LQReg,
            (Mbig.toEuclideanLin w).ofLp (lq, p) =
              ((S.heisenbergOp O U).toEuclideanLin wp).ofLp lq := by
          intro lq
          change (Mbig *ᵥ w.ofLp) (lq, p) = (S.heisenbergOp O U *ᵥ wp.ofLp) lq
          rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun lq' _ => ?_
          rw [Finset.sum_eq_single p]
          · simp [Mbig, wp, Matrix.kroneckerMap_apply]
          · intro p' _ hp'; simp [Mbig, Matrix.kroneckerMap_apply, Ne.symm hp']
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hc]
        rw [← EuclideanSpace.norm_sq_eq]
        have hwp : (∑ lq : S.LQReg, ‖w.ofLp (lq, p)‖ ^ 2) = ‖wp‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
        rw [hwp]
        have hle := norm_toEuclideanLin_le (S.heisenbergOp O U) wp
        calc
          ‖(S.heisenbergOp O U).toEuclideanLin wp‖ ^ 2
              ≤ (‖S.heisenbergOp O U‖ * ‖wp‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = ‖S.heisenbergOp O U‖ ^ 2 * ‖wp‖ ^ 2 := by ring
      calc
        (∑ p : S.PReg, ∑ lq : S.LQReg, ‖(Mbig.toEuclideanLin w).ofLp (lq, p)‖ ^ 2)
            ≤ ∑ p : S.PReg, ‖S.heisenbergOp O U‖ ^ 2 * ∑ lq : S.LQReg, ‖w.ofLp (lq, p)‖ ^ 2 :=
              Finset.sum_le_sum fun p _ => hcol p
        _ = ‖S.heisenbergOp O U‖ ^ 2 * ‖w‖ ^ 2 := by
              rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    have hO := S.opNorm_heisenbergOp_le (O := O) hU
    have hsq2 : ‖Mbig.toEuclideanLin w‖ ^ 2 ≤ (‖(O : Matrix V V ℂ)‖ * ‖w‖) ^ 2 := by
      calc
        ‖Mbig.toEuclideanLin w‖ ^ 2 ≤ ‖S.heisenbergOp O U‖ ^ 2 * ‖w‖ ^ 2 := hsq
        _ ≤ ‖(O : Matrix V V ℂ)‖ ^ 2 * ‖w‖ ^ 2 := by gcongr
        _ = (‖(O : Matrix V V ℂ)‖ * ‖w‖) ^ 2 := by ring
    nlinarith [norm_nonneg (Mbig.toEuclideanLin w),
      mul_nonneg (norm_nonneg (O : Matrix V V ℂ)) (norm_nonneg w)]
  have hisom_norm : ∀ (W : Matrix (S.LQReg × S.PReg) V ℂ), Wᴴ * W = 1 →
      ∀ v : EuclideanSpace ℂ V, ‖W.toEuclideanLin v‖ = ‖v‖ := by
    intro W hW v
    have hinner : ⟪W.toEuclideanLin v, W.toEuclideanLin v⟫_ℂ = ⟪v, v⟫_ℂ := by
      have hadj : ⟪W.toEuclideanLin v, W.toEuclideanLin v⟫_ℂ =
          ⟪v, (Wᴴ * W).toEuclideanLin v⟫_ℂ := by
        rw [toEuclideanLin_mul_apply]
        exact (inner_toEuclideanLin_conjTranspose W v _).symm
      rw [hadj, hW, toEuclideanLin_one_apply]
    have hre := congrArg Complex.re hinner
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    nlinarith [norm_nonneg (W.toEuclideanLin v), norm_nonneg v]
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  let b := hH.eigenvectorBasis
  have hdiff :
      (Mbig * (V_approx * ρ * V_approxᴴ)).trace - (Mbig * (S.matrix * ρ * S.matrixᴴ)).trace =
        ((V_approxᴴ * Mbig * V_approx - S.matrixᴴ * Mbig * S.matrix) * ρ).trace := by
    have h1 : (Mbig * (V_approx * ρ * V_approxᴴ)).trace =
        ((V_approxᴴ * Mbig * V_approx) * ρ).trace := by
      calc
        (Mbig * (V_approx * ρ * V_approxᴴ)).trace
            = (V_approxᴴ * (Mbig * V_approx * ρ)).trace := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((V_approxᴴ * Mbig * V_approx) * ρ).trace := by simp only [Matrix.mul_assoc]
    have h2 : (Mbig * (S.matrix * ρ * S.matrixᴴ)).trace =
        ((S.matrixᴴ * Mbig * S.matrix) * ρ).trace := by
      calc
        (Mbig * (S.matrix * ρ * S.matrixᴴ)).trace
            = (S.matrixᴴ * (Mbig * S.matrix * ρ)).trace := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((S.matrixᴴ * Mbig * S.matrix) * ρ).trace := by simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.sub_mul, Matrix.trace_sub]
  change ‖(Mbig * (V_approx * ρ * V_approxᴴ)).trace -
      (Mbig * (S.matrix * ρ * S.matrixᴴ)).trace‖ ≤ 2 * η * ‖(O : Matrix V V ℂ)‖
  rw [hdiff, trace_mul_density_eq_sum_eigenvalues hρ]
  have hev_nn : ∀ i : V, 0 ≤ hH.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg
  have hev_sum : ∑ i : V, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hterm : ∀ i : V,
      ‖⟪b i, (V_approxᴴ * Mbig * V_approx - S.matrixᴴ * Mbig * S.matrix).toEuclideanLin (b i)⟫_ℂ‖ ≤
        2 * η * ‖(O : Matrix V V ℂ)‖ := by
    intro i
    let vi := b i
    have hvi : ‖vi‖ = 1 := b.orthonormal.1 i
    have hsplit :
        ⟪vi, (V_approxᴴ * Mbig * V_approx - S.matrixᴴ * Mbig * S.matrix).toEuclideanLin vi⟫_ℂ =
          ⟪(V_approx - S.matrix).toEuclideanLin vi,
            Mbig.toEuclideanLin (V_approx.toEuclideanLin vi)⟫_ℂ +
          ⟪S.matrix.toEuclideanLin vi,
            Mbig.toEuclideanLin ((V_approx - S.matrix).toEuclideanLin vi)⟫_ℂ := by
      have h1 : ⟪vi, (V_approxᴴ * Mbig * V_approx).toEuclideanLin vi⟫_ℂ =
          ⟪V_approx.toEuclideanLin vi, Mbig.toEuclideanLin (V_approx.toEuclideanLin vi)⟫_ℂ := by
        rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
        exact inner_toEuclideanLin_conjTranspose V_approx vi _
      have h2 : ⟪vi, (S.matrixᴴ * Mbig * S.matrix).toEuclideanLin vi⟫_ℂ =
          ⟪S.matrix.toEuclideanLin vi, Mbig.toEuclideanLin (S.matrix.toEuclideanLin vi)⟫_ℂ := by
        rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
        exact inner_toEuclideanLin_conjTranspose S.matrix vi _
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, h1, h2, map_sub, LinearMap.sub_apply,
        map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    have hδ : ‖(V_approx - S.matrix).toEuclideanLin vi‖ ≤ η := by
      calc
        ‖(V_approx - S.matrix).toEuclideanLin vi‖
            ≤ ‖V_approx - S.matrix‖ * ‖vi‖ := norm_toEuclideanLin_le _ _
        _ ≤ η * 1 := by rw [hvi]; exact mul_le_mul_of_nonneg_right hη zero_le_one
        _ = η := mul_one η
    have hη_nn : 0 ≤ η := le_trans (norm_nonneg _) hη
    have hb1 : ‖⟪(V_approx - S.matrix).toEuclideanLin vi,
        Mbig.toEuclideanLin (V_approx.toEuclideanLin vi)⟫_ℂ‖ ≤
        η * ‖(O : Matrix V V ℂ)‖ := by
      calc
        ‖⟪(V_approx - S.matrix).toEuclideanLin vi,
            Mbig.toEuclideanLin (V_approx.toEuclideanLin vi)⟫_ℂ‖
            ≤ ‖(V_approx - S.matrix).toEuclideanLin vi‖ *
                ‖Mbig.toEuclideanLin (V_approx.toEuclideanLin vi)‖ := norm_inner_le_norm _ _
        _ ≤ η * (‖Mbig‖ * ‖V_approx.toEuclideanLin vi‖) := by
              gcongr; exact norm_toEuclideanLin_le _ _
        _ ≤ η * (‖(O : Matrix V V ℂ)‖ * 1) := by
              rw [hisom_norm V_approx hVa vi, hvi]; gcongr
        _ = η * ‖(O : Matrix V V ℂ)‖ := by ring
    have hb2 : ‖⟪S.matrix.toEuclideanLin vi,
        Mbig.toEuclideanLin ((V_approx - S.matrix).toEuclideanLin vi)⟫_ℂ‖ ≤
        η * ‖(O : Matrix V V ℂ)‖ := by
      calc
        ‖⟪S.matrix.toEuclideanLin vi,
            Mbig.toEuclideanLin ((V_approx - S.matrix).toEuclideanLin vi)⟫_ℂ‖
            ≤ ‖S.matrix.toEuclideanLin vi‖ *
                ‖Mbig.toEuclideanLin ((V_approx - S.matrix).toEuclideanLin vi)‖ :=
              norm_inner_le_norm _ _
        _ ≤ 1 * (‖Mbig‖ * ‖(V_approx - S.matrix).toEuclideanLin vi‖) := by
              rw [hisom_norm S.matrix S.matrix_isometry vi, hvi]
              gcongr; exact norm_toEuclideanLin_le _ _
        _ ≤ 1 * (‖(O : Matrix V V ℂ)‖ * η) := by gcongr
        _ = η * ‖(O : Matrix V V ℂ)‖ := by ring
    calc
      ‖⟪(V_approx - S.matrix).toEuclideanLin vi,
            Mbig.toEuclideanLin (V_approx.toEuclideanLin vi)⟫_ℂ +
          ⟪S.matrix.toEuclideanLin vi,
            Mbig.toEuclideanLin ((V_approx - S.matrix).toEuclideanLin vi)⟫_ℂ‖
          ≤ ‖⟪(V_approx - S.matrix).toEuclideanLin vi,
              Mbig.toEuclideanLin (V_approx.toEuclideanLin vi)⟫_ℂ‖ +
            ‖⟪S.matrix.toEuclideanLin vi,
              Mbig.toEuclideanLin ((V_approx - S.matrix).toEuclideanLin vi)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ η * ‖(O : Matrix V V ℂ)‖ + η * ‖(O : Matrix V V ℂ)‖ := add_le_add hb1 hb2
      _ = 2 * η * ‖(O : Matrix V V ℂ)‖ := by ring
  calc
    ‖∑ i : V, (hH.eigenvalues i : ℂ) *
        ⟪b i, (V_approxᴴ * Mbig * V_approx - S.matrixᴴ * Mbig * S.matrix).toEuclideanLin (b i)⟫_ℂ‖
        ≤ ∑ i : V, ‖(hH.eigenvalues i : ℂ) *
            ⟪b i, (V_approxᴴ * Mbig * V_approx -
              S.matrixᴴ * Mbig * S.matrix).toEuclideanLin (b i)⟫_ℂ‖ := norm_sum_le _ _
    _ = ∑ i : V, hH.eigenvalues i *
          ‖⟪b i, (V_approxᴴ * Mbig * V_approx -
            S.matrixᴴ * Mbig * S.matrix).toEuclideanLin (b i)⟫_ℂ‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hev_nn i)]
    _ ≤ ∑ i : V, hH.eigenvalues i * (2 * η * ‖(O : Matrix V V ℂ)‖) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hev_nn i)
    _ = (∑ i : V, hH.eigenvalues i) * (2 * η * ‖(O : Matrix V V ℂ)‖) := by rw [Finset.sum_mul]
    _ = 2 * η * ‖(O : Matrix V V ℂ)‖ := by rw [hev_sum, one_mul]

end SymmetryTransformProperties

end Papers.arxiv_2211_16998
