module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Løseth Elvetun, Bjørn Fredrik Nielsen,
   "Box constraints and weighted sparsity regularization for identifying sources in elliptic
   PDEs", arXiv:2206.06069, https://arxiv.org/abs/2206.06069. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ole Løseth Elvetun and Bjørn Fredrik Nielsen,
"Box constraints and weighted sparsity regularization for identifying sources in elliptic PDEs",
arXiv:2206.06069 (v1), https://arxiv.org/abs/2206.06069. Original paper copyright (c) 2022 Ole
Løseth Elvetun and Bjørn Fredrik Nielsen, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Normalized Cell Basis, Finite-Element Forward Matrix, and Projection Weights

Continuous-to-discrete $L^2(\Omega, \mu)$ source discretization, finite-element forward matrix
factorization, Moore–Penrose orthogonal projection $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A}$
onto $\mathcal{N}(\mathsf{A})^\perp$, diagonal column-projection weights $\mathsf{W}$,
single-source minimum-norm recovery, and Tikhonov zero-damping convergence for Ole Løseth Elvetun
and Bjørn Fredrik Nielsen, *Box constraints and weighted sparsity regularization for identifying
sources in elliptic PDEs* (`arXiv:2206.06069v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_06069.cellBasisLp`, `Papers.arxiv_2206_06069.orthonormal_cellBasisLp`:
  normalized indicator cell functions in $L^2(\Omega, \mu)$ and their $L^2$-orthonormality under
  positive finite cell measure and pairwise $\mu$-almost-everywhere disjointness.
* `Papers.arxiv_2206_06069.sourceSynthesisLp`,
  `Papers.arxiv_2206_06069.reducedSourceObjective_eq_discrete`: finite source synthesis
  $f = \sum_i x_i \phi_i$ in $L^2(\Omega, \mu)$ and exact equivalence between the reduced
  Hilbert-space objective and the discrete Euclidean weighted-$\ell^1$ objective.
* `Papers.arxiv_2206_06069.femForwardMatrix`,
  `Papers.arxiv_2206_06069.femForwardMatrix_toEuclideanLin_of_state_eq`: discretized
  finite-element forward matrix $\mathsf{A} = \mathsf{M}_\partial^{1/2}\mathsf{L}_\epsilon^{-1}
  \mathsf{M}$ eliminating $\mathsf{L}_\epsilon \mathbf{u} = \mathsf{M}\mathbf{x}$.
* `Papers.arxiv_2206_06069.pinvProj`,
  `Papers.arxiv_2206_06069.pinvProj_toEuclideanLin_eq_starProjection`: the symmetric idempotent
  matrix $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A}$ and its identification with
  `(LinearMap.ker A.toEuclideanLin)ᗮ.starProjection` onto $\mathcal{N}(\mathsf{A})^\perp$.
* `Papers.arxiv_2206_06069.colProjWeight`, `Papers.arxiv_2206_06069.colProjDiag`,
  `Papers.arxiv_2206_06069.isUnit_colProjDiag_iff`, `Papers.arxiv_2206_06069.inv_colProjDiag`:
  column projection norms $w_i = \|\mathsf{P}\mathbf{e}_i\|_2 \in [0, 1]$, diagonal weight matrix
  $\mathsf{W}$, and invertibility characterization.
* `Papers.arxiv_2206_06069.isMinNorm_pinvProj_single`,
  `Papers.arxiv_2206_06069.abs_inv_colProjDiag_pinvProj_single_le`,
  `Papers.arxiv_2206_06069.abs_inv_colProjDiag_pinvProj_single_lt_iff`,
  `Papers.arxiv_2206_06069.exists_collinear_cols_nonunique_argmax`: minimum-$\ell^2$-norm
  single-source solution $\mathbf{x}^\dagger = \mathsf{P}\mathbf{e}_j$, maximization at index $j$
  after $\mathsf{W}^{-1}$-rescaling, sharp pairwise column linear independence criterion, and a
  $1 \times 2$ collinear-column counterexample to singleton uniqueness.
* `Papers.arxiv_2206_06069.tikhonovColProj`,
  `Papers.arxiv_2206_06069.tikhonovColProj_normal_eq`,
  `Papers.arxiv_2206_06069.tendsto_tikhonovColProj_nhdsWithin_zero`,
  `Papers.arxiv_2206_06069.tendsto_norm_tikhonovColProj_nhdsWithin_zero`: unique solvability of
  $(\mathsf{A}^T \mathsf{A} + \gamma \mathsf{I})\mathbf{x}_\gamma =
  \mathsf{A}^T \mathsf{A}\mathbf{e}_i$ for $\gamma > 0$ and $\gamma \to 0^+$ convergence.

## Source correspondence

* Sections 1–2 (–, , ,
  in `arXiv:2206.06069v1`): `cellBasisLp`, `norm_cellBasisLp`, `inner_cellBasisLp_of_aeDisjoint`,
  `orthonormal_cellBasisLp`, `sourceSynthesisLp`, `inner_sourceSynthesisLp_of_orthonormal`,
  `reducedSourceObjective_eq_discrete`.
* Section 3: `femForwardMatrix`,
  `femForwardMatrix_toEuclideanLin_of_state_eq`,
  `norm_femForwardMatrix_toEuclideanLin_sub_of_state_eq`.
* Subsection 2.1 (, –, ,
  , , Tikhonov remark): `pinvProj`,
  `pinvProj_toEuclideanLin_eq_of_eq`, `toEuclideanLin_eq_iff_pinvProj_toEuclideanLin_eq`,
  `ker_pinvProj_toEuclideanLin`, `pinvProj_toEuclideanLin_eq_starProjection`, `colProjWeight`,
  `colProjDiag`, `colProjDiag_toEuclideanLin_single`, `isUnit_colProjDiag_iff`, `inv_colProjDiag`,
  `isMinNorm_pinvProj_single`, `inv_colProjDiag_pinvProj_single_self`,
  `abs_inv_colProjDiag_pinvProj_single_le`, `abs_inv_colProjDiag_pinvProj_single_lt_iff`,
  `exists_collinear_cols_nonunique_argmax`, `tikhonovColProj`, `tikhonovColProj_normal_eq`,
  `tendsto_tikhonovColProj_nhdsWithin_zero`, `tendsto_norm_tikhonovColProj_nhdsWithin_zero`.

## Formalization Notes

* **Pairwise column linear independence in  (`arXiv:2206.06069v1`,
  Subsection 2.1)**: Singleton uniqueness in $j = \mathrm{arg\,max}_i
  |[\mathsf{W}^{-1}\mathsf{A}^\dagger \mathsf{A}\mathbf{e}_j]_i|$ requires pairwise column linear
  independence of $\mathsf{A}$, an explicit hypothesis in `[Elv21, Theorem 4.2]` omitted in
   (`abs_inv_colProjDiag_pinvProj_single_le`,
  `abs_inv_colProjDiag_pinvProj_single_lt_iff`, `exists_collinear_cols_nonunique_argmax`).
-/

public section

namespace Papers.arxiv_2206_06069

open Filter Function MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace Matrix Topology

/-! ### Normalized $L^2(\Omega, \mu)$ cell basis and source synthesis -/

section CellBasis

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : Type*}
  (cell : n → Set Ω) (hmeas : ∀ i, MeasurableSet (cell i)) (hfin : ∀ i, μ (cell i) ≠ ⊤)

/-- Normalized $L^2(\mu)$ indicator basis function $\mu(\Omega_i)^{-1/2} \chi_{\Omega_i}$ of the
$i$-th measurable finite-measure cell $\Omega_i$. -/
noncomputable def cellBasisLp (i : n) : Lp ℝ 2 μ :=
  (Real.sqrt (μ.real (cell i)))⁻¹ • indicatorConstLp 2 (hmeas i) (hfin i) (1 : ℝ)

theorem cellBasisLp_def (i : n) :
    cellBasisLp μ cell hmeas hfin i =
      (Real.sqrt (μ.real (cell i)))⁻¹ • indicatorConstLp 2 (hmeas i) (hfin i) (1 : ℝ) := by rfl

/-- Every cell of positive finite measure has unit $L^2(\mu)$ normalized indicator basis norm. -/
theorem norm_cellBasisLp {i : n} (hne : μ (cell i) ≠ 0) :
    ‖cellBasisLp μ cell hmeas hfin i‖ = 1 := by
  have hsqrt : 0 < Real.sqrt (μ.real (cell i)) :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos hne (hfin i))
  have hind : ‖indicatorConstLp 2 (hmeas i) (hfin i) (1 : ℝ)‖ = Real.sqrt (μ.real (cell i)) := by
    rw [norm_eq_sqrt_real_inner,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hmeas i) (hmeas i) (hfin i) (hfin i),
      Set.inter_self]
  rw [cellBasisLp_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt, hind,
    inv_mul_cancel₀ hsqrt.ne']

/-- Normalized cell indicator functions on $\mu$-almost-everywhere disjoint cells are orthogonal in
$L^2(\mu)$. -/
theorem inner_cellBasisLp_of_aeDisjoint {i j : n} (hdisj : AEDisjoint μ (cell i) (cell j)) :
    ⟪cellBasisLp μ cell hmeas hfin i, cellBasisLp μ cell hmeas hfin j⟫_ℝ = 0 := by
  have hμ : μ.real (cell i ∩ cell j) = 0 := by
    simp [Measure.real, show μ (cell i ∩ cell j) = 0 from hdisj]
  rw [cellBasisLp_def, cellBasisLp_def, real_inner_smul_left, real_inner_smul_right,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hmeas i) (hmeas j) (hfin i) (hfin j),
    hμ, mul_zero, mul_zero]

/-- Normalized cell indicator functions form an $L^2(\mu)$-orthonormal family whenever each cell
has positive finite measure and distinct cells have $\mu$-null overlap. -/
theorem orthonormal_cellBasisLp (hne : ∀ i, μ (cell i) ≠ 0)
    (hdisj : Pairwise (AEDisjoint μ on cell)) :
    Orthonormal ℝ (cellBasisLp μ cell hmeas hfin) :=
  ⟨fun i ↦ norm_cellBasisLp μ cell hmeas hfin (hne i),
    fun {_ _} hij ↦ inner_cellBasisLp_of_aeDisjoint μ cell hmeas hfin (hdisj hij)⟩

end CellBasis

section SourceSynthesis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Type*} [Fintype n]

/-- Finite $L^2(\mu)$ source synthesis $f = \sum_i x_i \phi_i$ from Euclidean coordinate vector `x`
and basis family `φ`. -/
noncomputable def sourceSynthesisLp (φ : n → Lp ℝ 2 μ) (x : EuclideanSpace ℝ n) : Lp ℝ 2 μ :=
  ∑ i, x i • φ i

theorem sourceSynthesisLp_def (φ : n → Lp ℝ 2 μ) (x : EuclideanSpace ℝ n) :
    sourceSynthesisLp φ x = ∑ i, x i • φ i := by rfl

@[simp, grind =] theorem sourceSynthesisLp_zero (φ : n → Lp ℝ 2 μ) :
    sourceSynthesisLp φ 0 = 0 := by simp [sourceSynthesisLp]

/-- `sourceSynthesisLp φ` preserves vector addition. -/
theorem sourceSynthesisLp_add (φ : n → Lp ℝ 2 μ) (x y : EuclideanSpace ℝ n) :
    sourceSynthesisLp φ (x + y) = sourceSynthesisLp φ x + sourceSynthesisLp φ y := by
  simp [sourceSynthesisLp, add_smul, Finset.sum_add_distrib]

/-- `sourceSynthesisLp φ` commutes with real scalar multiplication. -/
theorem sourceSynthesisLp_smul (φ : n → Lp ℝ 2 μ) (c : ℝ) (x : EuclideanSpace ℝ n) :
    sourceSynthesisLp φ (c • x) = c • sourceSynthesisLp φ x := by
  simp [sourceSynthesisLp, mul_smul, Finset.smul_sum]

/-- For an $L^2(\mu)$-orthonormal family `φ`, taking $L^2$ inner products against `φ i` recovers
the $i$-th Euclidean coordinate of `x`. -/
theorem inner_sourceSynthesisLp_of_orthonormal {φ : n → Lp ℝ 2 μ} (hφ : Orthonormal ℝ φ)
    (x : EuclideanSpace ℝ n) (i : n) : ⟪sourceSynthesisLp φ x, φ i⟫_ℝ = x i := by
  simpa [sourceSynthesisLp] using hφ.inner_left_fintype x i

/-- **Exact discretization of the reduced source identification objective.** When `φ` is
$L^2(\mu)$-orthonormal and `K_h` maps each `φ j` into the span of an orthonormal boundary family
`ψ` with matrix entries `A r j` and data `d = ∑ r, b r • ψ r`, the Hilbert-space objective equals
$\frac{1}{2}\|\mathsf{A}\mathbf{x} - \mathbf{b}\|_2^2 + \alpha \sum_i w_i |x_i|$. -/
theorem reducedSourceObjective_eq_discrete [DecidableEq n]
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] {m : Type*} [Fintype m]
    {φ : n → Lp ℝ 2 μ} (hφ : Orthonormal ℝ φ) (K_h : Lp ℝ 2 μ →ₗ[ℝ] B)
    {ψ : m → B} (hψ : Orthonormal ℝ ψ) (A : Matrix m n ℝ)
    (hA : ∀ j, K_h (φ j) = ∑ r, A r j • ψ r) (b : EuclideanSpace ℝ m) {d : B}
    (hd : d = ∑ r, b r • ψ r) (α : ℝ) (w : n → ℝ) (x : EuclideanSpace ℝ n) :
    (1 / 2 : ℝ) * ‖K_h (sourceSynthesisLp φ x) - d‖ ^ 2 +
        α * ∑ i, w i * |⟪sourceSynthesisLp φ x, φ i⟫_ℝ| =
      (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 + α * ∑ i, w i * |x i| := by
  have hKh : K_h (sourceSynthesisLp φ x) = ∑ r, (A.toEuclideanLin x r) • ψ r := by
    rw [sourceSynthesisLp, map_sum]; simp_rw [map_smul, hA, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hdiff : K_h (sourceSynthesisLp φ x) - d = ∑ r, ((A.toEuclideanLin x - b) r) • ψ r := by
    rw [hKh, hd, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm
  have hnorm : ‖K_h (sourceSynthesisLp φ x) - d‖ ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 := by
    rw [hdiff, ← real_inner_self_eq_norm_sq,
      hψ.inner_sum (A.toEuclideanLin x - b).ofLp (A.toEuclideanLin x - b).ofLp Finset.univ,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq]
  simp_rw [hnorm, inner_sourceSynthesisLp_of_orthonormal hφ x]

end SourceSynthesis

private lemma toEuclideanLin_mul_apply {m r n : Type*} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] (M : Matrix m r ℝ) (N : Matrix r n ℝ) (x : EuclideanSpace ℝ n) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-! ### Finite-element forward matrix factorization -/

section FemForward

/-- Finite-element forward matrix $\mathsf{A} = \mathsf{M}_\partial^{1/2}\mathsf{L}_\epsilon^{-1}
\mathsf{M}$ built from the stiffness matrix $\mathsf{L}_\epsilon$, source mass matrix $\mathsf{M}$,
and boundary mass square-root matrix $\mathsf{M}_\partial^{1/2}$. -/
noncomputable def femForwardMatrix {m r n : Type*} [Fintype r] [DecidableEq r]
    (M_bdry_sqrt : Matrix m r ℝ) (L_eps : Matrix r r ℝ) (M_mass : Matrix r n ℝ) : Matrix m n ℝ :=
  M_bdry_sqrt * L_eps⁻¹ * M_mass

theorem femForwardMatrix_def {m r n : Type*} [Fintype r] [DecidableEq r]
    (M_bdry_sqrt : Matrix m r ℝ) (L_eps : Matrix r r ℝ) (M_mass : Matrix r n ℝ) :
    femForwardMatrix M_bdry_sqrt L_eps M_mass = M_bdry_sqrt * L_eps⁻¹ * M_mass := by rfl

/-- Eliminating a nonsingular discrete state system $\mathsf{L}_\epsilon \mathbf{u} =
\mathsf{M}\mathbf{x}$ expresses the boundary trace $\mathsf{M}_\partial^{1/2}\mathbf{u}$ as
$(\mathsf{M}_\partial^{1/2}\mathsf{L}_\epsilon^{-1}\mathsf{M})\mathbf{x}$. -/
theorem femForwardMatrix_toEuclideanLin_of_state_eq
    {m r n : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (M_bdry_sqrt : Matrix m r ℝ) {L_eps : Matrix r r ℝ} (M_mass : Matrix r n ℝ)
    (hL : IsUnit L_eps) {u : EuclideanSpace ℝ r} {x : EuclideanSpace ℝ n}
    (hu : L_eps.toEuclideanLin u = M_mass.toEuclideanLin x) :
    (femForwardMatrix M_bdry_sqrt L_eps M_mass).toEuclideanLin x =
      M_bdry_sqrt.toEuclideanLin u := by
  have hdet : IsUnit L_eps.det := (isUnit_iff_isUnit_det L_eps).mp hL
  rw [femForwardMatrix, toEuclideanLin_mul_apply, ← hu, ← toEuclideanLin_mul_apply,
    Matrix.mul_assoc, nonsing_inv_mul L_eps hdet, Matrix.mul_one]

/-- When $\mathsf{L}_\epsilon$ is nonsingular and $\mathsf{L}_\epsilon \mathbf{u} =
\mathsf{M}\mathbf{x}$, $\|\mathsf{M}_\partial^{1/2}\mathbf{u} - \mathbf{d}\|_2 =
\|\mathsf{A}\mathbf{x} - \mathbf{d}\|_2$ for $\mathsf{A} = \mathsf{M}_\partial^{1/2}
\mathsf{L}_\epsilon^{-1}\mathsf{M}$. -/
theorem norm_femForwardMatrix_toEuclideanLin_sub_of_state_eq
    {m r n : Type*} [Fintype m] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (M_bdry_sqrt : Matrix m r ℝ) {L_eps : Matrix r r ℝ} (M_mass : Matrix r n ℝ)
    (hL : IsUnit L_eps) {u : EuclideanSpace ℝ r} {x : EuclideanSpace ℝ n}
    (hu : L_eps.toEuclideanLin u = M_mass.toEuclideanLin x) (d : EuclideanSpace ℝ m) :
    ‖(femForwardMatrix M_bdry_sqrt L_eps M_mass).toEuclideanLin x - d‖ =
      ‖M_bdry_sqrt.toEuclideanLin u - d‖ := by
  rw [femForwardMatrix_toEuclideanLin_of_state_eq M_bdry_sqrt M_mass hL hu]

end FemForward

/-! ### Moore–Penrose orthogonal projector $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A}$ -/

section PinvProjMatrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Row-space projector matrix $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A} \in
\mathbb{R}^{n \times n}$ associated with $\mathsf{A} \in \mathbb{R}^{m \times n}$. -/
noncomputable def pinvProj (A : Matrix m n ℝ) : Matrix n n ℝ := A.pinv * A

theorem pinvProj_def (A : Matrix m n ℝ) : pinvProj A = A.pinv * A := by rfl
@[simp, grind =] theorem pinvProj_zero : pinvProj (0 : Matrix m n ℝ) = 0 := by simp [pinvProj]

/-- The projector matrix $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A}$ is symmetric. -/
theorem isSymm_pinvProj (A : Matrix m n ℝ) : (pinvProj A).IsSymm := by
  simpa only [pinvProj, IsSymm, ← conjTranspose_eq_transpose_of_trivial] using
    (isHermitian_pinv_mul A).eq

@[simp, grind =] theorem pinvProj_transpose (A : Matrix m n ℝ) : (pinvProj A)ᵀ = pinvProj A :=
  (isSymm_pinvProj A).eq

@[simp, grind =] theorem pinvProj_mul_pinvProj (A : Matrix m n ℝ) :
    pinvProj A * pinvProj A = pinvProj A := by
  rw [pinvProj, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

@[simp, grind =] theorem mul_pinvProj (A : Matrix m n ℝ) : A * pinvProj A = A := by
  rw [pinvProj, ← Matrix.mul_assoc, mul_pinv_mul_self]

@[simp, grind =] theorem pinvProj_mul_pinv (A : Matrix m n ℝ) : pinvProj A * A.pinv = A.pinv := by
  rw [pinvProj_def]
  exact pinv_mul_self_mul_pinv A

end PinvProjMatrix

section PinvProjEq

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Left-multiplying $\mathsf{A}\mathbf{x} = \mathbf{b}$ by $\mathsf{A}^\dagger$ yields
$\mathsf{P}\mathbf{x} = \mathsf{A}^\dagger \mathbf{b}$. -/
theorem pinvProj_toEuclideanLin_eq_of_eq {A : Matrix m n ℝ} {x : EuclideanSpace ℝ n}
    {b : EuclideanSpace ℝ m} (hx : A.toEuclideanLin x = b) :
    (pinvProj A).toEuclideanLin x = A.pinv.toEuclideanLin b := by
  rw [← hx, pinvProj, toEuclideanLin_mul_apply]

end PinvProjEq

section PinvProjEuclidean

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Two vectors have the same forward image under $\mathsf{A}$ if and only if they have the same
projection under $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A}$. -/
theorem toEuclideanLin_eq_iff_pinvProj_toEuclideanLin_eq {A : Matrix m n ℝ}
    {x y : EuclideanSpace ℝ n} :
    A.toEuclideanLin x = A.toEuclideanLin y ↔
      (pinvProj A).toEuclideanLin x = (pinvProj A).toEuclideanLin y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · classical
    exact (pinvProj_toEuclideanLin_eq_of_eq h).trans (pinvProj_toEuclideanLin_eq_of_eq rfl).symm
  · rw [← mul_pinvProj A, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, h]

/-- The Euclidean null space of $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A}$ coincides with the
null space of $\mathsf{A}$. -/
theorem ker_pinvProj_toEuclideanLin (A : Matrix m n ℝ) :
    LinearMap.ker (pinvProj A).toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
  ext x; simp only [LinearMap.mem_ker]
  refine ⟨fun h ↦ by rw [← mul_pinvProj A, toEuclideanLin_mul_apply, h, map_zero], fun h ↦ ?_⟩
  rw [← map_zero A.toEuclideanLin] at h
  rw [← map_zero (pinvProj A).toEuclideanLin]
  exact toEuclideanLin_eq_iff_pinvProj_toEuclideanLin_eq.mp h

/-- Self-adjointness of $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A}$ on `EuclideanSpace ℝ n`. -/
theorem inner_pinvProj_left (A : Matrix m n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪(pinvProj A).toEuclideanLin x, y⟫_ℝ = ⟪x, (pinvProj A).toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial, pinvProj_transpose]

/-- **Orthogonal projection characterization of $\mathsf{P} = \mathsf{A}^\dagger \mathsf{A}$.**
For every $\mathbf{x} \in \mathbb{R}^n$, `(pinvProj A).toEuclideanLin x` equals
`(LinearMap.ker A.toEuclideanLin)ᗮ.starProjection x`. -/
theorem pinvProj_toEuclideanLin_eq_starProjection (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (pinvProj A).toEuclideanLin x =
      ((LinearMap.ker A.toEuclideanLin)ᗮ.starProjection x : EuclideanSpace ℝ n) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [Submodule.mem_orthogonal']
    intro w hw
    have hwP : (pinvProj A).toEuclideanLin w = 0 := by
      rwa [← LinearMap.mem_ker, ker_pinvProj_toEuclideanLin]
    rw [real_inner_comm, ← inner_pinvProj_left, hwP, inner_zero_left]
  · intro w hw
    have hker : x - (pinvProj A).toEuclideanLin x ∈ LinearMap.ker A.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, ← toEuclideanLin_mul_apply, mul_pinvProj, sub_self]
    exact Submodule.inner_right_of_mem_orthogonal hker hw

/-- Because $\mathsf{P}$ is symmetric and idempotent, $\|\mathsf{P}\mathbf{x}\|_2^2 =
\langle \mathsf{P}\mathbf{x}, \mathbf{x}\rangle$. -/
theorem norm_pinvProj_sq_eq_inner (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(pinvProj A).toEuclideanLin x‖ ^ 2 = ⟪(pinvProj A).toEuclideanLin x, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_pinvProj_left, ← toEuclideanLin_mul_apply,
    pinvProj_mul_pinvProj, real_inner_comm]

/-- Coordinate identity $[\mathsf{P}\mathbf{v}]_i = \langle \mathsf{P}\mathbf{e}_i,
\mathbf{v}\rangle$. -/
theorem pinvProj_toEuclideanLin_apply (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : n) :
    (pinvProj A).toEuclideanLin v i =
      ⟪(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1), v⟫_ℝ := by
  rw [inner_pinvProj_left, EuclideanSpace.inner_single_left]; simp

/-- Entry identity $[\mathsf{P}\mathbf{e}_j]_i = \langle \mathsf{P}\mathbf{e}_i,
\mathsf{P}\mathbf{e}_j\rangle$. -/
theorem pinvProj_single_apply (A : Matrix m n ℝ) (i j : n) :
    (pinvProj A).toEuclideanLin (EuclideanSpace.single j 1) i =
      ⟪(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1),
        (pinvProj A).toEuclideanLin (EuclideanSpace.single j 1)⟫_ℝ := by
  conv_lhs => rw [← pinvProj_mul_pinvProj A, toEuclideanLin_mul_apply]
  exact pinvProj_toEuclideanLin_apply A _ i

/-- Diagonal entry identity $[\mathsf{P}\mathbf{e}_i]_i = \|\mathsf{P}\mathbf{e}_i\|_2^2$. -/
theorem pinvProj_single_apply_self (A : Matrix m n ℝ) (i : n) :
    (pinvProj A).toEuclideanLin (EuclideanSpace.single i 1) i =
      ‖(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [pinvProj_single_apply, real_inner_self_eq_norm_sq]

/-! ### Diagonal column-projection weight vector and matrix $\mathsf{W}$ -/

/-- Sparsity weight $w_i = \|\mathsf{P}\mathbf{e}_i\|_2$ measuring the norm of the orthogonal
projection of $\mathbf{e}_i$ onto $\mathcal{N}(\mathsf{A})^\perp$. -/
noncomputable def colProjWeight (A : Matrix m n ℝ) (i : n) : ℝ :=
  ‖(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1)‖

theorem colProjWeight_def (A : Matrix m n ℝ) (i : n) :
    colProjWeight A i = ‖(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1)‖ := by rfl

/-- Every column projection weight $w_i = \|\mathsf{P}\mathbf{e}_i\|_2$ is nonnegative. -/
theorem colProjWeight_nonneg (A : Matrix m n ℝ) (i : n) : 0 ≤ colProjWeight A i := by
  rw [colProjWeight_def]; exact norm_nonneg _

/-- Every column projection weight satisfies $w_i = \|\mathsf{P}\mathbf{e}_i\|_2 \le 1$. -/
theorem colProjWeight_le_one (A : Matrix m n ℝ) (i : n) : colProjWeight A i ≤ 1 := by
  have hsq : colProjWeight A i ^ 2 ≤ colProjWeight A i * 1 := by
    calc colProjWeight A i ^ 2
        = ⟪(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1),
            EuclideanSpace.single i 1⟫_ℝ := by
              rw [colProjWeight_def]; exact norm_pinvProj_sq_eq_inner A _
      _ ≤ ‖(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1)‖ *
            ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ n)‖ := real_inner_le_norm _ _
      _ = colProjWeight A i * 1 := by simp [colProjWeight, PiLp.norm_single]
  nlinarith [colProjWeight_nonneg A i]

@[simp, grind =] theorem colProjWeight_eq_zero_iff {A : Matrix m n ℝ} {i : n} :
    colProjWeight A i = 0 ↔ A.toEuclideanLin (EuclideanSpace.single i 1) = 0 := by
  rw [colProjWeight, norm_eq_zero, ← LinearMap.mem_ker, ker_pinvProj_toEuclideanLin,
    LinearMap.mem_ker]

theorem colProjWeight_ne_zero_iff {A : Matrix m n ℝ} {i : n} :
    colProjWeight A i ≠ 0 ↔ A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0 :=
  colProjWeight_eq_zero_iff.not

/-- Whenever $\mathbf{e}_i \notin \mathcal{N}(\mathsf{A})$, $w_i = \|\mathsf{P}\mathbf{e}_i\|_2 >
0$. -/
theorem colProjWeight_pos_of_ne_zero {A : Matrix m n ℝ} {i : n}
    (hi : A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) : 0 < colProjWeight A i :=
  (colProjWeight_nonneg A i).lt_of_ne' (colProjWeight_ne_zero_iff.mpr hi)

/-- Diagonal weight/regularization matrix $\mathsf{W} = \mathrm{diag}(w_1, \dots, w_n)$ with
diagonal entries $w_i = \|\mathsf{P}\mathbf{e}_i\|_2$. -/
noncomputable def colProjDiag (A : Matrix m n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (colProjWeight A)

theorem colProjDiag_def (A : Matrix m n ℝ) :
    colProjDiag A = Matrix.diagonal (colProjWeight A) := by rfl

@[simp, grind =] theorem colProjDiag_apply_same (A : Matrix m n ℝ) (i : n) :
    colProjDiag A i i = colProjWeight A i := by
  rw [colProjDiag_def]; exact diagonal_apply_eq _ _

@[simp, grind =] theorem colProjDiag_apply_ne (A : Matrix m n ℝ) {i j : n} (hij : i ≠ j) :
    colProjDiag A i j = 0 := by
  rw [colProjDiag_def]; exact diagonal_apply_ne _ hij

@[simp, grind =] theorem colProjDiag_toEuclideanLin_apply (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (i : n) :
    (colProjDiag A).toEuclideanLin x i = colProjWeight A i * x i := by
  simp [colProjDiag, toLpLin_apply, mulVec_diagonal]

/-- Action of $\mathsf{W}$ on $\mathbf{e}_i$: $\mathsf{W}\mathbf{e}_i =
\|\mathsf{P}\mathbf{e}_i\|_2 \mathbf{e}_i$. -/
theorem colProjDiag_toEuclideanLin_single (A : Matrix m n ℝ) (i : n) :
    (colProjDiag A).toEuclideanLin (EuclideanSpace.single i 1) =
      colProjWeight A i • EuclideanSpace.single i 1 := by
  ext k
  rcases eq_or_ne k i with rfl | hki
  · simp [colProjDiag_toEuclideanLin_apply]
  · simp [colProjDiag_toEuclideanLin_apply, hki]

/-- $\mathsf{W}$ is invertible if and only if no standard basis vector lies in
$\mathcal{N}(\mathsf{A})$. -/
theorem isUnit_colProjDiag_iff (A : Matrix m n ℝ) :
    IsUnit (colProjDiag A) ↔ ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0 := by
  rw [colProjDiag, isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp

/-- Explicit diagonal inverse formula $\mathsf{W}^{-1} = \mathrm{diag}(w_1^{-1}, \dots, w_n^{-1})$
when no standard basis vector lies in $\mathcal{N}(\mathsf{A})$. -/
theorem inv_colProjDiag {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) :
    (colProjDiag A)⁻¹ = Matrix.diagonal (fun i ↦ (colProjWeight A i)⁻¹) := by
  refine inv_eq_right_inv ?_
  rw [colProjDiag, diagonal_mul_diagonal]
  have hmul : (fun i ↦ colProjWeight A i * (colProjWeight A i)⁻¹) = fun _ ↦ 1 :=
    funext fun i ↦ mul_inv_cancel₀ (colProjWeight_ne_zero_iff.mpr (hA i))
  rw [hmul, diagonal_one]

/-- Coordinate evaluation of $\mathsf{W}^{-1}\mathbf{x}$ when no standard basis vector lies in
$\mathcal{N}(\mathsf{A})$. -/
theorem inv_colProjDiag_toEuclideanLin_apply {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    (x : EuclideanSpace ℝ n) (i : n) :
    (colProjDiag A)⁻¹.toEuclideanLin x i = (colProjWeight A i)⁻¹ * x i := by
  rw [inv_colProjDiag hA]; simp [toLpLin_apply, mulVec_diagonal]

/-! ### Minimum-norm single-source solution and $\mathrm{arg\,max}$ index recovery -/

/-- **Minimum-$\ell^2$-norm characterization of $\mathbf{x}^\dagger = \mathsf{P}\mathbf{e}_j$.**
$\mathsf{P}\mathbf{e}_j$ solves $\mathsf{A}\mathbf{x} = \mathsf{A}\mathbf{e}_j$ and uniquely
minimizes $\|\mathbf{x}\|_2$ over all solutions of $\mathsf{A}\mathbf{x} =
\mathsf{A}\mathbf{e}_j$. -/
theorem isMinNorm_pinvProj_single (A : Matrix m n ℝ) (j : n) :
    A.toEuclideanLin ((pinvProj A).toEuclideanLin (EuclideanSpace.single j 1)) =
      A.toEuclideanLin (EuclideanSpace.single j 1) ∧
    ∀ x : EuclideanSpace ℝ n,
      A.toEuclideanLin x = A.toEuclideanLin (EuclideanSpace.single j 1) →
        ‖(pinvProj A).toEuclideanLin (EuclideanSpace.single j 1)‖ ≤ ‖x‖ ∧
          (‖x‖ = ‖(pinvProj A).toEuclideanLin (EuclideanSpace.single j 1)‖ ↔
            x = (pinvProj A).toEuclideanLin (EuclideanSpace.single j 1)) := by
  refine ⟨by rw [← toEuclideanLin_mul_apply, mul_pinvProj], fun x hx ↦ ?_⟩
  classical
  let b := A.toEuclideanLin (EuclideanSpace.single j 1)
  have hp : (pinvProj A).toEuclideanLin (EuclideanSpace.single j 1) = A.pinv.toEuclideanLin b :=
    pinvProj_toEuclideanLin_eq_of_eq rfl
  have hLS : A.IsLeastSquaresSol b x := isLeastSquaresSol_of_toEuclideanLin_eq hx
  rw [hp]
  exact ⟨norm_pinv_toEuclideanLin_le hLS, norm_eq_norm_pinv_iff_eq hLS⟩

/-- When no standard basis vector lies in $\mathcal{N}(\mathsf{A})$,
$[\mathsf{W}^{-1}\mathsf{P}\mathbf{e}_j]_j = w_j = \|\mathsf{P}\mathbf{e}_j\|_2$. -/
theorem inv_colProjDiag_pinvProj_single_self {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) (j : n) :
    ((colProjDiag A)⁻¹.toEuclideanLin
        ((pinvProj A).toEuclideanLin (EuclideanSpace.single j 1))) j = colProjWeight A j := by
  rw [inv_colProjDiag_toEuclideanLin_apply hA, pinvProj_single_apply_self, ← colProjWeight_def, sq,
    inv_mul_cancel_left₀ (colProjWeight_ne_zero_iff.mpr (hA j))]

/-- **Single-source maximization bound.** When no standard basis vector lies in
$\mathcal{N}(\mathsf{A})$, $|[\mathsf{W}^{-1}\mathsf{P}\mathbf{e}_j]_i| \le
|[\mathsf{W}^{-1}\mathsf{P}\mathbf{e}_j]_j|$ for all indices $i, j$. -/
theorem abs_inv_colProjDiag_pinvProj_single_le {A : Matrix m n ℝ}
    (hA : ∀ k, A.toEuclideanLin (EuclideanSpace.single k 1) ≠ 0) (i j : n) :
    |((colProjDiag A)⁻¹.toEuclideanLin
        ((pinvProj A).toEuclideanLin (EuclideanSpace.single j 1))) i| ≤
      |((colProjDiag A)⁻¹.toEuclideanLin
        ((pinvProj A).toEuclideanLin (EuclideanSpace.single j 1))) j| := by
  have hwi : 0 < colProjWeight A i := colProjWeight_pos_of_ne_zero (hA i)
  rw [inv_colProjDiag_pinvProj_single_self hA j, abs_of_nonneg (colProjWeight_nonneg A j),
    inv_colProjDiag_toEuclideanLin_apply hA, pinvProj_single_apply, abs_mul, abs_inv,
    abs_of_pos hwi]
  calc (colProjWeight A i)⁻¹ *
        |⟪(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1),
          (pinvProj A).toEuclideanLin (EuclideanSpace.single j 1)⟫_ℝ|
      ≤ (colProjWeight A i)⁻¹ * (colProjWeight A i * colProjWeight A j) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hwi.le)
    _ = colProjWeight A j := inv_mul_cancel_left₀ hwi.ne' _

private lemma linearIndependent_pair_iff_forall_ne_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : E} (hu : u ≠ 0) : LinearIndependent ℝ ![u, v] ↔ ∀ r : ℝ, v ≠ r • u := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hli r hvr ↦ ?_, fun hne g hg ↦ ?_⟩
  · have hrel : (r • ![u, v] 0 + (-1 : ℝ) • ![u, v] 1 : E) = 0 := by simp [hvr]
    have h1 := hli ![r, -1] (by simpa [Fin.sum_univ_two] using hrel) 1
    norm_num at h1
  · rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra hg1
      refine hne (-(g 1)⁻¹ * g 0) ?_
      calc v = (g 1)⁻¹ • (g 1 • v) := (inv_smul_smul₀ hg1 v).symm
        _ = (g 1)⁻¹ • (-(g 0 • u)) := by rw [eq_neg_of_add_eq_zero_right hg]
        _ = (-(g 1)⁻¹ * g 0) • u := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hu
    intro k; fin_cases k <;> [exact hg0; exact hg1]

private lemma linearIndependent_pinvProj_pair_iff (A : Matrix m n ℝ) (i j : n) :
    LinearIndependent ℝ
      ![(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1),
        (pinvProj A).toEuclideanLin (EuclideanSpace.single j 1)] ↔
    LinearIndependent ℝ
      ![A.toEuclideanLin (EuclideanSpace.single i 1),
        A.toEuclideanLin (EuclideanSpace.single j 1)] := by
  simp only [Fintype.linearIndependent_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hker (g : Fin 2 → ℝ) :
      g 0 • (pinvProj A).toEuclideanLin (EuclideanSpace.single i 1) +
          g 1 • (pinvProj A).toEuclideanLin (EuclideanSpace.single j 1) = 0 ↔
        g 0 • A.toEuclideanLin (EuclideanSpace.single i 1) +
          g 1 • A.toEuclideanLin (EuclideanSpace.single j 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← LinearMap.mem_ker, ker_pinvProj_toEuclideanLin,
      LinearMap.mem_ker, map_add, map_smul, map_smul]
  simp_rw [hker]

/-- **Sharp strict-uniqueness criterion for single-source index recovery.** Under
$\mathbf{e}_k \notin \mathcal{N}(\mathsf{A})$ for all $k$, strict inequality
$|[\mathsf{W}^{-1}\mathsf{P}\mathbf{e}_j]_i| < |[\mathsf{W}^{-1}\mathsf{P}\mathbf{e}_j]_j|$ holds
if and only if the columns $\mathsf{A}\mathbf{e}_i$ and $\mathsf{A}\mathbf{e}_j$ are linearly
independent over $\mathbb{R}$. -/
theorem abs_inv_colProjDiag_pinvProj_single_lt_iff {A : Matrix m n ℝ}
    (hA : ∀ k, A.toEuclideanLin (EuclideanSpace.single k 1) ≠ 0) (i j : n) :
    |((colProjDiag A)⁻¹.toEuclideanLin
        ((pinvProj A).toEuclideanLin (EuclideanSpace.single j 1))) i| <
      |((colProjDiag A)⁻¹.toEuclideanLin
        ((pinvProj A).toEuclideanLin (EuclideanSpace.single j 1))) j| ↔
      LinearIndependent ℝ
        ![A.toEuclideanLin (EuclideanSpace.single i 1),
          A.toEuclideanLin (EuclideanSpace.single j 1)] := by
  set pi := (pinvProj A).toEuclideanLin (EuclideanSpace.single i 1)
  set pj := (pinvProj A).toEuclideanLin (EuclideanSpace.single j 1)
  have hwi : 0 < colProjWeight A i := colProjWeight_pos_of_ne_zero (hA i)
  have hwj : 0 < colProjWeight A j := colProjWeight_pos_of_ne_zero (hA j)
  have hpi : pi ≠ 0 := norm_ne_zero_iff.mp hwi.ne'
  have hpj : pj ≠ 0 := norm_ne_zero_iff.mp hwj.ne'
  rw [lt_iff_le_and_ne, and_iff_right (abs_inv_colProjDiag_pinvProj_single_le hA i j),
    ← linearIndependent_pinvProj_pair_iff A i j, linearIndependent_pair_iff_forall_ne_smul hpi,
    inv_colProjDiag_pinvProj_single_self hA j, abs_of_pos hwj,
    inv_colProjDiag_toEuclideanLin_apply hA, pinvProj_single_apply, abs_mul, abs_inv,
    abs_of_pos hwi]
  have hmul_eq : (colProjWeight A i)⁻¹ * |⟪pi, pj⟫_ℝ| = colProjWeight A j ↔
      ‖⟪pi, pj⟫_ℝ‖ = ‖pi‖ * ‖pj‖ := by
    rw [Real.norm_eq_abs, ← colProjWeight_def A i, ← colProjWeight_def A j,
      inv_mul_eq_iff_eq_mul₀ hwi.ne']
  rw [Ne, hmul_eq, norm_inner_eq_norm_iff hpi hpj]
  push Not
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ h r⟩
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hpj
  · exact h r hr

end PinvProjEuclidean

section CollinearCounterexample

/-- **Collinear-column counterexample to singleton $\mathrm{arg\,max}$ uniqueness.** For
$\mathsf{A} = [1\;\;1] \in \mathbb{R}^{1 \times 2}$, $\mathcal{N}(\mathsf{A})$ is nontrivial and
$\mathbf{e}_0, \mathbf{e}_1 \notin \mathcal{N}(\mathsf{A})$, yet
$|[\mathsf{W}^{-1}\mathsf{P}\mathbf{e}_0]_1| = |[\mathsf{W}^{-1}\mathsf{P}\mathbf{e}_0]_0|$. -/
theorem exists_collinear_cols_nonunique_argmax :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1]]
    (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A.toEuclideanLin v = 0) ∧
      (∀ i : Fin 2, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) ∧
      |((colProjDiag A)⁻¹.toEuclideanLin
          ((pinvProj A).toEuclideanLin (EuclideanSpace.single 0 1))) 1| =
        |((colProjDiag A)⁻¹.toEuclideanLin
          ((pinvProj A).toEuclideanLin (EuclideanSpace.single 0 1))) 0| := by
  intro A
  have hcol (i : Fin 2) : (A.toEuclideanLin (EuclideanSpace.single i 1)) 0 = 1 := by
    fin_cases i <;> simp [A, toLpLin_apply]
  have hA (i : Fin 2) : A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0 := fun h0 ↦ by
    have h1 := hcol i; rw [h0] at h1; simp at h1
  refine ⟨⟨EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1, ?_, ?_⟩, hA, ?_⟩
  · intro hv; have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv; simp at h0
  · ext r; obtain rfl : r = 0 := Subsingleton.elim r 0
    rw [map_sub, PiLp.sub_apply, hcol 0, hcol 1, sub_self, PiLp.zero_apply]
  · refine le_antisymm (abs_inv_colProjDiag_pinvProj_single_le hA 1 0) (not_lt.mp ?_)
    rw [abs_inv_colProjDiag_pinvProj_single_lt_iff hA 1 0]
    intro hli
    have heq : A.toEuclideanLin (EuclideanSpace.single 1 1) =
        A.toEuclideanLin (EuclideanSpace.single 0 1) := by
      ext r; obtain rfl : r = 0 := Subsingleton.elim r 0; rw [hcol 1, hcol 0]
    exact Fin.zero_ne_one (hli.injective (by simp [heq]))

end CollinearCounterexample

/-! ### Tikhonov regularization of the projected basis columns -/

section TikhonovColProj

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Tikhonov-regularized column projection $\mathbf{x}_\gamma =
(\mathsf{A}^T \mathsf{A} + \gamma \mathsf{I})^{-1}\mathsf{A}^T \mathsf{A}\mathbf{e}_i$. -/
noncomputable def tikhonovColProj (A : Matrix m n ℝ) (γ : ℝ) (i : n) : EuclideanSpace ℝ n :=
  ((Aᵀ * A + γ • 1)⁻¹ * (Aᵀ * A)).toEuclideanLin (EuclideanSpace.single i 1)

theorem tikhonovColProj_def (A : Matrix m n ℝ) (γ : ℝ) (i : n) :
    tikhonovColProj A γ i =
      ((Aᵀ * A + γ • 1)⁻¹ * (Aᵀ * A)).toEuclideanLin (EuclideanSpace.single i 1) := by rfl

/-- For $\gamma > 0$, `tikhonovColProj A γ i` is the unique solution of
$(\mathsf{A}^T \mathsf{A} + \gamma \mathsf{I})\mathbf{x} = \mathsf{A}^T \mathsf{A}\mathbf{e}_i$. -/
theorem tikhonovColProj_normal_eq (A : Matrix m n ℝ) {γ : ℝ} (hγ : 0 < γ) (i : n) :
    (Aᵀ * A + γ • 1).toEuclideanLin (tikhonovColProj A γ i) =
      (Aᵀ * A).toEuclideanLin (EuclideanSpace.single i 1) ∧
    ∀ x : EuclideanSpace ℝ n,
      (Aᵀ * A + γ • 1).toEuclideanLin x =
        (Aᵀ * A).toEuclideanLin (EuclideanSpace.single i 1) →
      x = tikhonovColProj A γ i := by
  have hunit : IsUnit (Aᵀ * A + γ • 1) := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      isUnit_conjTranspose_mul_self_add_smul_one A hγ
  have hdet : IsUnit (Aᵀ * A + γ • 1).det := (isUnit_iff_isUnit_det _).mp hunit
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [tikhonovColProj, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdet, Matrix.one_mul]
  · calc x = ((Aᵀ * A + γ • 1)⁻¹ * (Aᵀ * A + γ • 1)).toEuclideanLin x := by
            rw [nonsing_inv_mul _ hdet]; simp [toEuclideanLin, toLpLin_one]
      _ = (Aᵀ * A + γ • 1)⁻¹.toEuclideanLin ((Aᵀ * A + γ • 1).toEuclideanLin x) :=
            toEuclideanLin_mul_apply _ _ _
      _ = tikhonovColProj A γ i := by rw [hx, ← toEuclideanLin_mul_apply, ← tikhonovColProj_def]

/-- **Zero-damping limit of Tikhonov column projections.** As $\gamma \to 0^+$,
`tikhonovColProj A γ i` converges to $\mathsf{P}\mathbf{e}_i = \mathsf{A}^\dagger
\mathsf{A}\mathbf{e}_i$. -/
theorem tendsto_tikhonovColProj_nhdsWithin_zero (A : Matrix m n ℝ) (i : n) :
    Tendsto (fun γ : ℝ ↦ tikhonovColProj A γ i) (𝓝[>] 0)
      (𝓝 ((pinvProj A).toEuclideanLin (EuclideanSpace.single i 1))) := by
  classical
  let b : EuclideanSpace ℝ m := A.toEuclideanLin (EuclideanSpace.single i 1)
  have hfun : (fun γ : ℝ ↦ tikhonovColProj A γ i) =
      fun γ : ℝ ↦ (A.tikhonovMatrix γ).toEuclideanLin b := by
    ext γ k
    have hmat : (Aᵀ * A + γ • 1)⁻¹ * (Aᵀ * A) = A.tikhonovMatrix γ * A := by
      rw [tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]; rfl
    rw [tikhonovColProj, hmat, toEuclideanLin_mul_apply]
  rw [hfun,
    pinvProj_toEuclideanLin_eq_of_eq (rfl : A.toEuclideanLin (EuclideanSpace.single i 1) = b)]
  exact tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero A b

/-- As $\gamma \to 0^+$, $\|\mathbf{x}_\gamma\|_2 \to w_i = \|\mathsf{P}\mathbf{e}_i\|_2$. -/
theorem tendsto_norm_tikhonovColProj_nhdsWithin_zero (A : Matrix m n ℝ) (i : n) :
    Tendsto (fun γ : ℝ ↦ ‖tikhonovColProj A γ i‖) (𝓝[>] 0) (𝓝 (colProjWeight A i)) := by
  rw [colProjWeight_def]
  exact (continuous_norm.tendsto _).comp (tendsto_tikhonovColProj_nhdsWithin_zero A i)

end TikhonovColProj

end Papers.arxiv_2206_06069
