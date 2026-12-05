/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2210_08222.ShapeGauge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Yang-Mills Equations, Lagrangian Density, and Exponential Frame Variations

This module formalizes the foundational objects of Section 3.2 (*Rotating blade dynamics*,
Eqs. (19)–(21)) of Zatloukal and Vedl (`arXiv:2210.08222`) on flat $d$-dimensional spacetime
equipped with a constant diagonal metric $\eta : \mathrm{Fin}\,d \to \mathbb{R}$ (covering both
Minkowski and Euclidean signatures), under standard Lean axioms. Pointwise variational identities
(Eqs. (22)–(23)) live in `FrameVariational.lean`, action-integral Euler-Lagrange theorems live in
`VariationalAction.lean`, and shape-gauge Yang-Mills / $\sigma$-model dynamics (Eqs. (24)–(26))
live in `SigmaModel.lean`.

* **Yang-Mills equations and Lagrangian density (Eqs. (19)–(20))**:
  Vacuum Yang-Mills divergence $D^\mu F_{\mu\nu} = 0$, its Abelian ($n = 1$) specialization to
  vacuum Maxwell equations $\partial^\mu F_{\mu\nu} = 0$, Hermiticity of $D^\mu F_{\mu\nu}$ for
  Hermitian potentials and of $\partial^\nu(V(D^\mu F_{\mu\nu})V^\dagger)$ for $C^4$ isometric
  frames, and real-valuedness of $\mathcal{L}_{YM} = -\tfrac{1}{4}\mathrm{Tr}(F_{\mu\nu}
  F^{\mu\nu})$.
* **Constraint-preserving exponential frame deformation (Eq. (21))**:
  Deforming an isometric frame $V$ via $V(\varepsilon) = e^{i \varepsilon B} V$ for a Hermitian
  matrix field $B$ preserves $V(\varepsilon)^\dagger V(\varepsilon) = I_n$ for all
  $\varepsilon \in \mathbb{R}$, enjoys joint $C^k$ smoothness in $(\varepsilon, x)$, and yields
  the exact potential variation
  $$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} A_\mu(\varepsilon)
    = V^\dagger (\partial_\mu B) V.$$

## Main declarations

* `Papers.arxiv_2210_08222.Dynamics.yangMillsDiv`,
  `Papers.arxiv_2210_08222.Dynamics.IsYangMillsAt`,
  `Papers.arxiv_2210_08222.Dynamics.maxwellDiv`: Eq. (19) and its Abelian Maxwell reduction.
* `Papers.arxiv_2210_08222.Dynamics.ymLagrangian`,
  `Papers.arxiv_2210_08222.Dynamics.frameYMEOM`: Eq. (20) integrand and Eq. (22) operator.
* `Papers.arxiv_2210_08222.Dynamics.frameVariation`,
  `Papers.arxiv_2210_08222.Dynamics.frameVariation_iso`,
  `Papers.arxiv_2210_08222.Dynamics.potVariation_eq`: Eq. (21)
  ($\delta A_\mu = V^\dagger (\partial_\mu B) V$).

## Source correspondence

* `ShapeOp.tex` (Section 3.2, Eqs. `\label{YMeq}`, (21)–(22)).

## Formalization Notes

None.
-/

public section

open Matrix Complex
open scoped Matrix ContDiff

namespace Papers.arxiv_2210_08222.Dynamics

open Papers.arxiv_2210_08222.YangMills

section L2Bridge

open scoped Matrix.Norms.L2Operator

/-- Entrywise joint `C^k` smoothness of `(ε, x) ↦ exp((i ε) B(x))` whenever the entries of `B`
are `C^k` at `x`. -/
theorem contDiffAt_exp_I_smul_entries {d N : ℕ} {k : ℕ∞ω}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hB : ∀ i j, ContDiffAt ℝ k (fun y ↦ B y i j) x) :
    ∀ i j, ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      NormedSpace.exp (((I * p.1 : ℂ)) • B p.2) i j) (ε₀, x) := by
  let toOp : (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let toPi : Matrix (Fin N) (Fin N) ℂ →L[ℝ] (Fin N → Fin N → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M i j ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hBpi : ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦ fun i j ↦ B p.2 i j) (ε₀, x) :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
      (hB i j).comp (ε₀, x) contDiff_snd.contDiffAt
  have hBop : ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦ toOp (fun i j ↦ B p.2 i j)) (ε₀, x) :=
    toOp.contDiff.contDiffAt.comp (ε₀, x) hBpi
  have hIB : ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      p.1 • ((I : ℂ) • toOp (fun i j ↦ B p.2 i j))) (ε₀, x) :=
    contDiff_fst.contDiffAt.smul (hBop.const_smul (I : ℂ))
  have hexp_smooth :
      ContDiff ℝ k (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :=
    (NormedSpace.contDiff_exp ℂ).restrict_scalars ℝ
  have hexp : ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      toPi (NormedSpace.exp (p.1 • ((I : ℂ) • toOp (fun i j ↦ B p.2 i j))))) (ε₀, x) :=
    toPi.contDiff.contDiffAt.comp (ε₀, x) (hexp_smooth.contDiffAt.comp (ε₀, x) hIB)
  intro i j
  have hij := (contDiffAt_pi.mp ((contDiffAt_pi.mp hexp) i)) j
  refine hij.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  change NormedSpace.exp (((I * p.1 : ℂ)) • B p.2) i j =
    NormedSpace.exp (p.1 • ((I : ℂ) • B p.2)) i j
  have harg : p.1 • ((I : ℂ) • B p.2) = ((I * p.1 : ℂ)) • B p.2 := by
    ext a b
    simp [Complex.real_smul]
    ring
  rw [harg]

/-- Entrywise derivative `d/dε |_{ε = 0} (exp((i ε) B))_{i j} = ((i B)_{i j})`. -/
theorem hasDerivAt_exp_I_smul_entries {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    ∀ i j, HasDerivAt (fun ε : ℝ ↦ NormedSpace.exp (((I * ε : ℂ)) • B) i j)
      (((I : ℂ) • B) i j) 0 := by
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.l2OpNormedAlgebraReal (n := Fin N) (𝕜 := ℂ)
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • ((I : ℂ) • B)))
      (NormedSpace.exp ((0 : ℝ) • ((I : ℂ) • B)) * ((I : ℂ) • B)) 0 :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) ((I : ℂ) • B) 0
  have hexp0 : HasDerivAt (fun ε : ℝ ↦ NormedSpace.exp (((I * ε : ℂ)) • B))
      ((I : ℂ) • B) 0 := by
    have heq : (fun ε : ℝ ↦ NormedSpace.exp (((I * ε : ℂ)) • B)) =
        (fun t : ℝ ↦ NormedSpace.exp (t • ((I : ℂ) • B))) := by
      funext t
      congr 1
      ext a b
      simp [Complex.real_smul]
      ring
    rw [heq]
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using hexp
  intro i j
  let entryCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact entryCLM.hasFDerivAt.comp_hasDerivAt 0 hexp0

end L2Bridge

open scoped Matrix.Norms.Elementwise

section MatrixHasDerivHelpers

theorem hasDerivAt_matrix_add {m n : Type*} [Finite m] [Finite n]
    {A B : ℝ → Matrix m n ℂ} {A' B' : Matrix m n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s + B s) (A' + B') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [hasDerivAt_matrix_iff]
  intro i j
  exact ((hasDerivAt_matrix_iff.mp hA) i j).add ((hasDerivAt_matrix_iff.mp hB) i j)

theorem hasDerivAt_matrix_sub {m n : Type*} [Finite m] [Finite n]
    {A B : ℝ → Matrix m n ℂ} {A' B' : Matrix m n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s - B s) (A' - B') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [hasDerivAt_matrix_iff]
  intro i j
  exact ((hasDerivAt_matrix_iff.mp hA) i j).sub ((hasDerivAt_matrix_iff.mp hB) i j)

theorem hasDerivAt_matrix_const_smul {m n : Type*} [Finite m] [Finite n]
    (c : ℂ) {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ c • A s) (c • A') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [hasDerivAt_matrix_iff]
  intro i j
  exact ((hasDerivAt_matrix_iff.mp hA) i j).const_mul c

end MatrixHasDerivHelpers

variable {d n N : ℕ}

/-! ### Yang-Mills equations and Lagrangian density on flat spacetime -/

/-- The Yang-Mills current / divergence `D^μ F_{μν} = ∑_μ η_μ D_μ F_{μν}`, where
`η : Fin d → ℝ` gives the diagonal entries of the constant spacetime metric. -/
noncomputable def yangMillsDiv (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (ν : Fin d)
    (x : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ μ : Fin d, (η μ : ℂ) • adjCovDeriv A μ (fieldStrength A μ ν) x

/-- Vacuum Yang-Mills equation `D^μ F_{μν} = 0` at `x`. -/
def IsYangMillsAt (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin d → ℝ) : Prop :=
  ∀ ν : Fin d, yangMillsDiv η A ν x = 0

/-- Abelian (`n = 1`) vacuum Maxwell divergence `∂^μ F_{μν} = ∑_μ η_μ ∂_μ F_{μν}`. -/
noncomputable def maxwellDiv (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin 1) (Fin 1) ℂ) (ν : Fin d)
    (x : Fin d → ℝ) : ℂ :=
  ∑ μ : Fin d, (η μ : ℂ) * partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0) x

/-- Yang-Mills Lagrangian density `ℒ_{YM} = -(1/4) Tr(F_{μν} F^{μν})`. -/
noncomputable def ymLagrangian (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin d → ℝ) : ℂ :=
  (-(1 / 4) : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d,
    ((η μ * η ν : ℝ) : ℂ) * (fieldStrength A μ ν x * fieldStrength A μ ν x).trace

/-- Frame-varied Yang-Mills equation-of-motion operator `∂^ν (V (D^μ F_{μν}) V†)`. -/
noncomputable def frameYMEOM (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ ν : Fin d, (η ν : ℂ) •
    partialDeriv ν (fun y ↦ V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ) x

theorem yangMillsDiv_def (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (ν : Fin d) (x : Fin d → ℝ) :
    yangMillsDiv η A ν x =
      ∑ μ : Fin d, (η μ : ℂ) • adjCovDeriv A μ (fieldStrength A μ ν) x := by
  rfl

theorem isYangMillsAt_def (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin d → ℝ) :
    IsYangMillsAt η A x ↔ ∀ ν : Fin d, yangMillsDiv η A ν x = 0 := Iff.rfl

theorem maxwellDiv_def (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin 1) (Fin 1) ℂ) (ν : Fin d) (x : Fin d → ℝ) :
    maxwellDiv η A ν x =
      ∑ μ : Fin d, (η μ : ℂ) * partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0) x := by
  rfl

theorem ymLagrangian_def (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin d → ℝ) :
    ymLagrangian η A x =
      (-(1 / 4) : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d,
        ((η μ * η ν : ℝ) : ℂ) * (fieldStrength A μ ν x * fieldStrength A μ ν x).trace := by
  rfl

theorem frameYMEOM_def (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ) :
    frameYMEOM η V x = ∑ ν : Fin d, (η ν : ℂ) •
      partialDeriv ν (fun y ↦ V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ) x := by
  rfl

/-- For `n = 1` (electromagnetism), `D^μ F_{μν}` reduces to the Maxwell divergence `∂^μ F_{μν}`
since `1 × 1` matrices commute. -/
theorem yangMillsDiv_fin1_eq_maxwellDiv (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin 1) (Fin 1) ℂ) {x : Fin d → ℝ}
    (hF : ∀ μ ν, DifferentiableAt ℝ (fieldStrength A μ ν) x) (ν : Fin d) :
    yangMillsDiv η A ν x 0 0 = maxwellDiv η A ν x := by
  simp only [yangMillsDiv_def, maxwellDiv_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1
  simp only [adjCovDeriv_def, matComm_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, mul_comm, sub_self, smul_zero,
    add_zero]
  exact partialDeriv_matrix_apply (hF μ ν) μ 0 0

/-- For `n = 1` (electromagnetism), `IsYangMillsAt` holds iff the Maxwell divergence vanishes for
every index `ν`. -/
theorem isYangMillsAt_fin1_iff (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin 1) (Fin 1) ℂ) {x : Fin d → ℝ}
    (hF : ∀ μ ν, DifferentiableAt ℝ (fieldStrength A μ ν) x) :
    IsYangMillsAt η A x ↔ ∀ ν : Fin d, maxwellDiv η A ν x = 0 := by
  refine forall_congr' fun ν ↦ ?_
  rw [← yangMillsDiv_fin1_eq_maxwellDiv η A hF ν]
  constructor
  · intro h; rw [h]; rfl
  · intro h; ext i j; fin_cases i; fin_cases j; exact h

/-! ### Hermiticity and regularity -/

/-- For a Hermitian matrix `M`, `Re(Tr(M^2))` equals the sum of squared moduli of its entries. -/
theorem hermitian_trace_mul_self_re_eq {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : Mᴴ = M) :
    (M * M).trace.re = ∑ i : Fin k, ∑ j : Fin k, Complex.normSq (M i j) := by
  have hij : ∀ i j, M i j * M j i = ((Complex.normSq (M i j) : ℝ) : ℂ) := fun i j ↦ by
    have h := congrArg (fun X : Matrix (Fin k) (Fin k) ℂ ↦ X j i) hM
    have hji : M j i = star (M i j) := by simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hji, Complex.star_def, Complex.mul_conj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hij, Complex.re_sum, Complex.ofReal_re]

/-- For a Hermitian matrix `M`, `Tr(M^2)` has zero imaginary part. -/
theorem hermitian_trace_mul_self_im_eq_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : Mᴴ = M) :
    (M * M).trace.im = 0 := by
  have hij : ∀ i j, M i j * M j i = ((Complex.normSq (M i j) : ℝ) : ℂ) := fun i j ↦ by
    have h := congrArg (fun X : Matrix (Fin k) (Fin k) ℂ ↦ X j i) hM
    have hji : M j i = star (M i j) := by simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hji, Complex.star_def, Complex.mul_conj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hij, Complex.im_sum, Complex.ofReal_im,
    Finset.sum_const_zero]

/-- For a nonzero Hermitian matrix `M`, `0 < Re(Tr(M^2))`. -/
theorem hermitian_trace_mul_self_re_pos_of_ne_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : Mᴴ = M) (hne : M ≠ 0) :
    0 < (M * M).trace.re := by
  have hex : ∃ i j : Fin k, M i j ≠ 0 := by
    by_contra! h0
    exact hne (Matrix.ext fun i j ↦ h0 i j)
  rcases hex with ⟨i₀, j₀, hij⟩
  rw [hermitian_trace_mul_self_re_eq hM]
  have hpos : 0 < Complex.normSq (M i₀ j₀) := Complex.normSq_pos.mpr hij
  have hle1 : Complex.normSq (M i₀ j₀) ≤ ∑ j : Fin k, Complex.normSq (M i₀ j) :=
    Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (M i₀ j)) (Finset.mem_univ j₀)
  have hle2 : (∑ j : Fin k, Complex.normSq (M i₀ j)) ≤
      ∑ i : Fin k, ∑ j : Fin k, Complex.normSq (M i j) :=
    Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (M i j))
      (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hpos (hle1.trans hle2)

/-- The adjoint covariant derivative preserves Hermiticity when both `A_μ` and `M` are
Hermitian. -/
theorem adjCovDeriv_hermitian {k : ℕ} {A : Fin d → (Fin d → ℝ) → Matrix (Fin k) (Fin k) ℂ}
    {M : (Fin d → ℝ) → Matrix (Fin k) (Fin k) ℂ} {x : Fin d → ℝ} {μ : Fin d}
    (hM_diff : DifferentiableAt ℝ M x) (hA_herm : (A μ x)ᴴ = A μ x)
    (hM_herm : ∀ᶠ y in nhds x, (M y)ᴴ = M y) :
    (adjCovDeriv A μ M x)ᴴ = adjCovDeriv A μ M x := by
  have hMx : (M x)ᴴ = M x := hM_herm.self_of_nhds
  have hdM : (partialDeriv μ M x)ᴴ = partialDeriv μ M x := by
    rw [← partialDeriv_conjTranspose hM_diff μ, partialDeriv_congr_of_eventuallyEq hM_herm μ]
  simp only [adjCovDeriv_def, matComm_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, star_def, Complex.conj_I,
    hdM, hA_herm, hMx, neg_smul, smul_sub]
  abel

/-- Regularity helper: for a `C^k` potential `A` with `m + 1 ≤ k`, `fieldStrength A μ ν` is
`C^m` at `x`. -/
theorem contDiffAt_fieldStrength {k m : ℕ∞ω}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hA : ∀ α, ContDiffAt ℝ k (A α) x) (hkm : m + 1 ≤ k) (μ ν : Fin d) :
    ContDiffAt ℝ m (fieldStrength A μ ν) x := by
  have hmk : m ≤ k := le_trans (le_add_of_nonneg_right zero_le_one) hkm
  have hd1 := contDiffAt_partialDeriv (hA ν) hkm μ
  have hd2 := contDiffAt_partialDeriv (hA μ) hkm ν
  have hμ := (hA μ).of_le hmk
  have hν := (hA ν).of_le hmk
  have hc : ContDiffAt ℝ m (fun y ↦ (I : ℂ) • matComm (A μ y) (A ν y)) x := by
    simp_rw [matComm_def]
    exact ((contDiffAt_matrix_mul hμ hν).sub (contDiffAt_matrix_mul hν hμ)).const_smul (I : ℂ)
  have hfn : fieldStrength A μ ν =
      fun y ↦ partialDeriv μ (A ν) y - partialDeriv ν (A μ) y +
        (I : ℂ) • matComm (A μ y) (A ν y) := by
    funext y
    exact fieldStrength_def A μ ν y
  rw [hfn]
  exact (hd1.sub hd2).add hc

/-- Regularity helper: for a `C^k` potential `A` with `m + 2 ≤ k`, `yangMillsDiv η A ν` is
`C^m` at `x`. -/
theorem contDiffAt_yangMillsDiv (η : Fin d → ℝ) {k m : ℕ∞ω}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hA : ∀ α, ContDiffAt ℝ k (A α) x) (hkm : m + 2 ≤ k) (ν : Fin d) :
    ContDiffAt ℝ m (yangMillsDiv η A ν) x := by
  have hm1 : (m + 1) + 1 ≤ k := by
    calc (m + 1) + 1 = m + 2 := by ring
      _ ≤ k := hkm
  have hmk : m ≤ k := le_trans (le_add_of_nonneg_right (by norm_num)) hkm
  have hfn : yangMillsDiv η A ν =
      fun y ↦ ∑ μ : Fin d, (η μ : ℂ) • adjCovDeriv A μ (fieldStrength A μ ν) y := by
    funext y
    exact yangMillsDiv_def η A ν y
  rw [hfn]
  refine ContDiffAt.sum fun μ _ ↦ ?_
  have hF : ContDiffAt ℝ (m + 1) (fieldStrength A μ ν) x :=
    contDiffAt_fieldStrength hA hm1 μ ν
  have hadj : ContDiffAt ℝ m (adjCovDeriv A μ (fieldStrength A μ ν)) x := by
    have hdF := contDiffAt_partialDeriv hF (le_refl _) μ
    have hAm := (hA μ).of_le hmk
    have hFm := hF.of_le (le_add_of_nonneg_right zero_le_one)
    have hfn' : adjCovDeriv A μ (fieldStrength A μ ν) =
        fun y ↦ partialDeriv μ (fieldStrength A μ ν) y +
          (I : ℂ) • matComm (A μ y) (fieldStrength A μ ν y) := by
      funext y
      exact adjCovDeriv_def A μ (fieldStrength A μ ν) y
    rw [hfn']
    simp_rw [matComm_def]
    exact hdF.add
      (((contDiffAt_matrix_mul hAm hFm).sub (contDiffAt_matrix_mul hFm hAm)).const_smul (I : ℂ))
  exact hadj.const_smul (η μ : ℂ)

/-- Regularity helper: for a `C^k` frame `V` with `m + 1 ≤ k`, `potOfFrame V μ` is `C^m` at
`x`. -/
theorem contDiffAt_potOfFrame {k m : ℕ∞ω}
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ k V x) (hkm : m + 1 ≤ k) (μ : Fin d) :
    ContDiffAt ℝ m (potOfFrame V μ) x := by
  have hVm : ContDiffAt ℝ m V x := hV.of_le (le_trans (le_add_of_nonneg_right zero_le_one) hkm)
  have hfn : potOfFrame V μ = fun y ↦ (-I : ℂ) • ((V y)ᴴ * partialDeriv μ V y) := by
    funext y
    exact potOfFrame_def V μ y
  rw [hfn]
  exact (contDiffAt_matrix_mul (contDiffAt_conjTranspose hVm)
    (contDiffAt_partialDeriv hV hkm μ)).const_smul (-I : ℂ)

/-- For a `C^2` Hermitian gauge potential `A`, the Yang-Mills divergence `D^μ F_{μν}` is
Hermitian. -/
theorem yangMillsDiv_hermitian (η : Fin d → ℝ)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hA : ∀ α, ContDiffAt ℝ 2 (A α) x)
    (hHerm : ∀ α, ∀ᶠ y in nhds x, (A α y)ᴴ = A α y) (ν : Fin d) :
    (yangMillsDiv η A ν x)ᴴ = yangMillsDiv η A ν x := by
  have hAev : ∀ α, ∀ᶠ y in nhds x, DifferentiableAt ℝ (A α) y := fun α ↦
    ((hA α).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hAllDiff : ∀ᶠ y in nhds x, ∀ α, DifferentiableAt ℝ (A α) y :=
    Filter.eventually_all.mpr hAev
  have hAllHerm : ∀ᶠ y in nhds x, ∀ α, ∀ᶠ z in nhds y, (A α z)ᴴ = A α z :=
    Filter.eventually_all.mpr fun α ↦ eventually_eventually_nhds.mpr (hHerm α)
  rw [yangMillsDiv_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hF_diff : DifferentiableAt ℝ (fieldStrength A μ ν) x :=
    (contDiffAt_fieldStrength hA (m := 1) (by norm_num) μ ν).differentiableAt (by simp)
  have hF_herm : ∀ᶠ y in nhds x, (fieldStrength A μ ν y)ᴴ = fieldStrength A μ ν y := by
    filter_upwards [hAllDiff, hAllHerm] with y hyD hyH
    exact fieldStrength_conjTranspose hyD hyH μ ν
  rw [Matrix.conjTranspose_smul, star_def, Complex.conj_ofReal,
    adjCovDeriv_hermitian hF_diff (hHerm μ).self_of_nhds hF_herm]

/-- For a `C^4` isometric frame `V`, `frameYMEOM η V x` is Hermitian. -/
theorem frameYMEOM_hermitian (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 4 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) :
    (frameYMEOM η V x)ᴴ = frameYMEOM η V x := by
  have hA3 : ∀ α, ContDiffAt ℝ 3 (potOfFrame V α) x := fun α ↦
    contDiffAt_potOfFrame hV (by norm_num) α
  have hA2_ev : ∀ᶠ y in nhds x, ∀ α, ContDiffAt ℝ 2 (potOfFrame V α) y :=
    Filter.eventually_all.mpr fun α ↦
      ((hA3 α).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
  have hVd_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ V y :=
    ((hV.of_le (by norm_num : (1 : ℕ∞ω) ≤ 4)).eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt (by simp)
  have hAherm_ev : ∀ᶠ y in nhds x, ∀ α, (potOfFrame V α y)ᴴ = potOfFrame V α y := by
    filter_upwards [hVd_ev, eventually_eventually_nhds.mpr hIso] with y hyV hyIso α
    exact potOfFrame_hermitian hyV hyIso α
  have hYM_herm : ∀ ν, ∀ᶠ y in nhds x,
      (yangMillsDiv η (potOfFrame V) ν y)ᴴ = yangMillsDiv η (potOfFrame V) ν y := fun ν ↦ by
    filter_upwards [hA2_ev, eventually_eventually_nhds.mpr hAherm_ev] with y hyA2 hyH
    exact yangMillsDiv_hermitian η hyA2 (fun α ↦ hyH.mono fun z hz ↦ hz α) ν
  have hVd : DifferentiableAt ℝ V x := hV.differentiableAt (by simp)
  rw [frameYMEOM_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hYM_diff : DifferentiableAt ℝ (yangMillsDiv η (potOfFrame V) ν) x :=
    (contDiffAt_yangMillsDiv η hA3 (m := 1) (by norm_num) ν).differentiableAt (by simp)
  have hconj_diff : DifferentiableAt ℝ
      (fun y ↦ V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ) x :=
    differentiableAt_matrix_mul (differentiableAt_matrix_mul hVd hYM_diff)
      (differentiableAt_conjTranspose hVd)
  have hconj_herm : ∀ᶠ y in nhds x,
      (V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ)ᴴ =
        V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ :=
    (hYM_herm ν).mono fun y hy ↦ by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hy, Matrix.mul_assoc]
  rw [Matrix.conjTranspose_smul, star_def, Complex.conj_ofReal,
    ← partialDeriv_conjTranspose hconj_diff ν,
    partialDeriv_congr_of_eventuallyEq hconj_herm ν]

/-- For a differentiable Hermitian gauge potential `A`, the Yang-Mills Lagrangian density is
real-valued (`Im ℒ_{YM} = 0`). -/
theorem ymLagrangian_im_eq_zero (η : Fin d → ℝ)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hA : ∀ α, DifferentiableAt ℝ (A α) x)
    (hHerm : ∀ α, ∀ᶠ y in nhds x, (A α y)ᴴ = A α y) :
    (ymLagrangian η A x).im = 0 := by
  have him : ∀ μ ν : Fin d,
      (((η μ * η ν : ℝ) : ℂ) *
        (fieldStrength A μ ν x * fieldStrength A μ ν x).trace).im = 0 := fun μ ν ↦ by
    have h := hermitian_trace_mul_self_im_eq_zero (fieldStrength_conjTranspose hA hHerm μ ν)
    simp [Complex.mul_im, h]
  have hsum_im : (∑ μ : Fin d, ∑ ν : Fin d,
      ((η μ * η ν : ℝ) : ℂ) * (fieldStrength A μ ν x * fieldStrength A μ ν x).trace).im = 0 := by
    simp only [Complex.im_sum, him, Finset.sum_const_zero]
  rw [ymLagrangian_def, Complex.mul_im, hsum_im]
  have hc_im : (-(1 / 4) : ℂ).im = 0 := by norm_num
  rw [hc_im]
  ring

/-! ### Infinitesimal frame variation `V(ε) = exp(i ε B) V` (Eq. 21) -/

section FrameVariation

/-- Exponential deformation `V(ε)(x) = exp((i ε) B(x)) V(x)` for a Hermitian matrix field `B`. -/
noncomputable def frameVariation (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ)
    (B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin n) ℂ :=
  open scoped Matrix.Norms.L2Operator in
  NormedSpace.exp (((I * ε : ℂ)) • B x) * V x

theorem frameVariation_def (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ)
    (B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) (x : Fin d → ℝ) :
    frameVariation V B ε x =
      (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (((I * ε : ℂ)) • B x)) * V x := by
  rfl

/-- At `ε = 0`, `frameVariation V B 0 x = V x`. -/
@[simp]
theorem frameVariation_zero (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ)
    (B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) :
    frameVariation V B 0 x = V x := by
  open scoped Matrix.Norms.L2Operator in
  simp [frameVariation, NormedSpace.exp_zero]

/-- If `B x = 0`, then `frameVariation V B ε x = V x` for every `ε`. -/
theorem frameVariation_eq_of_eq_zero {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hB0 : B x = 0) (ε : ℝ) :
    frameVariation V B ε x = V x := by
  open scoped Matrix.Norms.L2Operator in
  simp [frameVariation, hB0, NormedSpace.exp_zero]

/-- If `B` is Hermitian, `exp(i ε B)` is unitary and `frameVariation` preserves `V† V = I`. -/
theorem frameVariation_iso {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hIso : (V x)ᴴ * V x = 1) (hB : (B x)ᴴ = B x) (ε : ℝ) :
    (frameVariation V B ε x)ᴴ * frameVariation V B ε x = 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hexpH : (NormedSpace.exp (((I * ε : ℂ)) • B x))ᴴ =
      NormedSpace.exp (-(((I * ε : ℂ)) • B x)) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hB]
    congr 1
    simp [mul_comm]
  have hunit : (NormedSpace.exp (((I * ε : ℂ)) • B x))ᴴ *
      NormedSpace.exp (((I * ε : ℂ)) • B x) = 1 := by
    let X : Matrix (Fin N) (Fin N) ℂ := ((I * ε : ℂ)) • B x
    have hcomm : Commute (-X) X := Commute.neg_left (Commute.refl X)
    rw [hexpH]
    change NormedSpace.exp (-X) * NormedSpace.exp X = 1
    rw [← Matrix.exp_add_of_commute (-X) X hcomm, neg_add_cancel, NormedSpace.exp_zero]
  simp only [frameVariation, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (NormedSpace.exp _)ᴴ, hunit, Matrix.one_mul, hIso]

/-- Joint `C^k` smoothness of `(ε, x) ↦ frameVariation V B ε x` in the elementwise norm. -/
theorem contDiffAt_uncurry_frameVariation {k : ℕ∞ω}
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ k V x) (hB : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (Function.uncurry (frameVariation V B)) (ε₀, x) := by
  have hBe : ∀ i j, ContDiffAt ℝ k (fun y ↦ B y i j) x := contDiffAt_matrix_iff.mp hB
  have hVe : ∀ i j, ContDiffAt ℝ k (fun y ↦ V y i j) x := contDiffAt_matrix_iff.mp hV
  have hE : ∀ i j, ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      (open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp (((I * p.1 : ℂ)) • B p.2)) i j) (ε₀, x) :=
    contDiffAt_exp_I_smul_entries hBe
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  have hmul : (fun p : ℝ × (Fin d → ℝ) ↦ Function.uncurry (frameVariation V B) p i j) =
      fun p ↦ ∑ r : Fin N,
        (open scoped Matrix.Norms.L2Operator in
          NormedSpace.exp (((I * p.1 : ℂ)) • B p.2)) i r * V p.2 r j := by
    funext p
    simp [Function.uncurry, frameVariation, Matrix.mul_apply]
  rw [hmul]
  exact ContDiffAt.sum fun r _ ↦
    (hE i r).mul ((hVe r j).comp (ε₀, x) contDiff_snd.contDiffAt)

/-- Exact derivative `d/dε |_{ε = 0} frameVariation V B ε x = i (B x * V x)`. -/
theorem hasDerivAt_frameVariation (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ)
    (B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ frameVariation V B ε x) ((I : ℂ) • (B x * V x)) 0 := by
  have hE : HasDerivAt
      (fun ε : ℝ ↦ open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp (((I * ε : ℂ)) • B x))
      ((I : ℂ) • B x) 0 :=
    hasDerivAt_matrix_iff.mpr (hasDerivAt_exp_I_smul_entries (B x))
  have h := hasDerivAt_matrix_mul hE (hasDerivAt_const (0 : ℝ) (V x))
  have h0 : (open scoped Matrix.Norms.L2Operator in
      NormedSpace.exp (((I * (0 : ℝ) : ℂ)) • B x)) = 1 := by
    open scoped Matrix.Norms.L2Operator in
    simp [NormedSpace.exp_zero]
  simpa only [frameVariation, h0, Matrix.mul_zero, add_zero, Matrix.smul_mul] using h

/-- Linearized frame variation identity: if `δ V = i B V` with `B` Hermitian, then
`δ A_μ = -i ((δ V)† ∂_μ V + V† ∂_μ (δ V)) = V† (∂_μ B) V`. -/
theorem potVariation_of_linearized {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x) (hB : DifferentiableAt ℝ B x)
    (hBherm : (B x)ᴴ = B x) (μ : Fin d) :
    (-I : ℂ) • (((I : ℂ) • (B x * V x))ᴴ * partialDeriv μ V x +
      (V x)ᴴ * partialDeriv μ (fun y ↦ (I : ℂ) • (B y * V y)) x) =
      (V x)ᴴ * partialDeriv μ B x * V x := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hBherm, star_def, Complex.conj_I,
    partialDeriv_const_smul (I : ℂ) (differentiableAt_matrix_mul hB hV) μ,
    partialDeriv_matrix_mul hB hV μ, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mul]
  have h1 : (-I : ℂ) * (-I : ℂ) = -1 := by ring_nf; exact Complex.I_sq
  have h2 : (-I : ℂ) * (I : ℂ) = 1 := by ring_nf; rw [Complex.I_sq]; ring
  simp only [smul_add, smul_smul, h1, h2, one_smul, neg_one_smul, Matrix.mul_assoc]
  abel

/-- Entrywise Schwarz-symmetry derivative helper for `partialDeriv μ (Φ ε) x` in matrix-valued
functions, avoiding `Matrix` topological-space instance diamonds by working entrywise in `ℂ`. -/
theorem hasDerivAt_partialDeriv_matrix {m p : Type*} [Fintype m] [Fintype p]
    {Φ : ℝ → (Fin d → ℝ) → Matrix m p ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    {δΦ : (Fin d → ℝ) → Matrix m p ℂ}
    (hΦ : ∀ i j, ContDiffAt ℝ 2 (fun q : ℝ × (Fin d → ℝ) ↦ Φ q.1 q.2 i j) (ε₀, x))
    (hderiv : ∀ᶠ y in nhds x, HasDerivAt (fun ε ↦ Φ ε y) (δΦ y) ε₀)
    (hδ : DifferentiableAt ℝ δΦ x) (μ : Fin d) :
    HasDerivAt (fun ε ↦ partialDeriv μ (Φ ε) x) (partialDeriv μ δΦ x) ε₀ := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hpd : HasDerivAt (fun ε ↦ partialDeriv μ (fun y ↦ Φ ε y i j) x)
      (partialDeriv μ (fun y ↦ deriv (fun ε ↦ Φ ε y i j) ε₀) x) ε₀ :=
    hasDerivAt_partialDeriv (Φ := fun ε y ↦ Φ ε y i j) (hΦ i j) μ
  have hΦ_diff_ev : ∀ᶠ ε in nhds ε₀, DifferentiableAt ℝ (Φ ε) x := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (ε, x)) ε₀ := continuousAt_id.prodMk continuousAt_const
    have hev_all : ∀ᶠ q in nhds (ε₀, x),
        ∀ a b, ContDiffAt ℝ 2 (fun p : ℝ × (Fin d → ℝ) ↦ Φ p.1 p.2 a b) q := by
      rw [Filter.eventually_all]
      intro a
      rw [Filter.eventually_all]
      intro b
      exact (hΦ a b).eventually (by simp)
    filter_upwards [hcont.preimage_mem_nhds hev_all] with ε hε
    rw [differentiableAt_matrix_iff]
    intro a b
    have hq : DifferentiableAt ℝ (fun p : ℝ × (Fin d → ℝ) ↦ Φ p.1 p.2 a b) (ε, x) :=
      (hε a b).differentiableAt (by simp)
    have hinr : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ (ε, y)) x :=
      (differentiableAt_const ε).prodMk differentiableAt_id
    exact hq.comp x hinr
  have hev_eq : (fun ε ↦ partialDeriv μ (Φ ε) x i j) =ᶠ[nhds ε₀]
      fun ε ↦ partialDeriv μ (fun y ↦ Φ ε y i j) x :=
    hΦ_diff_ev.mono fun ε hε ↦ partialDeriv_matrix_apply hε μ i j
  have hderiv_ev : (fun y ↦ deriv (fun ε ↦ Φ ε y i j) ε₀) =ᶠ[nhds x] fun y ↦ δΦ y i j :=
    hderiv.mono fun y hy ↦ ((hasDerivAt_matrix_iff.mp hy) i j).deriv
  have hrhs :
      partialDeriv μ (fun y ↦ deriv (fun ε ↦ Φ ε y i j) ε₀) x = partialDeriv μ δΦ x i j := by
    rw [partialDeriv_congr_of_eventuallyEq hderiv_ev μ, partialDeriv_matrix_apply hδ μ i j]
  rw [hrhs] at hpd
  exact hpd.congr_of_eventuallyEq hev_eq

/-- Exact potential variation under exponential frame deformation `V(ε) = exp(i ε B) V`:
`d/dε |_{ε = 0} A_μ[V(ε)](x) = V(x)† (∂_μ B(x)) V(x)`. -/
theorem potVariation_eq {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x) (hB : ContDiffAt ℝ 2 B x)
    (hBherm : (B x)ᴴ = B x) (μ : Fin d) :
    HasDerivAt (fun ε : ℝ ↦ potOfFrame (frameVariation V B ε) μ x)
      ((V x)ᴴ * partialDeriv μ B x * V x) 0 := by
  have hVd : DifferentiableAt ℝ V x := hV.differentiableAt (by simp)
  have hBd : DifferentiableAt ℝ B x := hB.differentiableAt (by simp)
  have hV_deriv : HasDerivAt (fun ε : ℝ ↦ frameVariation V B ε x) ((I : ℂ) • (B x * V x)) 0 :=
    hasDerivAt_frameVariation V B x
  have hVh_deriv : HasDerivAt (fun ε : ℝ ↦ (frameVariation V B ε x)ᴴ)
      (((I : ℂ) • (B x * V x))ᴴ) 0 :=
    hasDerivAt_conjTranspose hV_deriv
  have hΦ_entries : ∀ i j, ContDiffAt ℝ 2
      (fun q : ℝ × (Fin d → ℝ) ↦ frameVariation V B q.1 q.2 i j) (0, x) := by
    have hΦ := contDiffAt_uncurry_frameVariation (ε₀ := 0) hV hB
    intro i j
    exact (contDiffAt_pi.mp ((contDiffAt_pi.mp hΦ) i)) j
  have hδ_diff : DifferentiableAt ℝ (fun y ↦ (I : ℂ) • (B y * V y)) x :=
    (differentiableAt_matrix_mul hBd hVd).const_smul (I : ℂ)
  have hdV_deriv : HasDerivAt (fun ε : ℝ ↦ partialDeriv μ (frameVariation V B ε) x)
      (partialDeriv μ (fun y ↦ (I : ℂ) • (B y * V y)) x) 0 :=
    hasDerivAt_partialDeriv_matrix hΦ_entries
      (Filter.Eventually.of_forall fun y ↦ hasDerivAt_frameVariation V B y) hδ_diff μ
  have hprod := hasDerivAt_matrix_const_smul (-I : ℂ) (hasDerivAt_matrix_mul hVh_deriv hdV_deriv)
  have hzero : partialDeriv μ (frameVariation V B 0) x = partialDeriv μ V x := by
    have hfun : frameVariation V B 0 = V := funext fun y ↦ frameVariation_zero V B y
    rw [hfun]
  rw [frameVariation_zero, hzero, potVariation_of_linearized hVd hBd hBherm μ] at hprod
  have hfn : (fun ε : ℝ ↦ potOfFrame (frameVariation V B ε) μ x) =
      fun ε : ℝ ↦
        (-I : ℂ) • ((frameVariation V B ε x)ᴴ * partialDeriv μ (frameVariation V B ε) x) := by
    funext ε
    exact potOfFrame_def (frameVariation V B ε) μ x
  rw [hfn]
  exact hprod

/-- Joint `C^k` smoothness of `(ε, x) ↦ potOfFrame (frameVariation V B ε) μ x` when `V` and `B`
are `C^{k + 1}`. -/
theorem contDiffAt_uncurry_potOfFrame_frameVariation {k : ℕ∞ω}
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ (k + 1) V x) (hB : ContDiffAt ℝ (k + 1) B x) (μ : Fin d) :
    ContDiffAt ℝ k
      (fun p : ℝ × (Fin d → ℝ) ↦ potOfFrame (frameVariation V B p.1) μ p.2) (ε₀, x) := by
  have hΦ : ContDiffAt ℝ (k + 1) (Function.uncurry (frameVariation V B)) (ε₀, x) :=
    contDiffAt_uncurry_frameVariation hV hB
  have hΦk : ContDiffAt ℝ k (Function.uncurry (frameVariation V B)) (ε₀, x) :=
    hΦ.of_le (le_add_of_nonneg_right zero_le_one)
  have hΦ_entries : ∀ i j, ContDiffAt ℝ (k + 1)
      (fun p : ℝ × (Fin d → ℝ) ↦ frameVariation V B p.1 p.2 i j) (ε₀, x) := fun i j ↦
    (contDiffAt_pi.mp ((contDiffAt_pi.mp hΦ) i)) j
  have hΦ_diff_ev : ∀ᶠ p in nhds (ε₀, x),
      ∀ a b, DifferentiableAt ℝ (fun q : ℝ × (Fin d → ℝ) ↦ frameVariation V B q.1 q.2 a b) p := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    exact ((hΦ_entries a b).of_le
      (le_add_of_nonneg_left bot_le : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp) |>.mono
      fun p hp ↦ hp.differentiableAt (by simp)
  have hpd_smooth : ContDiffAt ℝ k
      (fun p : ℝ × (Fin d → ℝ) ↦ partialDeriv μ (frameVariation V B p.1) p.2) (ε₀, x) := by
    refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
    let uij : ℝ × (Fin d → ℝ) → ℂ := fun p ↦ frameVariation V B p.1 p.2 i j
    have hu_ev : (fun p : ℝ × (Fin d → ℝ) ↦ partialDeriv μ (frameVariation V B p.1) p.2 i j) =ᶠ[
        nhds (ε₀, x)]
        fun p ↦ fderiv ℝ uij p (0, Pi.single μ 1) := by
      filter_upwards [hΦ_diff_ev] with p hp
      have hMatDiff : DifferentiableAt ℝ (frameVariation V B p.1) p.2 := by
        rw [differentiableAt_matrix_iff]
        intro a b
        have hinr : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ (p.1, y)) p.2 :=
          (differentiableAt_const p.1).prodMk differentiableAt_id
        exact DifferentiableAt.comp
          (g := fun q : ℝ × (Fin d → ℝ) ↦ frameVariation V B q.1 q.2 a b)
          p.2 (hp a b) hinr
      let inrCLM : (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)
      have hinr_has : HasFDerivAt (fun y : Fin d → ℝ ↦ (p.1, y)) inrCLM p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hfuij : HasFDerivAt uij (fderiv ℝ uij p) p := (hp i j).hasFDerivAt
      have hy : HasFDerivAt (fun y : Fin d → ℝ ↦ uij (p.1, y))
          ((fderiv ℝ uij p).comp inrCLM) p.2 :=
        HasFDerivAt.comp (g := uij) p.2 hfuij hinr_has
      rw [partialDeriv_matrix_apply hMatDiff μ i j, partialDeriv_def]
      change fderiv ℝ (fun y ↦ uij (p.1, y)) p.2 (Pi.single μ 1) = _
      rw [hy.fderiv]
      rfl
    have hD : ContDiffAt ℝ k (fderiv ℝ uij) (ε₀, x) := (hΦ_entries i j).fderiv_right (le_refl _)
    let applyCLM : (ℝ × (Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), Pi.single μ (1 : ℝ))
    have happ : ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
        fderiv ℝ uij p (0, Pi.single μ 1)) (ε₀, x) := by
      change ContDiffAt ℝ k (fun p ↦ applyCLM (fderiv ℝ uij p)) (ε₀, x)
      exact applyCLM.contDiff.contDiffAt.comp (ε₀, x) hD
    exact happ.congr_of_eventuallyEq hu_ev
  have hVh : ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦ (frameVariation V B p.1 p.2)ᴴ) (ε₀, x) := by
    refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
    have hij := (contDiffAt_pi.mp ((contDiffAt_pi.mp hΦk) j)) i
    exact Complex.conjCLE.contDiff.contDiffAt.comp (ε₀, x) hij
  have hmul : ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      (frameVariation V B p.1 p.2)ᴴ * partialDeriv μ (frameVariation V B p.1) p.2) (ε₀, x) := by
    refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun r _ ↦
      ((contDiffAt_pi.mp ((contDiffAt_pi.mp hVh) i)) r).mul
        ((contDiffAt_pi.mp ((contDiffAt_pi.mp hpd_smooth) r)) j)
  have hfn : (fun p : ℝ × (Fin d → ℝ) ↦ potOfFrame (frameVariation V B p.1) μ p.2) =
      fun p ↦ (-I : ℂ) •
        ((frameVariation V B p.1 p.2)ᴴ * partialDeriv μ (frameVariation V B p.1) p.2) := by
    funext p
    exact potOfFrame_def (frameVariation V B p.1) μ p.2
  rw [hfn]
  exact hmul.const_smul (-I : ℂ)

end FrameVariation

end Papers.arxiv_2210_08222.Dynamics
