module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Core Definitions and Algorithms for `TGCR` and `nlTGCR` (`arXiv:2210.12573v1`)

Core mathematical objects and iterative algorithms from `arXiv:2210.12573v1`, formalized on
canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ I`, `Matrix I J ℝ`,
`Matrix.linearResidual`, `andersonResidual`, `HasFDerivAt`, and `HasGradientAt`) under standard
Lean axioms:

1. **Fixed-point and Anderson acceleration multi-secant operators**: fixed-point residual bridge to
   `andersonResidual`, Anderson least-squares iterate `andersonIterFromTheta`, Type-II multi-secant
   approximate inverse Jacobian update `andersonQuasiNewtonMatrix`, and zero-initial update
   `andersonZeroInitMatrix`.
2. **Linear Krylov solvers (`TGCR(m)` and `GCR`)**: Modified Gram–Schmidt loop `tgcrMGSLoop`,
   0-based Truncated Generalized Conjugate Residual recurrence (`tgcrHistory`, `tgcrX`, `tgcrR`,
   `tgcrP`, `tgcrV`, `tgcrAlpha`, `tgcrPreVec`), literal 1-based truncation variant
   `tgcrHistoryOneBased` (for source-discrepancy witness verification), and unnormalized full `GCR`
   (`gcrHistory`, `gcrX`, `gcrR`, `gcrP`).
3. **Nonlinear `nlTGCR(m)` and linearized-update variant**: sliding-window column matrices
   `nlTgcrWindowMat`, nonlinear `nlTGCR(m)` recurrence (`nlTgcrHistory`, `nlTgcrX`, `nlTgcrR`,
   `nlTgcrP`, `nlTgcrV`, `nlTgcrY`), linearized-update recurrence (`linNlTgcrHistory`,
   `linNlTgcrX`, `linNlTgcrR`, `linNlTgcrP`, `linNlTgcrV`), and quasi-Newton matrix
   `nlTgcrQuasiNewtonG`.
4. **Fréchet derivative, merit function, residual check, line search, and subsampled Newton**:
   `IsFrechetDerivativeAt` (bridged to `HasFDerivAt`), `meritPhi`, `SatisfiesResidualCheck`,
   `IsDescentDirection`, Algorithm 4 backtracking line search (`lineSearchInitStep`,
   `IsBacktrackingStep`), and Algorithm 5 subsampled exact Newton (`subsampleNewtonStep`).

## Main declarations

- `Papers.«arxiv-2210.12573».andersonIterFromTheta`,
  `Papers.«arxiv-2210.12573».andersonQuasiNewtonMatrix`,
  `Papers.«arxiv-2210.12573».andersonZeroInitMatrix`
- `Papers.«arxiv-2210.12573».tgcrMGSLoop`, `Papers.«arxiv-2210.12573».TGCRHistory`,
  `Papers.«arxiv-2210.12573».tgcrHistory`, `Papers.«arxiv-2210.12573».tgcrX`,
  `Papers.«arxiv-2210.12573».tgcrR`, `Papers.«arxiv-2210.12573».tgcrP`,
  `Papers.«arxiv-2210.12573».tgcrV`, `Papers.«arxiv-2210.12573».tgcrAlpha`,
  `Papers.«arxiv-2210.12573».tgcrPreVec`, `Papers.«arxiv-2210.12573».tgcrHistoryOneBased`,
  `Papers.«arxiv-2210.12573».gcrHistory`, `Papers.«arxiv-2210.12573».gcrX`,
  `Papers.«arxiv-2210.12573».gcrR`, `Papers.«arxiv-2210.12573».gcrP`
- `Papers.«arxiv-2210.12573».nlTgcrWinStart`, `Papers.«arxiv-2210.12573».nlTgcrWinLen`,
  `Papers.«arxiv-2210.12573».nlTgcrWindowMat`, `Papers.«arxiv-2210.12573».nlTgcrHistory`,
  `Papers.«arxiv-2210.12573».nlTgcrX`, `Papers.«arxiv-2210.12573».nlTgcrR`,
  `Papers.«arxiv-2210.12573».nlTgcrP`, `Papers.«arxiv-2210.12573».nlTgcrV`,
  `Papers.«arxiv-2210.12573».nlTgcrY`, `Papers.«arxiv-2210.12573».linNlTgcrHistory`,
  `Papers.«arxiv-2210.12573».linNlTgcrX`, `Papers.«arxiv-2210.12573».linNlTgcrR`,
  `Papers.«arxiv-2210.12573».linNlTgcrP`, `Papers.«arxiv-2210.12573».linNlTgcrV`,
  `Papers.«arxiv-2210.12573».nlTgcrQuasiNewtonG`
- `Papers.«arxiv-2210.12573».IsFrechetDerivativeAt`, `Papers.«arxiv-2210.12573».meritPhi`,
  `Papers.«arxiv-2210.12573».SatisfiesResidualCheck`,
  `Papers.«arxiv-2210.12573».IsDescentDirection`,
  `Papers.«arxiv-2210.12573».lineSearchInitStep`,
  `Papers.«arxiv-2210.12573».IsBacktrackingStep`,
  `Papers.«arxiv-2210.12573».subsampleNewtonStep`

## Source correspondence

- `intro.tex`, `\label{eq:fp}` & `background.tex`, `\label{eq:AA}`–`\label{eq:mscond}`:
  `andersonIterFromTheta`, `andersonQuasiNewtonMatrix`, `andersonZeroInitMatrix`.
- `method.tex`, `\label{alg:tgcr}` & `supplement.tex`, `\label{alg:gcr}`:
  `tgcrMGSLoop`, `tgcrHistory`, `tgcrX`, `tgcrR`, `tgcrP`, `tgcrV`, `gcrHistory`.
- `method.tex`, `\label{alg:nltgcr}`, `\label{eq:eta2nd}`, `\label{eq:Gj}`, `\label{eq:AAb0}`:
  `nlTgcrHistory`, `linNlTgcrHistory`, `meritPhi`, `SatisfiesResidualCheck`,
  `nlTgcrQuasiNewtonG`.
- `supplement.tex`, Definition 1 (lines 232–240), `\label{alg:linesearch}`,
  `\label{alg: subsample-Newton}`: `IsFrechetDerivativeAt`, `lineSearchInitStep`,
  `IsBacktrackingStep`, `subsampleNewtonStep`.

## Implementation notes

- In `supplement.tex` Definition 1 (lines 235–239), the linear Fréchet derivative at `x_0 ∈ X ⊆ S`
  is typed on the ambient normed space `S →L[ℝ] T` in `IsFrechetDerivativeAt`, matching Mathlib's
  `HasFDerivAt`.
- In `supplement.tex` `\label{alg:linesearch}` Step 2 (line 576), `IsBacktrackingStep` writes the
  directional derivative `⟪gradPhi, p⟫_ℝ` matching `method.tex` line 344 and `supplement.tex`
  line 631.

## Formalization notes

- In `method.tex` (`\label{alg:tgcr}` line 74 and `\label{alg:nltgcr}` line 213) and
  `supplement.tex` (`\label{alg:gcr}` line 261) of `arXiv:2210.12573v1`, search directions are
  0-indexed (`p_0, v_0` and outer loop `j = 0, 1, ...`), whereas the Gram–Schmidt start index is
  written with 1-based lower bound `i_0 = \max(1, j - m + 1)`. `tgcrHistory` and `nlTgcrHistory`
  use the 0-based start `(j + 1) - m = \max(0, j - m + 1)`, while `tgcrHistoryOneBased` records the
  literal `\max(1, j - m + 1)` formula for `tgcrOneBased_not_optimal_counterexample` in
  `LinearTGCR.lean` and `README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12573

open Filter Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Fixed-Point Residual and Anderson Multi-Secant Operators -/

section AndersonMultiSecant

/-- Fixed-point characterization via `andersonResidual`: `H x = x` holds if and only if the
fixed-point residual `andersonResidual H x = H x - x` vanishes. -/
theorem andersonResidual_eq_zero_iff {E : Type*} [AddCommGroup E] (H : E → E) (x : E) :
    andersonResidual H x = 0 ↔ H x = x :=
  sub_eq_zero

/-- Anderson Acceleration iterate from least-squares weight vector `θ`:
`x_{j+1} = x_j + β F(x_j) - (X_j + β F_j) θ`. -/
noncomputable def andersonIterFromTheta {I : Type*} {m : ℕ}
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (β : ℝ) (x : EuclideanSpace ℝ I)
    (XMat FMat : Matrix I (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ I :=
  x + β • F x - (XMat + β • FMat).toEuclideanLin θ

/-- Definitional unfolding of `andersonIterFromTheta`. -/
theorem andersonIterFromTheta_def {I : Type*} {m : ℕ}
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (β : ℝ) (x : EuclideanSpace ℝ I)
    (XMat FMat : Matrix I (Fin m) ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    andersonIterFromTheta F β x XMat FMat θ =
      x + β • F x - (XMat + β • FMat).toEuclideanLin θ :=
  rfl

/-- Type-II Broyden multi-secant inverse-Jacobian update:
`G_j = G_{prev} + (X_j - G_{prev} F_j) (F_j^T F_j)^{-1} F_j^T`. -/
noncomputable def andersonQuasiNewtonMatrix {I : Type*} [Fintype I] {m : ℕ}
    (GPrev : Matrix I I ℝ) (XMat FMat : Matrix I (Fin m) ℝ) : Matrix I I ℝ :=
  GPrev + (XMat - GPrev * FMat) * (FMatᵀ * FMat)⁻¹ * FMatᵀ

/-- Definitional unfolding of `andersonQuasiNewtonMatrix`. -/
theorem andersonQuasiNewtonMatrix_def {I : Type*} [Fintype I] {m : ℕ}
    (GPrev : Matrix I I ℝ) (XMat FMat : Matrix I (Fin m) ℝ) :
    andersonQuasiNewtonMatrix GPrev XMat FMat =
      GPrev + (XMat - GPrev * FMat) * (FMatᵀ * FMat)⁻¹ * FMatᵀ :=
  rfl

/-- Zero-initial (`G_{j-m} = 0`, `β = 0`) Anderson multi-secant matrix:
`G_j = X_j (F_j^T F_j)^{-1} F_j^T`. -/
noncomputable def andersonZeroInitMatrix {I : Type*} [Fintype I] {m : ℕ}
    (XMat FMat : Matrix I (Fin m) ℝ) : Matrix I I ℝ :=
  XMat * (FMatᵀ * FMat)⁻¹ * FMatᵀ

/-- Definitional unfolding of `andersonZeroInitMatrix`. -/
theorem andersonZeroInitMatrix_def {I : Type*} [Fintype I] {m : ℕ}
    (XMat FMat : Matrix I (Fin m) ℝ) :
    andersonZeroInitMatrix XMat FMat = XMat * (FMatᵀ * FMat)⁻¹ * FMatᵀ :=
  rfl

@[simp, grind =]
theorem andersonQuasiNewtonMatrix_zero {I : Type*} [Fintype I] {m : ℕ}
    (XMat FMat : Matrix I (Fin m) ℝ) :
    andersonQuasiNewtonMatrix 0 XMat FMat = andersonZeroInitMatrix XMat FMat := by
  simp [andersonQuasiNewtonMatrix_def, andersonZeroInitMatrix_def]

end AndersonMultiSecant

/-! ### 2. Linear `TGCR(m)` and `GCR` Algorithms -/

section LinearTGCRDefs

/-- History state of `TGCR(m)` and `nlTGCR(m)` storing the current iterate `x`, current residual
`r`, and direction histories `p` and `v`. -/
@[ext]
structure TGCRHistory (I : Type*) where
  /-- Current iterate vector `x_j`. -/
  x : EuclideanSpace ℝ I
  /-- Current residual vector `r_j`. -/
  r : EuclideanSpace ℝ I
  /-- History of normalized search directions `p_0, ..., p_j`. -/
  p : ℕ → EuclideanSpace ℝ I
  /-- History of normalized image directions `v_0, ..., v_j`. -/
  v : ℕ → EuclideanSpace ℝ I

section MGSLoop

variable {I : Type*} [Fintype I]

/-- Modified Gram–Schmidt orthogonalization loop used in `TGCR(m)` and `nlTGCR(m)`: starting from
`pv = (p, v)`, sequentially orthogonalizes against `(pHist (i₀ + k), vHist (i₀ + k))` for
`k = 0, ..., cnt - 1` using inner products `⟪v_cur, wHist (i₀ + k)⟫_ℝ`. -/
noncomputable def tgcrMGSLoop (pHist vHist wHist : ℕ → EuclideanSpace ℝ I) (i₀ : ℕ) :
    ℕ → EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I
  | 0, pv => pv
  | cnt + 1, pv =>
    let pv' := tgcrMGSLoop pHist vHist wHist i₀ cnt pv
    let i := i₀ + cnt
    let β := ⟪pv'.2, wHist i⟫_ℝ
    (pv'.1 - β • pHist i, pv'.2 - β • vHist i)

@[simp, grind =]
theorem tgcrMGSLoop_zero (pHist vHist wHist : ℕ → EuclideanSpace ℝ I) (i₀ : ℕ)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) :
    tgcrMGSLoop pHist vHist wHist i₀ 0 pv = pv :=
  rfl

/-- Single-step unfolding of `tgcrMGSLoop` at `cnt + 1`. -/
@[simp, grind =]
theorem tgcrMGSLoop_succ (pHist vHist wHist : ℕ → EuclideanSpace ℝ I) (i₀ cnt : ℕ)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) :
    tgcrMGSLoop pHist vHist wHist i₀ (cnt + 1) pv =
      let pv' := tgcrMGSLoop pHist vHist wHist i₀ cnt pv
      let i := i₀ + cnt
      let β := ⟪pv'.2, wHist i⟫_ℝ
      (pv'.1 - β • pHist i, pv'.2 - β • vHist i) :=
  rfl

private lemma tgcrMGSLoop_congr (p₁ p₂ v₁ v₂ w₁ w₂ : ℕ → EuclideanSpace ℝ I) (i₀ cnt : ℕ)
    (hp : ∀ i, i₀ ≤ i → i < i₀ + cnt → p₁ i = p₂ i)
    (hv : ∀ i, i₀ ≤ i → i < i₀ + cnt → v₁ i = v₂ i)
    (hw : ∀ i, i₀ ≤ i → i < i₀ + cnt → w₁ i = w₂ i)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) :
    tgcrMGSLoop p₁ v₁ w₁ i₀ cnt pv = tgcrMGSLoop p₂ v₂ w₂ i₀ cnt pv := by
  induction cnt with
  | zero => rfl
  | succ cnt ih =>
    have hprev := ih (fun i h1 h2 ↦ hp i h1 (by omega))
      (fun i h1 h2 ↦ hv i h1 (by omega)) (fun i h1 h2 ↦ hw i h1 (by omega))
    simp only [tgcrMGSLoop_succ, hprev, hp (i₀ + cnt) (by omega) (by omega),
      hv (i₀ + cnt) (by omega) (by omega), hw (i₀ + cnt) (by omega) (by omega)]

end MGSLoop

section LinearSequences

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Full history sequence of `TGCR(m)` (with 0-based sliding-window start `i₀ = (j + 1) - m`) for
solving `A x = b` from initial guess `x₀`. -/
noncomputable def tgcrHistory (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    ℕ → TGCRHistory I
  | 0 =>
    let r₀ := A.linearResidual b x₀
    let vInit := A.toEuclideanLin r₀
    let p₀ := ‖vInit‖⁻¹ • r₀
    let v₀ := ‖vInit‖⁻¹ • vInit
    { x := x₀
      r := r₀
      p := fun k ↦ if k = 0 then p₀ else 0
      v := fun k ↦ if k = 0 then v₀ else 0 }
  | j + 1 =>
    let st := tgcrHistory A b x₀ m j
    let α := ⟪st.r, st.v j⟫_ℝ
    let xNext := st.x + α • st.p j
    let rNext := st.r - α • st.v j
    let i₀ := (j + 1) - m
    let cnt := (j + 1) - i₀
    let pv := tgcrMGSLoop st.p st.v (fun i ↦ A.toEuclideanLin (st.p i)) i₀ cnt
      (rNext, A.toEuclideanLin rNext)
    let pNext := ‖pv.2‖⁻¹ • pv.1
    let vNext := ‖pv.2‖⁻¹ • pv.2
    { x := xNext
      r := rNext
      p := fun k ↦ if k = j + 1 then pNext else st.p k
      v := fun k ↦ if k = j + 1 then vNext else st.v k }

/-- The `j`-th iterate `x_j` generated by `TGCR(m)`. -/
noncomputable def tgcrX (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I :=
  (tgcrHistory A b x₀ m j).x

/-- The `j`-th residual vector `r_j` generated by `TGCR(m)`. -/
noncomputable def tgcrR (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I :=
  (tgcrHistory A b x₀ m j).r

/-- The `j`-th search direction `p_j` generated by `TGCR(m)`. -/
noncomputable def tgcrP (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I :=
  (tgcrHistory A b x₀ m j).p j

/-- The `j`-th orthonormalized image vector `v_j` generated by `TGCR(m)`. -/
noncomputable def tgcrV (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I :=
  (tgcrHistory A b x₀ m j).v j

/-- The `j`-th step scalar `α_j = ⟪r_j, v_j⟫_ℝ` in `TGCR(m)`. -/
noncomputable def tgcrAlpha (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) : ℝ :=
  ⟪tgcrR A b x₀ m j, tgcrV A b x₀ m j⟫_ℝ

/-- Definitional unfolding of `tgcrAlpha`. -/
theorem tgcrAlpha_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrAlpha A b x₀ m j = ⟪tgcrR A b x₀ m j, tgcrV A b x₀ m j⟫_ℝ :=
  rfl

private lemma tgcrHistory_p_eq_of_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ)
    {k j : ℕ} (hkj : k ≤ j) :
    (tgcrHistory A b x₀ m j).p k = tgcrP A b x₀ m k := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih =>
    simp only [tgcrHistory]
    split_ifs with h
    · omega
    · exact ih

private lemma tgcrHistory_v_eq_of_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ)
    {k j : ℕ} (hkj : k ≤ j) :
    (tgcrHistory A b x₀ m j).v k = tgcrV A b x₀ m k := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih =>
    simp only [tgcrHistory]
    split_ifs with h
    · omega
    · exact ih

/-- Pre-normalized Modified Gram–Schmidt pair `(p, v)` produced at the end of step `j` of `TGCR(m)`
before dividing by `‖v‖`. -/
noncomputable def tgcrPreVec (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I × EuclideanSpace ℝ I :=
  let rNext := tgcrR A b x₀ m (j + 1)
  let i₀ := (j + 1) - m
  let cnt := (j + 1) - i₀
  tgcrMGSLoop (tgcrP A b x₀ m) (tgcrV A b x₀ m)
    (fun i ↦ A.toEuclideanLin (tgcrP A b x₀ m i)) i₀ cnt (rNext, A.toEuclideanLin rNext)

/-- Definitional unfolding of `tgcrPreVec`. -/
theorem tgcrPreVec_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrPreVec A b x₀ m j =
      let rNext := tgcrR A b x₀ m (j + 1)
      let i₀ := (j + 1) - m
      let cnt := (j + 1) - i₀
      tgcrMGSLoop (tgcrP A b x₀ m) (tgcrV A b x₀ m)
        (fun i ↦ A.toEuclideanLin (tgcrP A b x₀ m i)) i₀ cnt (rNext, A.toEuclideanLin rNext) :=
  rfl

@[simp, grind =]
theorem tgcrX_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    tgcrX A b x₀ m 0 = x₀ :=
  rfl

@[simp, grind =]
theorem tgcrR_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    tgcrR A b x₀ m 0 = A.linearResidual b x₀ :=
  rfl

@[simp, grind =]
theorem tgcrP_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    tgcrP A b x₀ m 0 = ‖A.toEuclideanLin (A.linearResidual b x₀)‖⁻¹ • A.linearResidual b x₀ := by
  simp [tgcrP, tgcrHistory]

@[simp, grind =]
theorem tgcrV_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    tgcrV A b x₀ m 0 =
      ‖A.toEuclideanLin (A.linearResidual b x₀)‖⁻¹ • A.toEuclideanLin (A.linearResidual b x₀) := by
  simp [tgcrV, tgcrHistory]

/-- Iterate update recurrence `x_{j+1} = x_j + α_j p_j` of `TGCR(m)`. -/
@[simp, grind =]
theorem tgcrX_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrX A b x₀ m (j + 1) = tgcrX A b x₀ m j + tgcrAlpha A b x₀ m j • tgcrP A b x₀ m j :=
  rfl

/-- Residual update recurrence `r_{j+1} = r_j - α_j v_j` of `TGCR(m)`. -/
@[simp, grind =]
theorem tgcrR_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrR A b x₀ m (j + 1) = tgcrR A b x₀ m j - tgcrAlpha A b x₀ m j • tgcrV A b x₀ m j :=
  rfl

/-- Normalized search-direction recurrence `p_{j+1} = ‖v‖⁻¹ • p` of `TGCR(m)`. -/
theorem tgcrP_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrP A b x₀ m (j + 1) = ‖(tgcrPreVec A b x₀ m j).2‖⁻¹ • (tgcrPreVec A b x₀ m j).1 := by
  simp only [tgcrP, tgcrHistory, ↓reduceIte, tgcrPreVec_def]
  have heq := tgcrMGSLoop_congr
    (tgcrHistory A b x₀ m j).p (tgcrP A b x₀ m)
    (tgcrHistory A b x₀ m j).v (tgcrV A b x₀ m)
    (fun i ↦ A.toEuclideanLin ((tgcrHistory A b x₀ m j).p i))
    (fun i ↦ A.toEuclideanLin (tgcrP A b x₀ m i))
    ((j + 1) - m) ((j + 1) - ((j + 1) - m))
    (fun i _ hi2 ↦ tgcrHistory_p_eq_of_le A b x₀ m (by omega))
    (fun i _ hi2 ↦ tgcrHistory_v_eq_of_le A b x₀ m (by omega))
    (fun i _ hi2 ↦ congrArg A.toEuclideanLin (tgcrHistory_p_eq_of_le A b x₀ m (by omega)))
    (tgcrR A b x₀ m (j + 1), A.toEuclideanLin (tgcrR A b x₀ m (j + 1)))
  exact congrArg (fun pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ ‖pv.2‖⁻¹ • pv.1) heq

/-- Normalized image-direction recurrence `v_{j+1} = ‖v‖⁻¹ • v` of `TGCR(m)`. -/
theorem tgcrV_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrV A b x₀ m (j + 1) = ‖(tgcrPreVec A b x₀ m j).2‖⁻¹ • (tgcrPreVec A b x₀ m j).2 := by
  simp only [tgcrV, tgcrHistory, ↓reduceIte, tgcrPreVec_def]
  have heq := tgcrMGSLoop_congr
    (tgcrHistory A b x₀ m j).p (tgcrP A b x₀ m)
    (tgcrHistory A b x₀ m j).v (tgcrV A b x₀ m)
    (fun i ↦ A.toEuclideanLin ((tgcrHistory A b x₀ m j).p i))
    (fun i ↦ A.toEuclideanLin (tgcrP A b x₀ m i))
    ((j + 1) - m) ((j + 1) - ((j + 1) - m))
    (fun i _ hi2 ↦ tgcrHistory_p_eq_of_le A b x₀ m (by omega))
    (fun i _ hi2 ↦ tgcrHistory_v_eq_of_le A b x₀ m (by omega))
    (fun i _ hi2 ↦ congrArg A.toEuclideanLin (tgcrHistory_p_eq_of_le A b x₀ m (by omega)))
    (tgcrR A b x₀ m (j + 1), A.toEuclideanLin (tgcrR A b x₀ m (j + 1)))
  exact congrArg (fun pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ ‖pv.2‖⁻¹ • pv.2) heq

/-- Literal 1-based start-index `i₀ = max 1 ((j + 1) - m)` variant of `TGCR(m)`, retained to
demonstrate that skipping index `0` omits orthogonalization against `v_0`. -/
noncomputable def tgcrHistoryOneBased (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    ℕ → TGCRHistory I
  | 0 => tgcrHistory A b x₀ m 0
  | j + 1 =>
    let st := tgcrHistoryOneBased A b x₀ m j
    let α := ⟪st.r, st.v j⟫_ℝ
    let xNext := st.x + α • st.p j
    let rNext := st.r - α • st.v j
    let i₀ := max 1 ((j + 1) - m)
    let cnt := (j + 1) - i₀
    let pv := tgcrMGSLoop st.p st.v (fun i ↦ A.toEuclideanLin (st.p i)) i₀ cnt
      (rNext, A.toEuclideanLin rNext)
    let pNext := ‖pv.2‖⁻¹ • pv.1
    let vNext := ‖pv.2‖⁻¹ • pv.2
    { x := xNext
      r := rNext
      p := fun k ↦ if k = j + 1 then pNext else st.p k
      v := fun k ↦ if k = j + 1 then vNext else st.v k }

/-- Unnormalized full Generalized Conjugate Residual (`GCR`) recurrence with 0-based sum over
`i ∈ {0, ..., j}`. -/
noncomputable def gcrHistory (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ℕ → TGCRHistory I
  | 0 =>
    let r₀ := A.linearResidual b x₀
    { x := x₀
      r := r₀
      p := fun k ↦ if k = 0 then r₀ else 0
      v := fun k ↦ if k = 0 then A.toEuclideanLin r₀ else 0 }
  | j + 1 =>
    let st := gcrHistory A b x₀ j
    let apj := A.toEuclideanLin (st.p j)
    let α := ⟪st.r, apj⟫_ℝ / ⟪apj, apj⟫_ℝ
    let xNext := st.x + α • st.p j
    let rNext := st.r - α • apj
    let arNext := A.toEuclideanLin rNext
    let pNext := rNext - ∑ i ∈ Finset.range (j + 1),
      (⟪arNext, A.toEuclideanLin (st.p i)⟫_ℝ /
        ⟪A.toEuclideanLin (st.p i), A.toEuclideanLin (st.p i)⟫_ℝ) • st.p i
    { x := xNext
      r := rNext
      p := fun k ↦ if k = j + 1 then pNext else st.p k
      v := fun k ↦ if k = j + 1 then A.toEuclideanLin pNext else st.v k }

/-- The `j`-th iterate `x_j` of unnormalized `GCR`. -/
noncomputable def gcrX (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    EuclideanSpace ℝ I :=
  (gcrHistory A b x₀ j).x

/-- The `j`-th residual `r_j` of unnormalized `GCR`. -/
noncomputable def gcrR (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    EuclideanSpace ℝ I :=
  (gcrHistory A b x₀ j).r

/-- The `j`-th search direction `p_j` of unnormalized `GCR`. -/
noncomputable def gcrP (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    EuclideanSpace ℝ I :=
  (gcrHistory A b x₀ j).p j

end LinearSequences

end LinearTGCRDefs

/-! ### 3. Nonlinear `nlTGCR(m)`, Linearized Variant, and Quasi-Newton Matrix -/

section NonlinearTGCRDefs

/-- Sliding-window start index `i₀ = (j + 1) - m` at outer step `j` of `nlTGCR(m)`. -/
def nlTgcrWinStart (m j : ℕ) : ℕ :=
  (j + 1) - m

/-- Sliding-window column count `(j + 1) - ((j + 1) - m) = min (j + 1) m` at step `j`. -/
def nlTgcrWinLen (m j : ℕ) : ℕ :=
  (j + 1) - nlTgcrWinStart m j

@[simp, grind =]
theorem nlTgcrWinStart_def (m j : ℕ) : nlTgcrWinStart m j = (j + 1) - m :=
  rfl

@[simp, grind =]
theorem nlTgcrWinLen_def (m j : ℕ) : nlTgcrWinLen m j = (j + 1) - ((j + 1) - m) :=
  rfl

/-- Window matrix `[u_{i₀}, ..., u_j] : Matrix I (Fin (nlTgcrWinLen m j)) ℝ` extracted from a
vector history `u : ℕ → EuclideanSpace ℝ I`. -/
def nlTgcrWindowMat {I : Type*} (u : ℕ → EuclideanSpace ℝ I) (m j : ℕ) :
    Matrix I (Fin (nlTgcrWinLen m j)) ℝ :=
  Matrix.of fun row (col : Fin (nlTgcrWinLen m j)) ↦
    (u (nlTgcrWinStart m j + col.1)).ofLp row

@[simp, grind =]
theorem nlTgcrWindowMat_apply {I : Type*} (u : ℕ → EuclideanSpace ℝ I) (m j : ℕ) (row : I)
    (col : Fin (nlTgcrWinLen m j)) :
    nlTgcrWindowMat u m j row col = (u (nlTgcrWinStart m j + col.1)).ofLp row :=
  rfl

/-- Quasi-Newton approximate inverse Jacobian `G_j = P_j V_j^T` of `nlTGCR(m)`. -/
def nlTgcrQuasiNewtonG {I K : Type*} [Fintype K] (PMat VMat : Matrix I K ℝ) : Matrix I I ℝ :=
  PMat * VMatᵀ

/-- Definitional unfolding of `nlTgcrQuasiNewtonG`. -/
theorem nlTgcrQuasiNewtonG_def {I K : Type*} [Fintype K] (PMat VMat : Matrix I K ℝ) :
    nlTgcrQuasiNewtonG PMat VMat = PMat * VMatᵀ :=
  rfl

section NonlinearSequences

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Full history sequence of nonlinear `nlTGCR(m)` for solving `F x = 0` with exact directional
Jacobian operator `J`. -/
noncomputable def nlTgcrHistory (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    ℕ → TGCRHistory I
  | 0 =>
    let r₀ := -F x₀
    let vInit := (J x₀).toEuclideanLin r₀
    let p₀ := ‖vInit‖⁻¹ • r₀
    let v₀ := ‖vInit‖⁻¹ • vInit
    { x := x₀
      r := r₀
      p := fun k ↦ if k = 0 then p₀ else 0
      v := fun k ↦ if k = 0 then v₀ else 0 }
  | j + 1 =>
    let st := nlTgcrHistory F J x₀ m j
    let PMat := nlTgcrWindowMat st.p m j
    let VMat := nlTgcrWindowMat st.v m j
    let y := VMatᵀ.toEuclideanLin st.r
    let xNext := st.x + PMat.toEuclideanLin y
    let rNext := -F xNext
    let i₀ := nlTgcrWinStart m j
    let cnt := nlTgcrWinLen m j
    let pv := tgcrMGSLoop st.p st.v st.v i₀ cnt (rNext, (J xNext).toEuclideanLin rNext)
    let pNext := ‖pv.2‖⁻¹ • pv.1
    let vNext := ‖pv.2‖⁻¹ • pv.2
    { x := xNext
      r := rNext
      p := fun k ↦ if k = j + 1 then pNext else st.p k
      v := fun k ↦ if k = j + 1 then vNext else st.v k }

/-- The `j`-th iterate `x_j` of nonlinear `nlTGCR(m)`. -/
noncomputable def nlTgcrX (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I :=
  (nlTgcrHistory F J x₀ m j).x

/-- The `j`-th residual `r_j = -F(x_j)` of nonlinear `nlTGCR(m)`. -/
noncomputable def nlTgcrR (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I :=
  (nlTgcrHistory F J x₀ m j).r

/-- The `j`-th search direction `p_j` of nonlinear `nlTGCR(m)`. -/
noncomputable def nlTgcrP (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I :=
  (nlTgcrHistory F J x₀ m j).p j

/-- The `j`-th orthonormalized direction `v_j` of nonlinear `nlTGCR(m)`. -/
noncomputable def nlTgcrV (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ I :=
  (nlTgcrHistory F J x₀ m j).v j

/-- The `j`-th projection coefficient vector `y_j = V_j^T r_j` of nonlinear `nlTGCR(m)`. -/
noncomputable def nlTgcrY (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    EuclideanSpace ℝ (Fin (nlTgcrWinLen m j)) :=
  (nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j)ᵀ.toEuclideanLin
    (nlTgcrR F J x₀ m j)

/-- Linearized-update variant of `nlTGCR(m)`, updating residuals via `r_{j+1} = r_j - V_j y_j` and
evaluating Jacobian-vector products at fixed `J₀`. -/
noncomputable def linNlTgcrHistory (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m : ℕ) : ℕ → TGCRHistory I
  | 0 =>
    let r₀ := -F x₀
    let vInit := J₀.toEuclideanLin r₀
    let p₀ := ‖vInit‖⁻¹ • r₀
    let v₀ := ‖vInit‖⁻¹ • vInit
    { x := x₀
      r := r₀
      p := fun k ↦ if k = 0 then p₀ else 0
      v := fun k ↦ if k = 0 then v₀ else 0 }
  | j + 1 =>
    let st := linNlTgcrHistory F J₀ x₀ m j
    let PMat := nlTgcrWindowMat st.p m j
    let VMat := nlTgcrWindowMat st.v m j
    let y := VMatᵀ.toEuclideanLin st.r
    let xNext := st.x + PMat.toEuclideanLin y
    let rNext := st.r - VMat.toEuclideanLin y
    let i₀ := nlTgcrWinStart m j
    let cnt := nlTgcrWinLen m j
    let pv := tgcrMGSLoop st.p st.v st.v i₀ cnt (rNext, J₀.toEuclideanLin rNext)
    let pNext := ‖pv.2‖⁻¹ • pv.1
    let vNext := ‖pv.2‖⁻¹ • pv.2
    { x := xNext
      r := rNext
      p := fun k ↦ if k = j + 1 then pNext else st.p k
      v := fun k ↦ if k = j + 1 then vNext else st.v k }

/-- The `j`-th iterate `x_j` of the linearized-update variant of `nlTGCR(m)`. -/
noncomputable def linNlTgcrX (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) : EuclideanSpace ℝ I :=
  (linNlTgcrHistory F J₀ x₀ m j).x

/-- The `j`-th linearized residual `r_j` of `linNlTgcrHistory`. -/
noncomputable def linNlTgcrR (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) : EuclideanSpace ℝ I :=
  (linNlTgcrHistory F J₀ x₀ m j).r

/-- The `j`-th search direction `p_j` of `linNlTgcrHistory`. -/
noncomputable def linNlTgcrP (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) : EuclideanSpace ℝ I :=
  (linNlTgcrHistory F J₀ x₀ m j).p j

/-- The `j`-th orthonormalized image direction `v_j` of `linNlTgcrHistory`. -/
noncomputable def linNlTgcrV (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) : EuclideanSpace ℝ I :=
  (linNlTgcrHistory F J₀ x₀ m j).v j

end NonlinearSequences

end NonlinearTGCRDefs

/-! ### 4. Fréchet Derivative, Merit Function, Residual Check, Line Search & Subsampled Newton -/

section ConvergenceAndStochasticDefs

/-- Fréchet derivative predicate on an open subset `X ⊆ S`: for `x₀ ∈ X`, a continuous linear
operator `D : S →L[ℝ] T` satisfies `lim_{h → 0} ‖f(x₀ + h) - f(x₀) - D(h)‖ / ‖h‖ = 0`. -/
def IsFrechetDerivativeAt {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (X : Set S) (f : S → T) (x₀ : S) (D : S →L[ℝ] T) : Prop :=
  IsOpen X ∧ x₀ ∈ X ∧
    Tendsto (fun h : S ↦ ‖f (x₀ + h) - f x₀ - D h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0)

/-- Definitional unfolding of `IsFrechetDerivativeAt`. -/
theorem isFrechetDerivativeAt_def {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (X : Set S) (f : S → T) (x₀ : S) (D : S →L[ℝ] T) :
    IsFrechetDerivativeAt X f x₀ D =
      (IsOpen X ∧ x₀ ∈ X ∧
        Tendsto (fun h : S ↦ ‖f (x₀ + h) - f x₀ - D h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0)) :=
  rfl

/-- Equivalence between `IsFrechetDerivativeAt` and Mathlib's `HasFDerivAt`. -/
@[simp, grind =]
theorem isFrechetDerivativeAt_iff_hasFDerivAt {S T : Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {X : Set S} {f : S → T} {x₀ : S} {D : S →L[ℝ] T} :
    IsFrechetDerivativeAt X f x₀ D ↔ IsOpen X ∧ x₀ ∈ X ∧ HasFDerivAt f D x₀ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [hasFDerivAt_iff_tendsto]
  have hadd : Continuous fun h : S ↦ x₀ + h := continuous_const.add continuous_id
  have hhomeo : Tendsto (fun h : S ↦ x₀ + h) (𝓝[≠] (0 : S)) (𝓝 x₀) := by
    have ht := hadd.tendsto (0 : S)
    rw [add_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    have hev := h ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    by_cases hxeq : x = x₀
    · subst hxeq; simp [hε]
    · have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxeq
      have hdist : dist (x - x₀) 0 < δ := by simpa [dist_eq_norm] using hx
      have hb : dist (‖f (x₀ + (x - x₀)) - f x₀ - D (x - x₀)‖ / ‖x - x₀‖) 0 < ε := hball hdist hne
      have heq : ‖x - x₀‖⁻¹ * ‖f x - f x₀ - D (x - x₀)‖ =
          ‖f (x₀ + (x - x₀)) - f x₀ - D (x - x₀)‖ / ‖x - x₀‖ := by
        rw [add_sub_cancel, div_eq_inv_mul]
      rw [dist_zero_right, heq]
      rw [dist_zero_right] at hb
      exact hb
  · intro h
    have hcomp : Tendsto (fun h : S ↦ ‖(x₀ + h) - x₀‖⁻¹ * ‖f (x₀ + h) - f x₀ - D ((x₀ + h) - x₀)‖)
        (𝓝[≠] (0 : S)) (𝓝 0) := h.comp hhomeo
    refine hcomp.congr fun h ↦ ?_
    rw [add_sub_cancel_left, div_eq_inv_mul]

/-- Least-squares merit function `φ(x) = (1 / 2) ‖F(x)‖^2`. -/
noncomputable def meritPhi {E F : Type*} [SeminormedAddCommGroup F] (opF : E → F) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖opF x‖ ^ 2

/-- Definitional unfolding of `meritPhi`. -/
theorem meritPhi_def {E F : Type*} [SeminormedAddCommGroup F] (opF : E → F) (x : E) :
    meritPhi opF x = (1 / 2 : ℝ) * ‖opF x‖ ^ 2 :=
  rfl

@[simp]
theorem meritPhi_nonneg {E F : Type*} [SeminormedAddCommGroup F] (opF : E → F) (x : E) :
    0 ≤ meritPhi opF x := by
  unfold meritPhi; positivity

@[simp, grind =]
theorem meritPhi_eq_zero_iff {E F : Type*} [NormedAddCommGroup F] (opF : E → F) (x : E) :
    meritPhi opF x = 0 ↔ opF x = 0 := by
  simp [meritPhi_def]

/-- Inexact-Newton residual check condition `‖J p + F(x)‖ ≤ η ‖F(x)‖`. -/
def SatisfiesResidualCheck {E F : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [Module ℝ F]
    (opF : E → F) (J : E →ₗ[ℝ] F) (η : ℝ) (x p : E) : Prop :=
  ‖J p + opF x‖ ≤ η * ‖opF x‖

/-- Definitional unfolding of `SatisfiesResidualCheck`. -/
theorem satisfiesResidualCheck_def {E F : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [Module ℝ F]
    (opF : E → F) (J : E →ₗ[ℝ] F) (η : ℝ) (x p : E) :
    SatisfiesResidualCheck opF J η x p = (‖J p + opF x‖ ≤ η * ‖opF x‖) :=
  rfl

@[simp, grind =]
theorem satisfiesResidualCheck_iff {E F : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [Module ℝ F]
    {opF : E → F} {J : E →ₗ[ℝ] F} {η : ℝ} {x p : E} :
    SatisfiesResidualCheck opF J η x p ↔ ‖J p + opF x‖ ≤ η * ‖opF x‖ :=
  Iff.rfl

/-- Strict descent-direction predicate `⟪gradPhi, p⟫_ℝ < 0` on a real inner product space. -/
def IsDescentDirection {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradPhi p : E) : Prop :=
  ⟪gradPhi, p⟫_ℝ < 0

/-- Definitional unfolding of `IsDescentDirection`. -/
theorem isDescentDirection_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradPhi p : E) :
    IsDescentDirection gradPhi p = (⟪gradPhi, p⟫_ℝ < 0) :=
  rfl

@[simp, grind =]
theorem isDescentDirection_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {gradPhi p : E} :
    IsDescentDirection gradPhi p ↔ ⟪gradPhi, p⟫_ℝ < 0 :=
  Iff.rfl

/-- Initial backtracking trial step size `β₀ = max 1 (εStar * |⟪∇φ(x), p⟫_ℝ| / ‖p‖^2)`. -/
noncomputable def lineSearchInitStep {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradPhi p : E) (εStar : ℝ) : ℝ :=
  max 1 (εStar * |⟪gradPhi, p⟫_ℝ| / ‖p‖ ^ 2)

/-- Definitional unfolding of `lineSearchInitStep`. -/
theorem lineSearchInitStep_def {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradPhi p : E) (εStar : ℝ) :
    lineSearchInitStep gradPhi p εStar = max 1 (εStar * |⟪gradPhi, p⟫_ℝ| / ‖p‖ ^ 2) :=
  rfl

/-- Valid finite-step output `β_n` of Armijo backtracking line search: starting from
`β_0 = lineSearchInitStep gradPhi p εStar`, each rejected trial `β_t` (`t < k`) fails Armijo and is
shrunk into `[θMin * β_t, θMax * β_t]`, and `β_k = β_n` is accepted by Armijo. -/
def IsBacktrackingStep {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (gradPhi : E) (x p : E) (α εStar θMin θMax βOut : ℝ) : Prop :=
  ∃ (k : ℕ) (βSeq : ℕ → ℝ),
    βSeq 0 = lineSearchInitStep gradPhi p εStar ∧
    βSeq k = βOut ∧
    (∀ t < k, φ (x + βSeq t • p) > φ x + α * βSeq t * ⟪gradPhi, p⟫_ℝ ∧
      θMin * βSeq t ≤ βSeq (t + 1) ∧ βSeq (t + 1) ≤ θMax * βSeq t) ∧
    φ (x + βOut • p) ≤ φ x + α * βOut * ⟪gradPhi, p⟫_ℝ

/-- Definitional unfolding of `IsBacktrackingStep`. -/
theorem isBacktrackingStep_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (gradPhi : E) (x p : E) (α εStar θMin θMax βOut : ℝ) :
    IsBacktrackingStep φ gradPhi x p α εStar θMin θMax βOut =
      ∃ (k : ℕ) (βSeq : ℕ → ℝ),
        βSeq 0 = lineSearchInitStep gradPhi p εStar ∧
        βSeq k = βOut ∧
        (∀ t < k, φ (x + βSeq t • p) > φ x + α * βSeq t * ⟪gradPhi, p⟫_ℝ ∧
          θMin * βSeq t ≤ βSeq (t + 1) ∧ βSeq (t + 1) ≤ θMax * βSeq t) ∧
        φ (x + βOut • p) ≤ φ x + α * βOut * ⟪gradPhi, p⟫_ℝ :=
  rfl

/-- Single iteration of Subsampled Exact Newton: `x_{i+1} = x_i - s_i JSub⁻¹ FSub`. -/
noncomputable def subsampleNewtonStep {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℝ I) (s : ℝ) (JSub : Matrix I I ℝ) (FSub : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  x - s • JSub⁻¹.toEuclideanLin FSub

/-- Definitional unfolding of `subsampleNewtonStep`. -/
theorem subsampleNewtonStep_def {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℝ I) (s : ℝ) (JSub : Matrix I I ℝ) (FSub : EuclideanSpace ℝ I) :
    subsampleNewtonStep x s JSub FSub = x - s • JSub⁻¹.toEuclideanLin FSub :=
  rfl

end ConvergenceAndStochasticDefs

end Papers.arxiv_2210_12573
