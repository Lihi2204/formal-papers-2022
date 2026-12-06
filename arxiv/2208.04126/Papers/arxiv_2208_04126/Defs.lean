module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card

/-!
# Definitions and Basic API for Generalized Affine Fractal Interpolation Functions

Defines generalized affine fractal interpolation functions (FIFs), standing regularity and
positivity conditions `(A1)`–`(A6)` and `(A6')`, dyadic/N-adic subintervals, vertical scaling
matrices $M_k$ and $M'_k$, sum functions $\gamma$, oscillation functionals $O(g, U)$ and
$O_k(g, E)$, and $\varepsilon$-coordinate-square box dimensions in $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2208_04126.piecewiseLinearInterp`,
  `Papers.arxiv_2208_04126.generalizedAffineMap`,
  `Papers.arxiv_2208_04126.generalizedAffineIFS`,
  `Papers.arxiv_2208_04126.IsGeneralizedAffineFIF`.
- `Papers.arxiv_2208_04126.uniformGrid`, `Papers.arxiv_2208_04126.IsUniformGrid`,
  `Papers.arxiv_2208_04126.IsLipschitzOnIcc`, `Papers.arxiv_2208_04126.IsPositiveOnIcc`,
  `Papers.arxiv_2208_04126.NotIdenticallyZeroOnSubintervals`,
  `Papers.arxiv_2208_04126.IsVerticallyContractiveOnIcc`,
  `Papers.arxiv_2208_04126.IsSteadyOnIcc`.
- `Papers.arxiv_2208_04126.subinterval`, `Papers.arxiv_2208_04126.unitSubinterval`,
  `Papers.arxiv_2208_04126.dyadicSubinterval`,
  `Papers.arxiv_2208_04126.upperScaleBound`, `Papers.arxiv_2208_04126.lowerScaleBound`,
  `Papers.arxiv_2208_04126.upperScalingMatrix`,
  `Papers.arxiv_2208_04126.lowerScalingMatrix`,
  `Papers.arxiv_2208_04126.sampleScalingMatrix`.
- `Papers.arxiv_2208_04126.sumFunction`, `Papers.arxiv_2208_04126.sumFunctionSup`,
  `Papers.arxiv_2208_04126.sumFunctionInf`, `Papers.arxiv_2208_04126.upperLevelSum`,
  `Papers.arxiv_2208_04126.lowerLevelSum`.
- `Papers.arxiv_2208_04126.oscillationOn`, `Papers.arxiv_2208_04126.levelOscillation`,
  `Papers.arxiv_2208_04126.oscillationVec`, `Papers.arxiv_2208_04126.levelOscillationVec`.
- `Papers.arxiv_2208_04126.graphOn`, `Papers.arxiv_2208_04126.coordSquare`,
  `Papers.arxiv_2208_04126.coordSquareCount`, `Papers.arxiv_2208_04126.coordUpperBoxDim`,
  `Papers.arxiv_2208_04126.coordLowerBoxDim`, `Papers.arxiv_2208_04126.seqUpperBoxDim`,
  `Papers.arxiv_2208_04126.seqLowerBoxDim`.

## Source correspondence

- `FIF-JR.tex`:
  - Section 1: `generalizedAffineMap`, `generalizedAffineIFS`,
    `IsGeneralizedAffineFIF`, `IsUniformGrid`, `IsLipschitzOnIcc`, `IsPositiveOnIcc`.
  - Section 2: `coordSquare`, `coordSquareCount`, `coordUpperBoxDim`,
    `coordLowerBoxDim`, `seqUpperBoxDim`, `seqLowerBoxDim`, `graphOn`.
  - Section 3: `subinterval`, `unitSubinterval`,
    `dyadicSubinterval`, `upperScaleBound`, `lowerScaleBound`, `upperScalingMatrix`,
    `lowerScalingMatrix`, `sumFunction`, `sumFunctionSup`, `sumFunctionInf`,
    `upperLevelSum`, `lowerLevelSum`.
  - Section 4: `NotIdenticallyZeroOnSubintervals`, `IsSteadyOnIcc`,
    `oscillationOn`, `levelOscillation`, `oscillationVec`, `levelOscillationVec`.
  - Section 5: `sampleScalingMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Bornology Filter Set
open scoped Topology

section GeneralizedAffineFIFDefs

variable {N : ℕ}

/-- Affine segment connecting $(x_i, y_i)$ and $(x_{i+1}, y_{i+1})$ on $[x_i, x_{i+1}]$. -/
@[expose]
noncomputable def segmentInterp (x y : Fin (N + 1) → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  y i.castSucc + (y i.succ - y i.castSucc) / (x i.succ - x i.castSucc) * (t - x i.castSucc)

lemma segmentInterp_def (x y : Fin (N + 1) → ℝ) (i : Fin N) :
    segmentInterp x y i = fun t ↦
      y i.castSucc + (y i.succ - y i.castSucc) / (x i.succ - x i.castSucc) * (t - x i.castSucc) :=
  rfl

@[simp, grind =]
lemma segmentInterp_apply (x y : Fin (N + 1) → ℝ) (i : Fin N) (t : ℝ) :
    segmentInterp x y i t =
      y i.castSucc + (y i.succ - y i.castSucc) / (x i.succ - x i.castSucc) * (t - x i.castSucc) :=
  rfl

/-- Piecewise linear function $h$ interpolating $\{(x_i, y_i)\}_{i=0}^N$ on $[x_0, x_N]$,
corresponding to condition `(A2)`. -/
@[expose]
noncomputable def piecewiseLinearInterp (x y : Fin (N + 1) → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ i : Fin N, t ∈ Icc (x i.castSucc) (x i.succ) then
    segmentInterp x y h.choose t
  else
    Dynamics.fifBoundaryInterp x y t

lemma piecewiseLinearInterp_def (x y : Fin (N + 1) → ℝ) :
    piecewiseLinearInterp x y = fun t ↦ by
      classical
      exact if h : ∃ i : Fin N, t ∈ Icc (x i.castSucc) (x i.succ) then
        segmentInterp x y h.choose t
      else
        Dynamics.fifBoundaryInterp x y t :=
  rfl

/-- Vertical component $F_i(u, z) = S(L_i(u))(z - b(u)) + h(L_i(u))$ of a generalized affine
fractal interpolation function. -/
@[expose]
noncomputable def generalizedAffineMap (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (i : Fin N)
    (u z : ℝ) : ℝ :=
  S (Dynamics.fifSubMap x i u) * (z - Dynamics.fifBoundaryInterp x y u) +
    piecewiseLinearInterp x y (Dynamics.fifSubMap x i u)

lemma generalizedAffineMap_def (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (i : Fin N) :
    generalizedAffineMap x y S i = fun u z ↦
      S (Dynamics.fifSubMap x i u) * (z - Dynamics.fifBoundaryInterp x y u) +
        piecewiseLinearInterp x y (Dynamics.fifSubMap x i u) :=
  rfl

@[simp, grind =]
lemma generalizedAffineMap_apply (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (i : Fin N) (u z : ℝ) :
    generalizedAffineMap x y S i u z =
      S (Dynamics.fifSubMap x i u) * (z - Dynamics.fifBoundaryInterp x y u) +
        piecewiseLinearInterp x y (Dynamics.fifSubMap x i u) :=
  rfl

/-- Planar map $W_i(u, z) = (L_i(u), F_i(u, z))$ of the iterated function system defining a
generalized affine FIF. -/
@[expose]
noncomputable def generalizedAffineIFS (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (i : Fin N)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (Dynamics.fifSubMap x i p.1, generalizedAffineMap x y S i p.1 p.2)

lemma generalizedAffineIFS_def (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (i : Fin N) :
    generalizedAffineIFS x y S i = fun p ↦
      (Dynamics.fifSubMap x i p.1, generalizedAffineMap x y S i p.1 p.2) :=
  rfl

@[simp, grind =]
lemma generalizedAffineIFS_apply (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (i : Fin N) (p : ℝ × ℝ) :
    generalizedAffineIFS x y S i p =
      (Dynamics.fifSubMap x i p.1, generalizedAffineMap x y S i p.1 p.2) :=
  rfl

/-- Graph $\Gamma g = \{(t, g(t)) : t \in [a, b]\} \subseteq \mathbb{R} \times \mathbb{R}$ of a
function $g : \mathbb{R} \to \mathbb{R}$ on $[a, b]$. -/
@[expose]
def graphOn (a b : ℝ) (g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ ↦ (t, g t)) '' Icc a b

lemma graphOn_def (a b : ℝ) (g : ℝ → ℝ) :
    graphOn a b g = (fun t : ℝ ↦ (t, g t)) '' Icc a b :=
  rfl

@[simp, grind =]
lemma mem_graphOn_iff {a b : ℝ} {g : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ graphOn a b g ↔ ∃ t ∈ Icc a b, (t, g t) = p :=
  Iff.rfl

/-- Predicate expressing that $f$ is the generalized affine FIF on $[x_0, x_N]$ determined by the
interpolation data $(x, y)$ and vertical scaling function $S$. -/
@[expose]
def IsGeneralizedAffineFIF (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc (x 0) (x (Fin.last N))) ∧
  (∀ k : Fin (N + 1), f (x k) = y k) ∧
  (∀ i : Fin N, ∀ u ∈ Icc (x 0) (x (Fin.last N)),
    f (Dynamics.fifSubMap x i u) = generalizedAffineMap x y S i u (f u))

lemma isGeneralizedAffineFIF_def (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (f : ℝ → ℝ) :
    IsGeneralizedAffineFIF x y S f =
      (ContinuousOn f (Icc (x 0) (x (Fin.last N))) ∧
      (∀ k : Fin (N + 1), f (x k) = y k) ∧
      (∀ i : Fin N, ∀ u ∈ Icc (x 0) (x (Fin.last N)),
        f (Dynamics.fifSubMap x i u) = generalizedAffineMap x y S i u (f u))) :=
  rfl

@[simp, grind =]
lemma isGeneralizedAffineFIF_iff {x y : Fin (N + 1) → ℝ} {S : ℝ → ℝ} {f : ℝ → ℝ} :
    IsGeneralizedAffineFIF x y S f ↔
      ContinuousOn f (Icc (x 0) (x (Fin.last N))) ∧
      (∀ k : Fin (N + 1), f (x k) = y k) ∧
      (∀ i : Fin N, ∀ u ∈ Icc (x 0) (x (Fin.last N)),
        f (Dynamics.fifSubMap x i u) = generalizedAffineMap x y S i u (f u)) :=
  Iff.rfl

end GeneralizedAffineFIFDefs

section StandingConditions

/-- Uniformly spaced grid nodes $x_k = k / N$ on $[0, 1]$ for $k \in \mathrm{Fin}(N + 1)$. -/
@[expose]
noncomputable def uniformGrid (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (k : ℝ) / (N : ℝ)

lemma uniformGrid_def (N : ℕ) :
    uniformGrid N = fun k : Fin (N + 1) ↦ (k : ℝ) / (N : ℝ) :=
  rfl

@[simp, grind =]
lemma uniformGrid_apply (N : ℕ) (k : Fin (N + 1)) :
    uniformGrid N k = (k : ℝ) / (N : ℝ) :=
  rfl

/-- Condition `(A4)`: the grid nodes $x_0, \dots, x_N$ are uniformly spaced on $[x_0, x_N]$. -/
@[expose] def IsUniformGrid {N : ℕ} (x : Fin (N + 1) → ℝ) : Prop :=
  ∀ i : Fin N, x i.succ - x i.castSucc = (x (Fin.last N) - x 0) / (N : ℝ)

lemma isUniformGrid_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    IsUniformGrid x =
      (∀ i : Fin N, x i.succ - x i.castSucc = (x (Fin.last N) - x 0) / (N : ℝ)) :=
  rfl

@[simp, grind =]
lemma isUniformGrid_iff {N : ℕ} {x : Fin (N + 1) → ℝ} :
    IsUniformGrid x ↔
      ∀ i : Fin N, x i.succ - x i.castSucc = (x (Fin.last N) - x 0) / (N : ℝ) :=
  Iff.rfl

/-- Condition `(A5)`: $S$ is Lipschitz continuous on $[a, b]$ with Lipschitz constant
$\lambda_S > 0$. -/
@[expose] def IsLipschitzOnIcc (S : ℝ → ℝ) (a b lam : ℝ) : Prop :=
  0 < lam ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |S u - S v| ≤ lam * |u - v|

lemma isLipschitzOnIcc_def (S : ℝ → ℝ) (a b lam : ℝ) :
    IsLipschitzOnIcc S a b lam =
      (0 < lam ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |S u - S v| ≤ lam * |u - v|) :=
  rfl

@[simp, grind =]
lemma isLipschitzOnIcc_iff {S : ℝ → ℝ} {a b lam : ℝ} :
    IsLipschitzOnIcc S a b lam ↔
      0 < lam ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |S u - S v| ≤ lam * |u - v| :=
  Iff.rfl

/-- Condition `(A6)`: $S$ is strictly positive on $[a, b]$. -/
@[expose] def IsPositiveOnIcc (S : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u ∈ Icc a b, 0 < S u

lemma isPositiveOnIcc_def (S : ℝ → ℝ) (a b : ℝ) :
    IsPositiveOnIcc S a b = ∀ u ∈ Icc a b, 0 < S u :=
  rfl

@[simp, grind =]
lemma isPositiveOnIcc_iff {S : ℝ → ℝ} {a b : ℝ} :
    IsPositiveOnIcc S a b ↔ ∀ u ∈ Icc a b, 0 < S u :=
  Iff.rfl

/-- Condition `(A6')`: $S$ is not identically zero on any non-degenerate subinterval of $[a, b]$. -/
@[expose] def NotIdenticallyZeroOnSubintervals (S : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → ∃ t ∈ Icc u v, S t ≠ 0

lemma notIdenticallyZeroOnSubintervals_def (S : ℝ → ℝ) (a b : ℝ) :
    NotIdenticallyZeroOnSubintervals S a b =
      ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → ∃ t ∈ Icc u v, S t ≠ 0 :=
  rfl

@[simp, grind =]
lemma notIdenticallyZeroOnSubintervals_iff {S : ℝ → ℝ} {a b : ℝ} :
    NotIdenticallyZeroOnSubintervals S a b ↔
      ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → ∃ t ∈ Icc u v, S t ≠ 0 :=
  Iff.rfl

/-- Vertical contractivity condition $\lvert S(u) \rvert < 1$ on $[a, b]$. -/
@[expose] def IsVerticallyContractiveOnIcc (S : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u ∈ Icc a b, |S u| < 1

lemma isVerticallyContractiveOnIcc_def (S : ℝ → ℝ) (a b : ℝ) :
    IsVerticallyContractiveOnIcc S a b = ∀ u ∈ Icc a b, |S u| < 1 :=
  rfl

@[simp, grind =]
lemma isVerticallyContractiveOnIcc_iff {S : ℝ → ℝ} {a b : ℝ} :
    IsVerticallyContractiveOnIcc S a b ↔ ∀ u ∈ Icc a b, |S u| < 1 :=
  Iff.rfl

/-- Condition from Remark 4.13: $S$ is steady on $I = [0, 1]$ if on each subinterval
$I_i = [i/N, (i+1)/N]$, either $S(x) \ge 0$ for all $x \in I_i$ or $S(x) \le 0$ for all
$x \in I_i$. -/
@[expose] def IsSteadyOnIcc (S : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ i : Fin N,
    (∀ x ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), 0 ≤ S x) ∨
    (∀ x ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), S x ≤ 0)

lemma isSteadyOnIcc_def (S : ℝ → ℝ) (N : ℕ) :
    IsSteadyOnIcc S N =
      ∀ i : Fin N,
        (∀ x ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), 0 ≤ S x) ∨
        (∀ x ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), S x ≤ 0) :=
  rfl

@[simp, grind =]
lemma isSteadyOnIcc_iff {S : ℝ → ℝ} {N : ℕ} :
    IsSteadyOnIcc S N ↔
      ∀ i : Fin N,
        (∀ x ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), 0 ≤ S x) ∨
        (∀ x ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), S x ≤ 0) :=
  Iff.rfl

end StandingConditions

section VerticalScalingMatrices

/-- The $j$-th $N$-adic subinterval $E_j^k = [a + \frac{j}{N^k}(b-a), a + \frac{j+1}{N^k}(b-a)]$
of $[a, b]$ ($0 \le j < N^k$). -/
@[expose]
noncomputable def subinterval (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) : Set ℝ :=
  Icc (a + (j : ℝ) / (N : ℝ) ^ k * (b - a)) (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a))

lemma subinterval_def (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    subinterval N a b k j =
      Icc (a + (j : ℝ) / (N : ℝ) ^ k * (b - a)) (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)) :=
  rfl

/-- The $j$-th $N$-adic subinterval $I_j^k = [j / N^k, (j + 1) / N^k]$ of $I = [0, 1]$. -/
@[expose]
noncomputable def unitSubinterval (N : ℕ) (k : ℕ) (j : Fin (N ^ k)) : Set ℝ :=
  subinterval N 0 1 k j

lemma unitSubinterval_def (N : ℕ) (k : ℕ) (j : Fin (N ^ k)) :
    unitSubinterval N k j = subinterval N 0 1 k j :=
  rfl

/-- The $(i, j)$-th subinterval $I_{i, j}^k = (I_i)_j^k$ of $I_i = [i/N, (i+1)/N]$
($0 \le i < N$, $0 \le j < N^k$). -/
@[expose]
noncomputable def dyadicSubinterval (N : ℕ) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) : Set ℝ :=
  subinterval N ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) k j

lemma dyadicSubinterval_def (N : ℕ) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    dyadicSubinterval N k i j =
      subinterval N ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) k j :=
  rfl

/-- Upper vertical scaling bound $\overline{s}_{i,j}^k = \sup_{x \in I_{i,j}^k} \lvert S(x) \rvert$.
-/
@[expose]
noncomputable def upperScaleBound (S : ℝ → ℝ) (N k : ℕ) (i : Fin N) (j : Fin (N ^ k)) : ℝ :=
  sSup ((fun x : ℝ ↦ |S x|) '' dyadicSubinterval N k i j)

lemma upperScaleBound_def (S : ℝ → ℝ) (N k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    upperScaleBound S N k i j = sSup ((fun x : ℝ ↦ |S x|) '' dyadicSubinterval N k i j) :=
  rfl

/-- Lower vertical scaling bound
$\underline{s}_{i,j}^k = \inf_{x \in I_{i,j}^k} \lvert S(x) \rvert$. -/
@[expose]
noncomputable def lowerScaleBound (S : ℝ → ℝ) (N k : ℕ) (i : Fin N) (j : Fin (N ^ k)) : ℝ :=
  sInf ((fun x : ℝ ↦ |S x|) '' dyadicSubinterval N k i j)

lemma lowerScaleBound_def (S : ℝ → ℝ) (N k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    lowerScaleBound S N k i j = sInf ((fun x : ℝ ↦ |S x|) '' dyadicSubinterval N k i j) :=
  rfl

/-- Level-$k$ upper vertical scaling matrix $M_k$ of size $N^k \times N^k$ (`k ≥ 1`).
For row $r = i \cdot N^{k-1} + \ell$ ($0 \le i < N$, $0 \le \ell < N^{k-1}$) and column $j$,
$(M_k)_{r, j} = \overline{s}_{i,j}^k$ if $\lfloor j / N \rfloor = \ell$, and $0$ otherwise. -/
@[expose]
noncomputable def upperScalingMatrix (S : ℝ → ℝ) (N k : ℕ) :
    Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ :=
  Matrix.of fun r j : Fin (N ^ k) ↦
    if h : 0 < N ∧ j.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N then
      upperScaleBound S N k ⟨r.val / (N ^ (k - 1)), h.2.2⟩ j
    else
      0

lemma upperScalingMatrix_def (S : ℝ → ℝ) (N k : ℕ) :
    upperScalingMatrix S N k = Matrix.of fun r j : Fin (N ^ k) ↦
      if h : 0 < N ∧ j.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N then
        upperScaleBound S N k ⟨r.val / (N ^ (k - 1)), h.2.2⟩ j
      else
        0 :=
  rfl

/-- Level-$k$ lower vertical scaling matrix $M'_k$ of size $N^k \times N^k$ (`k ≥ 1`). -/
@[expose]
noncomputable def lowerScalingMatrix (S : ℝ → ℝ) (N k : ℕ) :
    Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ :=
  Matrix.of fun r j : Fin (N ^ k) ↦
    if h : 0 < N ∧ j.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N then
      lowerScaleBound S N k ⟨r.val / (N ^ (k - 1)), h.2.2⟩ j
    else
      0

lemma lowerScalingMatrix_def (S : ℝ → ℝ) (N k : ℕ) :
    lowerScalingMatrix S N k = Matrix.of fun r j : Fin (N ^ k) ↦
      if h : 0 < N ∧ j.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N then
        lowerScaleBound S N k ⟨r.val / (N ^ (k - 1)), h.2.2⟩ j
      else
        0 :=
  rfl

/-- Level-$k$ sample-point vertical scaling matrix $T_k$ obtained by replacing
$\overline{s}_{i,j}^k$ with $\lvert S(x_{i,j}^k) \rvert$ for sample points $x_{i,j}^k$. -/
@[expose]
noncomputable def sampleScalingMatrix (S : ℝ → ℝ) (N k : ℕ)
    (pt : Fin N → Fin (N ^ k) → ℝ) : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ :=
  Matrix.of fun r j : Fin (N ^ k) ↦
    if h : 0 < N ∧ j.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N then
      |S (pt ⟨r.val / (N ^ (k - 1)), h.2.2⟩ j)|
    else
      0

lemma sampleScalingMatrix_def (S : ℝ → ℝ) (N k : ℕ) (pt : Fin N → Fin (N ^ k) → ℝ) :
    sampleScalingMatrix S N k pt = Matrix.of fun r j : Fin (N ^ k) ↦
      if h : 0 < N ∧ j.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N then
        |S (pt ⟨r.val / (N ^ (k - 1)), h.2.2⟩ j)|
      else
        0 :=
  rfl

/-- Sum function $\gamma(x) = \sum_{i=0}^{N-1} \lvert S(L_i(x)) \rvert$ on $[0, 1]$. -/
@[expose]
noncomputable def sumFunction (S : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, |S (Dynamics.fifSubMap (uniformGrid N) i x)|

lemma sumFunction_def (S : ℝ → ℝ) (N : ℕ) :
    sumFunction S N = fun x : ℝ ↦ ∑ i : Fin N, |S (Dynamics.fifSubMap (uniformGrid N) i x)| :=
  rfl

@[simp, grind =]
lemma sumFunction_apply (S : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    sumFunction S N x = ∑ i : Fin N, |S (Dynamics.fifSubMap (uniformGrid N) i x)| :=
  rfl

/-- Maximum $\gamma^* = \sup_{x \in [0, 1]} \gamma(x)$ of the sum function on $I = [0, 1]$. -/
@[expose]
noncomputable def sumFunctionSup (S : ℝ → ℝ) (N : ℕ) : ℝ :=
  sSup (sumFunction S N '' Icc (0 : ℝ) 1)

lemma sumFunctionSup_def (S : ℝ → ℝ) (N : ℕ) :
    sumFunctionSup S N = sSup (sumFunction S N '' Icc (0 : ℝ) 1) :=
  rfl

/-- Minimum $\gamma_* = \inf_{x \in [0, 1]} \gamma(x)$ of the sum function on $I = [0, 1]$. -/
@[expose]
noncomputable def sumFunctionInf (S : ℝ → ℝ) (N : ℕ) : ℝ :=
  sInf (sumFunction S N '' Icc (0 : ℝ) 1)

lemma sumFunctionInf_def (S : ℝ → ℝ) (N : ℕ) :
    sumFunctionInf S N = sInf (sumFunction S N '' Icc (0 : ℝ) 1) :=
  rfl

/-- Level-$k$ upper column sum $\overline{\gamma}_k = \max_j \sum_i \overline{s}_{i,j}^k$. -/
@[expose]
noncomputable def upperLevelSum (S : ℝ → ℝ) (N k : ℕ) : ℝ :=
  sSup (Set.range fun j : Fin (N ^ k) ↦ ∑ i : Fin N, upperScaleBound S N k i j)

lemma upperLevelSum_def (S : ℝ → ℝ) (N k : ℕ) :
    upperLevelSum S N k =
      sSup (Set.range fun j : Fin (N ^ k) ↦ ∑ i : Fin N, upperScaleBound S N k i j) :=
  rfl

/-- Level-$k$ lower column sum $\underline{\gamma}_k = \min_j \sum_i \underline{s}_{i,j}^k$. -/
@[expose]
noncomputable def lowerLevelSum (S : ℝ → ℝ) (N k : ℕ) : ℝ :=
  sInf (Set.range fun j : Fin (N ^ k) ↦ ∑ i : Fin N, lowerScaleBound S N k i j)

lemma lowerLevelSum_def (S : ℝ → ℝ) (N k : ℕ) :
    lowerLevelSum S N k =
      sInf (Set.range fun j : Fin (N ^ k) ↦ ∑ i : Fin N, lowerScaleBound S N k i j) :=
  rfl

end VerticalScalingMatrices

section OscillationAndBoxDim

/-- Oscillation $O(g, U) = \sup \{ \lvert g(x') - g(x'') \rvert : x', x'' \in U \}$ of $g$ on
$U \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def oscillationOn (g : ℝ → ℝ) (U : Set ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x' ∈ U, ∃ x'' ∈ U, |g x' - g x''| = d}

lemma oscillationOn_def (g : ℝ → ℝ) (U : Set ℝ) :
    oscillationOn g U = sSup {d : ℝ | ∃ x' ∈ U, ∃ x'' ∈ U, |g x' - g x''| = d} :=
  rfl

/-- Level-$k$ total oscillation $O_k(g, [a, b]) = \sum_{j=0}^{N^k - 1} O(g, E_j^k)$ of $g$ on
$[a, b]$. -/
@[expose]
noncomputable def levelOscillation (N : ℕ) (g : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin (N ^ k), oscillationOn g (subinterval N a b k j)

lemma levelOscillation_def (N : ℕ) (g : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    levelOscillation N g a b k = ∑ j : Fin (N ^ k), oscillationOn g (subinterval N a b k j) :=
  rfl

/-- Level-$k$ oscillation vector $V(g, k) = (O(g, I_0^k), \dots, O(g, I_{N^k - 1}^k)) \in
\mathbb{R}^{N^k}$. -/
@[expose]
noncomputable def oscillationVec (N : ℕ) (g : ℝ → ℝ) (k : ℕ) : Fin (N ^ k) → ℝ :=
  fun j : Fin (N ^ k) ↦ oscillationOn g (unitSubinterval N k j)

lemma oscillationVec_def (N : ℕ) (g : ℝ → ℝ) (k : ℕ) :
    oscillationVec N g k = fun j : Fin (N ^ k) ↦ oscillationOn g (unitSubinterval N k j) :=
  rfl

@[simp, grind =]
lemma oscillationVec_apply (N : ℕ) (g : ℝ → ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    oscillationVec N g k j = oscillationOn g (unitSubinterval N k j) :=
  rfl

/-- Two-level oscillation vector $V(g, k, q) = (O_q(g, I_0^k), \dots, O_q(g, I_{N^k - 1}^k)) \in
\mathbb{R}^{N^k}$. -/
@[expose]
noncomputable def levelOscillationVec (N : ℕ) (g : ℝ → ℝ) (k q : ℕ) : Fin (N ^ k) → ℝ :=
  fun j : Fin (N ^ k) ↦
    levelOscillation N g ((j : ℝ) / (N : ℝ) ^ k) (((j : ℝ) + 1) / (N : ℝ) ^ k) q

lemma levelOscillationVec_def (N : ℕ) (g : ℝ → ℝ) (k q : ℕ) :
    levelOscillationVec N g k q = fun j : Fin (N ^ k) ↦
      levelOscillation N g ((j : ℝ) / (N : ℝ) ^ k) (((j : ℝ) + 1) / (N : ℝ) ^ k) q :=
  rfl

@[simp, grind =]
lemma levelOscillationVec_apply (N : ℕ) (g : ℝ → ℝ) (k q : ℕ) (j : Fin (N ^ k)) :
    levelOscillationVec N g k q j =
      levelOscillation N g ((j : ℝ) / (N : ℝ) ^ k) (((j : ℝ) + 1) / (N : ℝ) ^ k) q :=
  rfl

/-- The $\varepsilon$-coordinate square
$[k_1 \varepsilon, (k_1 + 1)\varepsilon] \times [k_2 \varepsilon, (k_2 + 1)\varepsilon]$ in
$\mathbb{R}^2$. -/
@[expose]
def coordSquare (ε : ℝ) (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Icc ((p.1 : ℝ) * ε) (((p.1 : ℝ) + 1) * ε) ×ˢ Icc ((p.2 : ℝ) * ε) (((p.2 : ℝ) + 1) * ε)

lemma coordSquare_def (ε : ℝ) (p : ℤ × ℤ) :
    coordSquare ε p =
      Icc ((p.1 : ℝ) * ε) (((p.1 : ℝ) + 1) * ε) ×ˢ Icc ((p.2 : ℝ) * ε) (((p.2 : ℝ) + 1) * ε) :=
  rfl

/-- Number $\mathcal{N}_E(\varepsilon)$ of $\varepsilon$-coordinate squares intersecting
$E \subseteq \mathbb{R}^2$. -/
@[expose]
noncomputable def coordSquareCount (ε : ℝ) (E : Set (ℝ × ℝ)) : ℕ :=
  Set.ncard {p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty}

lemma coordSquareCount_def (ε : ℝ) (E : Set (ℝ × ℝ)) :
    coordSquareCount ε E = Set.ncard {p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty} :=
  rfl

/-- Upper box dimension $\overline{\dim}_B E$ defined via $\varepsilon$-coordinate squares as
$\varepsilon \to 0^+$. -/
@[expose]
noncomputable def coordUpperBoxDim (E : Set (ℝ × ℝ)) : ℝ :=
  limsup (fun ε : ℝ ↦ Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε)) (𝓝[>] 0)

lemma coordUpperBoxDim_def (E : Set (ℝ × ℝ)) :
    coordUpperBoxDim E =
      limsup (fun ε : ℝ ↦ Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) :=
  rfl

/-- Lower box dimension $\underline{\dim}_B E$ defined via $\varepsilon$-coordinate squares as
$\varepsilon \to 0^+$. -/
@[expose]
noncomputable def coordLowerBoxDim (E : Set (ℝ × ℝ)) : ℝ :=
  liminf (fun ε : ℝ ↦ Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε)) (𝓝[>] 0)

lemma coordLowerBoxDim_def (E : Set (ℝ × ℝ)) :
    coordLowerBoxDim E =
      liminf (fun ε : ℝ ↦ Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) :=
  rfl

/-- Discrete-scale upper box dimension along $\varepsilon_k = N^{-k}$. -/
@[expose]
noncomputable def seqUpperBoxDim (N : ℕ) (E : Set (ℝ × ℝ)) : ℝ :=
  limsup
    (fun k : ℕ ↦ Real.log (coordSquareCount ((N : ℝ) ^ (-(k : ℤ))) E : ℝ) /
      ((k : ℝ) * Real.log N))
    atTop

lemma seqUpperBoxDim_def (N : ℕ) (E : Set (ℝ × ℝ)) :
    seqUpperBoxDim N E =
      limsup
        (fun k : ℕ ↦ Real.log (coordSquareCount ((N : ℝ) ^ (-(k : ℤ))) E : ℝ) /
          ((k : ℝ) * Real.log N))
        atTop :=
  rfl

/-- Discrete-scale lower box dimension along $\varepsilon_k = N^{-k}$. -/
@[expose]
noncomputable def seqLowerBoxDim (N : ℕ) (E : Set (ℝ × ℝ)) : ℝ :=
  liminf
    (fun k : ℕ ↦ Real.log (coordSquareCount ((N : ℝ) ^ (-(k : ℤ))) E : ℝ) /
      ((k : ℝ) * Real.log N))
    atTop

lemma seqLowerBoxDim_def (N : ℕ) (E : Set (ℝ × ℝ)) :
    seqLowerBoxDim N E =
      liminf
        (fun k : ℕ ↦ Real.log (coordSquareCount ((N : ℝ) ^ (-(k : ℤ))) E : ℝ) /
          ((k : ℝ) * Real.log N))
        atTop :=
  rfl

end OscillationAndBoxDim

end Papers.arxiv_2208_04126
