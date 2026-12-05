module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina N. Aleeva, Rifkhat Zh. Aleev,
   "Parallelism Resource of Numerical Algorithms. Version 1", arXiv:2207.11915 (v1),
   https://arxiv.org/abs/2207.11915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2207_11915.QParallelismResource
import Mathlib.Tactic

/-!
# The Jacobi Method for a System of Grid Equations: $Q$-Determinant and Height

This module formalizes Subsections 3.3.1 through 3.3.3 of Valentina N. Aleeva and
Rifkhat Zh. Aleev, *"Parallelism Resource of Numerical Algorithms. Version 1"*
(`arXiv:2207.11915v1`), under standard Lean axioms: the five-point linear grid system on a
$K \times J$ mesh, its concrete 2D discrete Poisson stencil instantiation, the Manhattan domain of
dependence, the untruncated conditional-infinite $Q$-determinant representation
`jacobiGridQDetRep` (and genuinely `ParamTuple 2`-parameterized `jacobiGridParamQDet`), semantic
evaluation, realizability, exact nesting levels, and algorithm height
$D_{\mathcal{J}} = 5n_0 + 3 + \lceil \log_2(KJ) \rceil$ (for $KJ \ge 2$) alongside $1 \times 1$
boundary-stabilization counterexamples for Lemma 4 and Lemma 5.

## Main declarations

- `Papers.«arxiv-2207.11915».FivePointGridCoeffs`,
  `Papers.«arxiv-2207.11915».poissonFivePointCoeffs`: coefficients
  $a_{kj}, b_{kj}, c_{kj}, d_{kj}, e_{kj}, f_{kj}$ of the five-point linear grid system and its
  concrete 2D discrete Poisson stencil instance ($a = b = c = d = 1$, $e = 4$).
- `Papers.«arxiv-2207.11915».clampGrid`, `Papers.«arxiv-2207.11915».jacobiGridStep`,
  `Papers.«arxiv-2207.11915».jacobiGridIter`, `Papers.«arxiv-2207.11915».stencilDomain`,
  `Papers.«arxiv-2207.11915».jacobiGridIter_eq_of_eq_on_stencilDomain`,
  `Papers.«arxiv-2207.11915».jacobiGridStop`: zero-boundary grid clamping, Jacobi iterates
  $u_{kj}^n$, Manhattan stencil domain of dependence $I_n(k, j)$, and stopping predicate $v^n$.
- `Papers.«arxiv-2207.11915».gridInitInterp`, `Papers.«arxiv-2207.11915».jacobiUExpr`,
  `Papers.«arxiv-2207.11915».jacobiCellCells`, `Papers.«arxiv-2207.11915».jacobiVExpr`,
  `Papers.«arxiv-2207.11915».jacobiGridQDetRep`: genuine untruncated syntactic expressions
  $u_{kj}^n, v^n$ and conditional-infinite $Q$-determinant representation of $\mathcal{J}$.
- `Papers.«arxiv-2207.11915».isRealExpr_jacobiUExpr`,
  `Papers.«arxiv-2207.11915».isBoolExpr_jacobiVExpr`,
  `Papers.«arxiv-2207.11915».isWellTyped_jacobiGridQDetRep`,
  `Papers.«arxiv-2207.11915».evalReal_jacobiUExpr`,
  `Papers.«arxiv-2207.11915».evalBool_jacobiVExpr`,
  `Papers.«arxiv-2207.11915».evalReal_jacobiGridQDetRep_of_first`,
  `Papers.«arxiv-2207.11915».evalReal_jacobiGridQDetRep_of_exists`,
  `Papers.«arxiv-2207.11915».nestingLevel_jacobiUExpr_of_mem`,
  `Papers.«arxiv-2207.11915».nestingLevel_jacobiVExpr`,
  `Papers.«arxiv-2207.11915».algHeight_jacobiGridQDetRep`,
  `Papers.«arxiv-2207.11915».algHeight_jacobiGridQDetRep_general`,
  `Papers.«arxiv-2207.11915».isRealizable_jacobiGridQDetRep`: syntactic well-typedness,
  semantic agreement with `jacobiGridIter` and `jacobiGridStop`, end-to-end `evalReal`, exact
  nesting levels, height $D_{\mathcal{J}}$, and realizability for all grid dimensions $(K, J)$.
- `Papers.«arxiv-2207.11915».jacobiUExpr_one_one_stabilizes`,
  `Papers.«arxiv-2207.11915».jacobiVExpr_one_one_stabilizes`,
  `Papers.«arxiv-2207.11915».lemma4_one_one_counterexample`,
  `Papers.«arxiv-2207.11915».lemma5_one_one_counterexample`: $1 \times 1$ stabilization and
  counterexamples showing $KJ \ge 2$ is required in Lemma 4 and Lemma 5.
- `Papers.«arxiv-2207.11915».jacobiUExprDyn`,
  `Papers.«arxiv-2207.11915».jacobiVExprDyn`,
  `Papers.«arxiv-2207.11915».jacobiGridParamQDet`,
  `Papers.«arxiv-2207.11915».isWellTyped_jacobiGridParamQDet`,
  `Papers.«arxiv-2207.11915».isRealizable_jacobiGridParamQDet`,
  `Papers.«arxiv-2207.11915».algHeight_jacobiGridParamQDet`: genuinely `ParamTuple 2`
  parameterized single-output $Q$-determinant representation over labels $\mathbb{N} \times
  \mathbb{N}$.

## Source correspondence

- Subsection 3.3 (`\label{ss:gJ}`), Subsection 3.3.1 (`\label{sss:qdJ}`, lines 1015–1089 of
  `AleevaAleevV1.tex`): `FivePointGridCoeffs`,
  `poissonFivePointCoeffs`, `clampGrid`, `jacobiGridStep`, `jacobiGridIter`, `stencilDomain`,
  `jacobiGridIter_eq_of_eq_on_stencilDomain`, `jacobiGridStop`, `jacobiUExpr`, `jacobiVExpr`,
  `jacobiGridQDetRep`, `jacobiGridParamQDet`, `isRealExpr_jacobiUExpr`,
  `isBoolExpr_jacobiVExpr`, `isWellTyped_jacobiGridQDetRep`, `evalReal_jacobiUExpr`,
  `evalBool_jacobiVExpr`, `evalReal_jacobiGridQDetRep_of_first`,
  `evalReal_jacobiGridQDetRep_of_exists`.
- Subsection 3.3.2, Lemma 4 (`\label{l:realJ}`, lines 1091–1130): `jacobiVNestingLevel`,
  `jacobiHeight`, `jacobiHeight_eq`, `jacobiActiveStagesFinite`,
  `nestingLevel_jacobiUExpr_of_mem`, `nestingLevel_jacobiVExpr`, `algHeight_jacobiGridQDetRep`,
  `algHeight_jacobiGridQDetRep_one_one`, `algHeight_jacobiGridQDetRep_general`,
  `isRealizable_jacobiGridQDetRep`, `algHeight_jacobiGridParamQDet`.
- Subsection 3.3.3, Lemma 5 (`\label{l:st}`, lines 1132–1180): `jacobiUNestingLevel`,
  `jacobiUNestingLevel_stage_diff`, `jacobiUNestingLevel_succ`.
-/

public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

/-! ### Subsection 3.3.1: Five-point Jacobi grid iteration and domain of dependence -/

/-- Coefficients of the five-point linear grid system
$$u_{kj} = \frac{f_{kj} + a_{kj} u_{k-1,j} + b_{kj} u_{k,j-1} + c_{kj} u_{k+1,j} +
  d_{kj} u_{k,j+1}}{e_{kj}}$$
on a $K \times J$ grid ($k \in \{1, \dots, K\}$, $j \in \{1, \dots, J\}$). -/
structure FivePointGridCoeffs (K J : ℕ) where
  /-- Left neighbor coefficient $a_{kj}$ multiplying $u_{k-1,j}$. -/
  a : ℤ → ℤ → ℝ
  /-- Bottom neighbor coefficient $b_{kj}$ multiplying $u_{k,j-1}$. -/
  b : ℤ → ℤ → ℝ
  /-- Right neighbor coefficient $c_{kj}$ multiplying $u_{k+1,j}$. -/
  c : ℤ → ℤ → ℝ
  /-- Top neighbor coefficient $d_{kj}$ multiplying $u_{k,j+1}$. -/
  d : ℤ → ℤ → ℝ
  /-- Diagonal divisor coefficient $e_{kj}$. -/
  e : ℤ → ℤ → ℝ
  /-- Right-hand side forcing term $f_{kj}$. -/
  f : ℤ → ℤ → ℝ

/-- Standard 2D discrete Poisson five-point stencil coefficients on a $K \times J$ grid
($a_{kj} = b_{kj} = c_{kj} = d_{kj} = 1$, $e_{kj} = 4$, and forcing $f_{kj} =
\mathrm{rhs}(k, j)$). -/
@[expose] def poissonFivePointCoeffs (K J : ℕ) (rhs : ℤ → ℤ → ℝ) : FivePointGridCoeffs K J where
  a := fun _ _ ↦ 1
  b := fun _ _ ↦ 1
  c := fun _ _ ↦ 1
  d := fun _ _ ↦ 1
  e := fun _ _ ↦ 4
  f := rhs

@[simp] theorem poissonFivePointCoeffs_a (K J : ℕ) (rhs : ℤ → ℤ → ℝ) (k j : ℤ) :
    (poissonFivePointCoeffs K J rhs).a k j = 1 := rfl
@[simp] theorem poissonFivePointCoeffs_b (K J : ℕ) (rhs : ℤ → ℤ → ℝ) (k j : ℤ) :
    (poissonFivePointCoeffs K J rhs).b k j = 1 := rfl
@[simp] theorem poissonFivePointCoeffs_c (K J : ℕ) (rhs : ℤ → ℤ → ℝ) (k j : ℤ) :
    (poissonFivePointCoeffs K J rhs).c k j = 1 := rfl
@[simp] theorem poissonFivePointCoeffs_d (K J : ℕ) (rhs : ℤ → ℤ → ℝ) (k j : ℤ) :
    (poissonFivePointCoeffs K J rhs).d k j = 1 := rfl
@[simp] theorem poissonFivePointCoeffs_e (K J : ℕ) (rhs : ℤ → ℤ → ℝ) (k j : ℤ) :
    (poissonFivePointCoeffs K J rhs).e k j = 4 := rfl
@[simp] theorem poissonFivePointCoeffs_f (K J : ℕ) (rhs : ℤ → ℤ → ℝ) (k j : ℤ) :
    (poissonFivePointCoeffs K J rhs).f k j = rhs k j := rfl

/-- Every diagonal divisor of the 2D discrete Poisson five-point stencil is $4 \ne 0$. -/
theorem poissonFivePointCoeffs_e_ne_zero (K J : ℕ) (rhs : ℤ → ℤ → ℝ) (k j : ℤ) :
    (poissonFivePointCoeffs K J rhs).e k j ≠ 0 := by norm_num

/-- Boundary-clamped grid evaluation returning $u_{kj}$ on the interior grid
$\{1, \dots, K\} \times \{1, \dots, J\}$ and $0$ on the boundary and exterior
($u_{0j} = u_{k0} = u_{K+1,j} = u_{k,J+1} = 0$). -/
def clampGrid (K J : ℕ) (u : ℤ → ℤ → ℝ) (k j : ℤ) : ℝ :=
  if 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J then u k j else 0

theorem clampGrid_def (K J : ℕ) (u : ℤ → ℤ → ℝ) (k j : ℤ) :
    clampGrid K J u k j = if 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J then u k j else 0 := by
  rw [clampGrid]

@[simp, grind =]
theorem clampGrid_of_mem (K J : ℕ) (u : ℤ → ℤ → ℝ) (k j : ℤ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ K) (hj1 : 1 ≤ j) (hj2 : j ≤ J) :
    clampGrid K J u k j = u k j := by simp [clampGrid, hk1, hk2, hj1, hj2]

theorem clampGrid_of_not_mem (K J : ℕ) (u : ℤ → ℤ → ℝ) (k j : ℤ)
    (h : ¬(1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J)) :
    clampGrid K J u k j = 0 := by simp [clampGrid, h]

@[simp, grind =]
theorem clampGrid_zero_left (K J : ℕ) (u : ℤ → ℤ → ℝ) (j : ℤ) :
    clampGrid K J u 0 j = 0 := by simp [clampGrid]

@[simp, grind =]
theorem clampGrid_zero_right (K J : ℕ) (u : ℤ → ℤ → ℝ) (k : ℤ) :
    clampGrid K J u k 0 = 0 := by simp [clampGrid]

@[simp, grind =]
theorem clampGrid_succ_left (K J : ℕ) (u : ℤ → ℤ → ℝ) (j : ℤ) :
    clampGrid K J u ((K : ℤ) + 1) j = 0 := by simp [clampGrid]

@[simp, grind =]
theorem clampGrid_succ_right (K J : ℕ) (u : ℤ → ℤ → ℝ) (k : ℤ) :
    clampGrid K J u k ((J : ℤ) + 1) = 0 := by simp [clampGrid]

@[simp, grind =]
theorem clampGrid_idem (K J : ℕ) (u : ℤ → ℤ → ℝ) (k j : ℤ) :
    clampGrid K J (clampGrid K J u) k j = clampGrid K J u k j := by
  by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J <;> simp [clampGrid, h]

/-- One iteration step of the five-point Jacobi grid method $\mathcal{J}$ on
$\{1, \dots, K\} \times \{1, \dots, J\}$,
$$u_{kj}^{\mathrm{next}} = \frac{f_{kj} + a_{kj} u_{k-1,j} + b_{kj} u_{k,j-1} +
  c_{kj} u_{k+1,j} + d_{kj} u_{k,j+1}}{e_{kj}}$$
for $1 \le k \le K$ and $1 \le j \le J$, and $0$ outside the interior mesh. -/
noncomputable def jacobiGridStep (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u : ℤ → ℤ → ℝ) (k j : ℤ) : ℝ :=
  if 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J then
    (P.f k j + P.a k j * clampGrid K J u (k - 1) j +
      P.b k j * clampGrid K J u k (j - 1) +
      P.c k j * clampGrid K J u (k + 1) j +
      P.d k j * clampGrid K J u k (j + 1)) / P.e k j
  else 0

theorem jacobiGridStep_def (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u : ℤ → ℤ → ℝ) (k j : ℤ) :
    jacobiGridStep K J P u k j =
      if 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J then
        (P.f k j + P.a k j * clampGrid K J u (k - 1) j +
          P.b k j * clampGrid K J u k (j - 1) +
          P.c k j * clampGrid K J u (k + 1) j +
          P.d k j * clampGrid K J u k (j + 1)) / P.e k j
      else 0 := by rw [jacobiGridStep]

@[simp, grind =]
theorem clampGrid_jacobiGridStep (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u : ℤ → ℤ → ℝ) (k j : ℤ) :
    clampGrid K J (jacobiGridStep K J P u) k j = jacobiGridStep K J P u k j := by
  by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J <;> simp [clampGrid, jacobiGridStep, h]

/-- The $n$-th approximate grid function $u_{kj}^n$ produced by the Jacobi grid iteration
$\mathcal{J}$ starting from initial grid values $u_{kj}^0$. -/
noncomputable def jacobiGridIter (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0 => clampGrid K J u0
  | n + 1 => jacobiGridStep K J P (jacobiGridIter K J P u0 n)

@[simp, grind =]
theorem jacobiGridIter_zero (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) (k j : ℤ) :
    jacobiGridIter K J P u0 0 k j = clampGrid K J u0 k j := by simp [jacobiGridIter]

@[simp, grind =]
theorem jacobiGridIter_succ (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) (n : ℕ) (k j : ℤ) :
    jacobiGridIter K J P u0 (n + 1) k j =
      jacobiGridStep K J P (jacobiGridIter K J P u0 n) k j := by simp [jacobiGridIter]

@[simp, grind =]
theorem clampGrid_jacobiGridIter (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) (n : ℕ) (k j : ℤ) :
    clampGrid K J (jacobiGridIter K J P u0 n) k j = jacobiGridIter K J P u0 n k j := by
  cases n with
  | zero => exact clampGrid_idem K J u0 k j
  | succ n => exact clampGrid_jacobiGridStep K J P (jacobiGridIter K J P u0 n) k j

/-- Explicit five-point recurrence formula for $u_{kj}^{n+1}$ at an interior mesh point
$(k, j) \in \{1, \dots, K\} \times \{1, \dots, J\}$. -/
theorem jacobiGridIter_succ_of_mem (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) (n : ℕ) (k j : ℤ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ K) (hj1 : 1 ≤ j) (hj2 : j ≤ J) :
    jacobiGridIter K J P u0 (n + 1) k j =
      (P.f k j + P.a k j * jacobiGridIter K J P u0 n (k - 1) j +
        P.b k j * jacobiGridIter K J P u0 n k (j - 1) +
        P.c k j * jacobiGridIter K J P u0 n (k + 1) j +
        P.d k j * jacobiGridIter K J P u0 n k (j + 1)) / P.e k j := by
  simp [jacobiGridIter, jacobiGridStep, hk1, hk2, hj1, hj2]

/-- Explicit one-step Jacobi evaluation for the 2D discrete Poisson five-point stencil on a
$2 \times 2$ grid with unit initial guess $u_{kj}^0 = 1$ and forcing $\mathrm{rhs}(k, j) = 4$:
each interior cell averages its two interior neighbors ($1 + 1$) and two zero boundary neighbors
with the forcing $4$, yielding $u_{kj}^1 = 3 / 2$. -/
theorem poissonFivePoint_iter_one_two_by_two :
    jacobiGridIter 2 2 (poissonFivePointCoeffs 2 2 (fun _ _ ↦ 4)) (fun _ _ ↦ 1) 1 1 1 = 3 / 2 ∧
      jacobiGridIter 2 2 (poissonFivePointCoeffs 2 2 (fun _ _ ↦ 4)) (fun _ _ ↦ 1) 1 2 2 =
        3 / 2 := by
  simp only [jacobiGridIter, jacobiGridStep, clampGrid, poissonFivePointCoeffs]
  norm_num

/-- The Manhattan stencil domain of dependence
$$I_n(k, j) = \{(s, l) \in \mathbb{Z} \times \mathbb{Z} \mid |s - k| + |l - j| \le n\}$$
consisting of grid indices at $\ell_1$-distance at most $n$ from $(k, j)$. -/
def stencilDomain (n : ℕ) (k j : ℤ) : Set (ℤ × ℤ) :=
  {p | |p.1 - k| + |p.2 - j| ≤ (n : ℤ)}

theorem stencilDomain_def (n : ℕ) (k j : ℤ) :
    stencilDomain n k j = {p | |p.1 - k| + |p.2 - j| ≤ (n : ℤ)} := by rw [stencilDomain]

@[simp, grind =]
theorem mem_stencilDomain_iff (n : ℕ) (k j s l : ℤ) :
    (s, l) ∈ stencilDomain n k j ↔ |s - k| + |l - j| ≤ (n : ℤ) := by rw [stencilDomain]; rfl

/-- Every grid point `(k, j)` lies in its own stencil neighborhood of any radius `n`. -/
theorem self_mem_stencilDomain (n : ℕ) (k j : ℤ) :
    (k, j) ∈ stencilDomain n k j := by simp [stencilDomain]

theorem mem_stencilDomain_zero_iff (k j s l : ℤ) :
    (s, l) ∈ stencilDomain 0 k j ↔ s = k ∧ l = j := by
  rw [mem_stencilDomain_iff]
  simp only [Nat.cast_zero]
  constructor
  · intro h
    have h1 : 0 ≤ |s - k| := abs_nonneg (s - k)
    have h2 : 0 ≤ |l - j| := abs_nonneg (l - j)
    have hs : |s - k| = 0 := by linarith
    have hl : |l - j| = 0 := by linarith
    rw [abs_eq_zero] at hs hl
    constructor <;> omega
  · rintro ⟨rfl, rfl⟩; simp

private theorem stencilDomain_step (n : ℕ) (k j s l k' j' : ℤ)
    (hsum : |k' - k| + |j' - j| ≤ 1) (h : (s, l) ∈ stencilDomain n k' j') :
    (s, l) ∈ stencilDomain (n + 1) k j := by
  rw [mem_stencilDomain_iff] at h ⊢
  have h1 : |s - k| ≤ |s - k'| + |k' - k| := by
    rw [show s - k = (s - k') + (k' - k) by ring]; exact abs_add_le _ _
  have h2 : |l - j| ≤ |l - j'| + |j' - j| := by
    rw [show l - j = (l - j') + (j' - j) by ring]; exact abs_add_le _ _
  push_cast; linarith

/-- Domain of dependence for the five-point Jacobi grid iteration: the $n$-th iterate $u_{kj}^n$
is completely determined by the initial grid values $u_{sl}^0$ on the Manhattan neighborhood
$I_n(k, j) = \{(s, l) \mid |s - k| + |l - j| \le n\}$. -/
theorem jacobiGridIter_eq_of_eq_on_stencilDomain (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 u0' : ℤ → ℤ → ℝ) (n : ℕ) (k j : ℤ)
    (h : ∀ s l, (s, l) ∈ stencilDomain n k j → u0 s l = u0' s l) :
    jacobiGridIter K J P u0 n k j = jacobiGridIter K J P u0' n k j := by
  induction n generalizing k j with
  | zero =>
    simp only [jacobiGridIter_zero, clampGrid]
    rw [h k j (self_mem_stencilDomain 0 k j)]
  | succ n ih =>
    simp only [jacobiGridIter_succ, jacobiGridStep, clampGrid_jacobiGridIter]
    split_ifs with hmem
    · have hs := stencilDomain_step n k j
      have h1 := ih (k - 1) j fun s l h' ↦ h s l (hs s l _ _ (by norm_num) h')
      have h2 := ih k (j - 1) fun s l h' ↦ h s l (hs s l _ _ (by norm_num) h')
      have h3 := ih (k + 1) j fun s l h' ↦ h s l (hs s l _ _ (by norm_num) h')
      have h4 := ih k (j + 1) fun s l h' ↦ h s l (hs s l _ _ (by norm_num) h')
      rw [h1, h2, h3, h4]
    · rfl

/-- Two-step domain of dependence: $u_{kj}^{n+2}$ is determined by the values $u_{sl}^n$ for
$(s, l) \in I_2(k, j) = \{(s, l) \mid |s - k| + |l - j| \le 2\}$. -/
theorem jacobiGridIter_add_two_eq_of_eq_on_stencilDomain_two (K J : ℕ)
    (P : FivePointGridCoeffs K J) (u0 u0' : ℤ → ℤ → ℝ) (n : ℕ) (k j : ℤ)
    (h : ∀ s l, (s, l) ∈ stencilDomain 2 k j →
      jacobiGridIter K J P u0 n s l = jacobiGridIter K J P u0' n s l) :
    jacobiGridIter K J P u0 (n + 2) k j = jacobiGridIter K J P u0' (n + 2) k j := by
  have hiter : ∀ (u : ℤ → ℤ → ℝ) m x y,
      jacobiGridIter K J P u (n + m) x y =
        jacobiGridIter K J P (jacobiGridIter K J P u n) m x y := by
    intro u m
    induction m with
    | zero => intro x y; simp
    | succ m ihm =>
      intro x y
      rw [Nat.add_succ, jacobiGridIter_succ, jacobiGridIter_succ]
      congr 1; ext a b; exact ihm a b
  rw [hiter u0 2 k j, hiter u0' 2 k j]
  exact jacobiGridIter_eq_of_eq_on_stencilDomain K J P
    (jacobiGridIter K J P u0 n) (jacobiGridIter K J P u0' n) 2 k j h

/-- Stopping predicate $v^n$ of the Jacobi grid algorithm $\mathcal{J}$ for accuracy $\epsilon$:
$$v^n = \bigwedge_{k=1}^K \bigwedge_{j=1}^J \left(|u_{kj}^n - u_{kj}^{n-1}| < \epsilon\right).$$
-/
def jacobiGridStop (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc (1 : ℤ) K, ∀ j ∈ Finset.Icc (1 : ℤ) J,
    |jacobiGridIter K J P u0 n k j - jacobiGridIter K J P u0 (n - 1) k j| < ε

theorem jacobiGridStop_def (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) (ε : ℝ) (n : ℕ) :
    jacobiGridStop K J P u0 ε n ↔
      ∀ k ∈ Finset.Icc (1 : ℤ) K, ∀ j ∈ Finset.Icc (1 : ℤ) J,
        |jacobiGridIter K J P u0 n k j - jacobiGridIter K J P u0 (n - 1) k j| < ε := Iff.rfl

/-- The stopping expression $v^n$ is determined solely by the initial grid set
$V_0 = \{u_{sl}^0 \mid s \in \{1, \dots, K\},\, l \in \{1, \dots, J\}\}$. -/
theorem jacobiGridStop_congr (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 u0' : ℤ → ℤ → ℝ) (ε : ℝ) (n : ℕ)
    (h : ∀ s ∈ Finset.Icc (1 : ℤ) K, ∀ l ∈ Finset.Icc (1 : ℤ) J, u0 s l = u0' s l) :
    jacobiGridStop K J P u0 ε n ↔ jacobiGridStop K J P u0' ε n := by
  have hclamp : clampGrid K J u0 = clampGrid K J u0' := by
    ext s l
    by_cases hs : 1 ≤ s ∧ s ≤ K ∧ 1 ≤ l ∧ l ≤ J
    · rcases hs with ⟨hs1, hs2, hl1, hl2⟩
      simp [clampGrid, hs1, hs2, hl1, hl2,
        h s (Finset.mem_Icc.mpr ⟨hs1, hs2⟩) l (Finset.mem_Icc.mpr ⟨hl1, hl2⟩)]
    · simp [clampGrid, hs]
  have hiter : ∀ m, jacobiGridIter K J P u0 m = jacobiGridIter K J P u0' m := by
    intro m; induction m with
    | zero => exact hclamp
    | succ m ihm => ext s l; simp [jacobiGridIter, ihm]
  simp [jacobiGridStop, hiter n, hiter (n - 1)]

/-! ### Untruncated $Q$-Determinant Representation of the Jacobi Grid Method $\mathcal{J}$ -/

/-- Variable interpretation mapping each interior grid variable `p : Fin K × Fin J` to the initial
grid value $u_{p_1+1, p_2+1}^0$. -/
def gridInitInterp (K J : ℕ) (u0 : ℤ → ℤ → ℝ) : Interp (Fin K × Fin J) :=
  fun p ↦ u0 ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)

/-- Recursive syntactic expression $u_{kj}^n$ over the initial grid variables `Fin K × Fin J`
for the $n$-th iterate of the five-point Jacobi grid method $\mathcal{J}$ on
$\{1, \dots, K\} \times \{1, \dots, J\}$, parenthesizing the five-term numerator sum via the
balanced doubling scheme. -/
def jacobiUExpr (K J : ℕ) (P : FivePointGridCoeffs K J) :
    ℕ → ℤ → ℤ → QExpr (Fin K × Fin J)
  | 0, k, j =>
      if h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J then
        .var (⟨(k - 1).toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩)
      else .const 0
  | n + 1, k, j =>
      if 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J then
        let t1 := QExpr.binary .mul (.const (P.a k j)) (jacobiUExpr K J P n (k - 1) j)
        let t2 := QExpr.binary .mul (.const (P.b k j)) (jacobiUExpr K J P n k (j - 1))
        let t3 := QExpr.binary .mul (.const (P.c k j)) (jacobiUExpr K J P n (k + 1) j)
        let t4 := QExpr.binary .mul (.const (P.d k j)) (jacobiUExpr K J P n k (j + 1))
        .binary .div (doublingChain .add (.const 0) [t1, t2, t3, t4, .const (P.f k j)])
          (.const (P.e k j))
      else .const 0

theorem jacobiUExpr_zero_of_mem (K J : ℕ) (P : FivePointGridCoeffs K J) {k j : ℤ}
    (h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J) :
    jacobiUExpr K J P 0 k j =
      .var (⟨(k - 1).toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩) := by
  simp [jacobiUExpr, h]

theorem jacobiUExpr_of_not_mem (K J : ℕ) (P : FivePointGridCoeffs K J) (n : ℕ) (k j : ℤ)
    (h : ¬(1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J)) :
    jacobiUExpr K J P n k j = .const 0 := by
  cases n <;> simp [jacobiUExpr, h]

theorem jacobiUExpr_succ_of_mem (K J : ℕ) (P : FivePointGridCoeffs K J) (n : ℕ) (k j : ℤ)
    (h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J) :
    jacobiUExpr K J P (n + 1) k j =
      let t1 := QExpr.binary .mul (.const (P.a k j)) (jacobiUExpr K J P n (k - 1) j)
      let t2 := QExpr.binary .mul (.const (P.b k j)) (jacobiUExpr K J P n k (j - 1))
      let t3 := QExpr.binary .mul (.const (P.c k j)) (jacobiUExpr K J P n (k + 1) j)
      let t4 := QExpr.binary .mul (.const (P.d k j)) (jacobiUExpr K J P n k (j + 1))
      .binary .div
        (.binary .add (.binary .add (.binary .add t1 t2) (.binary .add t3 t4))
          (.const (P.f k j)))
        (.const (P.e k j)) := by
  simp only [jacobiUExpr, h, and_self, ↓reduceIte]
  rfl

/-- Lexicographic enumeration of the $KJ$ interior grid cells `(k, j) : Fin K × Fin J`. -/
@[expose] def jacobiCellCells (K J : ℕ) : List (Fin K × Fin J) :=
  (List.finRange K).flatMap (fun k ↦ (List.finRange J).map (fun j ↦ (k, j)))

@[simp] theorem length_jacobiCellCells (K J : ℕ) :
    (jacobiCellCells K J).length = K * J := by
  simp [jacobiCellCells, List.length_flatMap]

@[simp] theorem mem_jacobiCellCells (K J : ℕ) (p : Fin K × Fin J) :
    p ∈ jacobiCellCells K J := by
  rcases p with ⟨k, j⟩
  simp [jacobiCellCells, List.mem_finRange]

theorem nodup_jacobiCellCells (K J : ℕ) : (jacobiCellCells K J).Nodup := by
  rw [jacobiCellCells, List.nodup_flatMap]
  refine ⟨fun k _ ↦ (List.nodup_finRange J).map (fun j₁ j₂ h ↦ by cases h; rfl), ?_⟩
  refine (List.nodup_finRange K).imp fun {k₁ k₂} hne p hp₁ hp₂ ↦ ?_
  rw [List.mem_map] at hp₁ hp₂
  rcases hp₁ with ⟨j₁, _, rfl⟩
  rcases hp₂ with ⟨j₂, _, hEq⟩
  cases hEq
  exact hne rfl

/-- Syntactic logical expression $v^n$ for the stopping condition
$\bigwedge_{k=1}^K \bigwedge_{j=1}^J (|u_{kj}^n - u_{kj}^{n-1}| < \epsilon)$
parenthesized via the balanced doubling scheme. -/
@[expose] def jacobiVExpr (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) (n : ℕ) :
    QExpr (Fin K × Fin J) :=
  doublingChain .and (.boolConst true)
    ((jacobiCellCells K J).map fun p ↦
      let k : ℤ := (p.1.val : ℤ) + 1
      let j : ℤ := (p.2.val : ℤ) + 1
      .binary .lt
        (.unary .abs (.binary .sub (jacobiUExpr K J P n k j) (jacobiUExpr K J P (n - 1) k j)))
        (.const ε))

theorem jacobiVExpr_def (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) (n : ℕ) :
    jacobiVExpr K J P ε n =
      doublingChain .and (.boolConst true)
        ((jacobiCellCells K J).map fun p ↦
          let k : ℤ := (p.1.val : ℤ) + 1
          let j : ℤ := (p.2.val : ℤ) + 1
          .binary .lt
            (.unary .abs (.binary .sub (jacobiUExpr K J P n k j)
              (jacobiUExpr K J P (n - 1) k j)))
            (.const ε)) := rfl

/-- For every output index `i : Fin (K * J)`, the decoded 1-based grid coordinates
`k = (i.val / J : ℕ) + 1` and `j = (i.val % J : ℕ) + 1` lie in `{1, ..., K} × {1, ..., J}`. -/
theorem jacobiOutputCoords_mem {K J : ℕ} (i : Fin (K * J)) :
    1 ≤ ((i.val / J : ℕ) : ℤ) + 1 ∧ ((i.val / J : ℕ) : ℤ) + 1 ≤ (K : ℤ) ∧
      1 ≤ ((i.val % J : ℕ) : ℤ) + 1 ∧ ((i.val % J : ℕ) : ℤ) + 1 ≤ (J : ℤ) := by
  have hKJ : 0 < K * J := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hJ : 0 < J := Nat.pos_of_mul_pos_left hKJ
  set q : ℕ := i.val / J
  set r : ℕ := i.val % J
  have hdiv : q < K := (Nat.div_lt_iff_lt_mul hJ).mpr i.isLt
  have hmod : r < J := Nat.mod_lt i.val hJ
  clear_value q r
  omega

/-- Untruncated conditional-infinite $Q$-determinant representation of the five-point Jacobi grid
algorithm $\mathcal{J}$ on a $K \times J$ grid ($k = 0$ runtime dimension parameters since $K, J$
are fixed at the type level, $m = KJ$ outputs in $I = \mathrm{univ}$ with $U = C = \emptyset$, and
variable set `Fin K × Fin J`), where branch $m \in \mathbb{N}$ of output $i \in \mathrm{Fin}(KJ)$
represents iteration $n = m + 1$ at grid cell
$(k, j) = (\lfloor i / J \rfloor + 1, (i \bmod J) + 1)$: $(v^{m+1}, u_{kj}^{m+1})$. -/
def jacobiGridQDetRep (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) :
    QDeterminantRep 0 (K * J) (Fin K × Fin J) where
  part := AlgorithmPartition.pureInf (K * J)
  uncondTerms := fun _ _ ↦ none
  condLength := fun _ _ ↦ 0
  condTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)
  infTerms := fun i m ↦
    let k : ℤ := ((i.val / J : ℕ) : ℤ) + 1
    let j : ℤ := ((i.val % J : ℕ) : ℤ) + 1
    (fun _ ↦ some (jacobiVExpr K J P ε (m + 1)),
     fun _ ↦ some (jacobiUExpr K J P (m + 1) k j))

theorem opSetAtLevel_jacobiGridQDetRep_iff (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ)
    (Nbar : ParamTuple 0) (r : ℕ) (e : QExpr (Fin K × Fin J)) :
    e ∈ opSetAtLevel (jacobiGridQDetRep K J P ε) Nbar r ↔
      ∃ m : ℕ, (0 < K * J ∧ e ∈ opSubexprsAtLevel r (jacobiVExpr K J P ε (m + 1))) ∨
        ∃ i : Fin (K * J),
          e ∈ opSubexprsAtLevel r (jacobiUExpr K J P (m + 1)
            (((i.val / J : ℕ) : ℤ) + 1) (((i.val % J : ℕ) : ℤ) + 1)) := by
  constructor
  · rintro ⟨w, hw, he⟩
    have hwn : ∃ i ∈ (jacobiGridQDetRep K J P ε).part.I, ∃ m : ℕ,
        ((jacobiGridQDetRep K J P ε).infTerms i m).1 Nbar = some w ∨
          ((jacobiGridQDetRep K J P ε).infTerms i m).2 Nbar = some w := by
      rcases hw with hUC | hInf
      · have hnil : finiteExprsUC (jacobiGridQDetRep K J P ε) Nbar = [] := by
          change (((List.finRange (K * J)).filter
            (· ∈ (∅ : Finset (Fin (K * J))))).filterMap _) ++
            (((List.finRange (K * J)).filter
            (· ∈ (∅ : Finset (Fin (K * J))))).flatMap _) = []
          simp
        rw [hnil] at hUC
        simp at hUC
      · exact hInf
    obtain ⟨i, _, m, hbr⟩ := hwn
    refine ⟨m, ?_⟩
    simp only [jacobiGridQDetRep, Option.some.injEq] at hbr
    rcases hbr with rfl | rfl
    · exact Or.inl ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt, he⟩
    · exact Or.inr ⟨i, he⟩
  · rintro ⟨m, ⟨hpos, he⟩ | ⟨i, he⟩⟩
    · let i0 : Fin (K * J) := ⟨0, hpos⟩
      refine ⟨jacobiVExpr K J P ε (m + 1), Or.inr ⟨i0, Finset.mem_univ i0, m, Or.inl rfl⟩, he⟩
    · refine ⟨jacobiUExpr K J P (m + 1) (((i.val / J : ℕ) : ℤ) + 1)
          (((i.val % J : ℕ) : ℤ) + 1),
        Or.inr ⟨i, Finset.mem_univ i, m, Or.inr rfl⟩, he⟩

/-- Semantic evaluation of `jacobiUExpr`: when all interior diagonal divisors $e_{kj}$ are
nonzero, `jacobiUExpr K J P n k j` evaluates under `gridInitInterp K J u0` to
`some (jacobiGridIter K J P u0 n k j)`. -/
theorem evalReal_jacobiUExpr (K J : ℕ) (P : FivePointGridCoeffs K J) (u0 : ℤ → ℤ → ℝ)
    (he : ∀ k ∈ Finset.Icc (1 : ℤ) K, ∀ j ∈ Finset.Icc (1 : ℤ) J, P.e k j ≠ 0)
    (n : ℕ) (k j : ℤ) :
    evalReal (gridInitInterp K J u0) (jacobiUExpr K J P n k j) =
      some (jacobiGridIter K J P u0 n k j) := by
  induction n generalizing k j with
  | zero =>
      by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J
      · rcases h with ⟨hk1, hk2, hj1, hj2⟩
        have hvar : jacobiUExpr K J P 0 k j =
            .var (⟨(k - 1).toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩) := by
          simp [jacobiUExpr, hk1, hk2, hj1, hj2]
        rw [hvar, evalReal_var, jacobiGridIter_zero, clampGrid_of_mem K J u0 k j hk1 hk2 hj1 hj2]
        simp only [gridInitInterp, Option.some.injEq]
        have hk_eq : ((k - 1).toNat : ℤ) + 1 = k := by omega
        have hj_eq : ((j - 1).toNat : ℤ) + 1 = j := by omega
        rw [hk_eq, hj_eq]
      · simp [jacobiUExpr, clampGrid, h]
  | succ n ih =>
      by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J
      · rcases h with ⟨hk1, hk2, hj1, hj2⟩
        have he0 : P.e k j ≠ 0 :=
          he k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
        rw [jacobiUExpr_succ_of_mem K J P n k j ⟨hk1, hk2, hj1, hj2⟩,
          jacobiGridIter_succ_of_mem K J P u0 n k j hk1 hk2 hj1 hj2]
        simp only [evalReal, ih (k - 1) j, ih k (j - 1), ih (k + 1) j, ih k (j + 1),
          he0, ↓reduceIte, Option.some.injEq]
        ring
      · rw [jacobiUExpr_of_not_mem K J P (n + 1) k j h, evalReal_const]
        simp [jacobiGridIter, jacobiGridStep, h]

/-- Semantic evaluation of `jacobiVExpr`: when all interior diagonal divisors $e_{kj}$ are
nonzero, `jacobiVExpr K J P ε n` evaluates under `gridInitInterp K J u0` to the boolean truth
value of `jacobiGridStop K J P u0 ε n`. -/
theorem evalBool_jacobiVExpr (K J : ℕ) (P : FivePointGridCoeffs K J) (u0 : ℤ → ℤ → ℝ)
    (ε : ℝ) (he : ∀ k ∈ Finset.Icc (1 : ℤ) K, ∀ j ∈ Finset.Icc (1 : ℤ) J, P.e k j ≠ 0)
    (n : ℕ) :
    evalBool (gridInitInterp K J u0) (jacobiVExpr K J P ε n) =
      some (@decide (jacobiGridStop K J P u0 ε n) (Classical.propDecidable _)) := by
  let cellPred : Fin K × Fin J → Bool := fun p ↦
    let k : ℤ := (p.1.val : ℤ) + 1
    let j : ℤ := (p.2.val : ℤ) + 1
    @decide (|jacobiGridIter K J P u0 n k j - jacobiGridIter K J P u0 (n - 1) k j| < ε)
      (Classical.propDecidable _)
  have hcell : ∀ p ∈ jacobiCellCells K J,
      evalBool (gridInitInterp K J u0)
        (let k : ℤ := (p.1.val : ℤ) + 1
         let j : ℤ := (p.2.val : ℤ) + 1
         .binary .lt
           (.unary .abs (.binary .sub (jacobiUExpr K J P n k j) (jacobiUExpr K J P (n - 1) k j)))
           (.const ε)) = some (cellPred p) := by
    intro p _
    simp [evalBool, evalReal, evalReal_jacobiUExpr K J P u0 he, cellPred]
  rw [jacobiVExpr, evalBool_doublingChain_and (gridInitInterp K J u0) (jacobiCellCells K J)
    _ cellPred hcell, Option.some.injEq, Bool.eq_iff_iff]
  simp only [List.all_eq_true, mem_jacobiCellCells, true_implies, cellPred, decide_eq_true_eq,
    jacobiGridStop_def, Finset.mem_Icc]
  constructor
  · intro hall k ⟨hk1, hk2⟩ j ⟨hj1, hj2⟩
    have hp := hall (⟨(k - 1).toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩)
    have hk_eq : ((k - 1).toNat : ℤ) + 1 = k := by omega
    have hj_eq : ((j - 1).toNat : ℤ) + 1 = j := by omega
    simpa only [hk_eq, hj_eq] using hp
  · intro hstop p
    exact hstop ((p.1.val : ℤ) + 1) ⟨by omega, by omega⟩
      ((p.2.val : ℤ) + 1) ⟨by omega, by omega⟩

/-- Every expression `jacobiUExpr K J P n k j` is syntactically real (`IsRealExpr`). -/
theorem isRealExpr_jacobiUExpr (K J : ℕ) (P : FivePointGridCoeffs K J) (n : ℕ) (k j : ℤ) :
    (jacobiUExpr K J P n k j).IsRealExpr := by
  induction n generalizing k j with
  | zero =>
      dsimp [jacobiUExpr]
      split_ifs
      · exact .var _
      · exact .const 0
  | succ n ih =>
      by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J
      · rw [jacobiUExpr_succ_of_mem K J P n k j h]
        exact .div (.add (.add (.add (.mul (.const _) (ih (k - 1) j))
          (.mul (.const _) (ih k (j - 1)))) (.add (.mul (.const _) (ih (k + 1) j))
          (.mul (.const _) (ih k (j + 1))))) (.const _)) (.const _)
      · rw [jacobiUExpr_of_not_mem K J P (n + 1) k j h]
        exact .const 0

/-- Every expression `jacobiVExpr K J P ε n` is syntactically boolean (`IsBoolExpr`). -/
theorem isBoolExpr_jacobiVExpr (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) (n : ℕ) :
    (jacobiVExpr K J P ε n).IsBoolExpr := by
  rw [jacobiVExpr]
  refine isBoolExpr_doublingChain_and (.boolConst true) fun z hz ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
  exact .lt (.abs (.sub (isRealExpr_jacobiUExpr K J P n _ _)
    (isRealExpr_jacobiUExpr K J P (n - 1) _ _))) (.const ε)

/-- The $Q$-determinant representation `jacobiGridQDetRep K J P ε` is syntactically
well-typed. -/
theorem isWellTyped_jacobiGridQDetRep (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) :
    (jacobiGridQDetRep K J P ε).IsWellTyped where
  uncondReal _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  condLogical _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  condReal _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  infLogical _ _ m _ u hu := by
    dsimp [jacobiGridQDetRep] at hu
    cases hu
    exact isBoolExpr_jacobiVExpr K J P ε (m + 1)
  infReal _ _ m _ w hw := by
    dsimp [jacobiGridQDetRep] at hw
    cases hw
    exact isRealExpr_jacobiUExpr K J P (m + 1) _ _

/-- End-to-end semantic evaluation of `jacobiGridQDetRep`: when all interior diagonal divisors
$e_{kj}$ are nonzero and $n_0 = m_0 + 1$ is the first stopping step (`jacobiGridStop`), evaluating
output `i : Fin (K * J)` yields the $n_0$-th Jacobi grid iterate at
$(k, j) = (\lfloor i / J \rfloor + 1, (i \bmod J) + 1)$. -/
theorem evalReal_jacobiGridQDetRep_of_first (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) (ε : ℝ)
    (he : ∀ k ∈ Finset.Icc (1 : ℤ) K, ∀ j ∈ Finset.Icc (1 : ℤ) J, P.e k j ≠ 0)
    (m₀ : ℕ) (hStop : jacobiGridStop K J P u0 ε (m₀ + 1))
    (hPrev : ∀ m < m₀, ¬ jacobiGridStop K J P u0 ε (m + 1))
    (i : Fin (K * J)) :
    (jacobiGridQDetRep K J P ε).evalReal ParamTuple.empty (gridInitInterp K J u0) i =
      some (jacobiGridIter K J P u0 (m₀ + 1)
        (((i.val / J : ℕ) : ℤ) + 1) (((i.val % J : ℕ) : ℤ) + 1)) := by
  refine (jacobiGridQDetRep K J P ε).evalReal_of_mem_I_of_first ParamTuple.empty
    (gridInitInterp K J u0) (Finset.mem_univ i) m₀ ?_ fun m hm ↦ ?_
  · have hu : UncondQTerm.evalBool ((jacobiGridQDetRep K J P ε).infTerms i m₀).1
        ParamTuple.empty (gridInitInterp K J u0) = some true := by
      change evalBool (gridInitInterp K J u0) (jacobiVExpr K J P ε (m₀ + 1)) = some true
      rw [evalBool_jacobiVExpr K J P u0 ε he, @decide_eq_true _ (Classical.propDecidable _) hStop]
    exact (CondQTerm.evalBranch_of_true _ _ _ hu).trans (evalReal_jacobiUExpr K J P u0 he _ _ _)
  · have hu : UncondQTerm.evalBool ((jacobiGridQDetRep K J P ε).infTerms i m).1
        ParamTuple.empty (gridInitInterp K J u0) = some false := by
      change evalBool (gridInitInterp K J u0) (jacobiVExpr K J P ε (m + 1)) = some false
      rw [evalBool_jacobiVExpr K J P u0 ε he,
        @decide_eq_false _ (Classical.propDecidable _) (hPrev m hm)]
    exact CondQTerm.evalBranch_of_false _ ParamTuple.empty (gridInitInterp K J u0) hu

/-- If `jacobiGridStop K J P u0 ε n₀` holds for some step $n_0 \ge 1$, then there exists a least
stopping step $m_0 + 1$ at which `jacobiGridQDetRep` evaluates every output `i : Fin (K * J)` to
`jacobiGridIter K J P u0 (m₀ + 1)`. -/
theorem evalReal_jacobiGridQDetRep_of_exists (K J : ℕ) (P : FivePointGridCoeffs K J)
    (u0 : ℤ → ℤ → ℝ) (ε : ℝ)
    (he : ∀ k ∈ Finset.Icc (1 : ℤ) K, ∀ j ∈ Finset.Icc (1 : ℤ) J, P.e k j ≠ 0)
    (hex : ∃ n₀ ≥ 1, jacobiGridStop K J P u0 ε n₀) :
    ∃ m₀ : ℕ, jacobiGridStop K J P u0 ε (m₀ + 1) ∧
      (∀ m < m₀, ¬ jacobiGridStop K J P u0 ε (m + 1)) ∧
      ∀ i : Fin (K * J),
        (jacobiGridQDetRep K J P ε).evalReal ParamTuple.empty (gridInitInterp K J u0) i =
          some (jacobiGridIter K J P u0 (m₀ + 1)
            (((i.val / J : ℕ) : ℤ) + 1) (((i.val % J : ℕ) : ℤ) + 1)) := by
  classical
  have hex' : ∃ m : ℕ, jacobiGridStop K J P u0 ε (m + 1) :=
    let ⟨n₀, hn₀, hstop⟩ := hex; ⟨n₀ - 1, by rwa [Nat.sub_add_cancel hn₀]⟩
  exact ⟨Nat.find hex', Nat.find_spec hex', fun _ hm ↦ Nat.find_min hex' hm, fun i ↦
    evalReal_jacobiGridQDetRep_of_first K J P u0 ε he (Nat.find hex') (Nat.find_spec hex')
      (fun _ hm ↦ Nat.find_min hex' hm) i⟩

/-! ### Subsections 3.3.2 & 3.3.3: Realizability, height, and stages of the Jacobi method -/

/-- Nesting level of each grid value $u_{kj}^n \in V_n$ after $n$ stages: each stage adds $5$
nesting levels (1 multiplication level, 3 doubling addition levels, and 1 division level). -/
def jacobiUNestingLevel (n : ℕ) : ℕ := 5 * n

theorem jacobiUNestingLevel_def (n : ℕ) : jacobiUNestingLevel n = 5 * n := by
  rw [jacobiUNestingLevel]

@[simp, grind =]
theorem jacobiUNestingLevel_zero : jacobiUNestingLevel 0 = 0 := by simp [jacobiUNestingLevel]

@[simp, grind =]
theorem jacobiUNestingLevel_succ (n : ℕ) :
    jacobiUNestingLevel (n + 1) = jacobiUNestingLevel n + 5 := by
  simp [jacobiUNestingLevel, Nat.mul_add]

/-- Every stage $p \ge 1$ of the $Q$-effective implementation of the algorithm $\mathcal{J}$ has
five levels of nesting. -/
theorem jacobiUNestingLevel_stage_diff (p : ℕ) (hp : 1 ≤ p) :
    jacobiUNestingLevel p - jacobiUNestingLevel (p - 1) = 5 := by
  simp [jacobiUNestingLevel]; omega

/-- Nesting level $T^{v^{n_0}}$ of the stopping condition $v^{n_0}$ on a $K \times J$ grid:
$5n_0$ levels to compute $V_{n_0}$, followed by $3$ levels for $|u_{kj}^{n_0} - u_{kj}^{n_0-1}| <
\epsilon$, and $\lceil \log_2(KJ) \rceil$ levels for the conjunction chain of length $KJ$. -/
def jacobiVNestingLevel (K J n0 : ℕ) : ℕ := 5 * n0 + 3 + Nat.clog 2 (K * J)

theorem jacobiVNestingLevel_def (K J n0 : ℕ) :
    jacobiVNestingLevel K J n0 = 5 * n0 + 3 + Nat.clog 2 (K * J) := by
  rw [jacobiVNestingLevel]

theorem jacobiUNestingLevel_le_jacobiVNestingLevel (K J n0 : ℕ) :
    jacobiUNestingLevel n0 ≤ jacobiVNestingLevel K J n0 := by
  simp [jacobiUNestingLevel, jacobiVNestingLevel]; omega

/-- Height $D_{\mathcal{J}}$ of the Jacobi grid algorithm $\mathcal{J}$ when stopping predicate
$v^{n_0}$ holds at step $n_0$, defined as the maximum nesting level over the output expression set
$\widetilde{W}(\bar{N}) = \{v^{n_0}\} \cup V_{n_0}$. -/
def jacobiHeight (K J n0 : ℕ) : ℕ :=
  max (jacobiUNestingLevel n0) (jacobiVNestingLevel K J n0)

theorem jacobiHeight_def (K J n0 : ℕ) :
    jacobiHeight K J n0 = max (jacobiUNestingLevel n0) (jacobiVNestingLevel K J n0) := by
  rw [jacobiHeight]

/-- If $n_0$ is the iteration step at which $v^{n_0}$ holds, then the height of the algorithm
$\mathcal{J}$ is $D_{\mathcal{J}} = 5n_0 + 3 + \lceil \log_2(KJ) \rceil$. -/
@[simp, grind =]
theorem jacobiHeight_eq (K J n0 : ℕ) :
    jacobiHeight K J n0 = 5 * n0 + 3 + Nat.clog 2 (K * J) := by
  rw [jacobiHeight, max_eq_right (jacobiUNestingLevel_le_jacobiVNestingLevel K J n0),
    jacobiVNestingLevel]

/-- At any nesting level $r$, only finitely many iteration stages $n \ge 1$ (namely those with
$5(n - 1) < r$) contribute operations at level $r$, ensuring finiteness of operations at every
nesting level and hence realizability of the $Q$-effective implementation of $\mathcal{J}$. -/
theorem jacobiActiveStagesFinite (r : ℕ) :
    Set.Finite {n : ℕ | 1 ≤ n ∧ 5 * (n - 1) < r} := by
  refine (Set.finite_le_nat (r + 1)).subset ?_
  intro n ⟨hn1, hnr⟩; change n ≤ r + 1; omega

@[simp]
theorem nestingLevel_jacobiUExpr_zero (K J : ℕ) (P : FivePointGridCoeffs K J) (k j : ℤ) :
    nestingLevel (jacobiUExpr K J P 0 k j) = 0 := by
  by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J <;> simp [jacobiUExpr, h]

theorem nestingLevel_jacobiUExpr_one_of_mem (K J : ℕ) (P : FivePointGridCoeffs K J)
    {k j : ℤ} (h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J) :
    nestingLevel (jacobiUExpr K J P 1 k j) = 5 := by
  rw [jacobiUExpr_succ_of_mem K J P 0 k j h]
  simp

theorem nestingLevel_jacobiUExpr_le (K J : ℕ) (P : FivePointGridCoeffs K J)
    (n : ℕ) (k j : ℤ) :
    nestingLevel (jacobiUExpr K J P n k j) ≤ 5 * n := by
  induction n generalizing k j with
  | zero => simp
  | succ n ih =>
      by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J
      · rw [jacobiUExpr_succ_of_mem K J P n k j h]
        have h1 := ih (k - 1) j
        have h2 := ih k (j - 1)
        have h3 := ih (k + 1) j
        have h4 := ih k (j + 1)
        simp only [nestingLevel_binary, nestingLevel_const]
        omega
      · rw [jacobiUExpr_of_not_mem K J P (n + 1) k j h]; simp

theorem exists_interior_neighbor_of_two_le {K J : ℕ} (hKJ : 2 ≤ K * J)
    {k j : ℤ} (h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J) :
    (1 ≤ k - 1 ∧ k - 1 ≤ K ∧ 1 ≤ j ∧ j ≤ J) ∨
      (1 ≤ k ∧ k ≤ K ∧ 1 ≤ j - 1 ∧ j - 1 ≤ J) ∨
      (1 ≤ k + 1 ∧ k + 1 ≤ K ∧ 1 ≤ j ∧ j ≤ J) ∨
      (1 ≤ k ∧ k ≤ K ∧ 1 ≤ j + 1 ∧ j + 1 ≤ J) := by
  have h2 : 2 ≤ K ∨ 2 ≤ J := by
    by_contra hnot; push Not at hnot
    have : K * J ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases h2 with hK2 | hJ2
  · by_cases hk1 : k = 1
    · right; right; left; omega
    · left; omega
  · by_cases hj1 : j = 1
    · right; right; right; omega
    · right; left; omega

/-- On any grid of size $KJ \ge 2$, every interior expression $u_{kj}^n$ ($n \ge 1$) has exact
syntactic nesting level $T^{u_{kj}^n} = 5n$. -/
theorem nestingLevel_jacobiUExpr_of_mem {K J : ℕ} (P : FivePointGridCoeffs K J)
    (hKJ : 2 ≤ K * J) {n : ℕ} (hn : 1 ≤ n) {k j : ℤ}
    (h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J) :
    nestingLevel (jacobiUExpr K J P n k j) = 5 * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m generalizing k j with
  | zero => exact nestingLevel_jacobiUExpr_one_of_mem K J P h
  | succ m ih =>
      rw [jacobiUExpr_succ_of_mem K J P (m + 1) k j h]
      have hle1 := nestingLevel_jacobiUExpr_le K J P (m + 1) (k - 1) j
      have hle2 := nestingLevel_jacobiUExpr_le K J P (m + 1) k (j - 1)
      have hle3 := nestingLevel_jacobiUExpr_le K J P (m + 1) (k + 1) j
      have hle4 := nestingLevel_jacobiUExpr_le K J P (m + 1) k (j + 1)
      simp only [nestingLevel_binary, nestingLevel_const]
      rcases exists_interior_neighbor_of_two_le hKJ h with hn1 | hn2 | hn3 | hn4
      · have heq := ih hn1; omega
      · have heq := ih hn2; omega
      · have heq := ih hn3; omega
      · have heq := ih hn4; omega

private def jacobiVCellExpr (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) (n : ℕ)
    (p : Fin K × Fin J) : QExpr (Fin K × Fin J) :=
  .binary .lt (.unary .abs (.binary .sub
    (jacobiUExpr K J P n ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1))
    (jacobiUExpr K J P (n - 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)))) (.const ε)

private theorem jacobiVCellExpr_list_ne_nil {K J : ℕ} (hKJ : 2 ≤ K * J)
    (f : Fin K × Fin J → QExpr (Fin K × Fin J)) : ((jacobiCellCells K J).map f) ≠ [] := by
  intro hnil; have hlen := congrArg List.length hnil
  simp only [List.length_map, length_jacobiCellCells, List.length_nil] at hlen; omega

/-- On any grid of size $KJ \ge 2$, the stopping expression $v^n$ ($n \ge 1$) has exact syntactic
nesting level $T^{v^n} = 5n + 3 + \lceil \log_2(KJ) \rceil$. -/
theorem nestingLevel_jacobiVExpr {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hKJ : 2 ≤ K * J) {n : ℕ} (hn : 1 ≤ n) :
    nestingLevel (jacobiVExpr K J P ε n) = 5 * n + 3 + Nat.clog 2 (K * J) := by
  have hunif : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε n),
      nestingLevel z = 5 * n + 3 := by
    rintro z hz; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
    have hp : 1 ≤ (p.1.val : ℤ) + 1 ∧ (p.1.val : ℤ) + 1 ≤ K ∧
        1 ≤ (p.2.val : ℤ) + 1 ∧ (p.2.val : ℤ) + 1 ≤ J := by omega
    have hu_curr := nestingLevel_jacobiUExpr_of_mem P hKJ hn hp
    have hu_prev :=
      nestingLevel_jacobiUExpr_le K J P (n - 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)
    simp only [jacobiVCellExpr, nestingLevel_binary, nestingLevel_unary, nestingLevel_const,
      hu_curr]; omega
  change nestingLevel (doublingChain .and (.boolConst true)
    ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε n))) = _
  rw [nestingLevel_doublingChain_of_uniform .and (.boolConst true)
    (jacobiVCellExpr_list_ne_nil hKJ _) hunif, List.length_map, length_jacobiCellCells]

/-- On a $1 \times 1$ grid, every iterate expression `jacobiUExpr 1 1 P (m + 1) 1 1` stabilizes
syntactically to `jacobiUExpr 1 1 P 1 1 1` because all four neighbors lie on the zero boundary. -/
theorem jacobiUExpr_one_one_stabilizes (P : FivePointGridCoeffs 1 1) (m : ℕ) :
    jacobiUExpr 1 1 P (m + 1) 1 1 = jacobiUExpr 1 1 P 1 1 1 := by
  have h11 : (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (1 : ℕ) ∧ (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (1 : ℕ) := by omega
  rw [jacobiUExpr_succ_of_mem 1 1 P m 1 1 h11, jacobiUExpr_succ_of_mem 1 1 P 0 1 1 h11]
  have h01 : ¬((1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (1 : ℕ) ∧ (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (1 : ℕ)) := by omega
  have h10 : ¬((1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (1 : ℕ) ∧ (1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (1 : ℕ)) := by omega
  have h21 : ¬((1 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ (1 : ℕ) ∧ (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (1 : ℕ)) := by omega
  have h12 : ¬((1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (1 : ℕ) ∧ (1 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ (1 : ℕ)) := by omega
  simp only [sub_self, one_add_one_eq_two]
  rw [jacobiUExpr_of_not_mem 1 1 P m 0 1 h01, jacobiUExpr_of_not_mem 1 1 P 0 0 1 h01,
    jacobiUExpr_of_not_mem 1 1 P m 1 0 h10, jacobiUExpr_of_not_mem 1 1 P 0 1 0 h10,
    jacobiUExpr_of_not_mem 1 1 P m 2 1 h21, jacobiUExpr_of_not_mem 1 1 P 0 2 1 h21,
    jacobiUExpr_of_not_mem 1 1 P m 1 2 h12, jacobiUExpr_of_not_mem 1 1 P 0 1 2 h12]

/-- On a $1 \times 1$ grid, every stopping expression `jacobiVExpr 1 1 P ε (m + 2)` stabilizes
syntactically to `jacobiVExpr 1 1 P ε 2`. -/
theorem jacobiVExpr_one_one_stabilizes (P : FivePointGridCoeffs 1 1) (ε : ℝ) (m : ℕ) :
    jacobiVExpr 1 1 P ε (m + 2) = jacobiVExpr 1 1 P ε 2 := by
  have hcells : jacobiCellCells 1 1 = [(0, 0)] := by decide
  have hsub : m + 2 - 1 = m + 1 := by omega
  simp only [jacobiVExpr, hcells, List.map_cons, List.map_nil, Fin.val_zero, CharP.cast_eq_zero,
    zero_add, hsub]
  rw [show m + 2 = (m + 1) + 1 by omega, show (2 : ℕ) = 1 + 1 by rfl,
    jacobiUExpr_one_one_stabilizes P (m + 1), jacobiUExpr_one_one_stabilizes P m,
    jacobiUExpr_one_one_stabilizes P 1]

/-- On a $1 \times 1$ grid, `jacobiUExpr 1 1 P n 1 1` has constant nesting level $5$ for every
$n \ge 1$. -/
theorem nestingLevel_jacobiUExpr_one_one (P : FivePointGridCoeffs 1 1) {n : ℕ} (hn : 1 ≤ n) :
    nestingLevel (jacobiUExpr 1 1 P n 1 1) = 5 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [jacobiUExpr_one_one_stabilizes]
  exact nestingLevel_jacobiUExpr_one_of_mem 1 1 P ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- On a $1 \times 1$ grid, `jacobiVExpr 1 1 P ε n` has constant nesting level $8$ for every
$n \ge 1$. -/
theorem nestingLevel_jacobiVExpr_one_one (P : FivePointGridCoeffs 1 1) (ε : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    nestingLevel (jacobiVExpr 1 1 P ε n) = 8 := by
  have hcells : jacobiCellCells 1 1 = [(0, 0)] := by decide
  have hu1 := nestingLevel_jacobiUExpr_one_one P le_rfl
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp [jacobiVExpr, hcells, hu1]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn2
    rw [show n = m + 2 by omega, jacobiVExpr_one_one_stabilizes]
    have hu2 := nestingLevel_jacobiUExpr_one_one P (n := 2) (by omega)
    simp [jacobiVExpr, hcells, hu1, hu2]

private theorem activeExprsWtilde_jacobiGridQDetRep (K J : ℕ) (P : FivePointGridCoeffs K J)
    (ε : ℝ) (stopIdx : Fin (K * J) → ℕ) :
    activeExprsWtilde (jacobiGridQDetRep K J P ε) ParamTuple.empty stopIdx =
      (List.finRange (K * J)).flatMap fun i ↦ [jacobiVExpr K J P ε (stopIdx i + 1),
        jacobiUExpr K J P (stopIdx i + 1)
          (((i.val / J : ℕ) : ℤ) + 1) (((i.val % J : ℕ) : ℤ) + 1)] := by
  change ((List.finRange (K * J)).filter (· ∈ (∅ : Finset _))).filterMap _ ++
    ((List.finRange (K * J)).filter (· ∈ (∅ : Finset _))).flatMap _ ++
    ((List.finRange (K * J)).filter (· ∈ (Finset.univ : Finset _))).flatMap (fun i ↦
      (some (jacobiVExpr K J P ε (stopIdx i + 1))).toList ++ (some (jacobiUExpr K J P
        (stopIdx i + 1) (((i.val / J : ℕ) : ℤ) + 1) (((i.val % J : ℕ) : ℤ) + 1))).toList) = _
  simp

/-- Exact algorithm height $D_{\mathcal{J}} = 5n_0 + 3 + \lceil \log_2(KJ) \rceil$ of the genuine
$Q$-determinant representation `jacobiGridQDetRep K J P ε` when stopping at iteration $n_0 \ge 1$
(`stopIdx = fun _ ↦ n0 - 1`) on any grid with $KJ \ge 2$. -/
theorem algHeight_jacobiGridQDetRep {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hKJ : 2 ≤ K * J) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algHeight (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) =
      5 * n0 + 3 + Nat.clog 2 (K * J) := by
  rw [algHeight_eq_maxNestingLevel_activeExprsWtilde, activeExprsWtilde_jacobiGridQDetRep]
  have hn0_eq : n0 - 1 + 1 = n0 := by omega
  apply le_antisymm
  · rw [maxNestingLevelOfExprs_le_iff]
    intro w hw
    simp only [List.mem_flatMap, List.mem_finRange, true_and, hn0_eq, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    obtain ⟨i, rfl | rfl⟩ := hw
    · rw [nestingLevel_jacobiVExpr P ε hKJ hn0]
    · rw [nestingLevel_jacobiUExpr_of_mem P hKJ hn0 (jacobiOutputCoords_mem i)]; omega
  · let i0 : Fin (K * J) := ⟨0, by omega⟩
    have hmem : jacobiVExpr K J P ε n0 ∈ (List.finRange (K * J)).flatMap fun i ↦
        [jacobiVExpr K J P ε (n0 - 1 + 1), jacobiUExpr K J P (n0 - 1 + 1)
          (((i.val / J : ℕ) : ℤ) + 1) (((i.val % J : ℕ) : ℤ) + 1)] :=
      List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, by rw [hn0_eq]; exact List.mem_cons_self⟩
    rw [← nestingLevel_jacobiVExpr P ε hKJ hn0]
    exact nestingLevel_le_maxNestingLevelOfExprs hmem

/-- On a $1 \times 1$ grid, for every stopping assignment `stopIdx : Fin (1 * 1) → ℕ`, the
algorithm height of `jacobiGridQDetRep 1 1 P ε` stabilizes at $8$. -/
theorem algHeight_jacobiGridQDetRep_one_one (P : FivePointGridCoeffs 1 1) (ε : ℝ)
    (stopIdx : Fin (1 * 1) → ℕ) :
    algHeight (jacobiGridQDetRep 1 1 P ε) ParamTuple.empty stopIdx = 8 := by
  rw [algHeight_eq_maxNestingLevel_activeExprsWtilde, activeExprsWtilde_jacobiGridQDetRep]
  have hv := nestingLevel_jacobiVExpr_one_one P ε (Nat.succ_pos (stopIdx 0))
  have hu := nestingLevel_jacobiUExpr_one_one P (Nat.succ_pos (stopIdx 0))
  have hact : ((List.finRange (1 * 1)).flatMap fun i ↦
      [jacobiVExpr 1 1 P ε (stopIdx i + 1), jacobiUExpr 1 1 P (stopIdx i + 1)
        (((i.val / 1 : ℕ) : ℤ) + 1) (((i.val % 1 : ℕ) : ℤ) + 1)]) =
      [jacobiVExpr 1 1 P ε (stopIdx 0 + 1), jacobiUExpr 1 1 P (stopIdx 0 + 1) 1 1] := by
    simp [List.finRange_succ]
  rw [hact]
  apply le_antisymm
  · rw [maxNestingLevelOfExprs_le_iff]; intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> [simp [hv]; simp [hu]]
  · have hle := nestingLevel_le_maxNestingLevelOfExprs (w := jacobiVExpr 1 1 P ε (stopIdx 0 + 1))
      (exprs := [jacobiVExpr 1 1 P ε (stopIdx 0 + 1), jacobiUExpr 1 1 P (stopIdx 0 + 1) 1 1])
      List.mem_cons_self
    rwa [hv] at hle

/-- Exact algorithm height of `jacobiGridQDetRep K J P ε` for all nonempty grids ($1 \le K$,
$1 \le J$) and stopping iterations $n_0 \ge 1$: equals $8$ on $1 \times 1$ and
$5n_0 + 3 + \lceil \log_2(KJ) \rceil$ whenever $KJ \ge 2$. -/
theorem algHeight_jacobiGridQDetRep_general {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algHeight (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) =
      if K * J = 1 then 8 else 5 * n0 + 3 + Nat.clog 2 (K * J) := by
  split_ifs with h1
  · have hK1 : K = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hJ1 : J = 1 := Nat.eq_one_of_mul_eq_one_left h1
    subst hK1 hJ1; exact algHeight_jacobiGridQDetRep_one_one P ε _
  · have hKJ1 : 0 < K * J := Nat.mul_pos hK hJ
    exact algHeight_jacobiGridQDetRep P ε (by omega) hn0

/-- Counterexample witnessing that Lemma 4 (`\label{l:realJ}`) fails on a $1 \times 1$ grid when
$n_0 \ge 2$: for the discrete Poisson stencil with $f_{11} = 1$, $u^0 = 0$, and $\epsilon = 1/8$,
$n_0 = 2$ is the first stopping step (`evalReal` returns `some (1 / 4)`), yet
`algHeight = 8 ≠ 13 = jacobiHeight 1 1 2`. -/
theorem lemma4_one_one_counterexample :
    let P := poissonFivePointCoeffs 1 1 (fun _ _ ↦ 1)
    let u0 : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    ¬ jacobiGridStop 1 1 P u0 (1 / 8) 1 ∧
      jacobiGridStop 1 1 P u0 (1 / 8) 2 ∧
      (jacobiGridQDetRep 1 1 P (1 / 8)).evalReal ParamTuple.empty (gridInitInterp 1 1 u0) 0 =
        some (1 / 4) ∧
      algHeight (jacobiGridQDetRep 1 1 P (1 / 8)) ParamTuple.empty (fun _ ↦ 1) = 8 ∧
      jacobiHeight 1 1 2 = 13 ∧
      algHeight (jacobiGridQDetRep 1 1 P (1 / 8)) ParamTuple.empty (fun _ ↦ 1) ≠
        jacobiHeight 1 1 2 := by
  intro P u0
  have hnot1 : ¬ jacobiGridStop 1 1 P u0 (1 / 8) 1 := by
    intro hstop
    have hcell := hstop 1 (by simp) 1 (by simp)
    have hdiff :
        |jacobiGridIter 1 1 P u0 1 1 1 - jacobiGridIter 1 1 P u0 0 1 1| = (1 / 4 : ℝ) := by
      simp [jacobiGridIter, jacobiGridStep, clampGrid, P, u0]
    rw [hdiff] at hcell; norm_num at hcell
  have hstop2 : jacobiGridStop 1 1 P u0 (1 / 8) 2 := by
    intro k hk j hj
    have hk1 : k = 1 := by simp only [Finset.mem_Icc] at hk; omega
    have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
    subst hk1 hj1
    have hdiff : |jacobiGridIter 1 1 P u0 2 1 1 - jacobiGridIter 1 1 P u0 1 1 1| = 0 := by
      simp [jacobiGridIter, jacobiGridStep, clampGrid, P]
    rw [hdiff]; norm_num
  have heval :
      (jacobiGridQDetRep 1 1 P (1 / 8)).evalReal ParamTuple.empty (gridInitInterp 1 1 u0) 0 =
        some (1 / 4) := by
    have he : ∀ k ∈ Finset.Icc (1 : ℤ) 1, ∀ j ∈ Finset.Icc (1 : ℤ) 1, P.e k j ≠ 0 :=
      fun k _ j _ ↦ poissonFivePointCoeffs_e_ne_zero 1 1 _ k j
    have hfirst := evalReal_jacobiGridQDetRep_of_first 1 1 P u0 (1 / 8) he 1 hstop2
      (fun m hm ↦ by have hm0 : m = 0 := by omega
                     subst hm0; exact hnot1) 0
    have hval : jacobiGridIter 1 1 P u0 2 1 1 = 1 / 4 := by
      simp [jacobiGridIter, jacobiGridStep, clampGrid, P]
    rw [← hval]; exact hfirst
  have hH := algHeight_jacobiGridQDetRep_one_one P (1 / 8) (fun _ ↦ 1)
  have hJH : jacobiHeight 1 1 2 = 13 := by decide
  refine ⟨hnot1, hstop2, heval, hH, hJH, by omega⟩

/-- Counterexample witnessing that Lemma 5 (`\label{l:st}`) fails on a $1 \times 1$ grid for
stages $p \ge 2$: `jacobiUExpr 1 1 P 2 1 1` has nesting level
$5 \ne 10 = \mathrm{jacobiUNestingLevel}\;2$, and stage $2$ adds $0 \ne 5$ nesting levels. -/
theorem lemma5_one_one_counterexample (P : FivePointGridCoeffs 1 1) :
    nestingLevel (jacobiUExpr 1 1 P 2 1 1) = 5 ∧
      jacobiUNestingLevel 2 = 10 ∧
      nestingLevel (jacobiUExpr 1 1 P 2 1 1) ≠ jacobiUNestingLevel 2 ∧
      nestingLevel (jacobiUExpr 1 1 P 2 1 1) - nestingLevel (jacobiUExpr 1 1 P 1 1 1) = 0 ∧
      nestingLevel (jacobiUExpr 1 1 P 2 1 1) - nestingLevel (jacobiUExpr 1 1 P 1 1 1) ≠ 5 := by
  have h1 := nestingLevel_jacobiUExpr_one_one P (n := 1) (by omega)
  have h2 := nestingLevel_jacobiUExpr_one_one P (n := 2) (by omega)
  have hU : jacobiUNestingLevel 2 = 10 := by decide
  refine ⟨h2, hU, by omega, by omega, by omega⟩

private theorem mem_opSubexprsAtLevel_binary_left {B : Type*} {r : ℕ} {g : BinaryOp}
    {w v e : QExpr B} (he : e ∈ opSubexprsAtLevel r w) :
    e ∈ opSubexprsAtLevel r (.binary g w v) := by
  simp only [opSubexprsAtLevel_binary, List.mem_append]; exact Or.inl (Or.inl he)

private theorem mem_opSubexprsAtLevel_binary_right {B : Type*} {r : ℕ} {g : BinaryOp}
    {w v e : QExpr B} (he : e ∈ opSubexprsAtLevel r v) :
    e ∈ opSubexprsAtLevel r (.binary g w v) := by
  simp only [opSubexprsAtLevel_binary, List.mem_append]; exact Or.inl (Or.inr he)

private theorem mem_opSubexprsAtLevel_binary_elim {B : Type*} {r : ℕ} {g : BinaryOp}
    {w v e : QExpr B} (hne : r ≠ max (nestingLevel w) (nestingLevel v) + 1)
    (he : e ∈ opSubexprsAtLevel r (.binary g w v)) :
    e ∈ opSubexprsAtLevel r w ∨ e ∈ opSubexprsAtLevel r v := by
  simpa [opSubexprsAtLevel_binary, hne] using he

private theorem mem_opSubexprsAtLevel_unary_elim {B : Type*} {r : ℕ} {f : UnaryOp}
    {w e : QExpr B} (hne : r ≠ nestingLevel w + 1)
    (he : e ∈ opSubexprsAtLevel r (.unary f w)) : e ∈ opSubexprsAtLevel r w := by
  simpa [opSubexprsAtLevel_unary, hne] using he

private def jacobiUBoundList (K J : ℕ) (P : FivePointGridCoeffs K J) (r : ℕ) :
    List (QExpr (Fin K × Fin J)) :=
  (List.range (r + 1)).flatMap fun m ↦ (jacobiCellCells K J).flatMap fun p ↦
    opSubexprsAtLevel r (jacobiUExpr K J P (m + 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1))

private theorem mem_jacobiUBoundList_of_lt {K J : ℕ} (P : FivePointGridCoeffs K J) {r m : ℕ}
    (hm : m < r + 1) {k j : ℤ} (h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J)
    {e : QExpr (Fin K × Fin J)} (he : e ∈ opSubexprsAtLevel r (jacobiUExpr K J P (m + 1) k j)) :
    e ∈ jacobiUBoundList K J P r := by
  unfold jacobiUBoundList; rw [List.mem_flatMap]
  refine ⟨m, List.mem_range.mpr hm, List.mem_flatMap.mpr ?_⟩
  let p : Fin K × Fin J := (⟨(k - 1).toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩)
  refine ⟨p, mem_jacobiCellCells K J p, ?_⟩
  rwa [show (p.1.val : ℤ) + 1 = k by dsimp [p]; omega,
    show (p.2.val : ℤ) + 1 = j by dsimp [p]; omega]

private theorem mem_jacobiUBoundList {K J : ℕ} (P : FivePointGridCoeffs K J)
    (hKJ : 2 ≤ K * J) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (k j : ℤ)
    {e : QExpr (Fin K × Fin J)} (he : e ∈ opSubexprsAtLevel r (jacobiUExpr K J P n k j)) :
    e ∈ jacobiUBoundList K J P r := by
  induction n generalizing k j with
  | zero => by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J <;> simp [jacobiUExpr, h] at he
  | succ n ih =>
      by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J
      · by_cases hnr : n < r + 1
        · exact mem_jacobiUBoundList_of_lt P hnr h he
        · have hn1 : 1 ≤ n := by omega
          have hStage1 : ∀ {e' : QExpr (Fin K × Fin J)},
              e' ∈ opSubexprsAtLevel r (jacobiUExpr K J P 1 k j) →
                e' ∈ jacobiUBoundList K J P r :=
            fun he' ↦ mem_jacobiUBoundList_of_lt P (by omega) h he'
          have h1eq := jacobiUExpr_succ_of_mem K J P 0 k j h
          rw [jacobiUExpr_succ_of_mem K J P n k j h] at he
          have hle1 := nestingLevel_jacobiUExpr_le K J P n (k - 1) j
          have hle2 := nestingLevel_jacobiUExpr_le K J P n k (j - 1)
          have hle3 := nestingLevel_jacobiUExpr_le K J P n (k + 1) j
          have hle4 := nestingLevel_jacobiUExpr_le K J P n k (j + 1)
          have hmax4 : max (max (nestingLevel (jacobiUExpr K J P n (k - 1) j) + 1)
              (nestingLevel (jacobiUExpr K J P n k (j - 1)) + 1) + 1)
              (max (nestingLevel (jacobiUExpr K J P n (k + 1) j) + 1)
              (nestingLevel (jacobiUExpr K J P n k (j + 1)) + 1) + 1) = 5 * n + 2 := by
            rcases exists_interior_neighbor_of_two_le hKJ h with hn' | hn' | hn' | hn' <;>
              · have := nestingLevel_jacobiUExpr_of_mem P hKJ hn1 hn'; omega
          rcases mem_opSubexprsAtLevel_binary_elim
              (by simp only [nestingLevel_binary, nestingLevel_const]; omega) he with
              he_num | he_c
          · rcases mem_opSubexprsAtLevel_binary_elim
                (by simp only [nestingLevel_binary, nestingLevel_const]; omega) he_num with
                he_sum4 | he_cf
            · have hTerm : ∀ (c : ℝ) (k' j' : ℤ),
                  (∀ {e'}, e' ∈ opSubexprsAtLevel r
                      (.binary .mul (.const c) (jacobiUExpr K J P 0 k' j')) →
                    e' ∈ opSubexprsAtLevel r (jacobiUExpr K J P 1 k j)) →
                  e ∈ opSubexprsAtLevel r
                    (.binary .mul (.const c) (jacobiUExpr K J P n k' j')) →
                  e ∈ jacobiUBoundList K J P r := by
                intro c k' j' hSub0 he_mul
                by_cases h' : 1 ≤ k' ∧ k' ≤ K ∧ 1 ≤ j' ∧ j' ≤ J
                · have hlvl := nestingLevel_jacobiUExpr_of_mem P hKJ hn1 h'
                  rcases mem_opSubexprsAtLevel_binary_elim
                      (by simp only [nestingLevel_const, hlvl]; omega) he_mul with he_ca | he_u
                  · simp at he_ca
                  · exact ih k' j' he_u
                · rw [jacobiUExpr_of_not_mem K J P n k' j' h',
                    ← jacobiUExpr_of_not_mem K J P 0 k' j' h'] at he_mul
                  exact hStage1 (hSub0 he_mul)
              have hPair : ∀ (c₁ c₂ : ℝ) (k₁ j₁ k₂ j₂ : ℤ),
                  (∀ {e'}, e' ∈ opSubexprsAtLevel r (.binary .add
                      (.binary .mul (.const c₁) (jacobiUExpr K J P 0 k₁ j₁))
                      (.binary .mul (.const c₂) (jacobiUExpr K J P 0 k₂ j₂))) →
                    e' ∈ opSubexprsAtLevel r (jacobiUExpr K J P 1 k j)) →
                  e ∈ opSubexprsAtLevel r (.binary .add
                    (.binary .mul (.const c₁) (jacobiUExpr K J P n k₁ j₁))
                    (.binary .mul (.const c₂) (jacobiUExpr K J P n k₂ j₂))) →
                  e ∈ jacobiUBoundList K J P r := by
                intro c₁ c₂ k₁ j₁ k₂ j₂ hSubPair he_p
                by_cases hm : (1 ≤ k₁ ∧ k₁ ≤ K ∧ 1 ≤ j₁ ∧ j₁ ≤ J) ∨
                    (1 ≤ k₂ ∧ k₂ ≤ K ∧ 1 ≤ j₂ ∧ j₂ ≤ J)
                · have hp_ne : r ≠ max (max 0 (nestingLevel (jacobiUExpr K J P n k₁ j₁)) + 1)
                      (max 0 (nestingLevel (jacobiUExpr K J P n k₂ j₂)) + 1) + 1 := by
                    simp only [zero_max]
                    rcases hm with hm1 | hm2 <;>
                      · have := nestingLevel_jacobiUExpr_of_mem P hKJ hn1 (by assumption); omega
                  rcases mem_opSubexprsAtLevel_binary_elim hp_ne he_p with he₁ | he₂
                  · exact hTerm c₁ k₁ j₁
                      (fun h0 ↦ hSubPair (mem_opSubexprsAtLevel_binary_left h0)) he₁
                  · exact hTerm c₂ k₂ j₂
                      (fun h0 ↦ hSubPair (mem_opSubexprsAtLevel_binary_right h0)) he₂
                · rw [not_or] at hm
                  rw [jacobiUExpr_of_not_mem K J P n k₁ j₁ hm.1,
                    ← jacobiUExpr_of_not_mem K J P 0 k₁ j₁ hm.1,
                    jacobiUExpr_of_not_mem K J P n k₂ j₂ hm.2,
                    ← jacobiUExpr_of_not_mem K J P 0 k₂ j₂ hm.2] at he_p
                  exact hStage1 (hSubPair he_p)
              rcases mem_opSubexprsAtLevel_binary_elim
                  (by simp only [nestingLevel_binary, nestingLevel_const]; omega) he_sum4 with
                  he_12 | he_34
              · exact hPair _ _ _ _ _ _ (fun {e'} h0 ↦ by
                  rw [h1eq]; exact mem_opSubexprsAtLevel_binary_left
                    (mem_opSubexprsAtLevel_binary_left (mem_opSubexprsAtLevel_binary_left h0)))
                  he_12
              · exact hPair _ _ _ _ _ _ (fun {e'} h0 ↦ by
                  rw [h1eq]; exact mem_opSubexprsAtLevel_binary_left
                    (mem_opSubexprsAtLevel_binary_left (mem_opSubexprsAtLevel_binary_right h0)))
                  he_34
            · simp at he_cf
          · simp at he_c
      · rw [jacobiUExpr_of_not_mem K J P (n + 1) k j h] at he; simp at he

/-- The $Q$-effective implementation of the genuine untruncated five-point Jacobi grid
$Q$-determinant `jacobiGridQDetRep K J P ε` is realizable for all grid dimensions $(K, J)$,
coefficients $P$, and accuracy $\epsilon$. -/
theorem isRealizable_jacobiGridQDetRep (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) :
    IsRealizable (jacobiGridQDetRep K J P ε) := by
  classical
  by_cases hKJ0 : K * J = 0
  · exact isRealizable_of_I_empty
      (Finset.eq_empty_of_forall_notMem fun i _ ↦ by have := i.isLt; omega)
  · by_cases hKJ1 : K * J = 1
    · have hK1 : K = 1 := Nat.eq_one_of_mul_eq_one_right hKJ1
      have hJ1 : J = 1 := Nat.eq_one_of_mul_eq_one_left hKJ1
      subst hK1 hJ1
      have hI : (jacobiGridQDetRep 1 1 P ε).part.I.Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      refine isRealizable_of_cond2 hI fun r _ ↦ ?_
      let finList : List (QExpr (Fin 1 × Fin 1)) :=
        opSubexprsAtLevel r (jacobiVExpr 1 1 P ε 1) ++
          opSubexprsAtLevel r (jacobiVExpr 1 1 P ε 2) ++
          opSubexprsAtLevel r (jacobiUExpr 1 1 P 1 1 1)
      refine finList.toFinset.finite_toSet.subset ?_
      rintro e ⟨i, _, m, w, hbranch, he⟩
      have hi0 : i.val = 0 := by omega
      simp only [Finset.mem_coe, List.mem_toFinset, finList, List.mem_append, jacobiGridQDetRep,
        hi0, Nat.zero_div, Nat.zero_mod, CharP.cast_eq_zero, zero_add, Option.some.injEq]
        at hbranch ⊢
      rcases hbranch with rfl | rfl
      · cases m with
        | zero => exact Or.inl (Or.inl he)
        | succ m' => rw [jacobiVExpr_one_one_stabilizes P ε m'] at he; exact Or.inl (Or.inr he)
      · rw [jacobiUExpr_one_one_stabilizes P m] at he; exact Or.inr he
    · have hKJ2 : 2 ≤ K * J := by omega
      have hI : (jacobiGridQDetRep K J P ε).part.I.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine isRealizable_of_cond2 hI fun r hr ↦ ?_
      let finList : List (QExpr (Fin K × Fin J)) := jacobiUBoundList K J P r ++
        (List.range r).flatMap (fun m ↦ opSubexprsAtLevel r (jacobiVExpr K J P ε (m + 1)))
      refine finList.toFinset.finite_toSet.subset ?_
      rintro e ⟨i, _, m, w, hbranch, he⟩
      simp only [Finset.mem_coe, List.mem_toFinset, finList, List.mem_append, jacobiGridQDetRep,
        Option.some.injEq] at hbranch ⊢
      rcases hbranch with rfl | rfl
      · by_cases hmr : m < r
        · exact Or.inr (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hmr, he⟩)
        · refine Or.inl ?_
          have hge : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (m + 1)),
              r ≤ nestingLevel z := by
            rintro z hz; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
            have hp : 1 ≤ (p.1.val : ℤ) + 1 ∧ (p.1.val : ℤ) + 1 ≤ K ∧
                1 ≤ (p.2.val : ℤ) + 1 ∧ (p.2.val : ℤ) + 1 ≤ J := by omega
            have hu_curr := nestingLevel_jacobiUExpr_of_mem (n := m + 1) P hKJ2 (by omega) hp
            simp only [jacobiVCellExpr, nestingLevel_binary, nestingLevel_unary, hu_curr]; omega
          obtain ⟨z, hz, hez⟩ := mem_opSubexprsAtLevel_doublingChain_of_le .and (.boolConst true)
            (jacobiVCellExpr_list_ne_nil hKJ2 _) hge he
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
          let k : ℤ := (p.1.val : ℤ) + 1; let j : ℤ := (p.2.val : ℤ) + 1
          have hp : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J := by dsimp [k, j]; omega
          have hu_curr := nestingLevel_jacobiUExpr_of_mem (n := m + 1) P hKJ2 (by omega) hp
          have hu_prev := nestingLevel_jacobiUExpr_le K J P m k j
          change e ∈ opSubexprsAtLevel r (.binary .lt (.unary .abs (.binary .sub
            (jacobiUExpr K J P (m + 1) k j) (jacobiUExpr K J P (m + 1 - 1) k j)))
            (.const ε)) at hez
          rw [show m + 1 - 1 = m by omega] at hez
          rcases mem_opSubexprsAtLevel_binary_elim
              (by simp only [nestingLevel_unary, nestingLevel_binary, nestingLevel_const,
                hu_curr]; omega) hez with he_abs | he_eps
          · have he_sub := mem_opSubexprsAtLevel_unary_elim
              (by simp only [nestingLevel_binary, hu_curr]; omega) he_abs
            rcases mem_opSubexprsAtLevel_binary_elim (by rw [hu_curr]; omega) he_sub with
                he_u1 | he_u0
            · exact mem_jacobiUBoundList P hKJ2 hr (m + 1) k j he_u1
            · exact mem_jacobiUBoundList P hKJ2 hr m k j he_u0
          · simp at he_eps
      · exact Or.inl (mem_jacobiUBoundList P hKJ2 hr (m + 1) _ _ he)

/-! ### Parameterized Two-Dimension $Q$-Determinant over $\mathbb{N} \times \mathbb{N}$ -/

/-- Converts a tuple-valued coefficient map `(a, b, c, d, e, f)` into
`FivePointGridCoeffs K J`. -/
def tupleToFivePointCoeffs (K J : ℕ)
    (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : FivePointGridCoeffs K J where
  a k j := (P k j).1
  b k j := (P k j).2.1
  c k j := (P k j).2.2.1
  d k j := (P k j).2.2.2.1
  e k j := (P k j).2.2.2.2.1
  f k j := (P k j).2.2.2.2.2

/-- Recursive syntactic expression $u_{kj}^n$ over infinite grid variable labels `ℕ × ℕ`, allowing
the grid dimensions $(K, J)$ to be passed via `ParamTuple 2`. -/
def jacobiUExprDyn (K J : ℕ) (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    ℕ → ℤ → ℤ → QExpr (ℕ × ℕ)
  | 0, k, j =>
      if 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J then .var ((k - 1).toNat, (j - 1).toNat) else .const 0
  | n + 1, k, j =>
      if 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J then
        let c := P k j
        let t1 := QExpr.binary .mul (.const c.1) (jacobiUExprDyn K J P n (k - 1) j)
        let t2 := QExpr.binary .mul (.const c.2.1) (jacobiUExprDyn K J P n k (j - 1))
        let t3 := QExpr.binary .mul (.const c.2.2.1) (jacobiUExprDyn K J P n (k + 1) j)
        let t4 := QExpr.binary .mul (.const c.2.2.2.1) (jacobiUExprDyn K J P n k (j + 1))
        .binary .div (doublingChain .add (.const 0) [t1, t2, t3, t4, .const c.2.2.2.2.2])
          (.const c.2.2.2.2.1)
      else .const 0

/-- Syntactic stopping expression $v^n$ over `ℕ × ℕ` for a $K \times J$ grid. -/
def jacobiVExprDyn (K J : ℕ) (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ) (n : ℕ) :
    QExpr (ℕ × ℕ) :=
  doublingChain .and (.boolConst true)
    ((jacobiCellCells K J).map fun p ↦
      .binary .lt (.unary .abs (.binary .sub
        (jacobiUExprDyn K J P n ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1))
        (jacobiUExprDyn K J P (n - 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)))) (.const ε))

/-- Genuinely `ParamTuple 2`-parameterized single-output $Q$-determinant representation returning
cell $(1, 1)$ at iteration $m + 1$ for runtime grid dimensions
`K = (Nbar 0).val`, `J = (Nbar 1).val`. -/
def jacobiGridParamQDet (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ) :
    QDeterminantRep 2 1 (ℕ × ℕ) where
  part := AlgorithmPartition.pureInf 1
  uncondTerms := fun _ _ ↦ none
  condLength := fun _ _ ↦ 0
  condTerms := fun _ _ ↦ (fun _ ↦ none, fun _ ↦ none)
  infTerms := fun _ m ↦
    (fun Nbar ↦ some (jacobiVExprDyn (Nbar 0).val (Nbar 1).val P ε (m + 1)),
     fun Nbar ↦ some (jacobiUExprDyn (Nbar 0).val (Nbar 1).val P (m + 1) 1 1))

private def mapQVars {B₁ B₂ : Type*} (f : B₁ → B₂) : QExpr B₁ → QExpr B₂
  | .const c => .const c | .boolConst b => .boolConst b | .var b => .var (f b)
  | .paren w => .paren (mapQVars f w) | .unary op w => .unary op (mapQVars f w)
  | .binary op w v => .binary op (mapQVars f w) (mapQVars f v)

private theorem nestingLevel_mapQVars {B₁ B₂ : Type*} (f : B₁ → B₂) :
    ∀ w : QExpr B₁, nestingLevel (mapQVars f w) = nestingLevel w
  | .const _ | .boolConst _ | .var _ => rfl
  | .paren w => nestingLevel_mapQVars f w
  | .unary _ w => by simp [mapQVars, nestingLevel_mapQVars f w]
  | .binary _ w v => by simp [mapQVars, nestingLevel_mapQVars f w, nestingLevel_mapQVars f v]

private theorem opSubexprsAtLevel_mapQVars {B₁ B₂ : Type*} (f : B₁ → B₂) (r : ℕ) :
    ∀ w : QExpr B₁, opSubexprsAtLevel r (mapQVars f w) = (opSubexprsAtLevel r w).map (mapQVars f)
  | .const _ | .boolConst _ | .var _ => rfl
  | .paren w => opSubexprsAtLevel_mapQVars f r w
  | .unary op w => by
      simp only [mapQVars, opSubexprsAtLevel_unary, nestingLevel_mapQVars,
        opSubexprsAtLevel_mapQVars f r w]; split_ifs <;> simp [mapQVars]
  | .binary op w v => by
      simp only [mapQVars, opSubexprsAtLevel_binary, nestingLevel_mapQVars,
        opSubexprsAtLevel_mapQVars f r w, opSubexprsAtLevel_mapQVars f r v]
      split_ifs <;> simp [mapQVars]

private theorem isRealExpr_mapQVars {B₁ B₂ : Type*} (f : B₁ → B₂) {w : QExpr B₁}
    (hw : w.IsRealExpr) : (mapQVars f w).IsRealExpr := by
  induction hw with
  | const c => exact .const c | var b => exact .var (f b) | paren _ ih => exact .paren ih
  | neg _ ih => exact .neg ih | abs _ ih => exact .abs ih | sqrt _ ih => exact .sqrt ih
  | add _ _ ih1 ih2 => exact .add ih1 ih2 | sub _ _ ih1 ih2 => exact .sub ih1 ih2
  | mul _ _ ih1 ih2 => exact .mul ih1 ih2 | div _ _ ih1 ih2 => exact .div ih1 ih2

private theorem isBoolExpr_mapQVars {B₁ B₂ : Type*} (f : B₁ → B₂) {w : QExpr B₁}
    (hw : w.IsBoolExpr) : (mapQVars f w).IsBoolExpr := by
  induction hw with
  | boolConst b => exact .boolConst b | paren _ ih => exact .paren ih | not _ ih => exact .not ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2 | and _ _ ih1 ih2 => exact .and ih1 ih2
  | eq h1 h2 | lt h1 h2 | le h1 h2 | gt h1 h2 | ge h1 h2 | ne h1 h2 =>
      constructor <;> [exact isRealExpr_mapQVars f h1; exact isRealExpr_mapQVars f h2]

private theorem mapQVars_doublingStep {B₁ B₂ : Type*} (f : B₁ → B₂) (g : BinaryOp) :
    ∀ xs : List (QExpr B₁),
      (doublingStep g xs).map (mapQVars f) = doublingStep g (xs.map (mapQVars f))
  | [] | [_] => rfl
  | _ :: _ :: rest => by simp [doublingStep, mapQVars, mapQVars_doublingStep f g rest]

private theorem mapQVars_doublingChain {B₁ B₂ : Type*} (f : B₁ → B₂) (g : BinaryOp)
    (d : QExpr B₁) (xs : List (QExpr B₁)) :
    mapQVars f (doublingChain g d xs) =
      doublingChain g (mapQVars f d) (xs.map (mapQVars f)) := by
  have haux : ∀ (fuel : ℕ) (ys : List (QExpr B₁)), mapQVars f (doublingChainAux g d fuel ys) =
      doublingChainAux g (mapQVars f d) fuel (ys.map (mapQVars f)) := by
    intro fuel; induction fuel with
    | zero => intro ys; rcases ys with _ | ⟨y, _ | _⟩ <;> rfl
    | succ fuel ih =>
        intro ys; rcases ys with _ | ⟨y, _ | ⟨z, rest⟩⟩
        · rfl
        · rfl
        · change mapQVars f (doublingChainAux g d fuel (doublingStep g (y :: z :: rest))) = _
          rw [ih, mapQVars_doublingStep]; rfl
  change mapQVars f (doublingChainAux g d xs.length xs) =
    doublingChainAux g (mapQVars f d) (xs.map (mapQVars f)).length (xs.map (mapQVars f))
  rw [List.length_map]; exact haux xs.length xs

private def finProdToNat {K J : ℕ} (p : Fin K × Fin J) : ℕ × ℕ := (p.1.val, p.2.val)

private theorem jacobiUExprDyn_eq_map {K J : ℕ} (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    (n : ℕ) (k j : ℤ) :
    jacobiUExprDyn K J P n k j =
      mapQVars finProdToNat (jacobiUExpr K J (tupleToFivePointCoeffs K J P) n k j) := by
  induction n generalizing k j with
  | zero => by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J <;>
      simp [jacobiUExprDyn, jacobiUExpr, h, mapQVars, finProdToNat]
  | succ n ih =>
      by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J
      · simp only [jacobiUExprDyn, jacobiUExpr, h, and_self, ↓reduceIte, mapQVars,
          mapQVars_doublingChain, List.map_cons, List.map_nil, ih, tupleToFivePointCoeffs]
      · simp [jacobiUExprDyn, jacobiUExpr, h, mapQVars]

private theorem jacobiVExprDyn_eq_map {K J : ℕ} (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    (ε : ℝ) (n : ℕ) :
    jacobiVExprDyn K J P ε n =
      mapQVars finProdToNat (jacobiVExpr K J (tupleToFivePointCoeffs K J P) ε n) := by
  simp only [jacobiVExprDyn, jacobiVExpr, mapQVars_doublingChain, mapQVars, List.map_map]
  congr 1; refine List.map_congr_left fun p _ ↦ ?_
  simp [mapQVars, jacobiUExprDyn_eq_map]

/-- The parameterized $Q$-determinant representation `jacobiGridParamQDet P ε` is syntactically
well-typed. -/
theorem isWellTyped_jacobiGridParamQDet (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ) :
    (jacobiGridParamQDet P ε).IsWellTyped where
  uncondReal _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  condLogical _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  condReal _ hi := by change _ ∈ (∅ : Finset _) at hi; simp at hi
  infLogical _ _ m Nbar u hu := by
    dsimp [jacobiGridParamQDet] at hu; cases hu
    rw [jacobiVExprDyn_eq_map]
    exact isBoolExpr_mapQVars _ (isBoolExpr_jacobiVExpr _ _ _ ε (m + 1))
  infReal _ _ m Nbar w hw := by
    dsimp [jacobiGridParamQDet] at hw; cases hw
    rw [jacobiUExprDyn_eq_map]
    exact isRealExpr_mapQVars _ (isRealExpr_jacobiUExpr _ _ _ (m + 1) 1 1)

/-- The parameterized $Q$-determinant representation `jacobiGridParamQDet P ε` is realizable for
all dimension parameters $\bar{N} = (K, J) \in (\mathbb{N}_+)^2$ via Theorem 1
(`theorem1_realizable` and `isRealizable_of_cond3`). -/
theorem isRealizable_jacobiGridParamQDet (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ) :
    IsRealizable (jacobiGridParamQDet P ε) := by
  refine theorem1_realizable (jacobiGridParamQDet P ε)
    (Or.inr (Or.inr ⟨by decide, ⟨0, Finset.mem_univ 0⟩, fun Nbar r hr ↦ ?_⟩))
  let K := (Nbar 0).val; let J := (Nbar 1).val; let Q := tupleToFivePointCoeffs K J P
  have hFin := (isRealizable_jacobiGridQDetRep K J Q ε ParamTuple.empty r hr).subset
    (infOpSetAtLevel_subset_opSetAtLevel (jacobiGridQDetRep K J Q ε) ParamTuple.empty r)
  refine (hFin.image (mapQVars (finProdToNat (K := K) (J := J)))).subset ?_
  rintro e ⟨_, _, m, w, hbr, he⟩
  have hKJ : 0 < K * J := Nat.mul_pos (Nbar 0).pos (Nbar 1).pos
  let i0 : Fin (K * J) := ⟨0, hKJ⟩
  simp only [jacobiGridParamQDet, Option.some.injEq] at hbr
  rcases hbr with rfl | rfl
  · rw [jacobiVExprDyn_eq_map, opSubexprsAtLevel_mapQVars, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩
    exact ⟨e', ⟨i0, Finset.mem_univ i0, m, jacobiVExpr K J Q ε (m + 1), Or.inl rfl, he'⟩, rfl⟩
  · rw [jacobiUExprDyn_eq_map, opSubexprsAtLevel_mapQVars, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩
    refine ⟨e', ⟨i0, Finset.mem_univ i0, m, jacobiUExpr K J Q (m + 1) 1 1, Or.inr ?_, he'⟩, rfl⟩
    simp [jacobiGridQDetRep, i0]

private theorem maxNestingLevel_dyn_pair (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ)
    (K J : ℕ) (hK : 1 ≤ K) (hJ : 1 ≤ J) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    max (nestingLevel (jacobiVExpr K J (tupleToFivePointCoeffs K J P) ε n0))
        (nestingLevel (jacobiUExpr K J (tupleToFivePointCoeffs K J P) n0 1 1)) =
      if K * J = 1 then 8 else 5 * n0 + 3 + Nat.clog 2 (K * J) := by
  split_ifs with h1
  · have hK1 : K = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hJ1 : J = 1 := Nat.eq_one_of_mul_eq_one_left h1
    subst hK1 hJ1
    rw [nestingLevel_jacobiVExpr_one_one _ ε hn0, nestingLevel_jacobiUExpr_one_one _ hn0]; decide
  · have hKJ1 : 0 < K * J := Nat.mul_pos hK hJ
    have hKJ2 : 2 ≤ K * J := by omega
    rw [nestingLevel_jacobiVExpr _ ε hKJ2 hn0,
      nestingLevel_jacobiUExpr_of_mem _ hKJ2 hn0 (k := 1) (j := 1) (by omega)]
    exact max_eq_left (by omega)

/-- Exact algorithm height of `jacobiGridParamQDet P ε` at runtime grid dimensions
$\bar{N} = (K, J)$, genuinely depending on `(Nbar 0).val` and `(Nbar 1).val`: equals $8$ when
$KJ = 1$ and $5n_0 + 3 + \lceil \log_2(KJ) \rceil$ when $KJ \ge 2$. -/
theorem algHeight_jacobiGridParamQDet (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ)
    (Nbar : ParamTuple 2) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algHeight (jacobiGridParamQDet P ε) Nbar (fun _ ↦ n0 - 1) =
      if (Nbar 0).val * (Nbar 1).val = 1 then 8
      else 5 * n0 + 3 + Nat.clog 2 ((Nbar 0).val * (Nbar 1).val) := by
  have hact : activeExprsWtilde (jacobiGridParamQDet P ε) Nbar (fun _ ↦ n0 - 1) =
      [jacobiVExprDyn (Nbar 0).val (Nbar 1).val P ε n0,
       jacobiUExprDyn (Nbar 0).val (Nbar 1).val P n0 1 1] := by
    change ([] ++ []) ++ (([0] : List (Fin 1)).filter (· ∈ Finset.univ)).flatMap (fun _ ↦
      (some (jacobiVExprDyn _ _ P ε (n0 - 1 + 1))).toList ++
        (some (jacobiUExprDyn _ _ P (n0 - 1 + 1) 1 1)).toList) = _
    simp [show n0 - 1 + 1 = n0 by omega]
  rw [algHeight_eq_maxNestingLevel_activeExprsWtilde, hact]
  change max (max 0 (nestingLevel (jacobiVExprDyn _ _ P ε n0)))
    (nestingLevel (jacobiUExprDyn _ _ P n0 1 1)) = _
  rw [Nat.zero_max, jacobiVExprDyn_eq_map, jacobiUExprDyn_eq_map,
    nestingLevel_mapQVars, nestingLevel_mapQVars]
  exact maxNestingLevel_dyn_pair P ε (Nbar 0).val (Nbar 1).val (Nbar 0).pos (Nbar 1).pos hn0

end Papers.arxiv_2207_11915

end
