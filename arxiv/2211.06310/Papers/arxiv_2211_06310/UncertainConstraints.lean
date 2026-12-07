module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Schieni, Chengwei Zhao, Michael
   Malisoff, Laurent Burlion, "Reference Governor Design in the Presence of Uncertain Polynomial
   Constraints", arXiv:2211.06310 (v2), https://arxiv.org/abs/2211.06310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2211_06310.KroneckerMonomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Uncertain Polynomial Constraints and Hyperrectangle Vertex Reduction

This module formalizes the uncertain polynomial constraint representation and its exact affine
lifting and hyperrectangle vertex reduction from Sections 2.2 and 3.2 of Schieni, Zhao, Malisoff,
and Burlion (`arXiv:2211.06310v2`).

## Main declarations

- `Papers.arxiv_2211_06310.UncertainPolyConstraint`,
  `Papers.arxiv_2211_06310.UncertainPolyConstraint.polyEval`:
  data of $n_c$ polynomial constraints $f_i(x_v, \theta) \le h_i$ of degree at most $p$ in the
  combined state-reference vector $x_v \in \mathbb{R}^{n_{xv}}$ and affine in the uncertain
  parameter vector $\theta \in \mathbb{R}^{n_\theta}$.
- `Papers.arxiv_2211_06310.PolyExtIdx`, `Papers.arxiv_2211_06310.polyExtVec`,
  `Papers.arxiv_2211_06310.liftC0`, `Papers.arxiv_2211_06310.liftC1`,
  `Papers.arxiv_2211_06310.UncertainPolyConstraint.polyEval_eq_lifted`,
  `Papers.arxiv_2211_06310.thetaCoeffVec`,
  `Papers.arxiv_2211_06310.UncertainPolyConstraint.polyEval_eq_affine_theta`:
  lifted linear-in-$X_v$ and affine-in-$\theta$ representation
  $D_0 \theta + C_0 X_v + C_1 (\theta \otimes X_v) \le H$.
- `Papers.arxiv_2211_06310.paramBox`, `Papers.arxiv_2211_06310.boxVertex`,
  `Papers.arxiv_2211_06310.range_boxVertex_eq_extremePoints`,
  `Papers.arxiv_2211_06310.forall_mem_paramBox_dotProduct_le_iff_boxVertex`:
  hyperrectangle parameter box $[\theta_{\min}, \theta_{\max}]$, its $2^{n_\theta}$ extreme-point
  vertices, and exact reduction of universal affine inequalities over the box to its vertices.
- `Papers.arxiv_2211_06310.vertexConstraintMat`,
  `Papers.arxiv_2211_06310.vertexConstraintRhs`,
  `UncertainPolyConstraint.forall_mem_paramBox_polyEval_le_iff_vertexConstraint`,
  `Papers.arxiv_2211_06310.card_vertexConstraintIdx`:
  parameter-free system of $2^{n_\theta} n_c$ linear inequalities in the extended monomial state
  $X_v$ equivalent to robust satisfaction of $f_i(x_v, \theta) \le h_i$ across all
  $\theta \in [\theta_{\min}, \theta_{\max}]$.

## Source correspondence

Formalizes Sections 2.2 and 3.2 of `Main.tex`
(`arXiv:2211.06310v2`) under standard Lean axioms:
- Eqs. (8)–(9): `UncertainPolyConstraint`,
  `UncertainPolyConstraint.polyEval`.
- Eq. (22): `PolyExtIdx`, `polyExtVec`, `liftC0`, `liftC1`,
  `UncertainPolyConstraint.polyEval_eq_lifted`, `thetaCoeffVec`,
  `UncertainPolyConstraint.polyEval_eq_affine_theta`.
- Eq. (23): `paramBox`, `boxVertex`,
  `range_boxVertex_eq_extremePoints`, `forall_mem_paramBox_dotProduct_le_iff_boxVertex`,
  `vertexConstraintMat`, `vertexConstraintRhs`,
  `UncertainPolyConstraint.forall_mem_paramBox_polyEval_le_iff_vertexConstraint`,
  `card_vertexConstraintIdx`.
-/

public section

namespace Papers.arxiv_2211_06310

open scoped Matrix Kronecker

/-! ### Uncertain polynomial constraints and lifted representation -/

section UncertainPoly

/-- An uncertain polynomial constraint system $f_i(x_v, \theta) \le h_i$
($i \in \mathrm{Fin}\,n_c$) of degree at most $p$ in $x_v \in \mathbb{R}^{n_{xv}}$ and affine in
the uncertain parameter vector $\theta \in \mathbb{R}^{n_\theta}$. -/
@[ext]
structure UncertainPolyConstraint (n_xv n_θ n_c p : ℕ) where
  /-- Linear-in-$\theta$ coefficients $d_{i,0}$ independent of $x_v$. -/
  d0 : Matrix (Fin n_c) (Fin n_θ) ℝ
  /-- State-monomial coefficients $c_{i, j+1}$ for degree $j + 1 \in \{1, \dots, p\}$. -/
  c : (j : Fin p) → Matrix (Fin n_c) (Sym (Fin n_xv) (j.1 + 1)) ℝ
  /-- Bilinear $\theta \otimes x_v^{j+1}$ coefficients $d_{i, j+1}$ for
  $j + 1 \in \{1, \dots, p\}$. -/
  d : (j : Fin p) → Matrix (Fin n_c) (Fin n_θ × Sym (Fin n_xv) (j.1 + 1)) ℝ
  /-- Upper-bound right-hand side vector $h \in \mathbb{R}^{n_c}$. -/
  h : Fin n_c → ℝ

/-- Evaluation $f(x_v, \theta) \in \mathbb{R}^{n_c}$ of an uncertain polynomial constraint system
at state-reference vector $x_v \in \mathbb{R}^{n_{xv}}$ and parameter
$\theta \in \mathbb{R}^{n_\theta}$:
$f_i(x_v, \theta) = d_{i,0} \theta +
\sum_{j=1}^p (c_{i,j} x_v^j + d_{i,j} (\theta \otimes x_v^j))$. -/
def UncertainPolyConstraint.polyEval {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (x_v : Fin n_xv → ℝ) (θ : Fin n_θ → ℝ) : Fin n_c → ℝ :=
  fun i ↦ (sys.d0 *ᵥ θ) i + ∑ j : Fin p,
    ((sys.c j *ᵥ monomialVec x_v (j.1 + 1)) i +
      (sys.d j *ᵥ kronVec θ (monomialVec x_v (j.1 + 1))) i)

/-- Definitional unfolding of `UncertainPolyConstraint.polyEval`. -/
theorem UncertainPolyConstraint.polyEval_def {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (x_v : Fin n_xv → ℝ) (θ : Fin n_θ → ℝ) :
    sys.polyEval x_v θ = fun i ↦ (sys.d0 *ᵥ θ) i + ∑ j : Fin p,
      ((sys.c j *ᵥ monomialVec x_v (j.1 + 1)) i +
        (sys.d j *ᵥ kronVec θ (monomialVec x_v (j.1 + 1))) i) := by
  rfl

@[simp]
theorem UncertainPolyConstraint.polyEval_apply {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (x_v : Fin n_xv → ℝ) (θ : Fin n_θ → ℝ) (i : Fin n_c) :
    sys.polyEval x_v θ i = (sys.d0 *ᵥ θ) i + ∑ j : Fin p,
      ((sys.c j *ᵥ monomialVec x_v (j.1 + 1)) i +
        (sys.d j *ᵥ kronVec θ (monomialVec x_v (j.1 + 1))) i) := by
  rfl

/-- Index type for the stacked reduced monomial vector $X_v = [x_v^T, \dots, (x_v^p)^T]^T$
of degrees $1, \dots, p$. -/
abbrev PolyExtIdx (n_xv p : ℕ) := (j : Fin p) × Sym (Fin n_xv) (j.1 + 1)

/-- Dimension of the extended monomial index `PolyExtIdx n_xv p`:
$\sum_{j=0}^{p-1} \sigma(n_{xv}, j+1) = \sum_{j : \mathrm{Fin}\,p} \binom{n_{xv} + j}{j + 1}$. -/
theorem card_polyExtIdx (n_xv p : ℕ) :
    Fintype.card (PolyExtIdx n_xv p) = ∑ j : Fin p, (n_xv + j.1).choose (j.1 + 1) := by
  simp only [PolyExtIdx, Fintype.card_sigma, card_sym_fin_eq_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : n_xv + (j.1 + 1) - 1 = n_xv + j.1 := by omega
  rw [hsub]

/-- Extended monomial vector $X_v = [x_v^T, (x_v^2)^T, \dots, (x_v^p)^T]^T$ stacking all
reduced monomial vectors of degrees $1, \dots, p$. -/
def polyExtVec {n_xv : ℕ} (x_v : Fin n_xv → ℝ) (p : ℕ) : PolyExtIdx n_xv p → ℝ :=
  fun ⟨j, s⟩ ↦ monomialVec x_v (j.1 + 1) s

/-- Definitional unfolding of `polyExtVec`. -/
theorem polyExtVec_def {n_xv : ℕ} (x_v : Fin n_xv → ℝ) (p : ℕ) :
    polyExtVec x_v p = fun ⟨j, s⟩ ↦ monomialVec x_v (j.1 + 1) s := by rfl

/-- Component evaluation of `polyExtVec` in terms of `monomialVec`. -/
theorem polyExtVec_apply {n_xv : ℕ} (x_v : Fin n_xv → ℝ) (p : ℕ) (idx : PolyExtIdx n_xv p) :
    polyExtVec x_v p idx = monomialVec x_v (idx.1.1 + 1) idx.2 := by rfl

/-- Lifted state-monomial coefficient matrix $C_0$ assembling the row vectors $c_{i, j+1}$
across all degrees $j + 1 \in \{1, \dots, p\}$. -/
def liftC0 {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p) :
    Matrix (Fin n_c) (PolyExtIdx n_xv p) ℝ :=
  Matrix.of fun i ⟨j, s⟩ ↦ sys.c j i s

/-- Definitional unfolding of `liftC0`. -/
theorem liftC0_def {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p) :
    liftC0 sys = Matrix.of fun i ⟨j, s⟩ ↦ sys.c j i s := by rfl

@[simp]
theorem liftC0_apply {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (i : Fin n_c) (idx : PolyExtIdx n_xv p) :
    liftC0 sys i idx = sys.c idx.1 i idx.2 := by rfl

/-- Lifted bilinear coefficient matrix $C_1$ assembling the row vectors $d_{i, j+1}$
across all degrees $j + 1 \in \{1, \dots, p\}$. -/
def liftC1 {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p) :
    Matrix (Fin n_c) (Fin n_θ × PolyExtIdx n_xv p) ℝ :=
  Matrix.of fun i (m, ⟨j, s⟩) ↦ sys.d j i (m, s)

/-- Definitional unfolding of `liftC1`. -/
theorem liftC1_def {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p) :
    liftC1 sys = Matrix.of fun i (m, ⟨j, s⟩) ↦ sys.d j i (m, s) := by rfl

@[simp]
theorem liftC1_apply {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (i : Fin n_c) (q : Fin n_θ × PolyExtIdx n_xv p) :
    liftC1 sys i q = sys.d q.2.1 i (q.1, q.2.2) := by rfl

/-- Lifted linear-in-$X_v$ representation of the polynomial constraints:
$f(x_v, \theta) = D_0 \theta + C_0 X_v + C_1 (\theta \otimes X_v)$ where
$X_v = \mathrm{polyExtVec}(x_v, p)$. -/
theorem UncertainPolyConstraint.polyEval_eq_lifted {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (x_v : Fin n_xv → ℝ) (θ : Fin n_θ → ℝ) :
    sys.polyEval x_v θ =
      sys.d0 *ᵥ θ + liftC0 sys *ᵥ polyExtVec x_v p +
        liftC1 sys *ᵥ kronVec θ (polyExtVec x_v p) := by
  ext i
  simp only [polyEval_apply, Pi.add_apply, Matrix.mulVec, dotProduct, liftC0_apply, liftC1_apply,
    polyExtVec_apply, kronVec_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_add_distrib, ← add_assoc]
  congr 1
  rw [Finset.sum_comm]

/-- Coefficient vector of $\theta \in \mathbb{R}^{n_\theta}$ in the affine representation of the
$i$-th lifted constraint evaluated at an extended state
$X_v : \mathrm{PolyExtIdx}\,n_{xv}\,p \to \mathbb{R}$:
$m \mapsto (D_0)_{i, m} + \sum_{\alpha} (C_1)_{i, (m, \alpha)} X_v(\alpha)$. -/
def thetaCoeffVec {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (X_v : PolyExtIdx n_xv p → ℝ) (i : Fin n_c) : Fin n_θ → ℝ :=
  fun m ↦ sys.d0 i m + ∑ idx : PolyExtIdx n_xv p, sys.d idx.1 i (m, idx.2) * X_v idx

/-- Definitional unfolding of `thetaCoeffVec`. -/
theorem thetaCoeffVec_def {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (X_v : PolyExtIdx n_xv p → ℝ) (i : Fin n_c) :
    thetaCoeffVec sys X_v i =
      fun m ↦ sys.d0 i m + ∑ idx : PolyExtIdx n_xv p, sys.d idx.1 i (m, idx.2) * X_v idx := by
  rfl

@[simp]
theorem thetaCoeffVec_apply {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (X_v : PolyExtIdx n_xv p → ℝ) (i : Fin n_c) (m : Fin n_θ) :
    thetaCoeffVec sys X_v i m =
      sys.d0 i m + ∑ idx : PolyExtIdx n_xv p, sys.d idx.1 i (m, idx.2) * X_v idx := by
  rfl

/-- Explicit affine-in-$\theta$ representation of the $i$-th polynomial constraint:
$f_i(x_v, \theta) = (C_0 X_v)_i + \mathrm{thetaCoeffVec}(X_v)_i \cdot \theta$. -/
theorem UncertainPolyConstraint.polyEval_eq_affine_theta {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (x_v : Fin n_xv → ℝ) (θ : Fin n_θ → ℝ) (i : Fin n_c) :
    sys.polyEval x_v θ i =
      (liftC0 sys *ᵥ polyExtVec x_v p) i +
        (thetaCoeffVec sys (polyExtVec x_v p) i) ⬝ᵥ θ := by
  rw [polyEval_eq_lifted]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, thetaCoeffVec_apply, liftC1_apply,
    kronVec_apply, Fintype.sum_prod_type]
  have hreorder :
      (∑ m : Fin n_θ, sys.d0 i m * θ m) +
          ∑ m : Fin n_θ, ∑ idx : PolyExtIdx n_xv p,
            sys.d idx.1 i (m, idx.2) * (θ m * polyExtVec x_v p idx) =
        ∑ m : Fin n_θ,
          (sys.d0 i m + ∑ idx : PolyExtIdx n_xv p,
            sys.d idx.1 i (m, idx.2) * polyExtVec x_v p idx) * θ m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  calc
    (∑ m : Fin n_θ, sys.d0 i m * θ m) + ∑ x, liftC0 sys i x * polyExtVec x_v p x +
        ∑ m, ∑ idx, sys.d idx.1 i (m, idx.2) * (θ m * polyExtVec x_v p idx)
      = ∑ x, liftC0 sys i x * polyExtVec x_v p x +
          ((∑ m : Fin n_θ, sys.d0 i m * θ m) +
            ∑ m, ∑ idx, sys.d idx.1 i (m, idx.2) * (θ m * polyExtVec x_v p idx)) := by
        ring
    _ = ∑ x, liftC0 sys i x * polyExtVec x_v p x +
          ∑ m, (sys.d0 i m + ∑ idx, sys.d idx.1 i (m, idx.2) * polyExtVec x_v p idx) * θ m := by
        rw [hreorder]

end UncertainPoly

/-! ### Hyperrectangle parameter box and extreme-point vertex reduction -/

section BoxVertexReduction

/-- Hyperrectangle parameter box $[\theta_{\min}, \theta_{\max}] \subseteq \mathbb{R}^{n_\theta}$.
-/
def paramBox {n_θ : ℕ} (θ_min θ_max : Fin n_θ → ℝ) : Set (Fin n_θ → ℝ) :=
  Set.univ.pi fun m ↦ Set.Icc (θ_min m) (θ_max m)

/-- Definitional unfolding of `paramBox`. -/
theorem paramBox_def {n_θ : ℕ} (θ_min θ_max : Fin n_θ → ℝ) :
    paramBox θ_min θ_max = Set.univ.pi fun m ↦ Set.Icc (θ_min m) (θ_max m) := by rfl

/-- Coordinatewise membership characterization for `paramBox`. -/
@[simp]
theorem mem_paramBox_iff {n_θ : ℕ} {θ_min θ_max θ : Fin n_θ → ℝ} :
    θ ∈ paramBox θ_min θ_max ↔ ∀ m : Fin n_θ, θ_min m ≤ θ m ∧ θ m ≤ θ_max m := by
  simp [paramBox, Pi.le_def, forall_and]

/-- Corner (vertex) of the hyperrectangle $[\theta_{\min}, \theta_{\max}]$ indexed by
$b : \mathrm{Fin}\,n_\theta \to \mathrm{Bool}$, selecting $\theta_{\max}(m)$ when
$b(m) = \mathrm{true}$ and $\theta_{\min}(m)$ when $b(m) = \mathrm{false}$. -/
def boxVertex {n_θ : ℕ} (θ_min θ_max : Fin n_θ → ℝ) (b : Fin n_θ → Bool) : Fin n_θ → ℝ :=
  fun m ↦ if b m then θ_max m else θ_min m

/-- Definitional unfolding of `boxVertex`. -/
theorem boxVertex_def {n_θ : ℕ} (θ_min θ_max : Fin n_θ → ℝ) (b : Fin n_θ → Bool) :
    boxVertex θ_min θ_max b = fun m ↦ if b m then θ_max m else θ_min m := by rfl

@[simp]
theorem boxVertex_apply {n_θ : ℕ} (θ_min θ_max : Fin n_θ → ℝ) (b : Fin n_θ → Bool) (m : Fin n_θ) :
    boxVertex θ_min θ_max b m = if b m then θ_max m else θ_min m := by rfl

/-- Every corner `boxVertex θ_min θ_max b` lies in `paramBox θ_min θ_max` whenever
`θ_min ≤ θ_max` coordinatewise. -/
theorem boxVertex_mem_paramBox {n_θ : ℕ} {θ_min θ_max : Fin n_θ → ℝ}
    (hθ : ∀ m, θ_min m ≤ θ_max m) (b : Fin n_θ → Bool) :
    boxVertex θ_min θ_max b ∈ paramBox θ_min θ_max := by
  rw [mem_paramBox_iff]
  intro m
  cases h : b m <;> simp [h, hθ m]

/-- The set of corners `Set.range (boxVertex θ_min θ_max)` coincides with the extreme points
`(paramBox θ_min θ_max).extremePoints ℝ` of the parameter box. -/
theorem range_boxVertex_eq_extremePoints {n_θ : ℕ} {θ_min θ_max : Fin n_θ → ℝ}
    (hθ : ∀ m, θ_min m ≤ θ_max m) :
    Set.range (boxVertex θ_min θ_max) = (paramBox θ_min θ_max).extremePoints ℝ := by
  classical
  rw [paramBox_def, extremePoints_pi]
  ext θ
  simp only [Set.mem_range, Set.mem_univ_pi, Set.extremePoints_Icc (hθ _),
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩ m
    cases h : b m <;> simp [h]
  · intro h
    refine ⟨fun m ↦ decide (θ m = θ_max m), funext fun m ↦ ?_⟩
    simp only [boxVertex_apply, decide_eq_true_eq]
    split_ifs with h'
    · exact h'.symm
    · rcases h m with hmin | hmax
      · exact hmin.symm
      · exact (h' hmax).elim

private lemma mem_paramBox_tail {n_θ : ℕ} {θ_min θ_max θ : Fin (n_θ + 1) → ℝ}
    (h : θ ∈ paramBox θ_min θ_max) :
    Fin.tail θ ∈ paramBox (Fin.tail θ_min) (Fin.tail θ_max) := by
  rw [mem_paramBox_iff] at h ⊢
  intro m
  exact h m.succ

private lemma boxVertex_cons {n_θ : ℕ} (θ_min θ_max : Fin (n_θ + 1) → ℝ)
    (b₀ : Bool) (b' : Fin n_θ → Bool) :
    boxVertex θ_min θ_max (Fin.cons b₀ b') =
      Fin.cons (if b₀ then θ_max 0 else θ_min 0)
        (boxVertex (Fin.tail θ_min) (Fin.tail θ_max) b') := by
  ext m
  refine Fin.cases ?_ ?_ m <;> simp [Fin.tail]

/-- An affine inequality $a_0 + a \cdot \theta \le \mathrm{rhs}$ holds for all
$\theta \in [\theta_{\min}, \theta_{\max}]$ if and only if it holds at all $2^{n_\theta}$
corners `boxVertex θ_min θ_max b`. -/
theorem forall_mem_paramBox_dotProduct_le_iff_boxVertex {n_θ : ℕ}
    {θ_min θ_max : Fin n_θ → ℝ} (hθ : ∀ m, θ_min m ≤ θ_max m)
    (a₀ : ℝ) (a : Fin n_θ → ℝ) (rhs : ℝ) :
    (∀ θ ∈ paramBox θ_min θ_max, a₀ + a ⬝ᵥ θ ≤ rhs) ↔
      (∀ b : Fin n_θ → Bool, a₀ + a ⬝ᵥ boxVertex θ_min θ_max b ≤ rhs) := by
  constructor
  · intro hall b
    exact hall (boxVertex θ_min θ_max b) (boxVertex_mem_paramBox hθ b)
  · induction n_θ generalizing a₀ with
    | zero =>
      intro hb θ _
      simpa [dotProduct] using hb (fun _ ↦ false)
    | succ n ih =>
      intro hb θ hθ_mem
      have hcoord0 : θ_min 0 ≤ θ 0 ∧ θ 0 ≤ θ_max 0 := mem_paramBox_iff.mp hθ_mem 0
      have htail : Fin.tail θ ∈ paramBox (Fin.tail θ_min) (Fin.tail θ_max) :=
        mem_paramBox_tail hθ_mem
      have hθ_tail : ∀ m, Fin.tail θ_min m ≤ Fin.tail θ_max m := fun m ↦ hθ m.succ
      have hstep : ∀ b₀ : Bool,
          a₀ + a 0 * (if b₀ then θ_max 0 else θ_min 0) + Fin.tail a ⬝ᵥ Fin.tail θ ≤ rhs := by
        intro b₀
        apply ih hθ_tail (a₀ + a 0 * (if b₀ then θ_max 0 else θ_min 0)) (Fin.tail a)
        · intro b'
          have hv := hb (Fin.cons b₀ b')
          rw [boxVertex_cons, dotProduct, Fin.sum_univ_succ] at hv
          simpa [dotProduct, Fin.tail, add_assoc] using hv
        · exact htail
      have htrue := hstep true
      have hfalse := hstep false
      simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
      rw [dotProduct, Fin.sum_univ_succ]
      change a₀ + (a 0 * θ 0 + Fin.tail a ⬝ᵥ Fin.tail θ) ≤ rhs
      rcases le_total 0 (a 0) with ha0 | ha0
      · have hmul : a 0 * θ 0 ≤ a 0 * θ_max 0 := mul_le_mul_of_nonneg_left hcoord0.2 ha0
        linarith
      · have hmul : a 0 * θ 0 ≤ a 0 * θ_min 0 := mul_le_mul_of_nonpos_left hcoord0.1 ha0
        linarith

/-- Left-hand matrix of the $2^{n_\theta} n_c$ parameter-free vertex inequalities
$C_{0,b} X_v \le H_b$ indexed by `(b, i) : (Fin n_θ → Bool) × Fin n_c`. -/
def vertexConstraintMat {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) :
    Matrix ((Fin n_θ → Bool) × Fin n_c) (PolyExtIdx n_xv p) ℝ :=
  Matrix.of fun (b, i) idx ↦
    liftC0 sys i idx + ∑ m : Fin n_θ, liftC1 sys i (m, idx) * boxVertex θ_min θ_max b m

/-- Definitional unfolding of `vertexConstraintMat`. -/
theorem vertexConstraintMat_def {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) :
    vertexConstraintMat sys θ_min θ_max =
      Matrix.of fun (b, i) idx ↦
        liftC0 sys i idx + ∑ m : Fin n_θ, liftC1 sys i (m, idx) * boxVertex θ_min θ_max b m := by
  rfl

/-- Component evaluation of `vertexConstraintMat`. -/
theorem vertexConstraintMat_apply {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ)
    (r : (Fin n_θ → Bool) × Fin n_c) (idx : PolyExtIdx n_xv p) :
    vertexConstraintMat sys θ_min θ_max r idx =
      liftC0 sys r.2 idx +
        ∑ m : Fin n_θ, liftC1 sys r.2 (m, idx) * boxVertex θ_min θ_max r.1 m := by
  rfl

/-- Right-hand side vector $H_b = H - D_0 \theta^{(b)}$ of the $2^{n_\theta} n_c$ parameter-free
vertex inequalities indexed by `(b, i) : (Fin n_θ → Bool) × Fin n_c`. -/
def vertexConstraintRhs {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) :
    (Fin n_θ → Bool) × Fin n_c → ℝ :=
  fun (b, i) ↦ sys.h i - (sys.d0 *ᵥ boxVertex θ_min θ_max b) i

/-- Definitional unfolding of `vertexConstraintRhs`. -/
theorem vertexConstraintRhs_def {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) :
    vertexConstraintRhs sys θ_min θ_max =
      fun (b, i) ↦ sys.h i - (sys.d0 *ᵥ boxVertex θ_min θ_max b) i := by
  rfl

/-- Component evaluation of `vertexConstraintRhs`. -/
theorem vertexConstraintRhs_apply {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (r : (Fin n_θ → Bool) × Fin n_c) :
    vertexConstraintRhs sys θ_min θ_max r =
      sys.h r.2 - (sys.d0 *ᵥ boxVertex θ_min θ_max r.1) r.2 := by
  rfl

/-- Exact evaluation identity relating row `(b, i)` of `vertexConstraintMat` to
`sys.polyEval x_v (boxVertex θ_min θ_max b) i`. -/
theorem UncertainPolyConstraint.vertexConstraintMat_mulVec_add {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (x_v : Fin n_xv → ℝ)
    (b : Fin n_θ → Bool) (i : Fin n_c) :
    (vertexConstraintMat sys θ_min θ_max *ᵥ polyExtVec x_v p) (b, i) +
        (sys.d0 *ᵥ boxVertex θ_min θ_max b) i =
      sys.polyEval x_v (boxVertex θ_min θ_max b) i := by
  rw [polyEval_eq_lifted]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, vertexConstraintMat_apply,
    liftC0_apply, liftC1_apply, polyExtVec_apply, kronVec_apply, Fintype.sum_prod_type]
  have hsum :
      (∑ idx : PolyExtIdx n_xv p,
        (sys.c idx.1 i idx.2 +
          ∑ m : Fin n_θ, sys.d idx.1 i (m, idx.2) * boxVertex θ_min θ_max b m) *
          monomialVec x_v (idx.1.1 + 1) idx.2) =
      (∑ idx : PolyExtIdx n_xv p, sys.c idx.1 i idx.2 * monomialVec x_v (idx.1.1 + 1) idx.2) +
        ∑ m : Fin n_θ, ∑ idx : PolyExtIdx n_xv p,
          sys.d idx.1 i (m, idx.2) *
            (boxVertex θ_min θ_max b m * monomialVec x_v (idx.1.1 + 1) idx.2) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  linarith

/-- At each vertex `b : Fin n_θ → Bool` and constraint index `i : Fin n_c`, the lifted vertex
inequality holds if and only if `sys.polyEval x_v (boxVertex θ_min θ_max b) i ≤ sys.h i`. -/
theorem UncertainPolyConstraint.vertexConstraint_le_iff_polyEval_boxVertex {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (x_v : Fin n_xv → ℝ)
    (b : Fin n_θ → Bool) (i : Fin n_c) :
    (vertexConstraintMat sys θ_min θ_max *ᵥ polyExtVec x_v p) (b, i) ≤
        vertexConstraintRhs sys θ_min θ_max (b, i) ↔
      sys.polyEval x_v (boxVertex θ_min θ_max b) i ≤ sys.h i := by
  have h := sys.vertexConstraintMat_mulVec_add θ_min θ_max x_v b i
  simp only [vertexConstraintRhs_apply]
  constructor <;> intro hle <;> linarith

/-- Equivalence between robust satisfaction of the uncertain polynomial constraints across the
hyperrectangle $[\theta_{\min}, \theta_{\max}]$ and the $2^{n_\theta} n_c$ parameter-free linear
inequalities in the extended monomial state $X_v$:
$(\forall \theta \in [\theta_{\min}, \theta_{\max}], \forall i,\, f_i(x_v, \theta) \le h_i)
\iff C_{0,\mathrm{vert}} X_v \le H_{\mathrm{vert}}$. -/
theorem UncertainPolyConstraint.forall_mem_paramBox_polyEval_le_iff_vertexConstraint
    {n_xv n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint n_xv n_θ n_c p)
    {θ_min θ_max : Fin n_θ → ℝ} (hθ : ∀ m, θ_min m ≤ θ_max m)
    (x_v : Fin n_xv → ℝ) :
    (∀ θ ∈ paramBox θ_min θ_max, ∀ i : Fin n_c, sys.polyEval x_v θ i ≤ sys.h i) ↔
      (∀ r : (Fin n_θ → Bool) × Fin n_c,
        (vertexConstraintMat sys θ_min θ_max *ᵥ polyExtVec x_v p) r ≤
          vertexConstraintRhs sys θ_min θ_max r) := by
  calc
    (∀ θ ∈ paramBox θ_min θ_max, ∀ i : Fin n_c, sys.polyEval x_v θ i ≤ sys.h i)
      ↔ ∀ i : Fin n_c, ∀ θ ∈ paramBox θ_min θ_max,
          (liftC0 sys *ᵥ polyExtVec x_v p) i +
            (thetaCoeffVec sys (polyExtVec x_v p) i) ⬝ᵥ θ ≤ sys.h i := by
        simp only [polyEval_eq_affine_theta]
        exact ⟨fun h i θ hθm ↦ h θ hθm i, fun h θ hθm i ↦ h i θ hθm⟩
    _ ↔ ∀ i : Fin n_c, ∀ b : Fin n_θ → Bool,
          (liftC0 sys *ᵥ polyExtVec x_v p) i +
            (thetaCoeffVec sys (polyExtVec x_v p) i) ⬝ᵥ boxVertex θ_min θ_max b ≤ sys.h i := by
        refine forall_congr' fun i ↦ ?_
        exact forall_mem_paramBox_dotProduct_le_iff_boxVertex hθ _ _ _
    _ ↔ ∀ (b : Fin n_θ → Bool) (i : Fin n_c),
          sys.polyEval x_v (boxVertex θ_min θ_max b) i ≤ sys.h i := by
        simp only [polyEval_eq_affine_theta]
        exact ⟨fun h b i ↦ h i b, fun h i b ↦ h b i⟩
    _ ↔ ∀ r : (Fin n_θ → Bool) × Fin n_c,
          (vertexConstraintMat sys θ_min θ_max *ᵥ polyExtVec x_v p) r ≤
            vertexConstraintRhs sys θ_min θ_max r := by
        simp only [Prod.forall, vertexConstraint_le_iff_polyEval_boxVertex]

/-- The vertex-reduced linear constraint system has $2^{n_\theta} \cdot n_c$ inequalities. -/
theorem card_vertexConstraintIdx (n_θ n_c : ℕ) :
    Fintype.card ((Fin n_θ → Bool) × Fin n_c) = 2 ^ n_θ * n_c := by
  simp

end BoxVertexReduction

end Papers.arxiv_2211_06310
