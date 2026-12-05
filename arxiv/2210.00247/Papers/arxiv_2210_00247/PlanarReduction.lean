module

public import PaperLib.Dynamics.QuadraticStochastic.SpectralPower

/-!
# Planar Reduction of the Two-Locus Evolution Operator

This module formalizes the two-dimensional planar reduction $W_\alpha$ on the invariant slice
$X_\alpha$ ($0 < \alpha < 1$) from Section 2 of A. M. Diyorov and U. A. Rozikov,
*Evolutionary behavior in a two-locus system* (`arXiv:2210.00247v1`):

1. **Planar box and reduced linear operator**: the rectangular state domain
   `[0, α] × [0, 1 - α]` (`Papers.arxiv_2210_00247.reducedBox`), the `2 × 2` transition
   matrix $M_\alpha$ (`Papers.arxiv_2210_00247.reducedMatrix`, Eq. (2.2)), the linear map
   $W_\alpha(p) = M_\alpha p$ (`Papers.arxiv_2210_00247.reducedOp`, Eq. (2.1)), the iterate
   identity $W_\alpha^n(p_0) = M_\alpha^n p_0$
   (`Papers.arxiv_2210_00247.iterate_reducedOp_eq_pow_mulVec`, Eq. (2.4)), and forward
   invariance of `reducedBox α` under `reducedOp a b α`
   (`Papers.arxiv_2210_00247.mapsTo_reducedOp_reducedBox`).
2. **Fixed points of $W_\alpha$**: when $a + b \ne 0$, fixed points of $W_\alpha$ are characterized
   by $(1 - \alpha) x - \alpha u = 0$ (`Papers.arxiv_2210_00247.reducedOp_eq_self_iff`,
   `Papers.arxiv_2210_00247.fixedPoints_reducedOp_inter_reducedBox`).
3. **Eigenvalues, conservation law, and boundary analysis**: the denominator
   $(1 - \alpha) a + \alpha b$ (`Papers.arxiv_2210_00247.limitDenom`), secondary eigenvalue
   $\lambda_2 = 1 - (1 - \alpha) a - \alpha b$
   (`Papers.arxiv_2210_00247.secondEigenvalue`, Eq. (2.3)),
   trace, determinant, and characteristic polynomial of $M_\alpha$, right eigenvector
   $(\alpha, 1 - \alpha)$ and left conservation covector $(b, a)$, sharp bounds
   $0 < (1 - \alpha) a + \alpha b \le 1$ and $0 \le \lambda_2 < 1$ (hence $|\lambda_2| < 1$),
   exact characterization $0 < \lambda_2 \iff (a, b) \ne (1, 1)$, and the boundary evaluation at
   $(a, b) = (1, 1)$.
4. **Matrix powers $M_\alpha^n$ and trajectory convergence**: closed-form Cayley–Hamilton powers of
   $M_\alpha$ (`Papers.arxiv_2210_00247.reducedMatrix_pow`), explicit rank-one limit matrix
   (`Papers.arxiv_2210_00247.reducedLimitMatrix`), matrix power convergence
   `Papers.arxiv_2210_00247.tendsto_reducedMatrix_pow`, and planar trajectory convergence
   $W_\alpha^n(p_0) \to \frac{b x_0 + a u_0}{(1 - \alpha) a + \alpha b} (\alpha, 1 - \alpha) \in
   \mathrm{Fix}(W_\alpha)$ (`Papers.arxiv_2210_00247.tendsto_reducedOp_iterate`,
   `Papers.arxiv_2210_00247.reducedLimitPoint_mem_fixedPoints`,
   `Papers.arxiv_2210_00247.reducedLimitPoint_mem_reducedBox`, Eq. (2.5)).

## Main declarations

- `Papers.arxiv_2210_00247.reducedBox`, `Papers.arxiv_2210_00247.reducedBox_def`,
  `Papers.arxiv_2210_00247.mem_reducedBox_iff`: planar domain
  $[0, \alpha] \times [0, 1 - \alpha]$.
- `Papers.arxiv_2210_00247.reducedMatrix`, `Papers.arxiv_2210_00247.reducedOp`,
  `Papers.arxiv_2210_00247.iterate_reducedOp_eq_pow_mulVec`,
  `Papers.arxiv_2210_00247.mapsTo_reducedOp_reducedBox`: reduced transition matrix $M_\alpha$
  and linear evolution operator $W_\alpha$.
- `Papers.arxiv_2210_00247.reducedOp_eq_self_iff`,
  `Papers.arxiv_2210_00247.fixedPoints_reducedOp_inter_reducedBox`: fixed-point locus of
  $W_\alpha$.
- `Papers.arxiv_2210_00247.limitDenom`, `Papers.arxiv_2210_00247.secondEigenvalue`,
  `Papers.arxiv_2210_00247.trace_reducedMatrix`, `Papers.arxiv_2210_00247.det_reducedMatrix`,
  `Papers.arxiv_2210_00247.charpoly_reducedMatrix`,
  `Papers.arxiv_2210_00247.reducedMatrix_mulVec_eigenvec`,
  `Papers.arxiv_2210_00247.vecMul_reducedMatrix_conservation`,
  `Papers.arxiv_2210_00247.weighted_sum_reducedOp`:
  spectral invariants and linear conservation law of $W_\alpha$.
- `Papers.arxiv_2210_00247.limitDenom_pos`, `Papers.arxiv_2210_00247.limitDenom_le_one`,
  `Papers.arxiv_2210_00247.limitDenom_mem_Ioc`,
  `Papers.arxiv_2210_00247.secondEigenvalue_nonneg`,
  `Papers.arxiv_2210_00247.secondEigenvalue_lt_one`,
  `Papers.arxiv_2210_00247.secondEigenvalue_mem_Ico`,
  `Papers.arxiv_2210_00247.abs_secondEigenvalue_lt_one`,
  `Papers.arxiv_2210_00247.secondEigenvalue_ne_one`,
  `Papers.arxiv_2210_00247.limitDenom_lt_one_iff`,
  `Papers.arxiv_2210_00247.secondEigenvalue_pos_iff`,
  `Papers.arxiv_2210_00247.limitDenom_one_one_eq_one`,
  `Papers.arxiv_2210_00247.secondEigenvalue_one_one_eq_zero`,
  `Papers.arxiv_2210_00247.not_secondEigenvalue_pos_one_one`: sharp eigenvalue bounds and
  $(a, b) = (1, 1)$ boundary evaluation.
- `Papers.arxiv_2210_00247.reducedMatrix_pow`, `Papers.arxiv_2210_00247.reducedLimitMatrix`,
  `Papers.arxiv_2210_00247.spectralProjFinTwo_reducedMatrix`,
  `Papers.arxiv_2210_00247.sub_smul_reducedMatrix_eq_reducedLimitMatrix`,
  `Papers.arxiv_2210_00247.tendsto_reducedMatrix_pow`,
  `Papers.arxiv_2210_00247.reducedLimitPoint`,
  `Papers.arxiv_2210_00247.reducedLimitMatrix_mulVec`,
  `Papers.arxiv_2210_00247.tendsto_reducedOp_iterate`,
  `Papers.arxiv_2210_00247.reducedLimitPoint_mem_fixedPoints`,
  `Papers.arxiv_2210_00247.reducedLimitPoint_mem_reducedBox`,
  `Papers.arxiv_2210_00247.reducedLimitPoint_mem_fixedPoints_inter_reducedBox`: matrix power
  formula, explicit limit projection, and planar trajectory convergence.

## Source correspondence

- `main.tex` (`arXiv:2210.00247v1`), Section 2 (`lines 274–323`):
  - `\label{ya}` (`lines 275–280`): `Papers.arxiv_2210_00247.reducedBox`,
    `Papers.arxiv_2210_00247.reducedOp`,
    `Papers.arxiv_2210_00247.mapsTo_reducedOp_reducedBox`.
  - Fixed points of $W_\alpha$ (`lines 282–283`):
    `Papers.arxiv_2210_00247.reducedOp_eq_self_iff`,
    `Papers.arxiv_2210_00247.fixedPoints_reducedOp_inter_reducedBox`.
  - `\label{m}` (`lines 285–291`): `Papers.arxiv_2210_00247.reducedMatrix`.
  - `\label{ev}` (`lines 293–297`): `Papers.arxiv_2210_00247.limitDenom`,
    `Papers.arxiv_2210_00247.secondEigenvalue`, `Papers.arxiv_2210_00247.trace_reducedMatrix`,
    `Papers.arxiv_2210_00247.det_reducedMatrix`,
    `Papers.arxiv_2210_00247.charpoly_reducedMatrix`,
    `Papers.arxiv_2210_00247.limitDenom_mem_Ioc`,
    `Papers.arxiv_2210_00247.secondEigenvalue_mem_Ico`,
    `Papers.arxiv_2210_00247.abs_secondEigenvalue_lt_one`,
    `Papers.arxiv_2210_00247.secondEigenvalue_pos_iff`.
  - `\label{sh}` and power formula (`lines 299–317`):
    `Papers.arxiv_2210_00247.iterate_reducedOp_eq_pow_mulVec`,
    `Papers.arxiv_2210_00247.reducedMatrix_pow`, `Papers.arxiv_2210_00247.reducedLimitMatrix`,
    `Papers.arxiv_2210_00247.spectralProjFinTwo_reducedMatrix`,
    `Papers.arxiv_2210_00247.sub_smul_reducedMatrix_eq_reducedLimitMatrix`,
    `Papers.arxiv_2210_00247.tendsto_reducedMatrix_pow`.
  - `\label{s}` (`lines 319–322`): `Papers.arxiv_2210_00247.reducedLimitPoint`,
    `Papers.arxiv_2210_00247.reducedLimitMatrix_mulVec`,
    `Papers.arxiv_2210_00247.tendsto_reducedOp_iterate`,
    `Papers.arxiv_2210_00247.reducedLimitPoint_mem_fixedPoints`,
    `Papers.arxiv_2210_00247.reducedLimitPoint_mem_reducedBox`,
    `Papers.arxiv_2210_00247.reducedLimitPoint_mem_fixedPoints_inter_reducedBox`.

## Formalization Notes

- **Boundary case $(a, b) = (1, 1)$ in the intermediate inequality on `main.tex:297`
  (`arXiv:2210.00247v1`)**: Line 297 writes that for any $a, b \in [0, 1]$ with $a + b \ne 0$ and
  $\alpha \in (0, 1)$ one has $0 < (1 - \alpha) a + \alpha b < 1$ and hence $0 < \lambda_2 < 1$. At
  the corner $a = b = 1$ (with any $\alpha \in (0, 1)$, e.g. $\alpha = 1 / 2$), one has
  $(1 - \alpha) \cdot 1 + \alpha \cdot 1 = 1$ and $\lambda_2 = 0$, so the strict upper bound on
  $(1 - \alpha) a + \alpha b$ and strict positivity $0 < \lambda_2$ weaken to
  $0 < (1 - \alpha) a + \alpha b \le 1$ and $0 \le \lambda_2 < 1$, with strict inequality if and
  only if $(a, b) \ne (1, 1)$ (`Papers.arxiv_2210_00247.not_secondEigenvalue_pos_one_one`,
  `Papers.arxiv_2210_00247.secondEigenvalue_pos_iff`). Because $|\lambda_2| = 0 < 1$ and
  $\lambda_2 \ne 1$ still hold at $(a, b) = (1, 1)$, the Cayley–Hamilton power formula, limit
  matrix, and trajectory convergence in Eq. `\label{s}` remain valid without change across all
  $a, b \in [0, 1]$ with $a + b \ne 0$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2210_00247

/-! ### Planar box and reduced linear operator -/

/-- The rectangular planar state domain $[0, \alpha] \times [0, 1 - \alpha]$ parameterizing the
invariant slice $X_\alpha$ via $(x, u) \mapsto (x, \alpha - x, u, 1 - \alpha - u)$. -/
def reducedBox (α : ℝ) : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Set.Icc 0 α ∧ p 1 ∈ Set.Icc 0 (1 - α)}

/-- Definitional unfolding of `reducedBox`. -/
theorem reducedBox_def (α : ℝ) :
    reducedBox α = {p | p 0 ∈ Set.Icc 0 α ∧ p 1 ∈ Set.Icc 0 (1 - α)} :=
  rfl

/-- Coordinatewise membership characterization of `reducedBox`. -/
@[simp, grind =]
theorem mem_reducedBox_iff {α : ℝ} {p : Fin 2 → ℝ} :
    p ∈ reducedBox α ↔ p 0 ∈ Set.Icc 0 α ∧ p 1 ∈ Set.Icc 0 (1 - α) :=
  Iff.rfl

/-- The `2 × 2` matrix $M_\alpha = \begin{pmatrix} 1 - a + a \alpha & a \alpha \\
(1 - \alpha) b & 1 - b \alpha \end{pmatrix}$ representing the planar reduced evolution operator. -/
def reducedMatrix (a b α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - a + a * α, a * α], ![(1 - α) * b, 1 - b * α]]

/-- Definitional unfolding of `reducedMatrix`. -/
theorem reducedMatrix_def (a b α : ℝ) :
    reducedMatrix a b α = Matrix.of ![![1 - a + a * α, a * α], ![(1 - α) * b, 1 - b * α]] :=
  rfl

/-- `(0, 0)` entry of `reducedMatrix`. -/
@[simp, grind =]
theorem reducedMatrix_zero_zero (a b α : ℝ) :
    reducedMatrix a b α 0 0 = 1 - a + a * α :=
  rfl

/-- `(0, 1)` entry of `reducedMatrix`. -/
@[simp, grind =]
theorem reducedMatrix_zero_one (a b α : ℝ) :
    reducedMatrix a b α 0 1 = a * α :=
  rfl

/-- `(1, 0)` entry of `reducedMatrix`. -/
@[simp, grind =]
theorem reducedMatrix_one_zero (a b α : ℝ) :
    reducedMatrix a b α 1 0 = (1 - α) * b :=
  rfl

/-- `(1, 1)` entry of `reducedMatrix`. -/
@[simp, grind =]
theorem reducedMatrix_one_one (a b α : ℝ) :
    reducedMatrix a b α 1 1 = 1 - b * α :=
  rfl

/-- The planar reduced linear evolution operator $W_\alpha(p) = M_\alpha p$ on $\mathbb{R}^2$. -/
def reducedOp (a b α : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  reducedMatrix a b α *ᵥ p

/-- Definitional unfolding of `reducedOp`. -/
theorem reducedOp_def (a b α : ℝ) (p : Fin 2 → ℝ) :
    reducedOp a b α p = reducedMatrix a b α *ᵥ p :=
  rfl

/-- First coordinate of `reducedOp`. -/
@[simp, grind =]
theorem reducedOp_zero (a b α : ℝ) (p : Fin 2 → ℝ) :
    reducedOp a b α p 0 = (1 - a + a * α) * p 0 + a * α * p 1 := by
  simp [reducedOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of `reducedOp`. -/
@[simp, grind =]
theorem reducedOp_one (a b α : ℝ) (p : Fin 2 → ℝ) :
    reducedOp a b α p 1 = (1 - α) * b * p 0 + (1 - b * α) * p 1 := by
  simp [reducedOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The $n$-th iterate of `reducedOp a b α` acts by left multiplication by
`reducedMatrix a b α ^ n`. -/
theorem iterate_reducedOp_eq_pow_mulVec (a b α : ℝ) (p₀ : Fin 2 → ℝ) (n : ℕ) :
    (reducedOp a b α)^[n] p₀ = (reducedMatrix a b α ^ n) *ᵥ p₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, reducedOp_def, Matrix.mulVec_mulVec, ← pow_succ']

/-- For $a, b, \alpha \in [0, 1]$, `reducedOp a b α` maps `reducedBox α` into itself. -/
theorem mapsTo_reducedOp_reducedBox {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hα : α ∈ Set.Icc 0 1) :
    Set.MapsTo (reducedOp a b α) (reducedBox α) (reducedBox α) := by
  rintro p ⟨⟨hp0_lo, hp0_hi⟩, ⟨hp1_lo, hp1_hi⟩⟩
  rcases ha with ⟨ha_lo, ha_hi⟩
  rcases hb with ⟨hb_lo, hb_hi⟩
  rcases hα with ⟨hα_lo, hα_hi⟩
  have haα : 0 ≤ a * α := mul_nonneg ha_lo hα_lo
  have hb1α : 0 ≤ (1 - α) * b := mul_nonneg (by linarith) hb_lo
  have hcoeff0 : 0 ≤ 1 - a + a * α := by nlinarith
  have hcoeff1 : 0 ≤ 1 - b * α := by nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [reducedOp_zero]
    nlinarith
  · rw [reducedOp_zero]
    have hdiff :
        α - ((1 - a + a * α) * p 0 + a * α * p 1) =
          (1 - a + a * α) * (α - p 0) + a * α * (1 - α - p 1) := by ring
    nlinarith
  · rw [reducedOp_one]
    nlinarith
  · rw [reducedOp_one]
    have hdiff :
        1 - α - ((1 - α) * b * p 0 + (1 - b * α) * p 1) =
          (1 - α) * b * (α - p 0) + (1 - b * α) * (1 - α - p 1) := by ring
    nlinarith

/-! ### Fixed points of $W_\alpha$ -/

/-- Whenever $a + b \ne 0$, a planar vector $p = (x, u)$ is fixed by `reducedOp a b α` if and only
if $(1 - \alpha) x - \alpha u = 0$. -/
theorem reducedOp_eq_self_iff {a b : ℝ} (α : ℝ) (hab : a + b ≠ 0) (p : Fin 2 → ℝ) :
    reducedOp a b α p = p ↔ (1 - α) * p 0 - α * p 1 = 0 := by
  constructor
  · intro hp
    have h0 : reducedOp a b α p 0 = p 0 := congr_fun hp 0
    have h1 : reducedOp a b α p 1 = p 1 := congr_fun hp 1
    rw [reducedOp_zero] at h0
    rw [reducedOp_one] at h1
    have hcomb : (a + b) * ((1 - α) * p 0 - α * p 1) = 0 := by linarith
    exact (mul_eq_zero.mp hcomb).resolve_left hab
  · intro hrel
    have ha_rel : a * ((1 - α) * p 0 - α * p 1) = 0 := by rw [hrel, mul_zero]
    have hb_rel : b * ((1 - α) * p 0 - α * p 1) = 0 := by rw [hrel, mul_zero]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, reducedOp_zero]
      linarith
    · simp only [Fin.mk_one, Fin.isValue, reducedOp_one]
      linarith

/-- Whenever $a + b \ne 0$, the fixed points of `reducedOp a b α` inside `reducedBox α` are
precisely $\{p \in [0, \alpha] \times [0, 1 - \alpha] \mid (1 - \alpha) p_0 - \alpha p_1 = 0\}$. -/
theorem fixedPoints_reducedOp_inter_reducedBox {a b : ℝ} (α : ℝ) (hab : a + b ≠ 0) :
    Function.fixedPoints (reducedOp a b α) ∩ reducedBox α =
      {p ∈ reducedBox α | (1 - α) * p 0 - α * p 1 = 0} := by
  ext p
  simp only [Set.mem_inter_iff, Function.mem_fixedPoints_iff, Set.mem_ofPred_eq,
    reducedOp_eq_self_iff α hab p, and_comm]

/-! ### Eigenvalues, conservation law, and boundary analysis -/

/-- The positive normalization denominator $(1 - \alpha) a + \alpha b = 1 - \lambda_2$ appearing in
the limit projection of $M_\alpha$. -/
def limitDenom (a b α : ℝ) : ℝ :=
  (1 - α) * a + α * b

/-- Definitional unfolding of `limitDenom`. -/
theorem limitDenom_def (a b α : ℝ) : limitDenom a b α = (1 - α) * a + α * b :=
  rfl

/-- The secondary eigenvalue $\lambda_2 = 1 - (1 - \alpha) a - \alpha b$ of $M_\alpha$. -/
def secondEigenvalue (a b α : ℝ) : ℝ :=
  1 - (1 - α) * a - α * b

/-- Definitional unfolding of `secondEigenvalue`. -/
theorem secondEigenvalue_def (a b α : ℝ) :
    secondEigenvalue a b α = 1 - (1 - α) * a - α * b :=
  rfl

/-- `secondEigenvalue a b α` equals `1 - limitDenom a b α`. -/
theorem secondEigenvalue_eq_one_sub_limitDenom (a b α : ℝ) :
    secondEigenvalue a b α = 1 - limitDenom a b α := by
  rw [secondEigenvalue_def, limitDenom_def]
  ring

/-- The trace of `reducedMatrix a b α` equals `1 + secondEigenvalue a b α`. -/
theorem trace_reducedMatrix (a b α : ℝ) :
    (reducedMatrix a b α).trace = 1 + secondEigenvalue a b α := by
  rw [Matrix.trace_fin_two, reducedMatrix_zero_zero, reducedMatrix_one_one, secondEigenvalue_def]
  ring

/-- The determinant of `reducedMatrix a b α` equals `secondEigenvalue a b α`. -/
theorem det_reducedMatrix (a b α : ℝ) :
    (reducedMatrix a b α).det = secondEigenvalue a b α := by
  rw [Matrix.det_fin_two, reducedMatrix_zero_zero, reducedMatrix_zero_one,
    reducedMatrix_one_zero, reducedMatrix_one_one, secondEigenvalue_def]
  ring

/-- The characteristic polynomial of `reducedMatrix a b α` factors as
`(X - 1) * (X - C (secondEigenvalue a b α))`. -/
theorem charpoly_reducedMatrix (a b α : ℝ) :
    (reducedMatrix a b α).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (secondEigenvalue a b α)) := by
  rw [← Polynomial.C_1]
  refine (Matrix.charpoly_fin_two_eq_mul_iff (reducedMatrix a b α) 1
    (secondEigenvalue a b α)).mpr ?_
  exact ⟨trace_reducedMatrix a b α, by simpa using det_reducedMatrix a b α⟩

/-- The vector `![α, 1 - α]` is a right fixed eigenvector of `reducedMatrix a b α` with eigenvalue
`1`. -/
theorem reducedMatrix_mulVec_eigenvec (a b α : ℝ) :
    reducedMatrix a b α *ᵥ ![α, 1 - α] = ![α, 1 - α] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The covector `![b, a]` is a left fixed eigenvector of `reducedMatrix a b α` with eigenvalue `1`.
-/
theorem vecMul_reducedMatrix_conservation (a b α : ℝ) :
    ![b, a] ᵥ* reducedMatrix a b α = ![b, a] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Linear conservation law: `b * p 0 + a * p 1` is invariant under `reducedOp a b α`. -/
theorem weighted_sum_reducedOp (a b α : ℝ) (p : Fin 2 → ℝ) :
    b * reducedOp a b α p 0 + a * reducedOp a b α p 1 = b * p 0 + a * p 1 := by
  rw [reducedOp_zero, reducedOp_one]
  ring

/-- For $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$, `limitDenom a b α` is
strictly positive. -/
theorem limitDenom_pos {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    0 < limitDenom a b α := by
  rw [limitDenom_def]
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · have hb_pos : 0 < b := lt_of_le_of_ne hb.1 (by intro h; exact hab (by linarith))
    nlinarith [hα.1, hα.2]
  · nlinarith [hb.1, hα.1, hα.2]

/-- For $a, b \in [0, 1]$ and $\alpha \in (0, 1)$, `limitDenom a b α ≤ 1`. -/
theorem limitDenom_le_one {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hα : α ∈ Set.Ioo 0 1) :
    limitDenom a b α ≤ 1 := by
  rw [limitDenom_def]
  have hdiff : 1 - ((1 - α) * a + α * b) = (1 - α) * (1 - a) + α * (1 - b) := by ring
  nlinarith [ha.2, hb.2, hα.1, hα.2]

/-- For $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$,
`limitDenom a b α ∈ Set.Ioc 0 1`. -/
theorem limitDenom_mem_Ioc {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    limitDenom a b α ∈ Set.Ioc 0 1 :=
  ⟨limitDenom_pos ha hb hab hα, limitDenom_le_one ha hb hα⟩

/-- For $a, b \in [0, 1]$ and $\alpha \in (0, 1)$, `0 ≤ secondEigenvalue a b α`. -/
theorem secondEigenvalue_nonneg {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hα : α ∈ Set.Ioo 0 1) :
    0 ≤ secondEigenvalue a b α := by
  linarith [limitDenom_le_one ha hb hα, secondEigenvalue_eq_one_sub_limitDenom a b α]

/-- For $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$,
`secondEigenvalue a b α < 1`. -/
theorem secondEigenvalue_lt_one {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    secondEigenvalue a b α < 1 := by
  linarith [limitDenom_pos ha hb hab hα, secondEigenvalue_eq_one_sub_limitDenom a b α]

/-- For $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$,
`secondEigenvalue a b α ∈ Set.Ico 0 1`. -/
theorem secondEigenvalue_mem_Ico {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    secondEigenvalue a b α ∈ Set.Ico 0 1 :=
  ⟨secondEigenvalue_nonneg ha hb hα, secondEigenvalue_lt_one ha hb hab hα⟩

/-- For $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$,
`|secondEigenvalue a b α| < 1`. -/
theorem abs_secondEigenvalue_lt_one {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    |secondEigenvalue a b α| < 1 :=
  abs_lt.mpr ⟨by linarith [secondEigenvalue_nonneg ha hb hα],
    secondEigenvalue_lt_one ha hb hab hα⟩

/-- For $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$,
`secondEigenvalue a b α ≠ 1`. -/
theorem secondEigenvalue_ne_one {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    secondEigenvalue a b α ≠ 1 :=
  (secondEigenvalue_lt_one ha hb hab hα).ne

/-- For $a, b \in [0, 1]$ and $\alpha \in (0, 1)$, the strict upper bound `limitDenom a b α < 1`
holds if and only if `(a, b) ≠ (1, 1)`. -/
theorem limitDenom_lt_one_iff {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hα : α ∈ Set.Ioo 0 1) :
    limitDenom a b α < 1 ↔ (a, b) ≠ (1, 1) := by
  have hdiff : 1 - limitDenom a b α = (1 - α) * (1 - a) + α * (1 - b) := by
    rw [limitDenom_def]
    ring
  constructor
  · rintro hlt hab_eq
    injection hab_eq with ha1 hb1
    subst ha1 hb1
    linarith
  · intro hne
    by_contra! hge
    have ha1 : a = 1 := by nlinarith [ha.2, hb.2, hα.1, hα.2]
    have hb1 : b = 1 := by nlinarith [ha.2, hb.2, hα.1, hα.2]
    exact hne (Prod.ext ha1 hb1)

/-- For $a, b \in [0, 1]$ and $\alpha \in (0, 1)$, strict positivity `0 < secondEigenvalue a b α`
holds if and only if `(a, b) ≠ (1, 1)`. -/
theorem secondEigenvalue_pos_iff {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hα : α ∈ Set.Ioo 0 1) :
    0 < secondEigenvalue a b α ↔ (a, b) ≠ (1, 1) := by
  rw [secondEigenvalue_eq_one_sub_limitDenom, sub_pos]
  exact limitDenom_lt_one_iff ha hb hα

/-- At the upper corner $(a, b) = (1, 1)$, `limitDenom 1 1 α = 1` for every $\alpha$. -/
theorem limitDenom_one_one_eq_one (α : ℝ) : limitDenom 1 1 α = 1 := by
  rw [limitDenom_def]
  ring

/-- At the upper corner $(a, b) = (1, 1)$, `secondEigenvalue 1 1 α = 0` for every $\alpha$. -/
theorem secondEigenvalue_one_one_eq_zero (α : ℝ) : secondEigenvalue 1 1 α = 0 := by
  rw [secondEigenvalue_def]
  ring

/-- Concrete boundary witness at $(a, b, \alpha) = (1, 1, 1 / 2)$: all standing assumptions
$a, b \in [0, 1]$, $a + b \ne 0$, and $\alpha \in (0, 1)$ hold, while
`limitDenom 1 1 (1 / 2) = 1` and `¬ 0 < secondEigenvalue 1 1 (1 / 2)`. -/
theorem not_secondEigenvalue_pos_one_one :
    (1 : ℝ) ∈ Set.Icc 0 1 ∧
      (1 : ℝ) + 1 ≠ 0 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      limitDenom 1 1 (1 / 2) = 1 ∧
      ¬ 0 < secondEigenvalue 1 1 (1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, limitDenom_one_one_eq_one (1 / 2), ?_⟩
  rw [secondEigenvalue_one_one_eq_zero]
  exact lt_irrefl 0

/-! ### Closed-form powers $M_\alpha^n$ and planar trajectory limit -/

/-- Closed-form Cayley–Hamilton formula for $M_\alpha^n$ when $a, b \in [0, 1]$, $a + b \ne 0$, and
$\alpha \in (0, 1)$. -/
theorem reducedMatrix_pow {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) (n : ℕ) :
    reducedMatrix a b α ^ n =
      ((secondEigenvalue a b α - secondEigenvalue a b α ^ n) /
          (secondEigenvalue a b α - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ((secondEigenvalue a b α ^ n - 1) / (secondEigenvalue a b α - 1)) •
          reducedMatrix a b α :=
  Matrix.pow_fin_two_of_one_and_eigenvalue (trace_reducedMatrix a b α) (det_reducedMatrix a b α)
    (secondEigenvalue_ne_one ha hb hab hα) n

/-- The explicit rank-one limit matrix
$\frac{1}{(1 - \alpha) a + \alpha b} \begin{pmatrix} \alpha b & \alpha a \\
(1 - \alpha) b & (1 - \alpha) a \end{pmatrix}$ of $M_\alpha^n$ as $n \to \infty$. -/
noncomputable def reducedLimitMatrix (a b α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / ((1 - α) * a + α * b)) •
    Matrix.of ![![α * b, α * a], ![(1 - α) * b, (1 - α) * a]]

/-- Definitional unfolding of `reducedLimitMatrix`. -/
theorem reducedLimitMatrix_def (a b α : ℝ) :
    reducedLimitMatrix a b α =
      (1 / ((1 - α) * a + α * b)) •
        Matrix.of ![![α * b, α * a], ![(1 - α) * b, (1 - α) * a]] :=
  rfl

/-- `(0, 0)` entry of `reducedLimitMatrix`. -/
@[simp, grind =]
theorem reducedLimitMatrix_zero_zero (a b α : ℝ) :
    reducedLimitMatrix a b α 0 0 = 1 / ((1 - α) * a + α * b) * (α * b) :=
  rfl

/-- `(0, 1)` entry of `reducedLimitMatrix`. -/
@[simp, grind =]
theorem reducedLimitMatrix_zero_one (a b α : ℝ) :
    reducedLimitMatrix a b α 0 1 = 1 / ((1 - α) * a + α * b) * (α * a) :=
  rfl

/-- `(1, 0)` entry of `reducedLimitMatrix`. -/
@[simp, grind =]
theorem reducedLimitMatrix_one_zero (a b α : ℝ) :
    reducedLimitMatrix a b α 1 0 = 1 / ((1 - α) * a + α * b) * ((1 - α) * b) :=
  rfl

/-- `(1, 1)` entry of `reducedLimitMatrix`. -/
@[simp, grind =]
theorem reducedLimitMatrix_one_one (a b α : ℝ) :
    reducedLimitMatrix a b α 1 1 = 1 / ((1 - α) * a + α * b) * ((1 - α) * a) :=
  rfl

/-- Whenever $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$,
`Matrix.spectralProjFinTwo` applied to `reducedMatrix a b α` and `secondEigenvalue a b α` equals
`reducedLimitMatrix a b α`. -/
theorem spectralProjFinTwo_reducedMatrix {a b α : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    Matrix.spectralProjFinTwo (reducedMatrix a b α) (secondEigenvalue a b α) =
      reducedLimitMatrix a b α := by
  have hden : (1 - α) * a + α * b ≠ 0 := by
    have hpos := limitDenom_pos ha hb hab hα
    rw [limitDenom_def] at hpos
    exact hpos.ne'
  have hgap : 1 - secondEigenvalue a b α = (1 - α) * a + α * b := by
    rw [secondEigenvalue_def]
    ring
  ext i j
  apply mul_left_cancel₀ hden
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.spectralProjFinTwo_apply, hgap,
      reducedMatrix_zero_zero, reducedLimitMatrix_zero_zero, ↓reduceIte, ← mul_assoc,
      mul_inv_cancel₀ hden, mul_one_div_cancel hden, one_mul]
    rw [secondEigenvalue_def]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.spectralProjFinTwo_apply, hgap,
      reducedMatrix_zero_one, reducedLimitMatrix_zero_one, zero_ne_one, ↓reduceIte, sub_zero,
      ← mul_assoc, mul_inv_cancel₀ hden, mul_one_div_cancel hden, one_mul]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.spectralProjFinTwo_apply, hgap,
      reducedMatrix_one_zero, reducedLimitMatrix_one_zero, one_ne_zero, ↓reduceIte, sub_zero,
      ← mul_assoc, mul_inv_cancel₀ hden, mul_one_div_cancel hden, one_mul]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.spectralProjFinTwo_apply, hgap,
      reducedMatrix_one_one, reducedLimitMatrix_one_one, ↓reduceIte, ← mul_assoc,
      mul_inv_cancel₀ hden, mul_one_div_cancel hden, one_mul]
    rw [secondEigenvalue_def]
    ring

/-- Explicit evaluation of $(\frac{\lambda_2}{\lambda_2 - 1}) I_2 - (\frac{1}{\lambda_2 - 1})
M_\alpha$ as `reducedLimitMatrix a b α` whenever $a, b \in [0, 1]$, $a + b \ne 0$, and
$\alpha \in (0, 1)$. -/
theorem sub_smul_reducedMatrix_eq_reducedLimitMatrix {a b α : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    (secondEigenvalue a b α / (secondEigenvalue a b α - 1)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (1 / (secondEigenvalue a b α - 1)) • reducedMatrix a b α =
        reducedLimitMatrix a b α := by
  rw [Matrix.sub_smul_eq_spectralProjFinTwo (reducedMatrix a b α)
    (secondEigenvalue_ne_one ha hb hab hα), spectralProjFinTwo_reducedMatrix ha hb hab hα]

/-- For $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$, the matrix powers
`reducedMatrix a b α ^ n` converge to `reducedLimitMatrix a b α` as $n \to \infty$. -/
theorem tendsto_reducedMatrix_pow {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n : ℕ ↦ reducedMatrix a b α ^ n) Filter.atTop
      (nhds (reducedLimitMatrix a b α)) := by
  rw [← spectralProjFinTwo_reducedMatrix ha hb hab hα]
  exact Matrix.tendsto_pow_fin_two_of_one_and_abs_lt_one (trace_reducedMatrix a b α)
    (det_reducedMatrix a b α) (abs_secondEigenvalue_lt_one ha hb hab hα)

/-- The asymptotic planar limit point
$\frac{b x_0 + a u_0}{(1 - \alpha) a + \alpha b} (\alpha, 1 - \alpha)$ of the reduced trajectory
starting from $p_0 = (x_0, u_0)$. -/
noncomputable def reducedLimitPoint (a b α : ℝ) (p₀ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b)) • ![α, 1 - α]

/-- Definitional unfolding of `reducedLimitPoint`. -/
theorem reducedLimitPoint_def (a b α : ℝ) (p₀ : Fin 2 → ℝ) :
    reducedLimitPoint a b α p₀ =
      ((b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b)) • ![α, 1 - α] :=
  rfl

/-- First coordinate of `reducedLimitPoint`. -/
@[simp, grind =]
theorem reducedLimitPoint_zero (a b α : ℝ) (p₀ : Fin 2 → ℝ) :
    reducedLimitPoint a b α p₀ 0 =
      (b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b) * α :=
  rfl

/-- Second coordinate of `reducedLimitPoint`. -/
@[simp, grind =]
theorem reducedLimitPoint_one (a b α : ℝ) (p₀ : Fin 2 → ℝ) :
    reducedLimitPoint a b α p₀ 1 =
      (b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b) * (1 - α) :=
  rfl

/-- Whenever $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$, applying
`reducedLimitMatrix a b α` to $p_0$ yields `reducedLimitPoint a b α p₀`. -/
theorem reducedLimitMatrix_mulVec {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) (p₀ : Fin 2 → ℝ) :
    reducedLimitMatrix a b α *ᵥ p₀ = reducedLimitPoint a b α p₀ := by
  have hden : (1 - α) * a + α * b ≠ 0 := by
    have hpos := limitDenom_pos ha hb hab hα
    rw [limitDenom_def] at hpos
    exact hpos.ne'
  ext i
  apply mul_left_cancel₀ hden
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      reducedLimitMatrix_zero_zero, reducedLimitMatrix_zero_one, reducedLimitPoint_zero]
    calc
      ((1 - α) * a + α * b) *
          (1 / ((1 - α) * a + α * b) * (α * b) * p₀ 0 +
            1 / ((1 - α) * a + α * b) * (α * a) * p₀ 1)
        = ((1 - α) * a + α * b) * (1 / ((1 - α) * a + α * b)) *
            ((b * p₀ 0 + a * p₀ 1) * α) := by ring
      _ = (b * p₀ 0 + a * p₀ 1) * α := by rw [mul_one_div_cancel hden, one_mul]
      _ = ((1 - α) * a + α * b) *
            ((b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b)) * α := by
            rw [mul_div_cancel₀ _ hden]
      _ = ((1 - α) * a + α * b) *
            ((b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b) * α) := by ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      reducedLimitMatrix_one_zero, reducedLimitMatrix_one_one, reducedLimitPoint_one]
    calc
      ((1 - α) * a + α * b) *
          (1 / ((1 - α) * a + α * b) * ((1 - α) * b) * p₀ 0 +
            1 / ((1 - α) * a + α * b) * ((1 - α) * a) * p₀ 1)
        = ((1 - α) * a + α * b) * (1 / ((1 - α) * a + α * b)) *
            ((b * p₀ 0 + a * p₀ 1) * (1 - α)) := by ring
      _ = (b * p₀ 0 + a * p₀ 1) * (1 - α) := by rw [mul_one_div_cancel hden, one_mul]
      _ = ((1 - α) * a + α * b) *
            ((b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b)) * (1 - α) := by
            rw [mul_div_cancel₀ _ hden]
      _ = ((1 - α) * a + α * b) *
            ((b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b) * (1 - α)) := by ring

/-- **Planar trajectory convergence**: for $a, b \in [0, 1]$ with $a + b \ne 0$,
$\alpha \in (0, 1)$, and any initial vector $p_0 \in \mathbb{R}^2$, the iterates
`(reducedOp a b α)^[n] p₀` converge to `reducedLimitPoint a b α p₀` as $n \to \infty$. -/
theorem tendsto_reducedOp_iterate {a b α : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) (p₀ : Fin 2 → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (reducedOp a b α)^[n] p₀) Filter.atTop
      (nhds (reducedLimitPoint a b α p₀)) := by
  rw [← reducedLimitMatrix_mulVec ha hb hab hα p₀,
    ← spectralProjFinTwo_reducedMatrix ha hb hab hα]
  exact (Matrix.tendsto_pow_mulVec_fin_two_of_one_and_abs_lt_one (trace_reducedMatrix a b α)
    (det_reducedMatrix a b α) (abs_secondEigenvalue_lt_one ha hb hab hα) p₀).congr fun n ↦
      (iterate_reducedOp_eq_pow_mulVec a b α p₀ n).symm

/-- Whenever $a, b \in [0, 1]$ with $a + b \ne 0$ and $\alpha \in (0, 1)$,
`reducedLimitPoint a b α p₀` is a fixed point of `reducedOp a b α`. -/
theorem reducedLimitPoint_mem_fixedPoints {a b α : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) (p₀ : Fin 2 → ℝ) :
    reducedLimitPoint a b α p₀ ∈ Function.fixedPoints (reducedOp a b α) := by
  rw [Function.mem_fixedPoints_iff, reducedOp_def,
    ← reducedLimitMatrix_mulVec ha hb hab hα p₀,
    ← spectralProjFinTwo_reducedMatrix ha hb hab hα]
  exact Matrix.mulVec_spectralProjFinTwo_fixed (trace_reducedMatrix a b α)
    (det_reducedMatrix a b α) (secondEigenvalue_ne_one ha hb hab hα) p₀

/-- Whenever $a, b \in [0, 1]$ with $a + b \ne 0$, $\alpha \in (0, 1)$, and
$p_0 \in \mathrm{reducedBox}(\alpha)$, the limit point `reducedLimitPoint a b α p₀` belongs to
`reducedBox α`. -/
theorem reducedLimitPoint_mem_reducedBox {a b α : ℝ} {p₀ : Fin 2 → ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1) (hp₀ : p₀ ∈ reducedBox α) :
    reducedLimitPoint a b α p₀ ∈ reducedBox α := by
  have hden : 0 < (1 - α) * a + α * b := by
    simpa [limitDenom_def] using limitDenom_pos ha hb hab hα
  rcases hp₀ with ⟨⟨hp0_lo, hp0_hi⟩, ⟨hp1_lo, hp1_hi⟩⟩
  have hnum_lo : 0 ≤ b * p₀ 0 + a * p₀ 1 := by nlinarith [ha.1, hb.1]
  have hnum_hi : b * p₀ 0 + a * p₀ 1 ≤ (1 - α) * a + α * b := by nlinarith [ha.1, hb.1]
  have hq_lo : 0 ≤ (b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b) :=
    div_nonneg hnum_lo hden.le
  have hq_hi : (b * p₀ 0 + a * p₀ 1) / ((1 - α) * a + α * b) ≤ 1 :=
    (div_le_one hden).mpr hnum_hi
  rw [mem_reducedBox_iff, reducedLimitPoint_zero, reducedLimitPoint_one]
  exact ⟨⟨by nlinarith [hα.1], by nlinarith [hα.1]⟩,
    ⟨by nlinarith [hα.2], by nlinarith [hα.2]⟩⟩

/-- Whenever $a, b \in [0, 1]$ with $a + b \ne 0$, $\alpha \in (0, 1)$, and
$p_0 \in \mathrm{reducedBox}(\alpha)$, `reducedLimitPoint a b α p₀` lies in
$\mathrm{Fix}(W_\alpha) = \mathrm{fixedPoints}(W_\alpha) \cap \mathrm{reducedBox}(\alpha)$. -/
theorem reducedLimitPoint_mem_fixedPoints_inter_reducedBox {a b α : ℝ} {p₀ : Fin 2 → ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hab : a + b ≠ 0) (hα : α ∈ Set.Ioo 0 1)
    (hp₀ : p₀ ∈ reducedBox α) :
    reducedLimitPoint a b α p₀ ∈ Function.fixedPoints (reducedOp a b α) ∩ reducedBox α :=
  ⟨reducedLimitPoint_mem_fixedPoints ha hb hab hα p₀,
    reducedLimitPoint_mem_reducedBox ha hb hab hα hp₀⟩

end Papers.arxiv_2210_00247
