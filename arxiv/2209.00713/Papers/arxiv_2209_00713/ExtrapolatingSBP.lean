module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, "Strongly Imposing the Free
   Surface Boundary Condition for Wave Equations with Finite Difference Operators",
   arXiv:2209.00713, https://arxiv.org/abs/2209.00713, DOI: https://doi.org/10.1137/22m1519572.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2209_00713.OneDimWave

import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Fourth-Order Extrapolating Staggered Summation-by-Parts Operators in One Dimension

This module formalizes in Lean under standard Lean axioms the concrete fourth-order extrapolating
staggered summation-by-parts (SBP) finite-difference operators on $[x_L, x_L + M \Delta x]$ for
all grid sizes $M \ge 7$, their reversal symmetries, exact boundary residual decomposition
$Q = -\mathcal{E}^L (\mathcal{P}^L)^T + \mathcal{E}^R (\mathcal{P}^R)^T$, global quadratic and
interior fourth-order polynomial differentiation exactness, and the near-boundary point-source
boundary-violation contrast between weak SAT and strong free-surface impositions.

## Main declarations

* `Papers.arxiv_2209_00713.extrapWeightM`, `Papers.arxiv_2209_00713.extrapWeightN`,
  `Papers.arxiv_2209_00713.extrapNormM`, `Papers.arxiv_2209_00713.extrapNormN`: positive
  diagonal norm weights and matrices $\mathcal{A}^M, \mathcal{A}^N$ scaled by $\Delta x$.
* `Papers.arxiv_2209_00713.extrapStencilN`, `Papers.arxiv_2209_00713.extrapStencilM`,
  `Papers.arxiv_2209_00713.extrapDiffN`, `Papers.arxiv_2209_00713.extrapDiffM`,
  `Papers.arxiv_2209_00713.extrapProjL`, `Papers.arxiv_2209_00713.extrapProjR`: fourth-order
  extrapolating staggered difference matrices $\mathcal{D}^N, \mathcal{D}^M$ and boundary
  extrapolation vectors $\mathcal{P}^L, \mathcal{P}^R$.
* `Papers.arxiv_2209_00713.sbpQ_extrap_eq`,
  `Papers.arxiv_2209_00713.sbpQ_extrap_strong_eq_zero`,
  `Papers.arxiv_2209_00713.sbpQ_extrap_weak_eq_zero`: exact SBP identity for all $M \ge 7$ and
  $\Delta x \ne 0$, together with skew-adjointness of both strong and weak free-surface operators.
* `Papers.arxiv_2209_00713.extrapDiffN_poly_exact_deg2`,
  `Papers.arxiv_2209_00713.extrapDiffM_poly_exact_deg2`,
  `Papers.arxiv_2209_00713.extrapProjL_poly_exact_deg2`,
  `Papers.arxiv_2209_00713.extrapProjR_poly_exact_deg2`,
  `Papers.arxiv_2209_00713.extrapDiffN_poly_exact_interior_deg4`,
  `Papers.arxiv_2209_00713.extrapDiffM_poly_exact_interior_deg4`: global second-order closure
  accuracy and fourth-order interior polynomial exactness.
* `Papers.arxiv_2209_00713.extrap_weak_near_boundary_impulse_eq`,
  `Papers.arxiv_2209_00713.extrap_weak_near_boundary_impulse_ne_zero`,
  `Papers.arxiv_2209_00713.extrap_strong_near_boundary_impulse_eq_zero`: exact nonzero boundary
  stress acceleration `-(540 / 91) * (dx⁻¹)^2` under a unit stress impulse one grid spacing from
  the left boundary in the weak SAT scheme versus identically zero boundary response in the strong
  scheme.

## Source correspondence

* Section 2.1: `\label{SBP_matrices_1D_extrapolating}` ->
  `extrapWeightM`, `extrapWeightN`, `extrapNormM`, `extrapNormN`, `extrapDiffN`, `extrapDiffM`,
  `extrapDiffN_poly_exact_deg2`, `extrapDiffM_poly_exact_deg2`,
  `extrapDiffN_poly_exact_interior_deg4`, `extrapDiffM_poly_exact_interior_deg4`;
  `\label{Q_1D_matrix_weak}` -> `extrapProjL`, `extrapProjR`, `sbpQ_extrap_eq`.
* Section 2.2: near-boundary point-source violation
  of weak SAT imposition -> `extrap_weak_near_boundary_impulse_eq`,
  `extrap_weak_near_boundary_impulse_ne_zero`,
  `extrap_weak_near_boundary_mulVec_single_ne_zero`.
* Section 2.3: `\label{Q_1D_property_strong}` on the
  concrete extrapolating operators -> `sbpQ_extrap_strong_eq_zero`,
  `extrap_strong_near_boundary_impulse_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2209_00713

/-! ### Part 1: Concrete 4th-Order Extrapolating Staggered SBP Operators -/

/-- Diagonal norm weights on the `M`-grid for the 4th-order extrapolating staggered SBP operator. -/
noncomputable def extrapWeightM (M : ℕ) (dx : ℝ) : Fin M → ℝ := fun k ↦ dx *
  if k.1 = 0 ∨ k.1 + 1 = M then 13 / 12 else if k.1 = 1 ∨ k.1 + 2 = M then 7 / 8
  else if k.1 = 2 ∨ k.1 + 3 = M then 25 / 24 else 1

theorem extrapWeightM_def (M : ℕ) (dx : ℝ) : extrapWeightM M dx = fun k ↦ dx *
  if k.1 = 0 ∨ k.1 + 1 = M then 13 / 12 else if k.1 = 1 ∨ k.1 + 2 = M then 7 / 8
  else if k.1 = 2 ∨ k.1 + 3 = M then 25 / 24 else 1 := rfl

theorem extrapWeightM_apply (M : ℕ) (dx : ℝ) (k : Fin M) :
    extrapWeightM M dx k = dx *
      if k.1 = 0 ∨ k.1 + 1 = M then 13 / 12 else if k.1 = 1 ∨ k.1 + 2 = M then 7 / 8
      else if k.1 = 2 ∨ k.1 + 3 = M then 25 / 24 else 1 := rfl

/-- Diagonal norm weights on the `N`-grid for the 4th-order extrapolating staggered SBP operator. -/
noncomputable def extrapWeightN (M : ℕ) (dx : ℝ) : Fin (M + 1) → ℝ := fun i ↦ dx *
  if i.1 = 0 ∨ i.1 = M then 7 / 18 else if i.1 = 1 ∨ i.1 + 1 = M then 9 / 8
  else if i.1 = 2 ∨ i.1 + 2 = M then 1 else if i.1 = 3 ∨ i.1 + 3 = M then 71 / 72 else 1

theorem extrapWeightN_def (M : ℕ) (dx : ℝ) : extrapWeightN M dx = fun i ↦ dx *
  if i.1 = 0 ∨ i.1 = M then 7 / 18 else if i.1 = 1 ∨ i.1 + 1 = M then 9 / 8
  else if i.1 = 2 ∨ i.1 + 2 = M then 1 else if i.1 = 3 ∨ i.1 + 3 = M then 71 / 72 else 1 := rfl

theorem extrapWeightN_apply (M : ℕ) (dx : ℝ) (i : Fin (M + 1)) :
    extrapWeightN M dx i = dx *
      if i.1 = 0 ∨ i.1 = M then 7 / 18 else if i.1 = 1 ∨ i.1 + 1 = M then 9 / 8
      else if i.1 = 2 ∨ i.1 + 2 = M then 1 else if i.1 = 3 ∨ i.1 + 3 = M then 71 / 72 else 1 :=
  rfl

/-- Diagonal norm matrix `A^M` on the `M`-grid for the 4th-order extrapolating SBP operators. -/
noncomputable def extrapNormM (M : ℕ) (dx : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (extrapWeightM M dx)

theorem extrapNormM_def (M : ℕ) (dx : ℝ) :
    extrapNormM M dx = Matrix.diagonal (extrapWeightM M dx) := rfl

/-- Diagonal norm matrix `A^N` on the `N`-grid for the 4th-order extrapolating SBP operators. -/
noncomputable def extrapNormN (M : ℕ) (dx : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.diagonal (extrapWeightN M dx)

theorem extrapNormN_def (M : ℕ) (dx : ℝ) :
    extrapNormN M dx = Matrix.diagonal (extrapWeightN M dx) := rfl

/-- Unscaled left/interior stencil entries of the 4th-order extrapolating `N`-to-`M` difference
operator. -/
noncomputable def extrapStencilN (r c : ℕ) : ℝ :=
  if r = 0 then
    if c = 0 then -(79 / 78) else if c = 1 then 27 / 26
    else if c = 2 then -(1 / 26) else if c = 3 then 1 / 78 else 0
  else if r = 1 then
    if c = 0 then 2 / 21 else if c = 1 then -(9 / 7)
    else if c = 2 then 9 / 7 else if c = 3 then -(2 / 21) else 0
  else if r = 2 then
    if c = 0 then 1 / 75 else if c = 2 then -(27 / 25)
    else if c = 3 then 83 / 75 else if c = 4 then -(1 / 25) else 0
  else
    if c + 1 = r then 1 / 24 else if c = r then -(9 / 8)
    else if c = r + 1 then 9 / 8 else if c = r + 2 then -(1 / 24) else 0

theorem extrapStencilN_def (r c : ℕ) : extrapStencilN r c =
  if r = 0 then
    if c = 0 then -(79 / 78) else if c = 1 then 27 / 26
    else if c = 2 then -(1 / 26) else if c = 3 then 1 / 78 else 0
  else if r = 1 then
    if c = 0 then 2 / 21 else if c = 1 then -(9 / 7)
    else if c = 2 then 9 / 7 else if c = 3 then -(2 / 21) else 0
  else if r = 2 then
    if c = 0 then 1 / 75 else if c = 2 then -(27 / 25)
    else if c = 3 then 83 / 75 else if c = 4 then -(1 / 25) else 0
  else
    if c + 1 = r then 1 / 24 else if c = r then -(9 / 8)
    else if c = r + 1 then 9 / 8 else if c = r + 2 then -(1 / 24) else 0 := rfl

/-- Unscaled left/interior stencil entries of the 4th-order extrapolating `M`-to-`N` difference
operator. -/
noncomputable def extrapStencilM (r c : ℕ) : ℝ :=
  if r = 0 then
    if c = 0 then -2 else if c = 1 then 3 else if c = 2 then -1 else 0
  else if r = 1 then
    if c = 0 then -1 else if c = 1 then 1 else 0
  else if r = 2 then
    if c = 0 then 1 / 24 else if c = 1 then -(9 / 8)
    else if c = 2 then 9 / 8 else if c = 3 then -(1 / 24) else 0
  else if r = 3 then
    if c = 0 then -(1 / 71) else if c = 1 then 6 / 71 else if c = 2 then -(83 / 71)
    else if c = 3 then 81 / 71 else if c = 4 then -(3 / 71) else 0
  else
    if c + 2 = r then 1 / 24 else if c + 1 = r then -(9 / 8)
    else if c = r then 9 / 8 else if c = r + 1 then -(1 / 24) else 0

theorem extrapStencilM_def (r c : ℕ) : extrapStencilM r c =
  if r = 0 then
    if c = 0 then -2 else if c = 1 then 3 else if c = 2 then -1 else 0
  else if r = 1 then
    if c = 0 then -1 else if c = 1 then 1 else 0
  else if r = 2 then
    if c = 0 then 1 / 24 else if c = 1 then -(9 / 8)
    else if c = 2 then 9 / 8 else if c = 3 then -(1 / 24) else 0
  else if r = 3 then
    if c = 0 then -(1 / 71) else if c = 1 then 6 / 71 else if c = 2 then -(83 / 71)
    else if c = 3 then 81 / 71 else if c = 4 then -(3 / 71) else 0
  else
    if c + 2 = r then 1 / 24 else if c + 1 = r then -(9 / 8)
    else if c = r then 9 / 8 else if c = r + 1 then -(1 / 24) else 0 := rfl

/-- Fourth-order extrapolating staggered SBP difference matrix `D^N` (`M × (M + 1)`). -/
noncomputable def extrapDiffN (M : ℕ) (dx : ℝ) : Matrix (Fin M) (Fin (M + 1)) ℝ :=
  Matrix.of fun k j ↦ dx⁻¹ *
    if k.1 < 3 then extrapStencilN k.1 j.1
    else if M ≤ k.1 + 3 then -extrapStencilN (M - 1 - k.1) (M - j.1)
    else extrapStencilN k.1 j.1

theorem extrapDiffN_def (M : ℕ) (dx : ℝ) (k : Fin M) (j : Fin (M + 1)) :
    extrapDiffN M dx k j = dx⁻¹ *
      if k.1 < 3 then extrapStencilN k.1 j.1
      else if M ≤ k.1 + 3 then -extrapStencilN (M - 1 - k.1) (M - j.1)
      else extrapStencilN k.1 j.1 := rfl

/-- Fourth-order extrapolating staggered SBP difference matrix `D^M` (`(M + 1) × M`). -/
noncomputable def extrapDiffM (M : ℕ) (dx : ℝ) : Matrix (Fin (M + 1)) (Fin M) ℝ :=
  Matrix.of fun i k ↦ dx⁻¹ *
    if i.1 < 4 then extrapStencilM i.1 k.1
    else if M ≤ i.1 + 3 then -extrapStencilM (M - i.1) (M - 1 - k.1)
    else extrapStencilM i.1 k.1

theorem extrapDiffM_def (M : ℕ) (dx : ℝ) (i : Fin (M + 1)) (k : Fin M) :
    extrapDiffM M dx i k = dx⁻¹ *
      if i.1 < 4 then extrapStencilM i.1 k.1
      else if M ≤ i.1 + 3 then -extrapStencilM (M - i.1) (M - 1 - k.1)
      else extrapStencilM i.1 k.1 := rfl

/-- Left boundary extrapolation vector `P^L` (`[15/8, -5/4, 3/8, 0, ...]`). -/
noncomputable def extrapProjL (M : ℕ) : Fin M → ℝ := fun k ↦
  if k.1 = 0 then 15 / 8 else if k.1 = 1 then -(5 / 4) else if k.1 = 2 then 3 / 8 else 0

theorem extrapProjL_def (M : ℕ) : extrapProjL M = fun k ↦
  if k.1 = 0 then 15 / 8 else if k.1 = 1 then -(5 / 4) else if k.1 = 2 then 3 / 8 else 0 := rfl

theorem extrapProjL_apply (M : ℕ) (k : Fin M) :
    extrapProjL M k =
      if k.1 = 0 then 15 / 8 else if k.1 = 1 then -(5 / 4) else if k.1 = 2 then 3 / 8 else 0 :=
  rfl

/-- Right boundary extrapolation vector `P^R` (`[..., 0, 3/8, -5/4, 15/8]`). -/
noncomputable def extrapProjR (M : ℕ) : Fin M → ℝ := fun k ↦
  if k.1 + 1 = M then 15 / 8 else if k.1 + 2 = M then -(5 / 4)
  else if k.1 + 3 = M then 3 / 8 else 0

theorem extrapProjR_def (M : ℕ) : extrapProjR M = fun k ↦
  if k.1 + 1 = M then 15 / 8 else if k.1 + 2 = M then -(5 / 4)
  else if k.1 + 3 = M then 3 / 8 else 0 := rfl

theorem extrapProjR_apply (M : ℕ) (k : Fin M) :
    extrapProjR M k =
      if k.1 + 1 = M then 15 / 8 else if k.1 + 2 = M then -(5 / 4)
      else if k.1 + 3 = M then 3 / 8 else 0 := rfl

/-- Strict positivity of `extrapWeightM` whenever `0 < dx`. -/
theorem extrapWeightM_pos {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (k : Fin M) :
    0 < extrapWeightM M dx k := by simp only [extrapWeightM]; split_ifs <;> linarith

theorem extrapWeightM_ne_zero {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (k : Fin M) :
    extrapWeightM M dx k ≠ 0 := by
  simp only [extrapWeightM]; refine mul_ne_zero hdx ?_; split_ifs <;> norm_num

/-- Strict positivity of `extrapWeightN` whenever `0 < dx`. -/
theorem extrapWeightN_pos {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (i : Fin (M + 1)) :
    0 < extrapWeightN M dx i := by simp only [extrapWeightN]; split_ifs <;> linarith

theorem extrapWeightN_ne_zero {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (i : Fin (M + 1)) :
    extrapWeightN M dx i ≠ 0 := by
  simp only [extrapWeightN]; refine mul_ne_zero hdx ?_; split_ifs <;> norm_num

/-! ### Part 2: Mirror Symmetries Under Grid Reversal `Fin.rev` -/

private lemma ite_eq_left_of_true {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_eq_right_of_false {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

@[simp, grind =]
theorem extrapWeightM_rev (M : ℕ) (dx : ℝ) (k : Fin M) :
    extrapWeightM M dx k.rev = extrapWeightM M dx k := by
  have hk := k.isLt
  have hr : (k.rev).1 = M - 1 - k.1 := by rw [Fin.val_rev]; omega
  dsimp only [extrapWeightM]; rw [hr]
  have h1 : (M - 1 - k.1 = 0 ∨ M - 1 - k.1 + 1 = M) ↔ (k.1 = 0 ∨ k.1 + 1 = M) := by omega
  have h2 : (M - 1 - k.1 = 1 ∨ M - 1 - k.1 + 2 = M) ↔ (k.1 = 1 ∨ k.1 + 2 = M) := by omega
  have h3 : (M - 1 - k.1 = 2 ∨ M - 1 - k.1 + 3 = M) ↔ (k.1 = 2 ∨ k.1 + 3 = M) := by omega
  simp only [h1, h2, h3]

@[simp, grind =]
theorem extrapWeightN_rev (M : ℕ) (dx : ℝ) (i : Fin (M + 1)) :
    extrapWeightN M dx i.rev = extrapWeightN M dx i := by
  have hi := i.isLt
  have hr : (i.rev).1 = M - i.1 := by rw [Fin.val_rev]; omega
  dsimp only [extrapWeightN]; rw [hr]
  have h0 : (M - i.1 = 0 ∨ M - i.1 = M) ↔ (i.1 = 0 ∨ i.1 = M) := by omega
  have h1 : (M - i.1 = 1 ∨ M - i.1 + 1 = M) ↔ (i.1 = 1 ∨ i.1 + 1 = M) := by omega
  have h2 : (M - i.1 = 2 ∨ M - i.1 + 2 = M) ↔ (i.1 = 2 ∨ i.1 + 2 = M) := by omega
  have h3 : (M - i.1 = 3 ∨ M - i.1 + 3 = M) ↔ (i.1 = 3 ∨ i.1 + 3 = M) := by omega
  simp only [h0, h1, h2, h3]

theorem extrapProjR_eq_extrapProjL_rev (M : ℕ) (k : Fin M) :
    extrapProjR M k = extrapProjL M k.rev := by
  have hk := k.isLt
  have hr : (k.rev).1 = M - 1 - k.1 := by rw [Fin.val_rev]; omega
  dsimp only [extrapProjR, extrapProjL]; rw [hr]
  have h0 : (M - 1 - k.1 = 0) ↔ (k.1 + 1 = M) := by omega
  have h1 : (M - 1 - k.1 = 1) ↔ (k.1 + 2 = M) := by omega
  have h2 : (M - 1 - k.1 = 2) ↔ (k.1 + 3 = M) := by omega
  simp only [h0, h1, h2]

@[simp, grind =]
theorem extrapProjL_rev (M : ℕ) (k : Fin M) : extrapProjL M k.rev = extrapProjR M k :=
  (extrapProjR_eq_extrapProjL_rev M k).symm

@[simp, grind =]
theorem extrapProjR_rev (M : ℕ) (k : Fin M) : extrapProjR M k.rev = extrapProjL M k := by
  rw [extrapProjR_eq_extrapProjL_rev, Fin.rev_rev]

theorem leftBasisVec_rev (M : ℕ) (i : Fin (M + 1)) :
    leftBasisVec (M + 1) i.rev = rightBasisVec (M + 1) i := by
  have hi := i.isLt
  have hr : (i.rev).1 = M - i.1 := by rw [Fin.val_rev]; omega
  rw [leftBasisVec_apply, rightBasisVec_apply, hr, Nat.add_sub_cancel]
  have h0 : (M - i.1 = 0) ↔ (i.1 = M) := by omega
  simp only [h0]

theorem rightBasisVec_rev (M : ℕ) (i : Fin (M + 1)) :
    rightBasisVec (M + 1) i.rev = leftBasisVec (M + 1) i := by
  rw [← leftBasisVec_rev, Fin.rev_rev]

/-- Negative mirror symmetry of `extrapDiffN` under reversal of both grid indices when `7 ≤ M`. -/
theorem extrapDiffN_rev {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (k : Fin M) (j : Fin (M + 1)) :
    extrapDiffN M dx k.rev j.rev = -extrapDiffN M dx k j := by
  have hk := k.isLt; have hj := j.isLt
  have hkrev : (k.rev).1 = M - 1 - k.1 := by rw [Fin.val_rev]; omega
  have hjrev : (j.rev).1 = M - j.1 := by rw [Fin.val_rev]; omega
  rw [extrapDiffN_def, extrapDiffN_def, hkrev, hjrev]
  rcases lt_or_ge k.1 3 with hk3 | hk3
  · simp only [hk3, show ¬(M - 1 - k.1 < 3) by omega, show M ≤ M - 1 - k.1 + 3 by omega,
      ite_true, ite_false, show M - 1 - (M - 1 - k.1) = k.1 by omega,
      show M - (M - j.1) = j.1 by omega]
    ring
  · rcases le_or_gt M (k.1 + 3) with hkM | hkM
    · simp only [show ¬(k.1 < 3) by omega, hkM, show M - 1 - k.1 < 3 by omega,
        ite_true, ite_false]
      ring
    · simp only [show ¬(k.1 < 3) by omega, show ¬(M ≤ k.1 + 3) by omega,
        show ¬(M - 1 - k.1 < 3) by omega, show ¬(M ≤ M - 1 - k.1 + 3) by omega, ite_false,
        extrapStencilN, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, show k.1 ≠ 2 by omega,
        show M - 1 - k.1 ≠ 0 by omega, show M - 1 - k.1 ≠ 1 by omega,
        show M - 1 - k.1 ≠ 2 by omega]
      split_ifs <;> first | omega | ring

/-- Negative mirror symmetry of `extrapDiffM` under reversal of both grid indices when `7 ≤ M`. -/
theorem extrapDiffM_rev {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (i : Fin (M + 1)) (k : Fin M) :
    extrapDiffM M dx i.rev k.rev = -extrapDiffM M dx i k := by
  have hi := i.isLt; have hk := k.isLt
  have hirev : (i.rev).1 = M - i.1 := by rw [Fin.val_rev]; omega
  have hkrev : (k.rev).1 = M - 1 - k.1 := by rw [Fin.val_rev]; omega
  rw [extrapDiffM_def, extrapDiffM_def, hirev, hkrev]
  rcases lt_or_ge i.1 4 with hi4 | hi4
  · simp only [hi4, show ¬(M - i.1 < 4) by omega, show M ≤ M - i.1 + 3 by omega,
      ite_true, ite_false, show M - (M - i.1) = i.1 by omega,
      show M - 1 - (M - 1 - k.1) = k.1 by omega]
    ring
  · rcases le_or_gt M (i.1 + 3) with hiM | hiM
    · simp only [show ¬(i.1 < 4) by omega, hiM, show M - i.1 < 4 by omega,
        ite_true, ite_false]
      ring
    · simp only [show ¬(i.1 < 4) by omega, show ¬(M ≤ i.1 + 3) by omega,
        show ¬(M - i.1 < 4) by omega, show ¬(M ≤ M - i.1 + 3) by omega, ite_false,
        extrapStencilM, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega,
        show i.1 ≠ 3 by omega, show M - i.1 ≠ 0 by omega, show M - i.1 ≠ 1 by omega,
        show M - i.1 ≠ 2 by omega, show M - i.1 ≠ 3 by omega]
      split_ifs <;> first | omega | ring

/-! ### Part 3: Exact SBP Residual Identity for the 4th-Order Extrapolating Operators -/

private lemma extrapStencilM_zero_right {i k M : ℕ} (hM : 7 ≤ M) (hiM : i + 4 ≤ M)
    (hkM : M ≤ k + 3) (hne : ¬(i + 4 = M ∧ M = k + 3)) :
    extrapStencilM i k = 0 := by
  have hk3 : 4 ≤ k := by omega
  have hik2 : i + 2 ≤ k := by omega
  dsimp only [extrapStencilM]
  rcases eq_or_ne i 0 with h0 | h0
  · subst h0
    rw [ite_eq_left_of_true rfl, ite_eq_right_of_false (by omega),
      ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega)]
  · rcases eq_or_ne i 1 with h1 | h1
    · subst h1
      rw [ite_eq_right_of_false h0, ite_eq_left_of_true rfl,
        ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega)]
    · rcases eq_or_ne i 2 with h2 | h2
      · subst h2
        rw [ite_eq_right_of_false h0, ite_eq_right_of_false h1, ite_eq_left_of_true rfl,
          ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
          ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega)]
      · rcases eq_or_ne i 3 with h3 | h3
        · subst h3
          have hk5 : 5 ≤ k := by omega
          rw [ite_eq_right_of_false h0, ite_eq_right_of_false h1,
            ite_eq_right_of_false h2, ite_eq_left_of_true rfl,
            ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega)]
        · rw [ite_eq_right_of_false h0, ite_eq_right_of_false h1,
            ite_eq_right_of_false h2, ite_eq_right_of_false h3,
            ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega)]

private lemma extrapStencilN_rev_zero_left {i k M : ℕ} (hiM : i + 4 ≤ M) (hkM : M ≤ k + 3)
    (hk : k < M) (hne : ¬(i + 4 = M ∧ M = k + 3)) :
    extrapStencilN (M - 1 - k) (M - i) = 0 := by
  have hmi : 4 ≤ M - i := by omega
  have hr : M - 1 - k < 3 := by omega
  interval_cases hrow : M - 1 - k
  · dsimp only [extrapStencilN]
    rw [ite_eq_left_of_true rfl, ite_eq_right_of_false (by omega),
      ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
      ite_eq_right_of_false (by omega)]
  · dsimp only [extrapStencilN]
    rw [ite_eq_right_of_false (by omega), ite_eq_left_of_true rfl,
      ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
      ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega)]
  · have hmi5 : 5 ≤ M - i := by omega
    dsimp only [extrapStencilN]
    rw [ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
      ite_eq_left_of_true rfl, ite_eq_right_of_false (by omega),
      ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
      ite_eq_right_of_false (by omega)]

private noncomputable def extrapLeftWeightN (i : ℕ) : ℝ :=
  if i = 0 then 7 / 18 else if i = 1 then 9 / 8 else if i = 2 then 1
  else if i = 3 then 71 / 72 else 1

private noncomputable def extrapLeftWeightM (k : ℕ) : ℝ :=
  if k = 0 then 13 / 12 else if k = 1 then 7 / 8 else if k = 2 then 25 / 24 else 1

private noncomputable def extrapLeftProj (k : ℕ) : ℝ :=
  if k = 0 then 15 / 8 else if k = 1 then -(5 / 4) else if k = 2 then 3 / 8 else 0

private lemma extrap_left_Q_stencil_eq (i k : ℕ) :
    extrapLeftWeightN i * extrapStencilM i k + extrapLeftWeightM k * extrapStencilN k i =
      -((if i = 0 then (1 : ℝ) else 0) * extrapLeftProj k) := by
  rcases lt_or_ge i 4 with hi4 | hi4
  · rcases lt_or_ge k 6 with hk6 | hk6
    · interval_cases hival : i <;> interval_cases hkval : k <;>
        (dsimp only [extrapLeftWeightN, extrapLeftWeightM, extrapLeftProj,
          extrapStencilM, extrapStencilN]; norm_num)
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk2 : k ≠ 2 := by omega
      have hM0 : extrapStencilM i k = 0 := by
        interval_cases hival : i
        · dsimp only [extrapStencilM]
          rw [ite_eq_left_of_true rfl, ite_eq_right_of_false hk0,
            ite_eq_right_of_false hk1, ite_eq_right_of_false hk2]
        · dsimp only [extrapStencilM]
          rw [ite_eq_right_of_false (by omega), ite_eq_left_of_true rfl,
            ite_eq_right_of_false hk0, ite_eq_right_of_false hk1]
        · dsimp only [extrapStencilM]
          rw [ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_left_of_true rfl, ite_eq_right_of_false hk0, ite_eq_right_of_false hk1,
            ite_eq_right_of_false hk2, ite_eq_right_of_false (by omega)]
        · dsimp only [extrapStencilM]
          rw [ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega), ite_eq_left_of_true rfl,
            ite_eq_right_of_false hk0, ite_eq_right_of_false hk1,
            ite_eq_right_of_false hk2, ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega)]
      have hN0 : extrapStencilN k i = 0 := by
        dsimp only [extrapStencilN]
        rw [ite_eq_right_of_false hk0, ite_eq_right_of_false hk1, ite_eq_right_of_false hk2,
          ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
          ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega)]
      have hP0 : extrapLeftProj k = 0 := by
        dsimp only [extrapLeftProj]
        rw [ite_eq_right_of_false hk0, ite_eq_right_of_false hk1, ite_eq_right_of_false hk2]
      rw [hM0, hN0, hP0]; ring
  · have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ 1 := by omega
    have hi2 : i ≠ 2 := by omega
    have hi3 : i ≠ 3 := by omega
    have hwN : extrapLeftWeightN i = 1 := by
      dsimp only [extrapLeftWeightN]
      rw [ite_eq_right_of_false hi0, ite_eq_right_of_false hi1,
        ite_eq_right_of_false hi2, ite_eq_right_of_false hi3]
    rw [hwN, one_mul, ite_eq_right_of_false hi0, zero_mul, neg_zero]
    rcases lt_or_ge k 3 with hk3 | hk3
    · rcases lt_or_ge i 6 with hi6 | hi6
      · interval_cases hkval : k <;> interval_cases hival : i <;>
          (dsimp only [extrapLeftWeightM, extrapStencilM, extrapStencilN]; norm_num)
      · have hM0 : extrapStencilM i k = 0 := by
          dsimp only [extrapStencilM]
          rw [ite_eq_right_of_false hi0, ite_eq_right_of_false hi1,
            ite_eq_right_of_false hi2, ite_eq_right_of_false hi3,
            ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega)]
        have hN0 : extrapStencilN k i = 0 := by
          interval_cases hkval : k
          · dsimp only [extrapStencilN]
            rw [ite_eq_left_of_true rfl, ite_eq_right_of_false hi0,
              ite_eq_right_of_false hi1, ite_eq_right_of_false hi2,
              ite_eq_right_of_false hi3]
          · dsimp only [extrapStencilN]
            rw [ite_eq_right_of_false (by omega), ite_eq_left_of_true rfl,
              ite_eq_right_of_false hi0, ite_eq_right_of_false hi1,
              ite_eq_right_of_false hi2, ite_eq_right_of_false hi3]
          · dsimp only [extrapStencilN]
            rw [ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
              ite_eq_left_of_true rfl, ite_eq_right_of_false hi0,
              ite_eq_right_of_false hi2, ite_eq_right_of_false hi3,
              ite_eq_right_of_false (by omega)]
        rw [hM0, hN0]; ring
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk2 : k ≠ 2 := by omega
      have hwM : extrapLeftWeightM k = 1 := by
        dsimp only [extrapLeftWeightM]
        rw [ite_eq_right_of_false hk0, ite_eq_right_of_false hk1, ite_eq_right_of_false hk2]
      rw [hwM, one_mul]
      dsimp only [extrapStencilM, extrapStencilN]
      rw [ite_eq_right_of_false hi0, ite_eq_right_of_false hi1,
        ite_eq_right_of_false hi2, ite_eq_right_of_false hi3,
        ite_eq_right_of_false hk0, ite_eq_right_of_false hk1, ite_eq_right_of_false hk2]
      rcases eq_or_ne (k + 2) i with ha | ha
      · rw [ite_eq_left_of_true ha, ite_eq_right_of_false (by omega),
          ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
          ite_eq_left_of_true (show i = k + 2 by omega)]; ring
      · rw [ite_eq_right_of_false ha]
        rcases eq_or_ne (k + 1) i with hb | hb
        · rw [ite_eq_left_of_true hb, ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega),
            ite_eq_left_of_true (show i = k + 1 by omega)]; ring
        · rw [ite_eq_right_of_false hb]
          rcases eq_or_ne k i with hc | hc
          · rw [ite_eq_left_of_true hc, ite_eq_right_of_false (by omega),
              ite_eq_left_of_true (show i = k by omega)]; ring
          · rw [ite_eq_right_of_false hc]
            rcases eq_or_ne k (i + 1) with hd | hd
            · rw [ite_eq_left_of_true hd, ite_eq_left_of_true (show i + 1 = k by omega)]; ring
            · rw [ite_eq_right_of_false hd, ite_eq_right_of_false (by omega),
                ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
                ite_eq_right_of_false (by omega), add_zero]

private lemma sbpQ_extrap_apply_left_and_int {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    {i : Fin (M + 1)} (hiM : i.1 + 4 ≤ M) (k : Fin M) :
    sbpQ (extrapNormM M dx) (extrapNormN M dx) (extrapDiffN M dx) (extrapDiffM M dx) i k =
      (-vecOuter (leftBasisVec (M + 1)) (extrapProjL M) +
        vecOuter (rightBasisVec (M + 1)) (extrapProjR M)) i k := by
  have hk := k.isLt
  have hcancel : ∀ a b c d : ℝ, (dx * a) * (dx⁻¹ * b) + (dx * c) * (dx⁻¹ * d) = a * b + c * d :=
    fun a b c d ↦ by field_simp [hdx]
  rw [extrapNormM_def, extrapNormN_def, sbpQ_diagonal_apply, extrapWeightN_def, extrapDiffM_def,
    extrapWeightM_def, extrapDiffN_def]
  dsimp only; rw [hcancel]
  simp only [Matrix.add_apply, Matrix.neg_apply, vecOuter_apply, leftBasisVec_apply,
    rightBasisVec_apply, Nat.add_sub_cancel, show i.1 ≠ M by omega, ite_false, zero_mul, add_zero]
  rcases le_or_gt M (k.1 + 3) with hkM | hkM
  · by_cases heq : i.1 + 4 = M ∧ M = k.1 + 3
    · obtain ⟨hi_eq, hk_eq⟩ := heq
      have hP_term : extrapProjL M k = 0 := by
        dsimp only [extrapProjL]
        rw [ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
          ite_eq_right_of_false (by omega)]
      have hi0 : i.1 ≠ 0 := by omega
      have hN_term : (if k.1 < 3 then extrapStencilN k.1 i.1
          else if M ≤ k.1 + 3 then -extrapStencilN (M - 1 - k.1) (M - i.1)
          else extrapStencilN k.1 i.1) = 1 / 25 := by
        rw [ite_eq_right_of_false (by omega), ite_eq_left_of_true hkM,
          show M - 1 - k.1 = 2 by omega, show M - i.1 = 4 by omega]
        norm_num [extrapStencilN]
      have hwM : (if k.1 = 0 ∨ k.1 + 1 = M then (13 / 12 : ℝ)
          else if k.1 = 1 ∨ k.1 + 2 = M then 7 / 8
          else if k.1 = 2 ∨ k.1 + 3 = M then 25 / 24 else 1) = 25 / 24 := by
        rw [ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
          ite_eq_left_of_true (by omega)]
      rw [hP_term, ite_eq_right_of_false hi0, zero_mul, neg_zero, hN_term, hwM,
        ite_eq_right_of_false (show ¬(M ≤ i.1 + 3) by omega), ite_self]
      by_cases hM7 : M = 7
      · subst hM7
        have hi3 : i.1 = 3 := by omega
        have hk4 : k.1 = 4 := by omega
        rw [hi3, hk4]; norm_num [extrapStencilM]
      · have hM8 : 8 ≤ M := by omega
        have hM_val : extrapStencilM i.1 k.1 = -(1 / 24) := by
          dsimp only [extrapStencilM]
          rw [ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
            ite_eq_right_of_false (by omega), ite_eq_left_of_true (by omega)]
        simp only [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 + 1 ≠ M by omega,
          show i.1 ≠ 2 by omega, show i.1 + 2 ≠ M by omega, show i.1 ≠ 3 by omega,
          show i.1 + 3 ≠ M by omega, or_self, ite_false, hM_val]
        norm_num
    · have hM_term : (if i.1 < 4 then extrapStencilM i.1 k.1
          else if M ≤ i.1 + 3 then -extrapStencilM (M - i.1) (M - 1 - k.1)
          else extrapStencilM i.1 k.1) = 0 := by
        rw [ite_eq_right_of_false (show ¬(M ≤ i.1 + 3) by omega), ite_self]
        exact extrapStencilM_zero_right hM hiM hkM heq
      have hN_term : (if k.1 < 3 then extrapStencilN k.1 i.1
          else if M ≤ k.1 + 3 then -extrapStencilN (M - 1 - k.1) (M - i.1)
          else extrapStencilN k.1 i.1) = 0 := by
        rw [ite_eq_right_of_false (by omega), ite_eq_left_of_true hkM,
          extrapStencilN_rev_zero_left hiM hkM hk heq, neg_zero]
      have hP_term : extrapProjL M k = 0 := by
        dsimp only [extrapProjL]
        rw [ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega),
          ite_eq_right_of_false (by omega)]
      rw [hM_term, hN_term, hP_term]; simp
  · have hM1 : k.1 + 1 ≠ M := by omega
    have hM2 : k.1 + 2 ≠ M := by omega
    have hM3 : k.1 + 3 ≠ M := by omega
    have hI1 : i.1 + 1 ≠ M := by omega
    have hI2 : i.1 + 2 ≠ M := by omega
    have hI3 : i.1 + 3 ≠ M := by omega
    simp only [hM1, hM2, hM3, hI1, hI2, hI3, or_false,
      ite_eq_right_of_false (show ¬(M ≤ k.1 + 3) by omega),
      ite_eq_right_of_false (show ¬(M ≤ i.1 + 3) by omega), ite_self]
    exact extrap_left_Q_stencil_eq i.1 k.1

/-- Exact summation-by-parts residual decomposition `Q = -e^L (P^L)ᵀ + e^R (P^R)ᵀ` for the
concrete 4th-order extrapolating staggered SBP operators for all `M ≥ 7` and `dx ≠ 0`. -/
theorem sbpQ_extrap_eq {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0) :
    sbpQ (extrapNormM M dx) (extrapNormN M dx) (extrapDiffN M dx) (extrapDiffM M dx) =
      -vecOuter (leftBasisVec (M + 1)) (extrapProjL M) +
        vecOuter (rightBasisVec (M + 1)) (extrapProjR M) := by
  ext i k
  rcases le_or_gt (i.1 + 4) M with hiM | hiM
  · exact sbpQ_extrap_apply_left_and_int hM hdx hiM k
  · have hi := i.isLt
    have hirev : (i.rev).1 + 4 ≤ M := by rw [Fin.val_rev]; omega
    have hrev := sbpQ_extrap_apply_left_and_int hM hdx hirev k.rev
    have hL : sbpQ (extrapNormM M dx) (extrapNormN M dx)
        (extrapDiffN M dx) (extrapDiffM M dx) i.rev k.rev =
        -sbpQ (extrapNormM M dx) (extrapNormN M dx)
          (extrapDiffN M dx) (extrapDiffM M dx) i k := by
      simp only [extrapNormM_def, extrapNormN_def, sbpQ_diagonal_apply, extrapWeightN_rev,
        extrapWeightM_rev, extrapDiffM_rev hM, extrapDiffN_rev hM]; ring
    have hR : (-vecOuter (leftBasisVec (M + 1)) (extrapProjL M) +
        vecOuter (rightBasisVec (M + 1)) (extrapProjR M)) i.rev k.rev =
        -(-vecOuter (leftBasisVec (M + 1)) (extrapProjL M) +
          vecOuter (rightBasisVec (M + 1)) (extrapProjR M)) i k := by
      simp only [Matrix.add_apply, Matrix.neg_apply, vecOuter_apply, leftBasisVec_rev,
        rightBasisVec_rev, extrapProjL_rev, extrapProjR_rev]; ring
    linarith

/-- Strong boundary modification of the 4th-order extrapolating SBP operators gives `Q = 0`. -/
theorem sbpQ_extrap_strong_eq_zero {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0) :
    sbpQ (extrapNormM M dx) (extrapNormN M dx)
      (zeroBoundaryCols (extrapDiffN M dx)) (zeroBoundaryRows (extrapDiffM M dx)) = 0 := by
  rw [extrapNormM_def, extrapNormN_def]
  exact sbpQ_strong_eq_zero_of_boundary_form (extrapWeightM M dx) (extrapWeightN M dx)
    (extrapDiffN M dx) (extrapDiffM M dx) (sbpQ_extrap_eq hM hdx)

/-- Weak SAT modification of the 4th-order extrapolating SBP operators gives `Q = 0`. -/
theorem sbpQ_extrap_weak_eq_zero {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0) :
    sbpQ (extrapNormM M dx) (extrapNormN M dx)
      (weakDiffN (extrapWeightM M dx) (extrapDiffN M dx) (extrapProjL M) (extrapProjR M))
      (extrapDiffM M dx) = 0 := by
  rw [extrapNormM_def, extrapNormN_def]
  exact sbpQ_weakDiffN_eq_zero (extrapWeightM_ne_zero hdx) (extrapWeightN M dx)
    (extrapDiffN M dx) (extrapDiffM M dx) (sbpQ_extrap_eq hM hdx)

/-! ### Part 4: Row Stencil Evaluation and Polynomial Exactness -/

private lemma sum_ite_val_eq {N : ℕ} (c : ℕ) (hc : c < N) (a : ℝ) (u : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 = c then a else 0) * u j) = a * u ⟨c, hc⟩ := by
  rw [Fintype.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro j hj; simp [show j.1 ≠ c from fun h ↦ hj (Fin.ext h)]

private lemma sum_fin_support5 {N : ℕ} (w u : Fin N → ℝ) {c0 c1 c2 c3 c4 : ℕ}
    (h0 : c0 < N) (h1 : c1 < N) (h2 : c2 < N) (h3 : c3 < N) (h4 : c4 < N)
    (hd : c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c0 ≠ c4 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧
      c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4)
    (hz : ∀ j : Fin N, j.1 ≠ c0 → j.1 ≠ c1 → j.1 ≠ c2 → j.1 ≠ c3 → j.1 ≠ c4 → w j = 0) :
    dotProduct w u = w ⟨c0, h0⟩ * u ⟨c0, h0⟩ + w ⟨c1, h1⟩ * u ⟨c1, h1⟩ +
      w ⟨c2, h2⟩ * u ⟨c2, h2⟩ + w ⟨c3, h3⟩ * u ⟨c3, h3⟩ + w ⟨c4, h4⟩ * u ⟨c4, h4⟩ := by
  have hsplit : ∀ j : Fin N, w j * u j =
      (if j.1 = c0 then w ⟨c0, h0⟩ else 0) * u j + (if j.1 = c1 then w ⟨c1, h1⟩ else 0) * u j +
      (if j.1 = c2 then w ⟨c2, h2⟩ else 0) * u j + (if j.1 = c3 then w ⟨c3, h3⟩ else 0) * u j +
      (if j.1 = c4 then w ⟨c4, h4⟩ else 0) * u j := by
    intro j
    rcases eq_or_ne j.1 c0 with r0 | r0
    · have hj : j = ⟨c0, h0⟩ := Fin.ext r0
      subst hj; simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1]
    · rcases eq_or_ne j.1 c1 with r1 | r1
      · have hj : j = ⟨c1, h1⟩ := Fin.ext r1
        subst hj; simp [r0, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1]
      · rcases eq_or_ne j.1 c2 with r2 | r2
        · have hj : j = ⟨c2, h2⟩ := Fin.ext r2
          subst hj; simp [r0, r1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1]
        · rcases eq_or_ne j.1 c3 with r3 | r3
          · have hj : j = ⟨c3, h3⟩ := Fin.ext r3
            subst hj; simp [r0, r1, r2, hd.2.2.2.2.2.2.2.2.2]
          · rcases eq_or_ne j.1 c4 with r4 | r4
            · have hj : j = ⟨c4, h4⟩ := Fin.ext r4
              subst hj; simp [r0, r1, r2, r3]
            · simp [r0, r1, r2, r3, r4, hz j r0 r1 r2 r3 r4]
  calc dotProduct w u = ∑ j : Fin N, w j * u j := rfl
    _ = ∑ j : Fin N, ((((if j.1 = c0 then w ⟨c0, h0⟩ else 0) * u j +
          (if j.1 = c1 then w ⟨c1, h1⟩ else 0) * u j) +
          (if j.1 = c2 then w ⟨c2, h2⟩ else 0) * u j) +
          (if j.1 = c3 then w ⟨c3, h3⟩ else 0) * u j +
          (if j.1 = c4 then w ⟨c4, h4⟩ else 0) * u j) := Finset.sum_congr rfl fun j _ ↦ hsplit j
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, sum_ite_val_eq c0 h0, sum_ite_val_eq c1 h1,
        sum_ite_val_eq c2 h2, sum_ite_val_eq c3 h3, sum_ite_val_eq c4 h4]

/-- Explicit 5-node evaluation of `extrapDiffN` on the left closure rows `k.1 < 3`. -/
theorem extrapDiffN_mulVec_left5 {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (u : Fin (M + 1) → ℝ)
    {k : Fin M} (hk3 : k.1 < 3) :
    (extrapDiffN M dx).mulVec u k = dx⁻¹ * (
      extrapStencilN k.1 0 * u ⟨0, by omega⟩ + extrapStencilN k.1 1 * u ⟨1, by omega⟩ +
      extrapStencilN k.1 2 * u ⟨2, by omega⟩ + extrapStencilN k.1 3 * u ⟨3, by omega⟩ +
      extrapStencilN k.1 4 * u ⟨4, by omega⟩) := by
  have hrow : ∀ j : Fin (M + 1), extrapDiffN M dx k j = dx⁻¹ * extrapStencilN k.1 j.1 := by
    intro j; simp only [extrapDiffN_def, hk3, ite_true]
  rw [Matrix.mulVec, sum_fin_support5 (extrapDiffN M dx k) u (c0 := 0) (c1 := 1) (c2 := 2)
    (c3 := 3) (c4 := 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · simp only [hrow]; ring
  · intro j h0 h1 h2 h3 h4; rw [hrow]; dsimp only [extrapStencilN]
    split_ifs <;> first | omega | ring

/-- Explicit 5-node evaluation of `extrapDiffM` on the left closure rows `i.1 < 4`. -/
theorem extrapDiffM_mulVec_left5 {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (v : Fin M → ℝ)
    {i : Fin (M + 1)} (hi4 : i.1 < 4) :
    (extrapDiffM M dx).mulVec v i = dx⁻¹ * (
      extrapStencilM i.1 0 * v ⟨0, by omega⟩ + extrapStencilM i.1 1 * v ⟨1, by omega⟩ +
      extrapStencilM i.1 2 * v ⟨2, by omega⟩ + extrapStencilM i.1 3 * v ⟨3, by omega⟩ +
      extrapStencilM i.1 4 * v ⟨4, by omega⟩) := by
  have hrow : ∀ k : Fin M, extrapDiffM M dx i k = dx⁻¹ * extrapStencilM i.1 k.1 := by
    intro k; simp only [extrapDiffM_def, hi4, ite_true]
  rw [Matrix.mulVec, sum_fin_support5 (extrapDiffM M dx i) v (c0 := 0) (c1 := 1) (c2 := 2)
    (c3 := 3) (c4 := 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · simp only [hrow]; ring
  · intro k h0 h1 h2 h3 h4; rw [hrow]; dsimp only [extrapStencilM]
    split_ifs <;> first | omega | ring

/-- Explicit evaluation of row `0` of `extrapDiffM`. -/
theorem extrapDiffM_mulVec_row0 {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (v : Fin M → ℝ)
    {i : Fin (M + 1)} (hi0 : i.1 = 0) :
    (extrapDiffM M dx).mulVec v i = dx⁻¹ *
      (-2 * v ⟨0, by omega⟩ + 3 * v ⟨1, by omega⟩ - v ⟨2, by omega⟩) := by
  rw [extrapDiffM_mulVec_left5 hM dx v (by omega), hi0]
  have hs0 : extrapStencilM 0 0 = -2 := by simp [extrapStencilM]
  have hs1 : extrapStencilM 0 1 = 3 := by simp [extrapStencilM]
  have hs2 : extrapStencilM 0 2 = -1 := by simp [extrapStencilM]
  have hs3 : extrapStencilM 0 3 = 0 := by simp [extrapStencilM]
  have hs4 : extrapStencilM 0 4 = 0 := by simp [extrapStencilM]
  rw [hs0, hs1, hs2, hs3, hs4]; ring

/-- Explicit 4-point evaluation of `extrapDiffN` on interior rows `3 ≤ k.1` and `k.1 + 4 ≤ M`. -/
theorem extrapDiffN_mulVec_interior {M : ℕ} (dx : ℝ) (u : Fin (M + 1) → ℝ)
    {k : Fin M} (hkL : 3 ≤ k.1) (hkR : k.1 + 4 ≤ M) :
    (extrapDiffN M dx).mulVec u k = dx⁻¹ *
      ((1 / 24 : ℝ) * u ⟨k.1 - 1, by omega⟩ - (9 / 8 : ℝ) * u ⟨k.1, by omega⟩ +
        (9 / 8 : ℝ) * u ⟨k.1 + 1, by omega⟩ - (1 / 24 : ℝ) * u ⟨k.1 + 2, by omega⟩) := by
  have hrow : ∀ j : Fin (M + 1), extrapDiffN M dx k j = dx⁻¹ *
      if j.1 + 1 = k.1 then 1 / 24 else if j.1 = k.1 then -(9 / 8)
      else if j.1 = k.1 + 1 then 9 / 8 else if j.1 = k.1 + 2 then -(1 / 24) else 0 := by
    intro j
    simp only [extrapDiffN_def, show ¬(k.1 < 3) by omega, show ¬(M ≤ k.1 + 3) by omega, ite_false,
      extrapStencilN, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, show k.1 ≠ 2 by omega]
  rw [Matrix.mulVec, sum_fin_support5 (extrapDiffN M dx k) u (c0 := k.1 - 1) (c1 := k.1)
    (c2 := k.1 + 1) (c3 := k.1 + 2) (c4 := k.1 + 3) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  · simp only [hrow]; split_ifs <;> first | omega | ring
  · intro j h0 h1 h2 h3 _; rw [hrow]; split_ifs <;> first | omega | ring

/-- Explicit 4-point evaluation of `extrapDiffM` on interior rows `4 ≤ i.1` and `i.1 + 4 ≤ M`. -/
theorem extrapDiffM_mulVec_interior {M : ℕ} (dx : ℝ) (v : Fin M → ℝ)
    {i : Fin (M + 1)} (hiL : 4 ≤ i.1) (hiR : i.1 + 4 ≤ M) :
    (extrapDiffM M dx).mulVec v i = dx⁻¹ *
      ((1 / 24 : ℝ) * v ⟨i.1 - 2, by omega⟩ - (9 / 8 : ℝ) * v ⟨i.1 - 1, by omega⟩ +
        (9 / 8 : ℝ) * v ⟨i.1, by omega⟩ - (1 / 24 : ℝ) * v ⟨i.1 + 1, by omega⟩) := by
  have hrow : ∀ k : Fin M, extrapDiffM M dx i k = dx⁻¹ *
      if k.1 + 2 = i.1 then 1 / 24 else if k.1 + 1 = i.1 then -(9 / 8)
      else if k.1 = i.1 then 9 / 8 else if k.1 = i.1 + 1 then -(1 / 24) else 0 := by
    intro k
    simp only [extrapDiffM_def, show ¬(i.1 < 4) by omega, show ¬(M ≤ i.1 + 3) by omega, ite_false,
      extrapStencilM, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega,
      show i.1 ≠ 3 by omega]
  rw [Matrix.mulVec, sum_fin_support5 (extrapDiffM M dx i) v (c0 := i.1 - 2) (c1 := i.1 - 1)
    (c2 := i.1) (c3 := i.1 + 1) (c4 := i.1 + 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  · simp only [hrow]; split_ifs <;> first | omega | ring
  · intro k h0 h1 h2 h3 _; rw [hrow]; split_ifs <;> first | omega | ring

/-- Reversal equivariance of `extrapDiffM.mulVec`: evaluating at `i.rev` negates the action on
`v ∘ Fin.rev`. -/
theorem extrapDiffM_mulVec_rev {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (v : Fin M → ℝ) (i : Fin (M + 1)) :
    (extrapDiffM M dx).mulVec v i.rev = -((extrapDiffM M dx).mulVec (fun k ↦ v k.rev) i) := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin M ↦ extrapDiffM M dx i.rev k * v k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change extrapDiffM M dx i.rev k.rev * v k.rev = -(extrapDiffM M dx i k * v k.rev)
  rw [extrapDiffM_rev hM dx i k]; ring

/-- Explicit 3-node evaluation of `dotProduct (extrapProjL M) v`. -/
theorem dotProduct_extrapProjL {M : ℕ} (hM : 7 ≤ M) (v : Fin M → ℝ) :
    dotProduct (extrapProjL M) v =
      (15 / 8 : ℝ) * v ⟨0, by omega⟩ - (5 / 4 : ℝ) * v ⟨1, by omega⟩ +
        (3 / 8 : ℝ) * v ⟨2, by omega⟩ := by
  rw [sum_fin_support5 (extrapProjL M) v (c0 := 0) (c1 := 1) (c2 := 2) (c3 := 3) (c4 := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · have hp0 : extrapProjL M ⟨0, by omega⟩ = 15 / 8 := by simp [extrapProjL]
    have hp1 : extrapProjL M ⟨1, by omega⟩ = -(5 / 4) := by simp [extrapProjL]
    have hp2 : extrapProjL M ⟨2, by omega⟩ = 3 / 8 := by simp [extrapProjL]
    have hp3 : extrapProjL M ⟨3, by omega⟩ = 0 := by simp [extrapProjL]
    have hp4 : extrapProjL M ⟨4, by omega⟩ = 0 := by simp [extrapProjL]
    rw [hp0, hp1, hp2, hp3, hp4]; ring
  · intro k h0 h1 h2 _ _; simp only [extrapProjL, h0, h1, h2, ite_false]

private lemma poly_eval_deg2 {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) (x : ℝ) :
    p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 ∧
      p.derivative.eval x = p.coeff 1 + 2 * p.coeff 2 * x := by
  have hsum := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)
  have hsum' : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simpa [pow_zero, pow_one, mul_one, add_assoc] using hsum
  refine ⟨by conv_lhs => rw [hsum']; simp, ?_⟩
  conv_lhs => rw [hsum']
  simp [Polynomial.derivative_add]; ring

private lemma poly_eval_deg4 {p : Polynomial ℝ} (hp : p.natDegree ≤ 4) (x : ℝ) :
    p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 +
        p.coeff 3 * x ^ 3 + p.coeff 4 * x ^ 4 ∧
      p.derivative.eval x = p.coeff 1 + 2 * p.coeff 2 * x +
        3 * p.coeff 3 * x ^ 2 + 4 * p.coeff 4 * x ^ 3 := by
  have hsum := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)
  have hsum' : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (p.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (p.coeff 4) * Polynomial.X ^ 4 := by
    iterate 4 rw [Finset.sum_range_succ] at hsum
    rw [Finset.sum_range_one] at hsum
    simpa [pow_zero, pow_one, mul_one, add_assoc] using hsum
  refine ⟨by conv_lhs => rw [hsum']; simp, ?_⟩
  conv_lhs => rw [hsum']
  simp [Polynomial.derivative_add]; ring

private lemma extrapDiffN_quad_left_and_int {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (c₀ c₁ c₂ xL : ℝ) {k : Fin M} (hkM : k.1 + 4 ≤ M) :
    (extrapDiffN M dx).mulVec (fun j : Fin (M + 1) ↦
        c₀ + c₁ * (xL + (j.1 : ℝ) * dx) + c₂ * (xL + (j.1 : ℝ) * dx) ^ 2) k =
      c₁ + 2 * c₂ * (xL + ((k.1 : ℝ) + 1 / 2) * dx) := by
  rcases Nat.lt_or_ge k.1 3 with hk3 | hk3
  · rw [extrapDiffN_mulVec_left5 hM dx _ hk3]
    interval_cases hkval : k.1 <;>
      (dsimp only [extrapStencilN]; norm_num; field_simp [hdx]; ring)
  · rw [extrapDiffN_mulVec_interior dx _ hk3 hkM]
    have hsub : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k.1 by omega), Nat.cast_one]
    simp only [hsub, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; field_simp [hdx]; ring

private lemma extrapDiffM_quad_left_and_int {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (c₀ c₁ c₂ xL : ℝ) {i : Fin (M + 1)} (hiM : i.1 + 4 ≤ M) :
    (extrapDiffM M dx).mulVec (fun k : Fin M ↦
        c₀ + c₁ * (xL + ((k.1 : ℝ) + 1 / 2) * dx) +
          c₂ * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 2) i =
      c₁ + 2 * c₂ * (xL + (i.1 : ℝ) * dx) := by
  rcases Nat.lt_or_ge i.1 4 with hi4 | hi4
  · rw [extrapDiffM_mulVec_left5 hM dx _ hi4]
    interval_cases hival : i.1 <;>
      (dsimp only [extrapStencilM]; norm_num; field_simp [hdx]; ring)
  · rw [extrapDiffM_mulVec_interior dx _ hi4 hiM]
    have hsub2 : ((i.1 - 2 : ℕ) : ℝ) = (i.1 : ℝ) - 2 := by
      rw [Nat.cast_sub (show 2 ≤ i.1 by omega)]; norm_num
    have hsub1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one]
    simp only [hsub2, hsub1, Nat.cast_add, Nat.cast_one]; field_simp [hdx]; ring

/-- Global quadratic exactness of `extrapDiffN` on all `M`-grid points for `p.natDegree ≤ 2`. -/
theorem extrapDiffN_poly_exact_deg2 {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (xL : ℝ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) (k : Fin M) :
    (extrapDiffN M dx).mulVec (fun j : Fin (M + 1) ↦ p.eval (xL + (j.1 : ℝ) * dx)) k =
      p.derivative.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx) := by
  have heval : (fun j : Fin (M + 1) ↦ p.eval (xL + (j.1 : ℝ) * dx)) = fun j ↦
      p.coeff 0 + p.coeff 1 * (xL + (j.1 : ℝ) * dx) + p.coeff 2 * (xL + (j.1 : ℝ) * dx) ^ 2 :=
    funext fun _ ↦ (poly_eval_deg2 hp _).1
  rw [heval, (poly_eval_deg2 hp _).2]
  rcases le_or_gt (k.1 + 4) M with hkM | hkM
  · exact extrapDiffN_quad_left_and_int hM hdx (p.coeff 0) (p.coeff 1) (p.coeff 2) xL hkM
  · have hk := k.isLt
    have hkrev : (k.rev).1 + 4 ≤ M := by rw [Fin.val_rev]; omega
    let S : ℝ := 2 * xL + (M : ℝ) * dx
    let d₀ : ℝ := p.coeff 0 + p.coeff 1 * S + p.coeff 2 * S ^ 2
    let d₁ : ℝ := -p.coeff 1 - 2 * p.coeff 2 * S
    have hsum_rev : (extrapDiffN M dx).mulVec (fun j : Fin (M + 1) ↦
        p.coeff 0 + p.coeff 1 * (xL + (j.1 : ℝ) * dx) + p.coeff 2 * (xL + (j.1 : ℝ) * dx) ^ 2) k =
        -(extrapDiffN M dx).mulVec (fun j : Fin (M + 1) ↦
          d₀ + d₁ * (xL + (j.1 : ℝ) * dx) + p.coeff 2 * (xL + (j.1 : ℝ) * dx) ^ 2) k.rev := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin (M + 1) ↦ -(extrapDiffN M dx k.rev j *
        (d₀ + d₁ * (xL + (j.1 : ℝ) * dx) + p.coeff 2 * (xL + (j.1 : ℝ) * dx) ^ 2)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := j.isLt
      have hjrev : ((Fin.revPerm j).1 : ℝ) = (M : ℝ) - (j.1 : ℝ) := by
        have hnat : (j.rev).1 = M - j.1 := by rw [Fin.val_rev]; omega
        change ((j.rev).1 : ℝ) = _; rw [hnat, Nat.cast_sub (show j.1 ≤ M by omega)]
      rw [show extrapDiffN M dx k.rev (Fin.revPerm j) = -extrapDiffN M dx k j from
        extrapDiffN_rev hM dx k j, hjrev]
      dsimp only [S, d₀, d₁]; ring
    have hkrev_cast : ((k.rev).1 : ℝ) = (M : ℝ) - ((k.1 : ℝ) + 1) := by
      rw [Fin.val_rev, Nat.cast_sub (show k.1 + 1 ≤ M by omega), Nat.cast_add, Nat.cast_one]
    rw [hsum_rev, extrapDiffN_quad_left_and_int hM hdx d₀ d₁ (p.coeff 2) xL hkrev, hkrev_cast]
    dsimp only [S, d₁]; ring

/-- Global quadratic exactness of `extrapDiffM` on all `N`-grid nodes for `p.natDegree ≤ 2`. -/
theorem extrapDiffM_poly_exact_deg2 {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (xL : ℝ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) (i : Fin (M + 1)) :
    (extrapDiffM M dx).mulVec
        (fun k : Fin M ↦ p.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx)) i =
      p.derivative.eval (xL + (i.1 : ℝ) * dx) := by
  have heval : (fun k : Fin M ↦ p.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx)) = fun k ↦
      p.coeff 0 + p.coeff 1 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) +
        p.coeff 2 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 2 :=
    funext fun _ ↦ (poly_eval_deg2 hp _).1
  rw [heval, (poly_eval_deg2 hp _).2]
  rcases le_or_gt (i.1 + 4) M with hiM | hiM
  · exact extrapDiffM_quad_left_and_int hM hdx (p.coeff 0) (p.coeff 1) (p.coeff 2) xL hiM
  · have hi := i.isLt
    have hirev : (i.rev).1 + 4 ≤ M := by rw [Fin.val_rev]; omega
    let S : ℝ := 2 * xL + (M : ℝ) * dx
    let d₀ : ℝ := p.coeff 0 + p.coeff 1 * S + p.coeff 2 * S ^ 2
    let d₁ : ℝ := -p.coeff 1 - 2 * p.coeff 2 * S
    have hsum_rev : (extrapDiffM M dx).mulVec (fun k : Fin M ↦
        p.coeff 0 + p.coeff 1 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) +
          p.coeff 2 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 2) i =
        -(extrapDiffM M dx).mulVec (fun k : Fin M ↦
          d₀ + d₁ * (xL + ((k.1 : ℝ) + 1 / 2) * dx) +
            p.coeff 2 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 2) i.rev := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin M ↦ -(extrapDiffM M dx i.rev k *
        (d₀ + d₁ * (xL + ((k.1 : ℝ) + 1 / 2) * dx) +
          p.coeff 2 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 2)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := k.isLt
      have hkrev : ((Fin.revPerm k).1 : ℝ) = (M : ℝ) - ((k.1 : ℝ) + 1) := by
        change ((k.rev).1 : ℝ) = _
        rw [Fin.val_rev, Nat.cast_sub (show k.1 + 1 ≤ M by omega), Nat.cast_add, Nat.cast_one]
      rw [show extrapDiffM M dx i.rev (Fin.revPerm k) = -extrapDiffM M dx i k from
        extrapDiffM_rev hM dx i k, hkrev]
      dsimp only [S, d₀, d₁]; ring
    have hirev_cast : ((i.rev).1 : ℝ) = (M : ℝ) - (i.1 : ℝ) := by
      have hnat : (i.rev).1 = M - i.1 := by rw [Fin.val_rev]; omega
      rw [hnat, Nat.cast_sub (show i.1 ≤ M by omega)]
    rw [hsum_rev, extrapDiffM_quad_left_and_int hM hdx d₀ d₁ (p.coeff 2) xL hirev, hirev_cast]
    dsimp only [S, d₁]; ring

/-- Quadratic exactness of `extrapProjL` at the left boundary `xL`. -/
theorem extrapProjL_poly_exact_deg2 {M : ℕ} (hM : 7 ≤ M) (xL dx : ℝ)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) :
    dotProduct (extrapProjL M) (fun k : Fin M ↦ p.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx)) =
      p.eval xL := by
  rw [dotProduct_extrapProjL hM]
  simp only [(poly_eval_deg2 hp _).1, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Quadratic exactness of `extrapProjR` at the right boundary `xL + M * dx`. -/
theorem extrapProjR_poly_exact_deg2 {M : ℕ} (hM : 7 ≤ M) (xL dx : ℝ)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) :
    dotProduct (extrapProjR M) (fun k : Fin M ↦ p.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx)) =
      p.eval (xL + (M : ℝ) * dx) := by
  let S : ℝ := 2 * xL + (M : ℝ) * dx
  let d₀ : ℝ := p.coeff 0 + p.coeff 1 * S + p.coeff 2 * S ^ 2
  let d₁ : ℝ := -p.coeff 1 - 2 * p.coeff 2 * S
  have hrev_sum : dotProduct (extrapProjR M)
      (fun k : Fin M ↦ p.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx)) =
      dotProduct (extrapProjL M) (fun k : Fin M ↦ d₀ + d₁ * (xL + ((k.1 : ℝ) + 1 / 2) * dx) +
        p.coeff 2 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 2) := by
    simp only [dotProduct]
    rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin M ↦ extrapProjL M k *
      (d₀ + d₁ * (xL + ((k.1 : ℝ) + 1 / 2) * dx) +
        p.coeff 2 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 2))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    have hkrev : ((Fin.revPerm k).1 : ℝ) = (M : ℝ) - ((k.1 : ℝ) + 1) := by
      change ((k.rev).1 : ℝ) = _
      rw [Fin.val_rev, Nat.cast_sub (show k.1 + 1 ≤ M by omega), Nat.cast_add, Nat.cast_one]
    rw [show extrapProjL M (Fin.revPerm k) = extrapProjR M k from extrapProjL_rev M k,
      hkrev, (poly_eval_deg2 hp _).1]
    dsimp only [S, d₀, d₁]; ring
  rw [hrev_sum, dotProduct_extrapProjL hM, (poly_eval_deg2 hp _).1]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; dsimp only [S, d₀, d₁]; ring

/-- Fourth-order interior polynomial exactness of `extrapDiffN` (`3 ≤ k.1` and `k.1 + 4 ≤ M`) for
all `p.natDegree ≤ 4`. -/
theorem extrapDiffN_poly_exact_interior_deg4 {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0)
    (xL : ℝ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 4)
    {k : Fin M} (hkL : 3 ≤ k.1) (hkR : k.1 + 4 ≤ M) :
    (extrapDiffN M dx).mulVec (fun j : Fin (M + 1) ↦ p.eval (xL + (j.1 : ℝ) * dx)) k =
      p.derivative.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx) := by
  have heval : (fun j : Fin (M + 1) ↦ p.eval (xL + (j.1 : ℝ) * dx)) = fun j ↦
      p.coeff 0 + p.coeff 1 * (xL + (j.1 : ℝ) * dx) + p.coeff 2 * (xL + (j.1 : ℝ) * dx) ^ 2 +
        p.coeff 3 * (xL + (j.1 : ℝ) * dx) ^ 3 + p.coeff 4 * (xL + (j.1 : ℝ) * dx) ^ 4 :=
    funext fun _ ↦ (poly_eval_deg4 hp _).1
  rw [heval, (poly_eval_deg4 hp _).2, extrapDiffN_mulVec_interior dx _ hkL hkR]
  have hsub : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k.1 by omega), Nat.cast_one]
  simp only [hsub, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; field_simp [hdx]; ring

/-- Fourth-order interior polynomial exactness of `extrapDiffM` (`4 ≤ i.1` and `i.1 + 4 ≤ M`) for
all `p.natDegree ≤ 4`. -/
theorem extrapDiffM_poly_exact_interior_deg4 {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0)
    (xL : ℝ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 4)
    {i : Fin (M + 1)} (hiL : 4 ≤ i.1) (hiR : i.1 + 4 ≤ M) :
    (extrapDiffM M dx).mulVec
        (fun k : Fin M ↦ p.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx)) i =
      p.derivative.eval (xL + (i.1 : ℝ) * dx) := by
  have heval : (fun k : Fin M ↦ p.eval (xL + ((k.1 : ℝ) + 1 / 2) * dx)) = fun k ↦
      p.coeff 0 + p.coeff 1 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) +
        p.coeff 2 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 2 +
        p.coeff 3 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 3 +
        p.coeff 4 * (xL + ((k.1 : ℝ) + 1 / 2) * dx) ^ 4 :=
    funext fun _ ↦ (poly_eval_deg4 hp _).1
  rw [heval, (poly_eval_deg4 hp _).2, extrapDiffM_mulVec_interior dx _ hiL hiR]
  have hsub2 : ((i.1 - 2 : ℕ) : ℝ) = (i.1 : ℝ) - 2 := by
    rw [Nat.cast_sub (show 2 ≤ i.1 by omega)]; norm_num
  have hsub1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ i.1 by omega), Nat.cast_one]
  simp only [hsub2, hsub1, Nat.cast_add, Nat.cast_one]; field_simp [hdx]; ring

/-! ### Part 5: Near-Boundary Point-Source Contrast Between Weak SAT and Strong Imposition -/

/-- Exact value `-(540 / 91) * (dx⁻¹)^2` of the `(0, 1)` entry of `extrapDiffM * weakDiffN`. -/
theorem extrap_weak_near_boundary_impulse_eq {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) :
    (extrapDiffM M dx *
      weakDiffN (extrapWeightM M dx) (extrapDiffN M dx) (extrapProjL M) (extrapProjR M))
      ⟨0, by omega⟩ ⟨1, by omega⟩ = -(540 / 91 : ℝ) * (dx⁻¹) ^ 2 := by
  let j1 : Fin (M + 1) := ⟨1, by omega⟩
  let col1 : Fin M → ℝ := fun k ↦
    weakDiffN (extrapWeightM M dx) (extrapDiffN M dx) (extrapProjL M) (extrapProjR M) k j1
  change (extrapDiffM M dx).mulVec col1 ⟨0, by omega⟩ = _
  rw [extrapDiffM_mulVec_row0 hM dx col1 rfl]
  have hL1 : leftBasisVec (M + 1) j1 = 0 := by simp [j1, leftBasisVec_apply]
  have hR1 : rightBasisVec (M + 1) j1 = 0 := by
    simp only [j1, rightBasisVec_apply, Nat.add_sub_cancel, show (1 : ℕ) ≠ M by omega, ite_false]
  have hs0 : extrapStencilN 0 1 = 27 / 26 := by simp [extrapStencilN]
  have hs1 : extrapStencilN 1 1 = -(9 / 7) := by simp [extrapStencilN]
  have hs2 : extrapStencilN 2 1 = 0 := by simp [extrapStencilN]
  have hc0 : col1 ⟨0, by omega⟩ = dx⁻¹ * (27 / 26 : ℝ) := by
    dsimp only [col1]; rw [weakDiffN_apply, hL1, hR1, extrapDiffN_def]
    simp only [show (0 : ℕ) < 3 by omega, ite_true, show j1.1 = 1 from rfl, hs0]; ring
  have hc1 : col1 ⟨1, by omega⟩ = dx⁻¹ * -(9 / 7 : ℝ) := by
    dsimp only [col1]; rw [weakDiffN_apply, hL1, hR1, extrapDiffN_def]
    simp only [show (1 : ℕ) < 3 by omega, ite_true, show j1.1 = 1 from rfl, hs1]; ring
  have hc2 : col1 ⟨2, by omega⟩ = 0 := by
    dsimp only [col1]; rw [weakDiffN_apply, hL1, hR1, extrapDiffN_def]
    simp only [show (2 : ℕ) < 3 by omega, ite_true, show j1.1 = 1 from rfl, hs2]; ring
  rw [hc0, hc1, hc2]; ring

/-- For `7 ≤ M` and `dx ≠ 0`, a point stress impulse at node `1` (one grid spacing from `xL`)
yields a strictly nonzero left-boundary response in `extrapDiffM * weakDiffN`. -/
theorem extrap_weak_near_boundary_impulse_ne_zero {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0) :
    (extrapDiffM M dx *
      weakDiffN (extrapWeightM M dx) (extrapDiffN M dx) (extrapProjL M) (extrapProjR M))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  rw [extrap_weak_near_boundary_impulse_eq hM dx]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (inv_ne_zero hdx))

/-- Applying `extrapDiffM * weakDiffN` to the unit point-source vector `Pi.single 1 1` produces a
nonzero response at boundary node `0`. -/
theorem extrap_weak_near_boundary_mulVec_single_ne_zero {M : ℕ} (hM : 7 ≤ M)
    {dx : ℝ} (hdx : dx ≠ 0) :
    (extrapDiffM M dx *
      weakDiffN (extrapWeightM M dx) (extrapDiffN M dx) (extrapProjL M) (extrapProjR M)).mulVec
      (Pi.single ⟨1, by omega⟩ (1 : ℝ)) ⟨0, by omega⟩ ≠ 0 := by
  rw [Matrix.mulVec_single_one]; exact extrap_weak_near_boundary_impulse_ne_zero hM hdx

/-- Under the strong free-surface operator pair, boundary rows `0` and `M` of the composed wave
operator vanish identically for all columns `j`. -/
theorem extrap_strong_near_boundary_impulse_eq_zero (M : ℕ) (dx : ℝ)
    {i : Fin (M + 1)} (hi : i.1 = 0 ∨ i.1 = M) (j : Fin (M + 1)) :
    (zeroBoundaryRows (extrapDiffM M dx) * zeroBoundaryCols (extrapDiffN M dx)) i j = 0 := by
  simp only [Matrix.mul_apply, zeroBoundaryRows_apply, Nat.add_sub_cancel, hi, ite_true, zero_mul,
    Finset.sum_const_zero]

end Papers.arxiv_2209_00713
