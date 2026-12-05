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
public import Papers.arxiv_2209_00713.ExtrapolatingSBP
public import Papers.arxiv_2209_00713.OneDimWave

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Intertwined Staggered Summation-by-Parts Operators and Truncation Equivalence

This module formalizes in Lean under standard Lean axioms the concrete intertwined one-dimensional
staggered summation-by-parts (SBP) finite-difference operators designed for simultaneous use across
$\mathbb{M}$-grid and $\mathbb{N}$-grid columns sharing $\mathcal{A}^M$, $\mathcal{A}^N$, and
$\mathcal{D}^N$. It proves direct skew-symmetry on $\mathbb{M}$-grid columns, boundary-reset
coincidence with the strong extrapolating operators on $\mathbb{N}$-grid columns, truncation
equivalence with the extended $(M + 1) \times (M + 2)$ operator on surface-vanishing vectors, and
global quadratic and interior fourth-order polynomial differentiation exactness.

## Main declarations

* `Papers.arxiv_2209_00713.intertwinedStencilM`, `Papers.arxiv_2209_00713.intertwinedDiffM`,
  `Papers.arxiv_2209_00713.intertwinedDiffM_rev`: $(M + 1) \times M$ intertwined difference
  matrix $\mathcal{D}^M$ and anti-reversal symmetry for $M \ge 7$.
* `Papers.arxiv_2209_00713.sbpQ_intertwined_eq_zero`,
  `Papers.arxiv_2209_00713.zeroBoundaryRows_intertwinedDiffM`,
  `Papers.arxiv_2209_00713.sbpQ_intertwined_strong_eq_zero`,
  `Papers.arxiv_2209_00713.discreteEnergy1D_conserved_intertwined`: direct $\mathbb{M}$-column
  skew-symmetry, $\mathbb{N}$-column reset identity, and 1D discrete energy conservation.
* `Papers.arxiv_2209_00713.gridNodeM`, `Papers.arxiv_2209_00713.gridNodeN`,
  `Papers.arxiv_2209_00713.extendedNodeM`,
  `Papers.arxiv_2209_00713.untruncatedIntertwinedDiffM`,
  `Papers.arxiv_2209_00713.untruncatedIntertwinedDiffM_mulVec_of_boundary_zero`: extended
  $(M + 1) \times (M + 2)$ stencil, boundary-drop decomposition, and truncation equivalence.
* `Papers.arxiv_2209_00713.untruncatedIntertwinedDiffM_poly_exact_deg2`,
  `Papers.arxiv_2209_00713.intertwinedDiffM_poly_exact_deg2_of_freeSurface`,
  `Papers.arxiv_2209_00713.intertwinedDiffM_poly_exact_interior_deg4`: global quadratic and
  interior fourth-order polynomial differentiation exactness.

## Source correspondence

* Section 4.2 & Remark 2 ->
  `extendedNodeM`, `untruncatedIntertwinedDiffM`, `untruncatedIntertwinedDiffM_mulVec_eq`,
  `untruncatedIntertwinedDiffM_mulVec_of_boundary_zero`.
* Section 4.3 ->
  `intertwinedStencilM`, `intertwinedDiffM`, `sbpQ_intertwined_eq_zero`,
  `zeroBoundaryRows_intertwinedDiffM`, `sbpQ_intertwined_strong_eq_zero`,
  `discreteEnergy1D_conserved_intertwined`, `untruncatedIntertwinedDiffM_poly_exact_deg2`,
  `intertwinedDiffM_poly_exact_deg2_of_freeSurface`, `intertwinedDiffM_poly_exact_interior_deg4`.
* Supplementary Section S7 ->
  `zeroBoundaryRows_intertwinedDiffM`, `discreteEnergy1D_conserved_intertwined_reset`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2209_00713

/-! ### Part 1: Concrete Intertwined 1D Staggered SBP Difference Operator and Symmetries -/

private lemma ite_eq_left_of_true {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_eq_right_of_false {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma dite_eq_left_of_true {α : Sort*} {P : Prop} [Decidable P] {a : P → α} {b : ¬P → α}
    (h : P) : (if hp : P then a hp else b hp) = a h := dite_eq_left_of_eq_true (eq_true h)

private lemma dite_eq_right_of_false {α : Sort*} {P : Prop} [Decidable P] {a : P → α} {b : ¬P → α}
    (h : ¬P) : (if hp : P then a hp else b hp) = b h := dite_eq_right_of_eq_false (eq_false h)

private lemma sum_ite_val_eq {N : ℕ} (c : ℕ) (hc : c < N) (a : ℝ) (u : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 = c then a else 0) * u j) = a * u ⟨c, hc⟩ := by
  rw [Fintype.sum_eq_single ⟨c, hc⟩]; · simp
  intro j hj; simp [show j.1 ≠ c from fun h ↦ hj (Fin.ext h)]

/-- Unscaled left/interior stencil of the intertwined `M`-to-`N` difference operator. -/
noncomputable def intertwinedStencilM (r c : ℕ) : ℝ :=
  if r = 0 then
    if c = 0 then 79 / 28 else if c = 1 then -(3 / 14) else if c = 2 then -(1 / 28) else 0
  else extrapStencilM r c

theorem intertwinedStencilM_def : intertwinedStencilM = fun r c ↦ if r = 0 then
    if c = 0 then 79 / 28 else if c = 1 then -(3 / 14) else if c = 2 then -(1 / 28) else 0
    else extrapStencilM r c := rfl

theorem intertwinedStencilM_apply (r c : ℕ) : intertwinedStencilM r c = if r = 0 then
    if c = 0 then 79 / 28 else if c = 1 then -(3 / 14) else if c = 2 then -(1 / 28) else 0
    else extrapStencilM r c := rfl

@[simp, grind =] theorem intertwinedStencilM_zero (c : ℕ) : intertwinedStencilM 0 c =
    if c = 0 then 79 / 28 else if c = 1 then -(3 / 14) else if c = 2 then -(1 / 28) else 0 := rfl

@[simp, grind =] theorem intertwinedStencilM_of_ne_zero {r : ℕ} (hr : r ≠ 0) (c : ℕ) :
    intertwinedStencilM r c = extrapStencilM r c := by simp [intertwinedStencilM, hr]

/-- Concrete intertwined staggered SBP difference matrix `D^M` (`(M + 1) × M`). -/
noncomputable def intertwinedDiffM (M : ℕ) (dx : ℝ) : Matrix (Fin (M + 1)) (Fin M) ℝ :=
  Matrix.of fun i k ↦ dx⁻¹ * if i.1 < 4 then intertwinedStencilM i.1 k.1
    else if M ≤ i.1 + 3 then -intertwinedStencilM (M - i.1) (M - 1 - k.1)
    else intertwinedStencilM i.1 k.1

theorem intertwinedDiffM_def (M : ℕ) (dx : ℝ) : intertwinedDiffM M dx = Matrix.of fun i k ↦ dx⁻¹ *
    if i.1 < 4 then intertwinedStencilM i.1 k.1
    else if M ≤ i.1 + 3 then -intertwinedStencilM (M - i.1) (M - 1 - k.1)
    else intertwinedStencilM i.1 k.1 := rfl

theorem intertwinedDiffM_apply (M : ℕ) (dx : ℝ) (i : Fin (M + 1)) (k : Fin M) :
    intertwinedDiffM M dx i k = dx⁻¹ * if i.1 < 4 then intertwinedStencilM i.1 k.1
      else if M ≤ i.1 + 3 then -intertwinedStencilM (M - i.1) (M - 1 - k.1)
      else intertwinedStencilM i.1 k.1 := rfl

/-- On non-boundary rows (`i.1 ≠ 0` and `i.1 ≠ M`), `intertwinedDiffM` equals `extrapDiffM`. -/
theorem intertwinedDiffM_eq_extrapDiffM_of_interior (M : ℕ) (dx : ℝ) {i : Fin (M + 1)}
    (hi0 : i.1 ≠ 0) (hiM : i.1 ≠ M) (k : Fin M) :
    intertwinedDiffM M dx i k = extrapDiffM M dx i k := by
  have hi := i.isLt; rw [intertwinedDiffM_apply, extrapDiffM_def]
  simp only [intertwinedStencilM_of_ne_zero hi0,
    intertwinedStencilM_of_ne_zero (show M - i.1 ≠ 0 by omega)]

/-- Explicit entry formula for row `0` (`i.1 = 0`) of `intertwinedDiffM`. -/
theorem intertwinedDiffM_row0 (M : ℕ) (dx : ℝ) {i : Fin (M + 1)} (hi0 : i.1 = 0) (k : Fin M) :
    intertwinedDiffM M dx i k = dx⁻¹ * if k.1 = 0 then 79 / 28 else if k.1 = 1 then -(3 / 14)
      else if k.1 = 2 then -(1 / 28) else 0 := by
  rw [intertwinedDiffM_apply, hi0, ite_eq_left_of_true (by decide), intertwinedStencilM_zero]

/-- Explicit entry formula for row `M` (`i.1 = M`) of `intertwinedDiffM` when `4 ≤ M`. -/
theorem intertwinedDiffM_row_last {M : ℕ} (hM : 4 ≤ M) (dx : ℝ) {i : Fin (M + 1)} (hiM : i.1 = M)
    (k : Fin M) : intertwinedDiffM M dx i k = dx⁻¹ * if k.1 + 1 = M then -(79 / 28)
      else if k.1 + 2 = M then 3 / 14 else if k.1 + 3 = M then 1 / 28 else 0 := by
  have hk := k.isLt
  rw [intertwinedDiffM_apply, hiM, ite_eq_right_of_false (by omega),
    ite_eq_left_of_true (by omega), Nat.sub_self, intertwinedStencilM_zero]
  simp only [show (M - 1 - k.1 = 0) ↔ (k.1 + 1 = M) by omega,
    show (M - 1 - k.1 = 1) ↔ (k.1 + 2 = M) by omega,
    show (M - 1 - k.1 = 2) ↔ (k.1 + 3 = M) by omega]; split_ifs <;> ring

/-- Exact rank-two boundary difference between `intertwinedDiffM` and `extrapDiffM`. -/
theorem intertwinedDiffM_sub_extrapDiffM_eq {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) :
    intertwinedDiffM M dx - extrapDiffM M dx =
      (dx⁻¹ * (18 / 7 : ℝ)) • (vecOuter (leftBasisVec (M + 1)) (extrapProjL M) -
        vecOuter (rightBasisVec (M + 1)) (extrapProjR M)) := by
  ext i k; have hk := k.isLt
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    vecOuter_apply, vecOuter_apply, leftBasisVec_apply, rightBasisVec_apply, Nat.add_sub_cancel]
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rw [intertwinedDiffM_row0 M dx hi0 k, extrapDiffM_def,
      ite_eq_left_of_true (show i.1 < 4 by omega), hi0, extrapStencilM_def,
      ite_eq_left_of_true rfl, extrapProjL_apply, ite_eq_left_of_true rfl,
      ite_eq_right_of_false (show (0 : ℕ) ≠ M by omega)]; split_ifs <;> first | omega | ring
  · rcases eq_or_ne i.1 M with hiM | hiM
    · have hex : extrapDiffM M dx i k = dx⁻¹ * -extrapStencilM 0 (M - 1 - k.1) := by
        rw [extrapDiffM_def, hiM, ite_eq_right_of_false (by omega),
          ite_eq_left_of_true (by omega), Nat.sub_self]
      rw [intertwinedDiffM_row_last (by omega) dx hiM k, hex, extrapStencilM_def,
        ite_eq_left_of_true rfl, extrapProjR_apply, ite_eq_right_of_false hi0,
        ite_eq_left_of_true hiM]
      simp only [show (M - 1 - k.1 = 0) ↔ (k.1 + 1 = M) by omega,
        show (M - 1 - k.1 = 1) ↔ (k.1 + 2 = M) by omega,
        show (M - 1 - k.1 = 2) ↔ (k.1 + 3 = M) by omega]; split_ifs <;> first | omega | ring
    · rw [intertwinedDiffM_eq_extrapDiffM_of_interior M dx hi0 hiM k,
        ite_eq_right_of_false hi0, ite_eq_right_of_false hiM]; ring

/-- Negative mirror symmetry of `intertwinedDiffM` under reversal of both grid indices (`7 ≤ M`). -/
theorem intertwinedDiffM_rev {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (i : Fin (M + 1)) (k : Fin M) :
    intertwinedDiffM M dx i.rev k.rev = -intertwinedDiffM M dx i k := by
  have hdecomp := sub_eq_iff_eq_add'.mp (intertwinedDiffM_sub_extrapDiffM_eq hM dx)
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, vecOuter_apply,
    extrapDiffM_rev hM, leftBasisVec_rev, rightBasisVec_rev, extrapProjL_rev, extrapProjR_rev]; ring

/-- Reversal equivariance of `intertwinedDiffM.mulVec` for `7 ≤ M`. -/
theorem intertwinedDiffM_mulVec_rev {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (v : Fin M → ℝ)
    (i : Fin (M + 1)) : (intertwinedDiffM M dx).mulVec v i.rev =
      -((intertwinedDiffM M dx).mulVec (fun k ↦ v k.rev) i) := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin M ↦ intertwinedDiffM M dx i.rev k * v k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change intertwinedDiffM M dx i.rev k.rev * v k.rev = -(intertwinedDiffM M dx i k * v k.rev)
  rw [intertwinedDiffM_rev hM dx i k]; ring

/-- On interior rows (`i.1 ≠ 0` and `i.1 ≠ M`), `intertwinedDiffM.mulVec` agrees with
`extrapDiffM.mulVec`. -/
theorem intertwinedDiffM_mulVec_of_interior (M : ℕ) (dx : ℝ) (v : Fin M → ℝ) {i : Fin (M + 1)}
    (hi0 : i.1 ≠ 0) (hiM : i.1 ≠ M) :
    (intertwinedDiffM M dx).mulVec v i = (extrapDiffM M dx).mulVec v i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intertwinedDiffM_eq_extrapDiffM_of_interior M dx hi0 hiM k]

/-- Explicit 3-point evaluation of row `0` of `intertwinedDiffM.mulVec` for `3 ≤ M`. -/
theorem intertwinedDiffM_mulVec_row0 {M : ℕ} (hM : 3 ≤ M) (dx : ℝ) (v : Fin M → ℝ)
    {i : Fin (M + 1)} (hi0 : i.1 = 0) : (intertwinedDiffM M dx).mulVec v i = dx⁻¹ *
      ((79 / 28 : ℝ) * v ⟨0, by omega⟩ - (3 / 14 : ℝ) * v ⟨1, by omega⟩ -
        (1 / 28 : ℝ) * v ⟨2, by omega⟩) := by
  have hsplit : ∀ k : Fin M, intertwinedDiffM M dx i k * v k =
      ((if k.1 = 0 then dx⁻¹ * (79 / 28 : ℝ) else 0) * v k +
        (if k.1 = 1 then dx⁻¹ * -(3 / 14 : ℝ) else 0) * v k) +
      (if k.1 = 2 then dx⁻¹ * -(1 / 28 : ℝ) else 0) * v k := fun k ↦ by
    rw [intertwinedDiffM_row0 M dx hi0 k]; split_ifs <;> first | omega | ring
  calc (intertwinedDiffM M dx).mulVec v i = ∑ k : Fin M, intertwinedDiffM M dx i k * v k := rfl
    _ = _ := Finset.sum_congr rfl fun k _ ↦ hsplit k
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_val_eq 0 (by omega),
        sum_ite_val_eq 1 (by omega), sum_ite_val_eq 2 (by omega)]; ring

/-- Explicit 3-point evaluation of row `M` of `intertwinedDiffM.mulVec` for `7 ≤ M`. -/
theorem intertwinedDiffM_mulVec_row_last {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (v : Fin M → ℝ)
    {i : Fin (M + 1)} (hiM : i.1 = M) : (intertwinedDiffM M dx).mulVec v i = dx⁻¹ *
      ((1 / 28 : ℝ) * v ⟨M - 3, by omega⟩ + (3 / 14 : ℝ) * v ⟨M - 2, by omega⟩ -
        (79 / 28 : ℝ) * v ⟨M - 1, by omega⟩) := by
  have hi : i = (0 : Fin (M + 1)).rev := by ext; rw [hiM, Fin.val_rev]; simp
  rw [congr_arg ((intertwinedDiffM M dx).mulVec v) hi, intertwinedDiffM_mulVec_rev hM dx v 0,
    intertwinedDiffM_mulVec_row0 (by omega) dx (fun k ↦ v k.rev) rfl]
  have hr0 : (⟨0, by omega⟩ : Fin M).rev = ⟨M - 1, by omega⟩ := by ext; simp [Fin.val_rev]
  have hr1 : (⟨1, by omega⟩ : Fin M).rev = ⟨M - 2, by omega⟩ := by ext; rw [Fin.val_rev]
  have hr2 : (⟨2, by omega⟩ : Fin M).rev = ⟨M - 3, by omega⟩ := by ext; rw [Fin.val_rev]
  rw [hr0, hr1, hr2]; ring

/-! ### Part 2: Dual `𝕄`-Column vs `ℕ`-Column Skew-Symmetry and 1D Discrete Energy Conservation -/

/-- Multiplying `intertwinedDiffM` on the left by `extrapNormN` cancels `7 / 18` against `18 / 7`,
shifting `extrapNormN * extrapDiffM` by `e^L (P^L)ᵀ - e^R (P^R)ᵀ`. -/
theorem extrapNormN_mul_intertwinedDiffM {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0) :
    extrapNormN M dx * intertwinedDiffM M dx = extrapNormN M dx * extrapDiffM M dx +
      (vecOuter (leftBasisVec (M + 1)) (extrapProjL M) -
        vecOuter (rightBasisVec (M + 1)) (extrapProjR M)) := by
  rw [sub_eq_iff_eq_add'.mp (intertwinedDiffM_sub_extrapDiffM_eq hM dx),
    Matrix.mul_add, Matrix.mul_smul]; congr 1; ext i k
  rw [extrapNormN_def, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, extrapWeightN_apply,
    Matrix.sub_apply, vecOuter_apply, vecOuter_apply, leftBasisVec_apply, rightBasisVec_apply,
    Nat.add_sub_cancel]
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rw [ite_eq_left_of_true (Or.inl hi0), ite_eq_left_of_true hi0,
      ite_eq_right_of_false (by omega)]; field_simp [hdx]
  · rcases eq_or_ne i.1 M with hiM | hiM
    · rw [ite_eq_left_of_true (Or.inr hiM), ite_eq_right_of_false hi0, ite_eq_left_of_true hiM]
      field_simp [hdx]
    · rw [ite_eq_right_of_false hi0, ite_eq_right_of_false hiM]; ring

/-- Direct skew-symmetry `Q = 0` on `𝕄`-grid columns for the intertwined 1D SBP operators. -/
theorem sbpQ_intertwined_eq_zero {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0) :
    sbpQ (extrapNormM M dx) (extrapNormN M dx) (extrapDiffN M dx) (intertwinedDiffM M dx) = 0 := by
  rw [sbpQ_def, extrapNormN_mul_intertwinedDiffM hM hdx, add_right_comm, ← sbpQ_def,
    sbpQ_extrap_eq hM hdx]; ext i k; simp [sub_eq_add_neg]; ring

/-- Resetting boundary rows `0` and `M` of `intertwinedDiffM` yields `zeroBoundaryRows extrapDiffM`.
-/
@[simp, grind =] theorem zeroBoundaryRows_intertwinedDiffM (M : ℕ) (dx : ℝ) :
    zeroBoundaryRows (intertwinedDiffM M dx) = zeroBoundaryRows (extrapDiffM M dx) := by
  ext i k; rw [zeroBoundaryRows_apply, zeroBoundaryRows_apply, Nat.add_sub_cancel]
  by_cases hi : i.1 = 0 ∨ i.1 = M
  · rw [ite_eq_left_of_true hi, ite_eq_left_of_true hi]
  · push Not at hi
    rw [ite_eq_right_of_false (not_or.mpr hi), ite_eq_right_of_false (not_or.mpr hi),
      intertwinedDiffM_eq_extrapDiffM_of_interior M dx hi.1 hi.2 k]

/-- Skew-symmetry `Q = 0` on `ℕ`-grid columns after resetting boundary rows and columns (`7 ≤ M`).
-/
theorem sbpQ_intertwined_strong_eq_zero {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0) :
    sbpQ (extrapNormM M dx) (extrapNormN M dx)
      (zeroBoundaryCols (extrapDiffN M dx)) (zeroBoundaryRows (intertwinedDiffM M dx)) = 0 := by
  rw [zeroBoundaryRows_intertwinedDiffM]; exact sbpQ_extrap_strong_eq_zero hM hdx

private lemma eq_of_hasDerivAt_zero_intertwined {g : ℝ → ℝ} (hg : ∀ τ : ℝ, HasDerivAt g 0 τ)
    (t₁ t₂ : ℝ) : g t₁ = g t₂ :=
  is_const_of_deriv_eq_zero (fun τ ↦ (hg τ).differentiableAt) (fun τ ↦ (hg τ).deriv) t₁ t₂

/-- Zero time derivative of `discreteEnergy1D` for the intertwined `𝕄`-column operator pair. -/
theorem hasDerivAt_discreteEnergy1D_intertwined {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (ρM : Fin M → ℝ) (βN : Fin (M + 1) → ℝ) {V : ℝ → Fin M → ℝ} {sv : ℝ → Fin (M + 1) → ℝ}
    {dV : Fin M → ℝ} {dsv : Fin (M + 1) → ℝ} {t : ℝ}
    (hV : ∀ k, HasDerivAt (fun τ ↦ V τ k) (dV k) t)
    (hsv : ∀ i, HasDerivAt (fun τ ↦ sv τ i) (dsv i) t)
    (heqV : (extrapNormM M dx * Matrix.diagonal ρM).mulVec dV =
      (extrapNormM M dx * extrapDiffN M dx).mulVec (sv t))
    (heqsv : (extrapNormN M dx * Matrix.diagonal βN).mulVec dsv =
      (extrapNormN M dx * intertwinedDiffM M dx).mulVec (V t)) :
    HasDerivAt
      (fun τ ↦ discreteEnergy1D (extrapNormM M dx) (extrapNormN M dx) ρM βN (V τ) (sv τ)) 0 t := by
  have hd := hasDerivAt_discreteEnergy1D_wo_sat (extrapWeightM M dx) ρM (extrapWeightN M dx) βN
    (extrapDiffN M dx) (intertwinedDiffM M dx) hV hsv heqV heqsv
  rwa [← extrapNormM_def, ← extrapNormN_def, sbpQ_intertwined_eq_zero hM hdx,
    Matrix.zero_mulVec, dotProduct_zero] at hd

/-- Exact conservation of `discreteEnergy1D` for the intertwined `𝕄`-column 1D wave system. -/
theorem discreteEnergy1D_conserved_intertwined {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (ρM : Fin M → ℝ) (βN : Fin (M + 1) → ℝ) {V dV : ℝ → Fin M → ℝ} {sv dsv : ℝ → Fin (M + 1) → ℝ}
    (hV : ∀ τ k, HasDerivAt (fun s ↦ V s k) (dV τ k) τ)
    (hsv : ∀ τ i, HasDerivAt (fun s ↦ sv s i) (dsv τ i) τ)
    (heqV : ∀ τ, (extrapNormM M dx * Matrix.diagonal ρM).mulVec (dV τ) =
      (extrapNormM M dx * extrapDiffN M dx).mulVec (sv τ))
    (heqsv : ∀ τ, (extrapNormN M dx * Matrix.diagonal βN).mulVec (dsv τ) =
      (extrapNormN M dx * intertwinedDiffM M dx).mulVec (V τ)) (t₁ t₂ : ℝ) :
    discreteEnergy1D (extrapNormM M dx) (extrapNormN M dx) ρM βN (V t₁) (sv t₁) =
      discreteEnergy1D (extrapNormM M dx) (extrapNormN M dx) ρM βN (V t₂) (sv t₂) :=
  eq_of_hasDerivAt_zero_intertwined (fun τ ↦ hasDerivAt_discreteEnergy1D_intertwined hM hdx ρM βN
    (hV τ) (hsv τ) (heqV τ) (heqsv τ)) t₁ t₂

/-- Exact conservation of `discreteEnergy1D` for the boundary-reset `ℕ`-column operators. -/
theorem discreteEnergy1D_conserved_intertwined_reset {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (ρM : Fin M → ℝ) (βN : Fin (M + 1) → ℝ) {V dV : ℝ → Fin M → ℝ} {sv dsv : ℝ → Fin (M + 1) → ℝ}
    (hV : ∀ τ k, HasDerivAt (fun s ↦ V s k) (dV τ k) τ)
    (hsv : ∀ τ i, HasDerivAt (fun s ↦ sv s i) (dsv τ i) τ)
    (heqV : ∀ τ, (extrapNormM M dx * Matrix.diagonal ρM).mulVec (dV τ) =
      (extrapNormM M dx * zeroBoundaryCols (extrapDiffN M dx)).mulVec (sv τ))
    (heqsv : ∀ τ, (extrapNormN M dx * Matrix.diagonal βN).mulVec (dsv τ) =
      (extrapNormN M dx * zeroBoundaryRows (intertwinedDiffM M dx)).mulVec (V τ)) (t₁ t₂ : ℝ) :
    discreteEnergy1D (extrapNormM M dx) (extrapNormN M dx) ρM βN (V t₁) (sv t₁) =
      discreteEnergy1D (extrapNormM M dx) (extrapNormN M dx) ρM βN (V t₂) (sv t₂) := by
  refine eq_of_hasDerivAt_zero_intertwined
    (g := fun τ ↦ discreteEnergy1D (extrapNormM M dx) (extrapNormN M dx) ρM βN (V τ) (sv τ))
    (fun τ ↦ ?_) t₁ t₂
  have hd := hasDerivAt_discreteEnergy1D_wo_sat (extrapWeightM M dx) ρM (extrapWeightN M dx) βN
    (zeroBoundaryCols (extrapDiffN M dx)) (zeroBoundaryRows (intertwinedDiffM M dx))
    (hV τ) (hsv τ) (heqV τ) (heqsv τ)
  rwa [← extrapNormM_def, ← extrapNormN_def, sbpQ_intertwined_strong_eq_zero hM hdx,
    Matrix.zero_mulVec, dotProduct_zero] at hd

/-- Non-vacuity witness for `discreteEnergy1D_conserved_intertwined`: for `7 ≤ M` and `0 < dx`, the
unit-medium intertwined `𝕄`-column system admits a smooth solution with positive energy. -/
theorem exists_pos_energy_intertwined_solution {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx) :
    ∃ (V dV : ℝ → Fin M → ℝ) (sv dsv : ℝ → Fin (M + 1) → ℝ),
      (∀ τ k, HasDerivAt (fun s ↦ V s k) (dV τ k) τ) ∧
      (∀ τ i, HasDerivAt (fun s ↦ sv s i) (dsv τ i) τ) ∧
      (∀ τ, (extrapNormM M dx * Matrix.diagonal (fun _ ↦ (1 : ℝ))).mulVec (dV τ) =
        (extrapNormM M dx * extrapDiffN M dx).mulVec (sv τ)) ∧
      (∀ τ, (extrapNormN M dx * Matrix.diagonal (fun _ ↦ (1 : ℝ))).mulVec (dsv τ) =
        (extrapNormN M dx * intertwinedDiffM M dx).mulVec (V τ)) ∧
      0 < discreteEnergy1D (extrapNormM M dx) (extrapNormN M dx)
        (fun _ ↦ 1) (fun _ ↦ 1) (V 0) (sv 0) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 0, fun τ _ ↦ hasDerivAt_const τ 0,
    fun τ _ ↦ hasDerivAt_const τ 1, fun _ ↦ ?_, fun _ ↦ by simp, ?_⟩
  · have hker : (extrapDiffN M dx).mulVec (fun _ : Fin (M + 1) ↦ (1 : ℝ)) = 0 := by
      ext k; simpa using extrapDiffN_poly_exact_deg2 hM hdx.ne' 0 (p := 1) (by simp) k
    rw [Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  · rw [discreteEnergy1D_def, extrapNormN_def]
    simp only [Matrix.diagonal_one, Matrix.mul_one, Matrix.mulVec_zero, dotProduct_zero,
      mul_zero, zero_add]
    have hsum_pos : 0 < dotProduct (fun _ : Fin (M + 1) ↦ (1 : ℝ))
        ((Matrix.diagonal (extrapWeightN M dx)).mulVec fun _ ↦ 1) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, mul_one, one_mul]
      exact Finset.sum_pos (fun i _ ↦ extrapWeightN_pos hdx i) Finset.univ_nonempty
    linarith

/-! ### Part 3: Untruncated Stencil, Truncation Equivalence, and Polynomial Exactness -/

/-- Staggered `M`-grid node coordinate `xL + (k + 1 / 2) * dx` for `k : Fin M`. -/
noncomputable def gridNodeM (xL dx : ℝ) {M : ℕ} (k : Fin M) : ℝ := xL + ((k.1 : ℝ) + 1 / 2) * dx

theorem gridNodeM_def (xL dx : ℝ) (M : ℕ) :
    gridNodeM xL dx (M := M) = fun k : Fin M ↦ xL + ((k.1 : ℝ) + 1 / 2) * dx := rfl

@[simp, grind =] theorem gridNodeM_apply (xL dx : ℝ) {M : ℕ} (k : Fin M) :
    gridNodeM xL dx k = xL + ((k.1 : ℝ) + 1 / 2) * dx := rfl

/-- Aligned `N`-grid node coordinate `xL + i * dx` for `i : Fin N`. -/
noncomputable def gridNodeN (xL dx : ℝ) {N : ℕ} (i : Fin N) : ℝ := xL + (i.1 : ℝ) * dx

theorem gridNodeN_def (xL dx : ℝ) (N : ℕ) :
    gridNodeN xL dx (N := N) = fun i : Fin N ↦ xL + (i.1 : ℝ) * dx := rfl

@[simp, grind =] theorem gridNodeN_apply (xL dx : ℝ) {N : ℕ} (i : Fin N) :
    gridNodeN xL dx i = xL + (i.1 : ℝ) * dx := rfl

/-- Surface-extended `M`-grid node map on `Fin (M + 2)`, placing `0` at `xL`, interior indices
`k.castSucc.succ` (`k : Fin M`) at `gridNodeM xL dx k`, and `Fin.last (M + 1)` at `xL + M * dx`. -/
noncomputable def extendedNodeM (xL dx : ℝ) (M : ℕ) (q : Fin (M + 2)) : ℝ :=
  if q.1 = 0 then xL else if q.1 = M + 1 then xL + (M : ℝ) * dx
  else xL + (((q.1 - 1 : ℕ) : ℝ) + 1 / 2) * dx

theorem extendedNodeM_def (xL dx : ℝ) (M : ℕ) : extendedNodeM xL dx M = fun q : Fin (M + 2) ↦
    if q.1 = 0 then xL else if q.1 = M + 1 then xL + (M : ℝ) * dx
    else xL + (((q.1 - 1 : ℕ) : ℝ) + 1 / 2) * dx := rfl

@[simp, grind =]
theorem extendedNodeM_zero (xL dx : ℝ) (M : ℕ) : extendedNodeM xL dx M 0 = xL := rfl

@[simp, grind =] theorem extendedNodeM_last (xL dx : ℝ) (M : ℕ) :
    extendedNodeM xL dx M (Fin.last (M + 1)) = xL + (M : ℝ) * dx := by
  simp [extendedNodeM, Fin.val_last]

@[simp, grind =] theorem extendedNodeM_castSucc_succ (xL dx : ℝ) {M : ℕ} (k : Fin M) :
    extendedNodeM xL dx M k.castSucc.succ = gridNodeM xL dx k := by
  have hk := k.isLt
  rw [extendedNodeM, ite_eq_right_of_false (by simp), ite_eq_right_of_false (by simp; omega)]
  simp [gridNodeM]

/-- Full untruncated `(M + 1) × (M + 2)` intertwined difference operator before omitting the
surface boundary nodes `0` and `M + 1`. -/
noncomputable def untruncatedIntertwinedDiffM (M : ℕ) (dx : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 2)) ℝ :=
  Matrix.of fun i q ↦ if h0 : q.1 = 0 then if i.1 = 0 then dx⁻¹ * -(18 / 7) else 0
    else if hR : q.1 = M + 1 then if i.1 = M then dx⁻¹ * (18 / 7) else 0
    else intertwinedDiffM M dx i ⟨q.1 - 1, by omega⟩

theorem untruncatedIntertwinedDiffM_def (M : ℕ) (dx : ℝ) :
    untruncatedIntertwinedDiffM M dx = Matrix.of fun i q ↦
      if h0 : q.1 = 0 then if i.1 = 0 then dx⁻¹ * -(18 / 7) else 0
      else if hR : q.1 = M + 1 then if i.1 = M then dx⁻¹ * (18 / 7) else 0
      else intertwinedDiffM M dx i ⟨q.1 - 1, by omega⟩ := rfl

theorem untruncatedIntertwinedDiffM_apply (M : ℕ) (dx : ℝ) (i : Fin (M + 1)) (q : Fin (M + 2)) :
    untruncatedIntertwinedDiffM M dx i q =
      if h0 : q.1 = 0 then if i.1 = 0 then dx⁻¹ * -(18 / 7) else 0
      else if hR : q.1 = M + 1 then if i.1 = M then dx⁻¹ * (18 / 7) else 0
      else intertwinedDiffM M dx i ⟨q.1 - 1, by omega⟩ := rfl

@[simp, grind =] theorem untruncatedIntertwinedDiffM_col_zero (M : ℕ) (dx : ℝ) (i : Fin (M + 1)) :
    untruncatedIntertwinedDiffM M dx i 0 = if i.1 = 0 then dx⁻¹ * -(18 / 7) else 0 := rfl

@[simp, grind =] theorem untruncatedIntertwinedDiffM_col_last (M : ℕ) (dx : ℝ) (i : Fin (M + 1)) :
    untruncatedIntertwinedDiffM M dx i (Fin.last (M + 1)) =
      if i.1 = M then dx⁻¹ * (18 / 7) else 0 := by simp [untruncatedIntertwinedDiffM, Fin.val_last]

@[simp, grind =] theorem untruncatedIntertwinedDiffM_castSucc_succ (M : ℕ) (dx : ℝ)
    (i : Fin (M + 1)) (k : Fin M) :
    untruncatedIntertwinedDiffM M dx i k.castSucc.succ = intertwinedDiffM M dx i k := by
  have hk := k.isLt
  rw [untruncatedIntertwinedDiffM_apply, dite_eq_right_of_false (by simp),
    dite_eq_right_of_false (by simp; omega)]; congr 1

/-- Explicit full stencil `dx⁻¹ * [-18/7, 79/28, -3/14, -1/28, 0, ..., 0]` on row `0` (`3 ≤ M`). -/
theorem untruncatedIntertwinedDiffM_row0 {M : ℕ} (hM : 3 ≤ M) (dx : ℝ) {i : Fin (M + 1)}
    (hi0 : i.1 = 0) (q : Fin (M + 2)) : untruncatedIntertwinedDiffM M dx i q = dx⁻¹ *
      if q.1 = 0 then -(18 / 7) else if q.1 = 1 then 79 / 28
      else if q.1 = 2 then -(3 / 14) else if q.1 = 3 then -(1 / 28) else 0 := by
  have hq := q.isLt; rw [untruncatedIntertwinedDiffM_apply]
  by_cases h0 : q.1 = 0
  · rw [dite_eq_left_of_true h0, ite_eq_left_of_true hi0, ite_eq_left_of_true h0]
  · by_cases hR : q.1 = M + 1
    · rw [dite_eq_right_of_false h0, dite_eq_left_of_true hR, ite_eq_right_of_false (by omega),
        ite_eq_right_of_false h0, ite_eq_right_of_false (by omega),
        ite_eq_right_of_false (by omega), ite_eq_right_of_false (by omega)]; ring
    · rw [dite_eq_right_of_false h0, dite_eq_right_of_false hR,
        intertwinedDiffM_row0 M dx hi0, ite_eq_right_of_false h0]
      simp only [show (q.1 - 1 = 0) ↔ (q.1 = 1) by omega,
        show (q.1 - 1 = 1) ↔ (q.1 = 2) by omega, show (q.1 - 1 = 2) ↔ (q.1 = 3) by omega]

/-- Anti-reversal symmetry of `untruncatedIntertwinedDiffM` when `7 ≤ M`. -/
theorem untruncatedIntertwinedDiffM_rev {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (i : Fin (M + 1))
    (q : Fin (M + 2)) :
    untruncatedIntertwinedDiffM M dx i.rev q.rev = -untruncatedIntertwinedDiffM M dx i q := by
  have hi := i.isLt; have hq := q.isLt
  have hirev : (i.rev).1 = M - i.1 := by rw [Fin.val_rev]; omega
  have hqrev : (q.rev).1 = M + 1 - q.1 := by rw [Fin.val_rev]; omega
  rw [untruncatedIntertwinedDiffM_apply, untruncatedIntertwinedDiffM_apply]
  by_cases h0 : q.1 = 0
  · rw [dite_eq_left_of_true h0, dite_eq_right_of_false (by omega),
      dite_eq_left_of_true (by omega)]
    simp only [hirev, show (M - i.1 = M) ↔ (i.1 = 0) by omega]; split_ifs <;> ring
  · by_cases hR : q.1 = M + 1
    · rw [dite_eq_right_of_false h0, dite_eq_left_of_true hR, dite_eq_left_of_true (by omega)]
      simp only [hirev, show (M - i.1 = 0) ↔ (i.1 = M) by omega]; split_ifs <;> ring
    · rw [dite_eq_right_of_false h0, dite_eq_right_of_false hR,
        dite_eq_right_of_false (by omega), dite_eq_right_of_false (by omega)]
      have hkrev : (⟨(q.rev).1 - 1, by omega⟩ : Fin M) = (⟨q.1 - 1, by omega⟩ : Fin M).rev := by
        ext; simp only [Fin.val_rev]; omega
      rw [hkrev, intertwinedDiffM_rev hM dx i ⟨q.1 - 1, by omega⟩]

/-- Explicit anti-reversed stencil on row `M` (`7 ≤ M`) of `untruncatedIntertwinedDiffM`. -/
theorem untruncatedIntertwinedDiffM_row_last {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) {i : Fin (M + 1)}
    (hiM : i.1 = M) (q : Fin (M + 2)) : untruncatedIntertwinedDiffM M dx i q = dx⁻¹ *
      if q.1 = M + 1 then 18 / 7 else if q.1 = M then -(79 / 28)
      else if q.1 + 1 = M then 3 / 14 else if q.1 + 2 = M then 1 / 28 else 0 := by
  have hi := i.isLt; have hq := q.isLt
  have hirev : (i.rev).1 = 0 := by rw [Fin.val_rev]; omega
  have hqrev : (q.rev).1 = M + 1 - q.1 := by rw [Fin.val_rev]; omega
  have hrev := untruncatedIntertwinedDiffM_rev hM dx i.rev q.rev
  rw [Fin.rev_rev, Fin.rev_rev, untruncatedIntertwinedDiffM_row0 (by omega) dx hirev q.rev,
    hqrev] at hrev
  simp only [show (M + 1 - q.1 = 0) ↔ (q.1 = M + 1) by omega,
    show (M + 1 - q.1 = 1) ↔ (q.1 = M) by omega, show (M + 1 - q.1 = 2) ↔ (q.1 + 1 = M) by omega,
    show (M + 1 - q.1 = 3) ↔ (q.1 + 2 = M) by omega] at hrev; rw [hrev]; split_ifs <;> ring

/-- Exact boundary-drop decomposition of `untruncatedIntertwinedDiffM.mulVec`. -/
theorem untruncatedIntertwinedDiffM_mulVec_eq (M : ℕ) (dx : ℝ) (u : Fin (M + 2) → ℝ) :
    (untruncatedIntertwinedDiffM M dx).mulVec u =
      (intertwinedDiffM M dx).mulVec (fun k : Fin M ↦ u k.castSucc.succ) -
        (18 / (7 * dx) * u 0) • leftBasisVec (M + 1) +
        (18 / (7 * dx) * u (Fin.last (M + 1))) • rightBasisVec (M + 1) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    leftBasisVec_apply, rightBasisVec_apply, Nat.add_sub_cancel]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
  simp only [hlast, untruncatedIntertwinedDiffM_col_zero,
    untruncatedIntertwinedDiffM_castSucc_succ, untruncatedIntertwinedDiffM_col_last]
  have hdiv : 18 / (7 * dx) = dx⁻¹ * (18 / 7 : ℝ) := by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  rw [hdiv]; split_ifs <;> ring

/-- Entrywise left-boundary drop formula at row `0` (`1 ≤ M`). -/
theorem untruncatedIntertwinedDiffM_mulVec_row0 {M : ℕ} (hM : 1 ≤ M) (dx : ℝ)
    (u : Fin (M + 2) → ℝ) : (untruncatedIntertwinedDiffM M dx).mulVec u 0 =
      (intertwinedDiffM M dx).mulVec (fun k : Fin M ↦ u k.castSucc.succ) 0 -
        18 / (7 * dx) * u 0 := by
  rw [untruncatedIntertwinedDiffM_mulVec_eq]
  simp [leftBasisVec_apply, rightBasisVec_apply, show (0 : ℕ) ≠ M by omega]

/-- Entrywise right-boundary drop formula at row `M` (`1 ≤ M`). -/
theorem untruncatedIntertwinedDiffM_mulVec_row_last {M : ℕ} (hM : 1 ≤ M) (dx : ℝ)
    (u : Fin (M + 2) → ℝ) : (untruncatedIntertwinedDiffM M dx).mulVec u (Fin.last M) =
      (intertwinedDiffM M dx).mulVec (fun k : Fin M ↦ u k.castSucc.succ) (Fin.last M) +
        18 / (7 * dx) * u (Fin.last (M + 1)) := by
  rw [untruncatedIntertwinedDiffM_mulVec_eq]
  simp [leftBasisVec_apply, rightBasisVec_apply, Fin.val_last, show M ≠ 0 by omega]

/-- Truncation equivalence: for any surface-extended vector vanishing at both boundary surface
nodes, `untruncatedIntertwinedDiffM` agrees identically with `intertwinedDiffM`. -/
theorem untruncatedIntertwinedDiffM_mulVec_of_boundary_zero {M : ℕ} (dx : ℝ)
    {u : Fin (M + 2) → ℝ} (hu0 : u 0 = 0) (huR : u (Fin.last (M + 1)) = 0) :
    (untruncatedIntertwinedDiffM M dx).mulVec u =
      (intertwinedDiffM M dx).mulVec (fun k : Fin M ↦ u k.castSucc.succ) := by
  rw [untruncatedIntertwinedDiffM_mulVec_eq, hu0, huR]; simp

/-- On any quadratic polynomial (`p.natDegree ≤ 2`) for `7 ≤ M`, `untruncatedIntertwinedDiffM` on
the surface-extended `M`-grid agrees identically with `extrapDiffM` on the interior `M`-grid. -/
theorem untruncatedIntertwinedDiffM_poly_deg2_eq_extrapDiffM {M : ℕ} (hM : 7 ≤ M) (xL dx : ℝ)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) :
    (untruncatedIntertwinedDiffM M dx).mulVec (fun q ↦ p.eval (extendedNodeM xL dx M q)) =
      (extrapDiffM M dx).mulVec (fun k ↦ p.eval (gridNodeM xL dx k)) := by
  let v : Fin M → ℝ := fun k ↦ p.eval (gridNodeM xL dx k)
  have hsub := congr_arg (fun A : Matrix (Fin (M + 1)) (Fin M) ℝ ↦ A.mulVec v)
    (intertwinedDiffM_sub_extrapDiffM_eq hM dx)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    vecOuter_mulVec, vecOuter_mulVec] at hsub
  rw [untruncatedIntertwinedDiffM_mulVec_eq]
  simp only [extendedNodeM_castSucc_succ, extendedNodeM_zero, extendedNodeM_last]
  change (intertwinedDiffM M dx).mulVec v - (18 / (7 * dx) * p.eval xL) • leftBasisVec (M + 1) +
      (18 / (7 * dx) * p.eval (xL + (M : ℝ) * dx)) • rightBasisVec (M + 1) =
    (extrapDiffM M dx).mulVec v
  rw [sub_eq_iff_eq_add'.mp hsub, ← extrapProjL_poly_exact_deg2 hM xL dx hp,
    ← extrapProjR_poly_exact_deg2 hM xL dx hp]
  have hdiv : 18 / (7 * dx) = dx⁻¹ * (18 / 7 : ℝ) := by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdiv, v, gridNodeM_apply]; ring

/-- Global quadratic (`p.natDegree ≤ 2`) polynomial differentiation exactness of
`untruncatedIntertwinedDiffM` at every `N`-grid node `i : Fin (M + 1)` (`7 ≤ M`, `dx ≠ 0`). -/
theorem untruncatedIntertwinedDiffM_poly_exact_deg2 {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (xL : ℝ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) (i : Fin (M + 1)) :
    ((untruncatedIntertwinedDiffM M dx).mulVec
        (fun q ↦ p.eval (extendedNodeM xL dx M q))) i = p.derivative.eval (gridNodeN xL dx i) := by
  rw [untruncatedIntertwinedDiffM_poly_deg2_eq_extrapDiffM hM xL dx hp]
  exact extrapDiffM_poly_exact_deg2 hM hdx xL hp i

/-- Global quadratic (`p.natDegree ≤ 2`) polynomial differentiation exactness of `intertwinedDiffM`
at all `M + 1` nodes of the `N`-grid for every polynomial with `p(xL) = 0` and `p(xL + M * dx) = 0`.
-/
theorem intertwinedDiffM_poly_exact_deg2_of_freeSurface {M : ℕ} (hM : 7 ≤ M) {dx : ℝ}
    (hdx : dx ≠ 0) (xL : ℝ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 2)
    (hL : p.eval xL = 0) (hR : p.eval (xL + (M : ℝ) * dx) = 0) (i : Fin (M + 1)) :
    ((intertwinedDiffM M dx).mulVec (fun k : Fin M ↦ p.eval (gridNodeM xL dx k))) i =
      p.derivative.eval (gridNodeN xL dx i) := by
  have htrunc := untruncatedIntertwinedDiffM_mulVec_of_boundary_zero (M := M) dx
    (u := fun q ↦ p.eval (extendedNodeM xL dx M q)) (by simpa using hL) (by simpa using hR)
  have hfun : (fun k : Fin M ↦ p.eval (extendedNodeM xL dx M k.castSucc.succ)) =
      fun k : Fin M ↦ p.eval (gridNodeM xL dx k) := by ext k; rw [extendedNodeM_castSucc_succ]
  rw [← hfun, ← congr_fun htrunc i]
  exact untruncatedIntertwinedDiffM_poly_exact_deg2 hM hdx xL hp i

/-- Non-vacuity witness for `intertwinedDiffM_poly_exact_deg2_of_freeSurface`: `intertwinedDiffM`
recovers the nonzero boundary slopes `-M * dx` and `M * dx` of `(X - xL)(X - (xL + M * dx))`. -/
theorem intertwinedDiffM_freeSurface_quadratic_witness {M : ℕ} (hM : 7 ≤ M) {dx : ℝ}
    (hdx : dx ≠ 0) (xL : ℝ) :
    let p : Polynomial ℝ :=
      (Polynomial.X - Polynomial.C xL) * (Polynomial.X - Polynomial.C (xL + (M : ℝ) * dx))
    p.natDegree ≤ 2 ∧ p.eval xL = 0 ∧ p.eval (xL + (M : ℝ) * dx) = 0 ∧
      ((intertwinedDiffM M dx).mulVec (fun k : Fin M ↦ p.eval (gridNodeM xL dx k))) 0 =
        -(M : ℝ) * dx ∧
      ((intertwinedDiffM M dx).mulVec (fun k : Fin M ↦ p.eval (gridNodeM xL dx k))) (Fin.last M) =
        (M : ℝ) * dx := by
  intro p
  have hp_deg : p.natDegree ≤ 2 := le_trans Polynomial.natDegree_mul_le
    (add_le_add (Polynomial.natDegree_X_sub_C_le xL)
      (Polynomial.natDegree_X_sub_C_le (xL + (M : ℝ) * dx)))
  have hpL : p.eval xL = 0 := by simp [p]
  have hpR : p.eval (xL + (M : ℝ) * dx) = 0 := by simp [p]
  have hderiv : ∀ x : ℝ, p.derivative.eval x = (x - (xL + (M : ℝ) * dx)) + (x - xL) := fun x ↦ by
    dsimp only [p]; simp [Polynomial.derivative_mul]
  refine ⟨hp_deg, hpL, hpR, ?_, ?_⟩
  · rw [intertwinedDiffM_poly_exact_deg2_of_freeSurface hM hdx xL hp_deg hpL hpR 0,
      gridNodeN_apply, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, hderiv]; ring
  · rw [intertwinedDiffM_poly_exact_deg2_of_freeSurface hM hdx xL hp_deg hpL hpR (Fin.last M),
      gridNodeN_apply, Fin.val_last, hderiv]; ring

/-- Fourth-order (`p.natDegree ≤ 4`) interior polynomial differentiation exactness of
`intertwinedDiffM` on all interior rows `4 ≤ i.1` with `i.1 + 4 ≤ M` (`dx ≠ 0`). -/
theorem intertwinedDiffM_poly_exact_interior_deg4 {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0)
    (xL : ℝ) {p : Polynomial ℝ} (hp : p.natDegree ≤ 4)
    {i : Fin (M + 1)} (hiL : 4 ≤ i.1) (hiR : i.1 + 4 ≤ M) :
    ((intertwinedDiffM M dx).mulVec (fun k : Fin M ↦ p.eval (gridNodeM xL dx k))) i =
      p.derivative.eval (gridNodeN xL dx i) := by
  rw [intertwinedDiffM_mulVec_of_interior M dx _ (by omega) (by omega)]
  exact extrapDiffM_poly_exact_interior_deg4 hdx xL hp hiL hiR

end Papers.arxiv_2209_00713
