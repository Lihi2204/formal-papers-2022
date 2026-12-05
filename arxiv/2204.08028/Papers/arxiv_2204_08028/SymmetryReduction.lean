module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rohollah Bakhshandeh-Chamazkoti and Mohsen Alipour, "Lie symmetries reduction and spectral methods
on the fractional two-dimensional heat equation", arXiv:2204.08028,
https://arxiv.org/abs/2204.08028. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, corrected where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.ErdelyiKober.Similarity
public import Papers.arxiv_2204_08028.HeatEquation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Lie Symmetry Reduction of the $(2 + 1)$-Dimensional Fractional Heat Equation

Formalizes the scaling-group similarity reduction of Bakhshandeh-Chamazkoti and Alipour
(`arXiv:2204.08028`, Section 4, `RevisedNew.tex`, lines 359–449) under standard Lean axioms:

1. **Similarity invariants and $\mathbf{X}_5$ scaling group (`\eqref{inv5}`, lines 363–371)**:
   defines $\xi_1(t, x, y) = x t^{-\beta/\alpha}$, $\xi_2(t, x, y) = y t^{-\beta/\alpha}$, and
   the similarity ansatz $u(t, x, y) = \omega(\xi_1, \xi_2)$, proving exact invariance under the
   one-parameter scaling group
   $(t, x, y) \mapsto (e^{\alpha \varepsilon} t, e^{\beta \varepsilon} x, e^{\beta \varepsilon} y)$
   and annihilation by the characteristic operator
   $\alpha t \partial_t + \beta x \partial_x + \beta y \partial_y$ on $(0, \infty)^3$ for
   $\alpha \ne 0$.
2. **Time-variable and spatial Erdélyi–Kober reductions (`\eqref{pt}`, `\eqref{pxpy}`,
   lines 411–447)**: proves that for $n_\alpha - 1 < \alpha \le n_\alpha$ and
   $n_\beta - 1 < \beta < n_\beta$,
   $$D_t^\alpha u = t^{-\alpha} D_{1 - \alpha, \alpha}^{n_\alpha; \beta/\alpha, \beta/\alpha}
   \omega, \qquad
   D_x^\beta u = x^{-\beta} D_{1 - \beta, \beta}^{n_\beta; -1, 0} \omega, \qquad
   D_y^\beta u = y^{-\beta} D_{1 - \beta, \beta}^{n_\beta; 0, -1} \omega.$$
3. **Main Similarity Reduction Theorem (Theorem 3, `\eqref{heateqreduc}`, lines 373–404)**: proves
   that $u(t, x, y) = \omega(\xi_1, \xi_2)$ satisfies `IsHomogFracHeatSolution α β u posOctant`
   if and only if the reduced Erdélyi–Kober PDE holds on $(0, \infty)^3$ across the full regime
   $n_\alpha - 1 < \alpha \le n_\alpha$ and $n_\beta - 1 < \beta < n_\beta$, together with the
   same-ceiling ($n_\alpha = n_\beta = n$), standing-regime ($0 < \alpha \le 1$, $0 < \beta < 1$),
   and $0 < \alpha, \beta < 1$ specializations plus an explicit joint-hypothesis non-vacuity
   witness.
4. **Unconditional power-monomial reduction, self-similar solution, and counterexamples**:
   evaluates the reduced PDE unconditionally in closed Gamma-ratio form on
   $\omega(z_1, z_2) = z_1^a z_2^b$, constructs an explicit non-trivial self-similar power-law
   solution, and refutes the paper's literal Eqs. `\eqref{pt}`, `\eqref{pxpy}`, and
   `\eqref{heateqreduc}` (`not_literal_paper_heateqreduc`, `not_literal_paper_pt_const_one`,
   `not_literal_paper_px_const_one`, `not_literal_paper_heateqreduc_equiv_rpow_half`).

## Main declarations

- `Papers.arxiv_2204_08028.simXi1`, `Papers.arxiv_2204_08028.simXi2`,
  `Papers.arxiv_2204_08028.similarityAnsatz`
- `Papers.arxiv_2204_08028.x5GroupAction`, `Papers.arxiv_2204_08028.x5CharOp`,
  `Papers.arxiv_2204_08028.simXi1_x5GroupAction`,
  `Papers.arxiv_2204_08028.simXi2_x5GroupAction`,
  `Papers.arxiv_2204_08028.similarityAnsatz_x5GroupAction`,
  `Papers.arxiv_2204_08028.x5CharOp_simXi1`, `Papers.arxiv_2204_08028.x5CharOp_simXi2`,
  `Papers.arxiv_2204_08028.x5CharOp_similarityAnsatz`
- `Papers.arxiv_2204_08028.rlPartialT_similarityAnsatz`,
  `Papers.arxiv_2204_08028.rlPartialX_similarityAnsatz_of_Ioo`,
  `Papers.arxiv_2204_08028.rlPartialY_similarityAnsatz_of_Ioo`
- `Papers.arxiv_2204_08028.isHomogFracHeatSolution_similarityAnsatz_iff`,
  `Papers.arxiv_2204_08028.isHomogFracHeatSolution_similarityAnsatz_iff_same_ceil`,
  `Papers.arxiv_2204_08028.isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioc_Ioo`,
  `Papers.arxiv_2204_08028.isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioo_one`,
  `Papers.arxiv_2204_08028.exists_contDiffAt_ekIntegralExp_witness`,
  `Papers.arxiv_2204_08028.isHomogFracHeatSolution_similarityAnsatz_iff_witness`
- `Papers.arxiv_2204_08028.isHomogFracHeatSolution_similarityAnsatz_rpow_mul_rpow_iff`,
  `Papers.arxiv_2204_08028.isHomogFracHeatSolution_similarityAnsatz_selfSimilar`,
  `Papers.arxiv_2204_08028.exists_nontrivial_selfSimilar_fracHeatSolution`
- `Papers.arxiv_2204_08028.not_literal_paper_heateqreduc`,
  `Papers.arxiv_2204_08028.not_literal_paper_pt_const_one`,
  `Papers.arxiv_2204_08028.not_literal_paper_px_const_one`,
  `Papers.arxiv_2204_08028.not_literal_paper_heateqreduc_equiv_rpow_half`

## Source correspondence

- Section 4, Eq. `\eqref{inv5}` (`RevisedNew.tex`, lines 363–371): `simXi1`, `simXi2`,
  `similarityAnsatz`, `x5GroupAction`, `x5CharOp`, and their invariance/annihilation theorems.
- Section 4, Eqs. `\eqref{pt}`–`\eqref{pxpy}` (`RevisedNew.tex`, lines 411–447):
  `rlPartialT_similarityAnsatz`, `rlPartialX_similarityAnsatz_of_Ioo`,
  `rlPartialY_similarityAnsatz_of_Ioo`, `not_literal_paper_pt_const_one`, and
  `not_literal_paper_px_const_one`.
- Section 4, Theorem 3, Eq. `\eqref{heateqreduc}` (`RevisedNew.tex`, lines 373–404):
  `isHomogFracHeatSolution_similarityAnsatz_iff`,
  `isHomogFracHeatSolution_similarityAnsatz_iff_same_ceil`,
  `isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioc_Ioo`,
  `isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioo_one`,
  `exists_contDiffAt_ekIntegralExp_witness`,
  `isHomogFracHeatSolution_similarityAnsatz_iff_witness`,
  `not_literal_paper_heateqreduc`, and `not_literal_paper_heateqreduc_equiv_rpow_half`.

## Formalization Notes

- Section 4 (`RevisedNew.tex`, line 364) writes $\alpha t \partial_t + \beta t \partial_t +
  \beta y \partial_y$ by typographical slip for $\alpha t \partial_t + \beta x \partial_x +
  \beta y \partial_y$ (matching the characteristic equation $dt/(\alpha t) = dx/(\beta x) =
  dy/(\beta y)$ on line 366).
- Section 4 (`RevisedNew.tex`, lines 377–378 and 423–446) writes $\tau = 1$ in the superscript of
  $\mathcal{P}_{\gamma_1, \gamma_2}^{\tau, n - \nu}$ instead of $\tau = 1 - \alpha$ (respectively
  $\tau = 1 - \beta$), and writes both spatial terms with $(\gamma_1, \gamma_2) = (1, \infty)$
  (exponents $(p_1, p_2) = (1, 0)$) instead of $(p_1, p_2) = (-1, 0)$ for $D_x^\beta$ and
  $(p_1, p_2) = (0, -1)$ for $D_y^\beta$. Moreover, lines 377 and 411 assume a single ceiling
  $n$ for both $\alpha$ and $\beta$, whereas general orders require $n_\alpha = \lceil \alpha
  \rceil_+$ and $n_\beta = \lceil \beta \rceil_+$. See `not_literal_paper_heateqreduc`,
  `not_literal_paper_pt_const_one`, `not_literal_paper_px_const_one`, and
  `not_literal_paper_heateqreduc_equiv_rpow_half`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2204_08028

/-! ### Similarity Invariants, $\mathbf{X}_5$ Scaling Group, and Characteristic Operator -/

/-- First scaling-group similarity invariant $\xi_1(t, x, y) = x t^{-\beta/\alpha}$
(`RevisedNew.tex`, Eq. `\eqref{inv5}`). -/
noncomputable def simXi1 (α β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.1 * p.1 ^ (-β / α)

/-- Definitional unfolding of `simXi1`. -/
lemma simXi1_def (α β : ℝ) (p : ℝ × ℝ × ℝ) :
    simXi1 α β p = p.2.1 * p.1 ^ (-β / α) := rfl

@[simp, grind =] theorem simXi1_apply (α β t x y : ℝ) :
    simXi1 α β (t, x, y) = x * t ^ (-β / α) := rfl

/-- Second scaling-group similarity invariant $\xi_2(t, x, y) = y t^{-\beta/\alpha}$
(`RevisedNew.tex`, Eq. `\eqref{inv5}`). -/
noncomputable def simXi2 (α β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.2 * p.1 ^ (-β / α)

/-- Definitional unfolding of `simXi2`. -/
lemma simXi2_def (α β : ℝ) (p : ℝ × ℝ × ℝ) :
    simXi2 α β p = p.2.2 * p.1 ^ (-β / α) := rfl

@[simp, grind =] theorem simXi2_apply (α β t x y : ℝ) :
    simXi2 α β (t, x, y) = y * t ^ (-β / α) := rfl

/-- Similarity profile ansatz $u(t, x, y) = \omega(\xi_1(t, x, y), \xi_2(t, x, y))$
(`RevisedNew.tex`, Eq. `\eqref{inv5}`). -/
noncomputable def similarityAnsatz (α β : ℝ) (ω : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ω (simXi1 α β p) (simXi2 α β p)

/-- Definitional unfolding of `similarityAnsatz`. -/
lemma similarityAnsatz_def (α β : ℝ) (ω : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    similarityAnsatz α β ω p = ω (simXi1 α β p) (simXi2 α β p) := rfl

@[simp, grind =] theorem similarityAnsatz_apply (α β : ℝ) (ω : ℝ → ℝ → ℝ) (t x y : ℝ) :
    similarityAnsatz α β ω (t, x, y) = ω (x * t ^ (-β / α)) (y * t ^ (-β / α)) := rfl

/-- On `posOctant`, the first similarity invariant $\xi_1(p)$ is strictly positive. -/
theorem simXi1_pos (α β : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) : 0 < simXi1 α β p :=
  mul_pos hp.2.1 (Real.rpow_pos_of_pos hp.1 _)

/-- On `posOctant`, the second similarity invariant $\xi_2(p)$ is strictly positive. -/
theorem simXi2_pos (α β : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) : 0 < simXi2 α β p :=
  mul_pos hp.2.2 (Real.rpow_pos_of_pos hp.1 _)

/-- One-parameter Lie scaling group generated by $\mathbf{X}_5 = \alpha t \partial_t +
\beta x \partial_x + \beta y \partial_y$:
$(t, x, y) \mapsto (e^{\alpha \varepsilon} t, e^{\beta \varepsilon} x, e^{\beta \varepsilon} y)$. -/
noncomputable def x5GroupAction (α β ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp (α * ε) * p.1, Real.exp (β * ε) * p.2.1, Real.exp (β * ε) * p.2.2)

/-- Definitional unfolding of `x5GroupAction`. -/
lemma x5GroupAction_def (α β ε : ℝ) (p : ℝ × ℝ × ℝ) :
    x5GroupAction α β ε p =
      (Real.exp (α * ε) * p.1, Real.exp (β * ε) * p.2.1, Real.exp (β * ε) * p.2.2) := rfl

@[simp, grind =] theorem x5GroupAction_apply (α β ε t x y : ℝ) :
    x5GroupAction α β ε (t, x, y) =
      (Real.exp (α * ε) * t, Real.exp (β * ε) * x, Real.exp (β * ε) * y) := rfl

@[simp, grind =] theorem x5GroupAction_zero (α β : ℝ) (p : ℝ × ℝ × ℝ) :
    x5GroupAction α β 0 p = p := by
  rcases p with ⟨t, x, y⟩
  simp

/-- Additive one-parameter group law for `x5GroupAction`. -/
theorem x5GroupAction_add (α β ε₁ ε₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    x5GroupAction α β (ε₁ + ε₂) p = x5GroupAction α β ε₁ (x5GroupAction α β ε₂ p) := by
  rcases p with ⟨t, x, y⟩
  simp only [x5GroupAction_apply, mul_add, Real.exp_add, mul_assoc]

/-- The positive octant $(0, \infty)^3$ is invariant under `x5GroupAction`. -/
theorem x5GroupAction_mem_posOctant {α β ε : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    x5GroupAction α β ε p ∈ posOctant :=
  ⟨mul_pos (Real.exp_pos _) hp.1, mul_pos (Real.exp_pos _) hp.2.1,
    mul_pos (Real.exp_pos _) hp.2.2⟩

/-- Invariance of `simXi1` under the $\mathbf{X}_5$ scaling group for $\alpha \ne 0$ and
$p.1 > 0$. -/
theorem simXi1_x5GroupAction {α β ε : ℝ} (hα : α ≠ 0) {p : ℝ × ℝ × ℝ} (ht : 0 < p.1) :
    simXi1 α β (x5GroupAction α β ε p) = simXi1 α β p := by
  rcases p with ⟨t, x, y⟩
  dsimp only at ht
  simp only [x5GroupAction_apply, simXi1_apply]
  rw [Real.mul_rpow (Real.exp_pos _).le ht.le, ← Real.exp_mul]
  have hexp : α * ε * (-β / α) = -(β * ε) := by field_simp [hα]
  rw [hexp, Real.exp_neg]
  calc Real.exp (β * ε) * x * ((Real.exp (β * ε))⁻¹ * t ^ (-β / α))
      = (Real.exp (β * ε) * (Real.exp (β * ε))⁻¹) * (x * t ^ (-β / α)) := by ring
    _ = x * t ^ (-β / α) := by rw [mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]

/-- Invariance of `simXi2` under the $\mathbf{X}_5$ scaling group for $\alpha \ne 0$ and
$p.1 > 0$. -/
theorem simXi2_x5GroupAction {α β ε : ℝ} (hα : α ≠ 0) {p : ℝ × ℝ × ℝ} (ht : 0 < p.1) :
    simXi2 α β (x5GroupAction α β ε p) = simXi2 α β p := by
  have h := simXi1_x5GroupAction (α := α) (β := β) (ε := ε) hα (p := (p.1, p.2.2, p.2.1)) ht
  simpa only [simXi1_def, simXi2_def, x5GroupAction_def] using h

/-- Exact $\mathbf{X}_5$-group invariance of `similarityAnsatz α β ω` for $\alpha \ne 0$ and
$p.1 > 0$. -/
theorem similarityAnsatz_x5GroupAction {α β ε : ℝ} (hα : α ≠ 0) (ω : ℝ → ℝ → ℝ)
    {p : ℝ × ℝ × ℝ} (ht : 0 < p.1) :
    similarityAnsatz α β ω (x5GroupAction α β ε p) = similarityAnsatz α β ω p := by
  rw [similarityAnsatz_def, simXi1_x5GroupAction hα ht, simXi2_x5GroupAction hα ht]
  rfl

/-- Characteristic differential operator $\mathbf{X}_5 = \alpha t \partial_t +
\beta x \partial_x + \beta y \partial_y$ associated with the scaling generator (`RevisedNew.tex`,
lines 364–366). -/
noncomputable def x5CharOp (α β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  α * p.1 * deriv (fun s ↦ u (s, p.2.1, p.2.2)) p.1 +
    β * p.2.1 * deriv (fun s ↦ u (p.1, s, p.2.2)) p.2.1 +
    β * p.2.2 * deriv (fun s ↦ u (p.1, p.2.1, s)) p.2.2

/-- Definitional unfolding of `x5CharOp`. -/
lemma x5CharOp_def (α β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    x5CharOp α β u p =
      α * p.1 * deriv (fun s ↦ u (s, p.2.1, p.2.2)) p.1 +
        β * p.2.1 * deriv (fun s ↦ u (p.1, s, p.2.2)) p.2.1 +
        β * p.2.2 * deriv (fun s ↦ u (p.1, p.2.1, s)) p.2.2 := rfl

@[simp, grind =] theorem x5CharOp_apply (α β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    x5CharOp α β u (t, x, y) =
      α * t * deriv (fun s ↦ u (s, x, y)) t +
        β * x * deriv (fun s ↦ u (t, s, y)) x +
        β * y * deriv (fun s ↦ u (t, x, s)) y := rfl

/-- The characteristic operator $\mathbf{X}_5$ annihilates `simXi1` on `posOctant` for
$\alpha \ne 0$. -/
theorem x5CharOp_simXi1 {α β : ℝ} (hα : α ≠ 0) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    x5CharOp α β (simXi1 α β) p = 0 := by
  rcases p with ⟨t, x, y⟩
  obtain ⟨ht, _, _⟩ := hp
  have hdt : HasDerivAt (fun s : ℝ ↦ x * s ^ (-β / α))
      (x * ((-β / α) * t ^ (-β / α - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul x
  have hdx : HasDerivAt (fun s : ℝ ↦ s * t ^ (-β / α)) (1 * t ^ (-β / α)) x :=
    (hasDerivAt_id x).mul_const (t ^ (-β / α))
  have hdy : HasDerivAt (fun _ : ℝ ↦ x * t ^ (-β / α)) 0 y := hasDerivAt_const y _
  have htpow : t * t ^ (-β / α - 1) = t ^ (-β / α) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
    calc t * (t ^ (-β / α) * t⁻¹) = (t * t⁻¹) * t ^ (-β / α) := by ring
      _ = t ^ (-β / α) := by rw [mul_inv_cancel₀ ht.ne', one_mul]
  simp only [x5CharOp_apply, simXi1_apply, hdt.deriv, hdx.deriv, hdy.deriv, mul_zero, add_zero,
    one_mul]
  calc α * t * (x * (-β / α * t ^ (-β / α - 1))) + β * x * t ^ (-β / α)
      = (α * (-β / α)) * x * (t * t ^ (-β / α - 1)) + β * x * t ^ (-β / α) := by ring
    _ = 0 := by rw [mul_div_cancel₀ _ hα, htpow]; ring

/-- The characteristic operator $\mathbf{X}_5$ annihilates `simXi2` on `posOctant` for
$\alpha \ne 0$. -/
theorem x5CharOp_simXi2 {α β : ℝ} (hα : α ≠ 0) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    x5CharOp α β (simXi2 α β) p = 0 := by
  rcases p with ⟨t, x, y⟩
  obtain ⟨ht, hx, hy⟩ := hp
  have h := x5CharOp_simXi1 (α := α) (β := β) hα (p := (t, y, x)) ⟨ht, hy, hx⟩
  simpa only [x5CharOp_apply, simXi1_apply, simXi2_apply, add_right_comm] using h

/-- For every profile $\omega$ differentiable at $(\xi_1(p), \xi_2(p))$, the similarity ansatz
$u = \omega(\xi_1, \xi_2)$ satisfies the first-order characteristic PDE
$(\alpha t \partial_t + \beta x \partial_x + \beta y \partial_y) u = 0$ on `posOctant`. -/
theorem x5CharOp_similarityAnsatz {α β : ℝ} (hα : α ≠ 0) {ω : ℝ → ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant)
    (hω : DifferentiableAt ℝ (Function.uncurry ω) (simXi1 α β p, simXi2 α β p)) :
    x5CharOp α β (similarityAnsatz α β ω) p = 0 := by
  rcases p with ⟨t, x, y⟩
  obtain ⟨ht, _, _⟩ := hp
  have hω' : DifferentiableAt ℝ (Function.uncurry ω) (x * t ^ (-β / α), y * t ^ (-β / α)) := by
    simpa only [simXi1_apply, simXi2_apply] using hω
  set L := fderiv ℝ (Function.uncurry ω) (x * t ^ (-β / α), y * t ^ (-β / α))
  have hdt_pair : HasDerivAt (fun s : ℝ ↦ (x * s ^ (-β / α), y * s ^ (-β / α)))
      (x * ((-β / α) * t ^ (-β / α - 1)), y * ((-β / α) * t ^ (-β / α - 1))) t :=
    (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul x).prodMk
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul y))
  have hdt : HasDerivAt (fun s : ℝ ↦ ω (x * s ^ (-β / α)) (y * s ^ (-β / α)))
      (L (x * ((-β / α) * t ^ (-β / α - 1)), y * ((-β / α) * t ^ (-β / α - 1)))) t := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hω'.hasFDerivAt.comp_hasDerivAt t hdt_pair
  have hdx_pair : HasDerivAt (fun s : ℝ ↦ (s * t ^ (-β / α), y * t ^ (-β / α)))
      (1 * t ^ (-β / α), 0) x :=
    ((hasDerivAt_id x : HasDerivAt (fun s : ℝ ↦ s) 1 x).mul_const (t ^ (-β / α))).prodMk
      (hasDerivAt_const x (y * t ^ (-β / α)) : HasDerivAt (fun _ : ℝ ↦ y * t ^ (-β / α)) 0 x)
  have hdx : HasDerivAt (fun s : ℝ ↦ ω (s * t ^ (-β / α)) (y * t ^ (-β / α)))
      (L (1 * t ^ (-β / α), 0)) x := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hω'.hasFDerivAt.comp_hasDerivAt x hdx_pair
  have hdy_pair : HasDerivAt (fun s : ℝ ↦ (x * t ^ (-β / α), s * t ^ (-β / α)))
      (0, 1 * t ^ (-β / α)) y :=
    (hasDerivAt_const y (x * t ^ (-β / α)) : HasDerivAt (fun _ : ℝ ↦ x * t ^ (-β / α)) 0 y).prodMk
      ((hasDerivAt_id y : HasDerivAt (fun s : ℝ ↦ s) 1 y).mul_const (t ^ (-β / α)))
  have hdy : HasDerivAt (fun s : ℝ ↦ ω (x * t ^ (-β / α)) (s * t ^ (-β / α)))
      (L (0, 1 * t ^ (-β / α))) y := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hω'.hasFDerivAt.comp_hasDerivAt y hdy_pair
  have htpow : t * t ^ (-β / α - 1) = t ^ (-β / α) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
    calc t * (t ^ (-β / α) * t⁻¹) = (t * t⁻¹) * t ^ (-β / α) := by ring
      _ = t ^ (-β / α) := by rw [mul_inv_cancel₀ ht.ne', one_mul]
  have hvec :
      (α * t) • (x * (-β / α * t ^ (-β / α - 1)), y * (-β / α * t ^ (-β / α - 1))) +
        (β * x) • (1 * t ^ (-β / α), (0 : ℝ)) +
        (β * y) • ((0 : ℝ), 1 * t ^ (-β / α)) = 0 := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_zero, add_zero,
        one_mul]
      calc α * t * (x * (-β / α * t ^ (-β / α - 1))) + β * x * t ^ (-β / α)
          = (α * (-β / α)) * x * (t * t ^ (-β / α - 1)) + β * x * t ^ (-β / α) := by ring
        _ = 0 := by rw [mul_div_cancel₀ _ hα, htpow]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_zero, add_zero,
        one_mul]
      calc α * t * (y * (-β / α * t ^ (-β / α - 1))) + β * y * t ^ (-β / α)
          = (α * (-β / α)) * y * (t * t ^ (-β / α - 1)) + β * y * t ^ (-β / α) := by ring
        _ = 0 := by rw [mul_div_cancel₀ _ hα, htpow]; ring
  simp only [x5CharOp_apply, similarityAnsatz_apply, hdt.deriv, hdx.deriv, hdy.deriv]
  calc α * t * L (x * (-β / α * t ^ (-β / α - 1)), y * (-β / α * t ^ (-β / α - 1))) +
        β * x * L (1 * t ^ (-β / α), 0) + β * y * L (0, 1 * t ^ (-β / α))
      = L ((α * t) • (x * (-β / α * t ^ (-β / α - 1)), y * (-β / α * t ^ (-β / α - 1))) +
          (β * x) • (1 * t ^ (-β / α), (0 : ℝ)) +
          (β * y) • ((0 : ℝ), 1 * t ^ (-β / α))) := by
          simp only [map_add, map_smul, smul_eq_mul]
    _ = 0 := by rw [hvec, map_zero]

/-! ### Time-Variable and Spatial Erdélyi–Kober Similarity Reductions -/

/-- **Time-variable Erdélyi–Kober similarity reduction (`RevisedNew.tex`, Eq. `\eqref{pt}`,
line 441)** for non-integer order $n_\alpha - 1 < \alpha < n_\alpha$ at $t > 0$. -/
theorem rlPartialT_similarityAnsatz_of_Ioo {nα : ℕ} {α β t x y : ℝ} {ω : ℝ → ℝ → ℝ}
    (hα_lo : (nα : ℝ) - 1 < α) (hα_hi : α < (nα : ℝ)) (ht : 0 < t)
    (hcd : ContDiffAt ℝ nα
      (Function.uncurry (ekIntegralExp 1 ((nα : ℝ) - α) (β / α) (β / α) ω))
      (simXi1 α β (t, x, y), simXi2 α β (t, x, y))) :
    rlPartialT α (similarityAnsatz α β ω) (t, x, y) =
      t ^ (-α) * ekDerivExp nα (1 - α) α (β / α) (β / α) ω
        (simXi1 α β (t, x, y)) (simXi2 α β (t, x, y)) := by
  have hneg : -(β / α) = -β / α := (neg_div α β).symm
  have hcd' : ContDiffAt ℝ nα
      (Function.uncurry (ekIntegralExp 1 ((nα : ℝ) - α) (β / α) (β / α) ω))
      (x * t ^ (-(β / α)), y * t ^ (-(β / α))) := by
    simpa only [simXi1_apply, simXi2_apply, hneg] using hcd
  rw [rlPartialT_def]
  simp only [similarityAnsatz_apply, ← hneg]
  rw [rlDeriv0_of_Ioo hα_lo hα_hi,
    riemannLiouvilleDerivOrder_comp_similarity_rpow hα_hi ht hcd',
    simXi1_apply, simXi2_apply, hneg]

/-- **Integer-order time-variable similarity reduction** for $\alpha = n_\alpha \in \mathbb{N}$
at $t > 0$. -/
theorem rlPartialT_similarityAnsatz_nat (nα : ℕ) {β t x y : ℝ} {ω : ℝ → ℝ → ℝ} (ht : 0 < t)
    (hcd : ContDiffAt ℝ nα (Function.uncurry ω)
      (simXi1 (nα : ℝ) β (t, x, y), simXi2 (nα : ℝ) β (t, x, y))) :
    rlPartialT (nα : ℝ) (similarityAnsatz (nα : ℝ) β ω) (t, x, y) =
      t ^ (-(nα : ℝ)) *
        ekDerivExp nα (1 - (nα : ℝ)) (nα : ℝ) (β / (nα : ℝ)) (β / (nα : ℝ)) ω
          (simXi1 (nα : ℝ) β (t, x, y)) (simXi2 (nα : ℝ) β (t, x, y)) := by
  have hneg : -(β / (nα : ℝ)) = -β / (nα : ℝ) := (neg_div (nα : ℝ) β).symm
  have hcd' : ContDiffAt ℝ nα (Function.uncurry ω)
      (x * t ^ (-(β / (nα : ℝ))), y * t ^ (-(β / (nα : ℝ)))) := by
    simpa only [simXi1_apply, simXi2_apply, hneg] using hcd
  rw [rlPartialT_def, rlDeriv0_nat]
  have hev : (fun s : ℝ ↦ similarityAnsatz (nα : ℝ) β ω (s, x, y)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ s ^ ((nα : ℝ) - (nα : ℝ)) *
        ω (x * s ^ (-(β / (nα : ℝ)))) (y * s ^ (-(β / (nα : ℝ)))) := by
    filter_upwards [Ioi_mem_nhds ht] with s _
    simp only [similarityAnsatz_apply, sub_self, Real.rpow_zero, one_mul, hneg]
  rw [hev.iteratedDeriv_eq nα, iteratedDeriv_rpow_mul_similarity ht hcd', ekDerivExp_def,
    sub_self, show ekIntegralExp (1 - (nα : ℝ) + (nα : ℝ)) 0 (β / (nα : ℝ)) (β / (nα : ℝ)) ω = ω
      from funext fun _ ↦ funext fun _ ↦ ekIntegralExp_zero _ _ _ _ _ _,
    simXi1_apply, simXi2_apply, hneg]

/-- **Unified time-variable Erdélyi–Kober similarity reduction (`RevisedNew.tex`,
Eq. `\eqref{pt}`)**: holds across the full half-open regime $n_\alpha - 1 < \alpha \le n_\alpha$
($t > 0$). -/
theorem rlPartialT_similarityAnsatz {nα : ℕ} {α β t x y : ℝ} {ω : ℝ → ℝ → ℝ}
    (hα_lo : (nα : ℝ) - 1 < α) (hα_hi : α ≤ (nα : ℝ)) (ht : 0 < t)
    (hcd : ContDiffAt ℝ nα
      (Function.uncurry (ekIntegralExp 1 ((nα : ℝ) - α) (β / α) (β / α) ω))
      (simXi1 α β (t, x, y), simXi2 α β (t, x, y))) :
    rlPartialT α (similarityAnsatz α β ω) (t, x, y) =
      t ^ (-α) * ekDerivExp nα (1 - α) α (β / α) (β / α) ω
        (simXi1 α β (t, x, y)) (simXi2 α β (t, x, y)) := by
  rcases lt_or_eq_of_le hα_hi with hlt | rfl
  · exact rlPartialT_similarityAnsatz_of_Ioo hα_lo hlt ht hcd
  · have hcd' : ContDiffAt ℝ nα (Function.uncurry ω)
        (simXi1 (nα : ℝ) β (t, x, y), simXi2 (nα : ℝ) β (t, x, y)) := by
      have hek : ekIntegralExp 1 ((nα : ℝ) - (nα : ℝ)) (β / (nα : ℝ)) (β / (nα : ℝ)) ω = ω := by
        rw [sub_self]; ext _ _; exact ekIntegralExp_zero _ _ _ _ _ _
      rwa [hek] at hcd
    exact rlPartialT_similarityAnsatz_nat nα ht hcd'

/-- **First-coordinate spatial Erdélyi–Kober similarity reduction (corrected `\eqref{pxpy}`,
line 445)**: for $n_\beta - 1 < \beta < n_\beta$ and $(t, x, y) \in \mathrm{posOctant}$,
$$D_x^\beta (\omega(\xi_1, \xi_2)) =
x^{-\beta} \bigl(D_{1 - \beta, \beta}^{n_\beta; -1, 0} \omega\bigr)(\xi_1, \xi_2).$$ -/
theorem rlPartialX_similarityAnsatz_of_Ioo {nβ : ℕ} {α β t x y : ℝ} {ω : ℝ → ℝ → ℝ}
    (hβ_lo : (nβ : ℝ) - 1 < β) (hβ_hi : β < (nβ : ℝ)) (hp : (t, x, y) ∈ posOctant)
    (hcd : ContDiffAt ℝ nβ
      (fun w₁ ↦ ekIntegralExp 1 ((nβ : ℝ) - β) (-1) 0 ω w₁ (simXi2 α β (t, x, y)))
      (simXi1 α β (t, x, y))) :
    rlPartialX β (similarityAnsatz α β ω) (t, x, y) =
      x ^ (-β) * ekDerivExp nβ (1 - β) β (-1) 0 ω
        (simXi1 α β (t, x, y)) (simXi2 α β (t, x, y)) := by
  obtain ⟨ht, hx, _⟩ := hp
  dsimp only at ht hx
  have hneg : -(β / α) = -β / α := (neg_div α β).symm
  have hcd' : ContDiffAt ℝ nβ
      (fun w₁ ↦ ekIntegralExp 1 ((nβ : ℝ) - β) (-1) 0 ω w₁ (y * t ^ (-(β / α))))
      (x * t ^ (-(β / α))) := by
    simpa only [simXi1_apply, simXi2_apply, hneg] using hcd
  rw [rlPartialX_def]
  simp only [similarityAnsatz_apply, ← hneg]
  rw [rlDeriv0_of_Ioo hβ_lo hβ_hi,
    riemannLiouvilleDerivOrder_fst_similarity_eq_ekDerivExp hβ_hi hx ht hcd',
    simXi1_apply, simXi2_apply, hneg]
  rw [Real.mul_rpow hx.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le]
  have hcancel : t ^ (-β / α * β) * t ^ (-β / α * -β) = 1 := by
    rw [← Real.rpow_add ht, show -β / α * β + -β / α * -β = 0 by ring, Real.rpow_zero]
  calc t ^ (-β / α * β) * (x ^ (-β) * t ^ (-β / α * -β) *
        ekDerivExp nβ (1 - β) β (-1) 0 ω (x * t ^ (-β / α)) (y * t ^ (-β / α)))
      = (t ^ (-β / α * β) * t ^ (-β / α * -β)) * (x ^ (-β) *
          ekDerivExp nβ (1 - β) β (-1) 0 ω (x * t ^ (-β / α)) (y * t ^ (-β / α))) := by ring
    _ = x ^ (-β) * ekDerivExp nβ (1 - β) β (-1) 0 ω (x * t ^ (-β / α)) (y * t ^ (-β / α)) := by
        rw [hcancel, one_mul]

/-- **Second-coordinate spatial Erdélyi–Kober similarity reduction (corrected `\eqref{pxpy}`,
line 446)**: for $n_\beta - 1 < \beta < n_\beta$ and $(t, x, y) \in \mathrm{posOctant}$,
$$D_y^\beta (\omega(\xi_1, \xi_2)) =
y^{-\beta} \bigl(D_{1 - \beta, \beta}^{n_\beta; 0, -1} \omega\bigr)(\xi_1, \xi_2).$$ -/
theorem rlPartialY_similarityAnsatz_of_Ioo {nβ : ℕ} {α β t x y : ℝ} {ω : ℝ → ℝ → ℝ}
    (hβ_lo : (nβ : ℝ) - 1 < β) (hβ_hi : β < (nβ : ℝ)) (hp : (t, x, y) ∈ posOctant)
    (hcd : ContDiffAt ℝ nβ
      (fun w₂ ↦ ekIntegralExp 1 ((nβ : ℝ) - β) 0 (-1) ω (simXi1 α β (t, x, y)) w₂)
      (simXi2 α β (t, x, y))) :
    rlPartialY β (similarityAnsatz α β ω) (t, x, y) =
      y ^ (-β) * ekDerivExp nβ (1 - β) β 0 (-1) ω
        (simXi1 α β (t, x, y)) (simXi2 α β (t, x, y)) := by
  obtain ⟨ht, _, hy⟩ := hp
  dsimp only at ht hy
  have hneg : -(β / α) = -β / α := (neg_div α β).symm
  have hcd' : ContDiffAt ℝ nβ
      (fun w₂ ↦ ekIntegralExp 1 ((nβ : ℝ) - β) 0 (-1) ω (x * t ^ (-(β / α))) w₂)
      (y * t ^ (-(β / α))) := by
    simpa only [simXi1_apply, simXi2_apply, hneg] using hcd
  rw [rlPartialY_def]
  simp only [similarityAnsatz_apply, ← hneg]
  rw [rlDeriv0_of_Ioo hβ_lo hβ_hi,
    riemannLiouvilleDerivOrder_snd_similarity_eq_ekDerivExp hβ_hi hy ht hcd',
    simXi1_apply, simXi2_apply, hneg]
  rw [Real.mul_rpow hy.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le]
  have hcancel : t ^ (-β / α * β) * t ^ (-β / α * -β) = 1 := by
    rw [← Real.rpow_add ht, show -β / α * β + -β / α * -β = 0 by ring, Real.rpow_zero]
  calc t ^ (-β / α * β) * (y ^ (-β) * t ^ (-β / α * -β) *
        ekDerivExp nβ (1 - β) β 0 (-1) ω (x * t ^ (-β / α)) (y * t ^ (-β / α)))
      = (t ^ (-β / α * β) * t ^ (-β / α * -β)) * (y ^ (-β) *
          ekDerivExp nβ (1 - β) β 0 (-1) ω (x * t ^ (-β / α)) (y * t ^ (-β / α))) := by ring
    _ = y ^ (-β) * ekDerivExp nβ (1 - β) β 0 (-1) ω (x * t ^ (-β / α)) (y * t ^ (-β / α)) := by
        rw [hcancel, one_mul]

/-! ### Main Similarity Reduction Theorem (Theorem 3, `\eqref{heateqreduc}`) -/

/-- **Main Similarity Reduction Theorem (`RevisedNew.tex`, Theorem 3, ,
Eq. `\eqref{heateqreduc}`)**: for general orders $n_\alpha - 1 < \alpha \le n_\alpha$ and
$n_\beta - 1 < \beta < n_\beta$, the similarity profile $u(t, x, y) = \omega(\xi_1, \xi_2)$
solves the homogeneous $(2 + 1)$-dimensional Riemann–Liouville fractional heat equation on
`posOctant` if and only if
$$\bigl(D_{1 - \alpha, \alpha}^{n_\alpha; \beta/\alpha, \beta/\alpha} \omega\bigr)(\xi_1, \xi_2) =
t^\alpha \Bigl(x^{-\beta} \bigl(D_{1 - \beta, \beta}^{n_\beta; -1, 0} \omega\bigr)(\xi_1, \xi_2) +
y^{-\beta} \bigl(D_{1 - \beta, \beta}^{n_\beta; 0, -1} \omega\bigr)(\xi_1, \xi_2)\Bigr)$$
holds at every $(t, x, y) \in \mathrm{posOctant}$. -/
theorem isHomogFracHeatSolution_similarityAnsatz_iff {nα nβ : ℕ} {α β : ℝ} {ω : ℝ → ℝ → ℝ}
    (hα_lo : (nα : ℝ) - 1 < α) (hα_hi : α ≤ (nα : ℝ))
    (hβ_lo : (nβ : ℝ) - 1 < β) (hβ_hi : β < (nβ : ℝ))
    (hcdt : ∀ p ∈ posOctant, ContDiffAt ℝ nα
      (Function.uncurry (ekIntegralExp 1 ((nα : ℝ) - α) (β / α) (β / α) ω))
      (simXi1 α β p, simXi2 α β p))
    (hcdx : ∀ p ∈ posOctant, ContDiffAt ℝ nβ
      (fun w₁ ↦ ekIntegralExp 1 ((nβ : ℝ) - β) (-1) 0 ω w₁ (simXi2 α β p))
      (simXi1 α β p))
    (hcdy : ∀ p ∈ posOctant, ContDiffAt ℝ nβ
      (fun w₂ ↦ ekIntegralExp 1 ((nβ : ℝ) - β) 0 (-1) ω (simXi1 α β p) w₂)
      (simXi2 α β p)) :
    IsHomogFracHeatSolution α β (similarityAnsatz α β ω) posOctant ↔
      ∀ p ∈ posOctant,
        ekDerivExp nα (1 - α) α (β / α) (β / α) ω (simXi1 α β p) (simXi2 α β p) =
          p.1 ^ α *
            (p.2.1 ^ (-β) * ekDerivExp nβ (1 - β) β (-1) 0 ω (simXi1 α β p) (simXi2 α β p) +
              p.2.2 ^ (-β) * ekDerivExp nβ (1 - β) β 0 (-1) ω (simXi1 α β p) (simXi2 α β p)) := by
  rw [isHomogFracHeatSolution_iff]
  refine forall₂_congr fun ⟨t, x, y⟩ hp ↦ ?_
  have ht : 0 < t := hp.1
  rw [rlPartialT_similarityAnsatz hα_lo hα_hi ht (hcdt (t, x, y) hp),
    rlPartialX_similarityAnsatz_of_Ioo hβ_lo hβ_hi hp (hcdx (t, x, y) hp),
    rlPartialY_similarityAnsatz_of_Ioo hβ_lo hβ_hi hp (hcdy (t, x, y) hp)]
  have hmul1 : t ^ α * t ^ (-α) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hmul2 : t ^ (-α) * t ^ α = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  constructor
  · intro h
    have h' := congrArg (fun r ↦ t ^ α * r) h
    rwa [← mul_assoc, hmul1, one_mul] at h'
  · intro h
    rw [h, ← mul_assoc, hmul2, one_mul]

/-- **Same-ceiling specialization of Theorem 3 (`RevisedNew.tex`, line 411)**: for
$n - 1 < \alpha \le n$ and $n - 1 < \beta < n$, the reduced PDE holds with common ceiling $n$. -/
theorem isHomogFracHeatSolution_similarityAnsatz_iff_same_ceil {n : ℕ} {α β : ℝ}
    {ω : ℝ → ℝ → ℝ} (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α ≤ (n : ℝ))
    (hβ_lo : (n : ℝ) - 1 < β) (hβ_hi : β < (n : ℝ))
    (hcdt : ∀ p ∈ posOctant, ContDiffAt ℝ n
      (Function.uncurry (ekIntegralExp 1 ((n : ℝ) - α) (β / α) (β / α) ω))
      (simXi1 α β p, simXi2 α β p))
    (hcdx : ∀ p ∈ posOctant, ContDiffAt ℝ n
      (fun w₁ ↦ ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 ω w₁ (simXi2 α β p))
      (simXi1 α β p))
    (hcdy : ∀ p ∈ posOctant, ContDiffAt ℝ n
      (fun w₂ ↦ ekIntegralExp 1 ((n : ℝ) - β) 0 (-1) ω (simXi1 α β p) w₂)
      (simXi2 α β p)) :
    IsHomogFracHeatSolution α β (similarityAnsatz α β ω) posOctant ↔
      ∀ p ∈ posOctant,
        ekDerivExp n (1 - α) α (β / α) (β / α) ω (simXi1 α β p) (simXi2 α β p) =
          p.1 ^ α *
            (p.2.1 ^ (-β) * ekDerivExp n (1 - β) β (-1) 0 ω (simXi1 α β p) (simXi2 α β p) +
              p.2.2 ^ (-β) * ekDerivExp n (1 - β) β 0 (-1) ω (simXi1 α β p) (simXi2 α β p)) :=
  isHomogFracHeatSolution_similarityAnsatz_iff hα_lo hα_hi hβ_lo hβ_hi hcdt hcdx hcdy

/-- **Standing-regime ($0 < \alpha \le 1$, $0 < \beta < 1$) specialization of Theorem 3**:
covers the exact standing parameter range, including the integer time-order endpoint
$\alpha = 1$. -/
theorem isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioc_Ioo {α β : ℝ} {ω : ℝ → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hcdt : ∀ p ∈ posOctant, ContDiffAt ℝ 1
      (Function.uncurry (ekIntegralExp 1 (1 - α) (β / α) (β / α) ω))
      (simXi1 α β p, simXi2 α β p))
    (hcdx : ∀ p ∈ posOctant, ContDiffAt ℝ 1
      (fun w₁ ↦ ekIntegralExp 1 (1 - β) (-1) 0 ω w₁ (simXi2 α β p))
      (simXi1 α β p))
    (hcdy : ∀ p ∈ posOctant, ContDiffAt ℝ 1
      (fun w₂ ↦ ekIntegralExp 1 (1 - β) 0 (-1) ω (simXi1 α β p) w₂)
      (simXi2 α β p)) :
    IsHomogFracHeatSolution α β (similarityAnsatz α β ω) posOctant ↔
      ∀ p ∈ posOctant,
        ekDerivExp 1 (1 - α) α (β / α) (β / α) ω (simXi1 α β p) (simXi2 α β p) =
          p.1 ^ α *
            (p.2.1 ^ (-β) * ekDerivExp 1 (1 - β) β (-1) 0 ω (simXi1 α β p) (simXi2 α β p) +
              p.2.2 ^ (-β) * ekDerivExp 1 (1 - β) β 0 (-1) ω (simXi1 α β p) (simXi2 α β p)) :=
  isHomogFracHeatSolution_similarityAnsatz_iff_same_ceil (n := 1)
    (by norm_num; exact hα0) (by norm_num; exact hα1)
    (by norm_num; exact hβ0) (by norm_num; exact hβ1)
    (by simpa using hcdt) (by simpa using hcdx) (by simpa using hcdy)

/-- **Unit-ceiling ($n = 1$) specialization of Theorem 3**: for $0 < \alpha < 1$ and
$0 < \beta < 1$. -/
theorem isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioo_one {α β : ℝ} {ω : ℝ → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hcdt : ∀ p ∈ posOctant, ContDiffAt ℝ 1
      (Function.uncurry (ekIntegralExp 1 (1 - α) (β / α) (β / α) ω))
      (simXi1 α β p, simXi2 α β p))
    (hcdx : ∀ p ∈ posOctant, ContDiffAt ℝ 1
      (fun w₁ ↦ ekIntegralExp 1 (1 - β) (-1) 0 ω w₁ (simXi2 α β p))
      (simXi1 α β p))
    (hcdy : ∀ p ∈ posOctant, ContDiffAt ℝ 1
      (fun w₂ ↦ ekIntegralExp 1 (1 - β) 0 (-1) ω (simXi1 α β p) w₂)
      (simXi2 α β p)) :
    IsHomogFracHeatSolution α β (similarityAnsatz α β ω) posOctant ↔
      ∀ p ∈ posOctant,
        ekDerivExp 1 (1 - α) α (β / α) (β / α) ω (simXi1 α β p) (simXi2 α β p) =
          p.1 ^ α *
            (p.2.1 ^ (-β) * ekDerivExp 1 (1 - β) β (-1) 0 ω (simXi1 α β p) (simXi2 α β p) +
              p.2.2 ^ (-β) * ekDerivExp 1 (1 - β) β 0 (-1) ω (simXi1 α β p) (simXi2 α β p)) :=
  isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioc_Ioo hα0 hα1.le hβ0 hβ1 hcdt hcdx hcdy

private theorem contDiffAt_ekIntegralExp_rpow_mul_rpow {α β a b : ℝ}
    (hα1 : α ≤ 1) (hβ1 : β < 1)
    (hσ : 0 < 1 - (a + b) * (β / α)) (ha : -1 < a) (hb : -1 < b) :
    (∀ p ∈ posOctant, ContDiffAt ℝ 1
      (Function.uncurry (ekIntegralExp 1 (1 - α) (β / α) (β / α)
        (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b)))
      (simXi1 α β p, simXi2 α β p)) ∧
    (∀ p ∈ posOctant, ContDiffAt ℝ 1
      (fun w₁ ↦ ekIntegralExp 1 (1 - β) (-1) 0 (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b) w₁ (simXi2 α β p))
      (simXi1 α β p)) ∧
    (∀ p ∈ posOctant, ContDiffAt ℝ 1
      (fun w₂ ↦ ekIntegralExp 1 (1 - β) 0 (-1) (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b) (simXi1 α β p) w₂)
      (simXi2 α β p)) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hz₁ : 0 < simXi1 α β p := simXi1_pos α β hp
    have hz₂ : 0 < simXi2 α β p := simXi2_pos α β hp
    have hbase : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ q.1 ^ a * q.2 ^ b)
        (simXi1 α β p, simXi2 α β p) :=
      (contDiffAt_fst.rpow_const_of_ne hz₁.ne').mul (contDiffAt_snd.rpow_const_of_ne hz₂.ne')
    rcases lt_or_eq_of_le hα1 with hlt | rfl
    · have hσ' : 0 < 1 - (a * (β / α) + b * (β / α)) := by linarith
      exact (contDiffAt_const.mul hbase).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hz₁, hz₂⟩) fun q hq ↦
          ekIntegralExp_rpow_mul_rpow (sub_pos.mpr hlt) hq.1 hq.2 hσ')
    · exact hbase.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun ⟨w₁, w₂⟩ ↦ by
        simp only [Function.uncurry_apply_pair, sub_self, ekIntegralExp_zero]
  · have hz₁ : 0 < simXi1 α β p := simXi1_pos α β hp
    have hz₂ : 0 < simXi2 α β p := simXi2_pos α β hp
    exact (contDiffAt_const.mul
      ((contDiffAt_id.rpow_const_of_ne hz₁.ne').mul contDiffAt_const)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hz₁) fun w₁ hw₁ ↦
          ekIntegralExp_rpow_mul_rpow (sub_pos.mpr hβ1) hw₁ hz₂ (by linarith))
  · have hz₁ : 0 < simXi1 α β p := simXi1_pos α β hp
    have hz₂ : 0 < simXi2 α β p := simXi2_pos α β hp
    exact (contDiffAt_const.mul
      (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hz₂.ne'))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hz₂) fun w₂ hw₂ ↦
          ekIntegralExp_rpow_mul_rpow (sub_pos.mpr hβ1) hz₁ hw₂ (by linarith))

/-- **Joint-hypothesis non-vacuity witness for Theorem 3**: the non-constant profile
$\omega(z_1, z_2) = z_1^{1/4} z_2^{1/4}$ with $\alpha = \beta = 1/2$ simultaneously satisfies all
three Erdélyi–Kober $C^1$ regularity hypotheses of
`isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioo_one` on `posOctant`. -/
theorem exists_contDiffAt_ekIntegralExp_witness :
    ∃ (α β : ℝ) (ω : ℝ → ℝ → ℝ),
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
        ω 1 1 ≠ ω 2 1 ∧
        (∀ p ∈ posOctant, ContDiffAt ℝ 1
          (Function.uncurry (ekIntegralExp 1 (1 - α) (β / α) (β / α) ω))
          (simXi1 α β p, simXi2 α β p)) ∧
        (∀ p ∈ posOctant, ContDiffAt ℝ 1
          (fun w₁ ↦ ekIntegralExp 1 (1 - β) (-1) 0 ω w₁ (simXi2 α β p))
          (simXi1 α β p)) ∧
        (∀ p ∈ posOctant, ContDiffAt ℝ 1
          (fun w₂ ↦ ekIntegralExp 1 (1 - β) 0 (-1) ω (simXi1 α β p) w₂)
          (simXi2 α β p)) := by
  have hcd := contDiffAt_ekIntegralExp_rpow_mul_rpow
    (α := 1 / 2) (β := 1 / 2) (a := 1 / 4) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 / 2, 1 / 2, fun z₁ z₂ ↦ z₁ ^ (1 / 4 : ℝ) * z₂ ^ (1 / 4 : ℝ),
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, hcd.1, hcd.2.1, hcd.2.2⟩
  simp only [Real.one_rpow, mul_one]
  exact (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4)).ne

/-- Concrete instantiation of `isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioo_one` on the
non-constant profile $\omega(z_1, z_2) = z_1^{1/4} z_2^{1/4}$ at $\alpha = \beta = 1/2$. -/
theorem isHomogFracHeatSolution_similarityAnsatz_iff_witness :
    IsHomogFracHeatSolution (1 / 2) (1 / 2)
        (similarityAnsatz (1 / 2) (1 / 2) (fun z₁ z₂ ↦ z₁ ^ (1 / 4 : ℝ) * z₂ ^ (1 / 4 : ℝ)))
        posOctant ↔
      ∀ p ∈ posOctant,
        ekDerivExp 1 (1 - 1 / 2) (1 / 2) ((1 / 2) / (1 / 2)) ((1 / 2) / (1 / 2))
            (fun z₁ z₂ ↦ z₁ ^ (1 / 4 : ℝ) * z₂ ^ (1 / 4 : ℝ))
            (simXi1 (1 / 2) (1 / 2) p) (simXi2 (1 / 2) (1 / 2) p) =
          p.1 ^ (1 / 2 : ℝ) *
            (p.2.1 ^ (-(1 / 2 : ℝ)) *
                ekDerivExp 1 (1 - 1 / 2) (1 / 2) (-1) 0
                  (fun z₁ z₂ ↦ z₁ ^ (1 / 4 : ℝ) * z₂ ^ (1 / 4 : ℝ))
                  (simXi1 (1 / 2) (1 / 2) p) (simXi2 (1 / 2) (1 / 2) p) +
              p.2.2 ^ (-(1 / 2 : ℝ)) *
                ekDerivExp 1 (1 - 1 / 2) (1 / 2) 0 (-1)
                  (fun z₁ z₂ ↦ z₁ ^ (1 / 4 : ℝ) * z₂ ^ (1 / 4 : ℝ))
                  (simXi1 (1 / 2) (1 / 2) p) (simXi2 (1 / 2) (1 / 2) p)) := by
  have hcd := contDiffAt_ekIntegralExp_rpow_mul_rpow
    (α := 1 / 2) (β := 1 / 2) (a := 1 / 4) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact isHomogFracHeatSolution_similarityAnsatz_iff_of_Ioo_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcd.1 hcd.2.1 hcd.2.2

/-! ### Unconditional Power-Monomial Similarity Reduction and Self-Similar Solution -/

/-- Unconditional Gamma-ratio evaluation of `rlPartialT` on the bivariate power-monomial similarity
ansatz $\omega(z_1, z_2) = z_1^a z_2^b$ on `posOctant` without external $C^n$ hypotheses. -/
theorem rlPartialT_similarityAnsatz_rpow_mul_rpow {nα : ℕ} {α β a b : ℝ}
    (hα_lo : (nα : ℝ) - 1 < α) (hα_hi : α < (nα : ℝ))
    (hσ : 0 < 1 - (a + b) * (β / α)) (hσα : 0 < 1 - α - (a + b) * (β / α))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    rlPartialT α (similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b)) p =
      p.1 ^ (-α) *
        (Real.Gamma (1 - (a + b) * (β / α)) / Real.Gamma (1 - α - (a + b) * (β / α)) *
          (simXi1 α β p ^ a * simXi2 α β p ^ b)) := by
  rcases p with ⟨t, x, y⟩
  obtain ⟨ht, hx, hy⟩ := hp
  have hneg : -(β / α) = -β / α := (neg_div α β).symm
  rw [rlPartialT_def]
  simp only [similarityAnsatz_apply, ← hneg]
  rw [rlDeriv0_of_Ioo hα_lo hα_hi,
    riemannLiouvilleDerivOrder_comp_similarity_rpow_mul_rpow_eq_gamma hx hy ht hα_hi hσ hσα,
    simXi1_apply, simXi2_apply, hneg]

/-- Unconditional Gamma-ratio evaluation of `rlPartialX` on the bivariate power-monomial similarity
ansatz $\omega(z_1, z_2) = z_1^a z_2^b$ on `posOctant` without external $C^n$ hypotheses. -/
theorem rlPartialX_similarityAnsatz_rpow_mul_rpow {nβ : ℕ} {α β a b : ℝ}
    (hβ_lo : (nβ : ℝ) - 1 < β) (hβ_hi : β < (nβ : ℝ))
    (ha : -1 < a) (hGamma : ∀ k : ℕ, a + 1 - β ≠ -(k : ℝ))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    rlPartialX β (similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b)) p =
      p.2.1 ^ (-β) *
        (Real.Gamma (a + 1) / Real.Gamma (a + 1 - β) *
          (simXi1 α β p ^ a * simXi2 α β p ^ b)) := by
  rcases p with ⟨t, x, y⟩
  obtain ⟨ht, hx, _⟩ := hp
  have htp : 0 < t ^ (-β / α) := Real.rpow_pos_of_pos ht _
  have heq : EqOn
      (fun s : ℝ ↦ similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b) (t, s, y))
      (fun s : ℝ ↦ s ^ a * ((t ^ (-β / α)) ^ a * (y * t ^ (-β / α)) ^ b)) (Ioo 0 (x + 1)) :=
    fun s hs ↦ by
      simp only [similarityAnsatz_apply]
      rw [Real.mul_rpow hs.1.le htp.le]; ring
  rw [rlPartialX_def, rlDeriv0_congr ⟨hx, lt_add_one x⟩ heq, rlDeriv0_mul_const,
    rlDeriv0_rpow_of_Ioo hβ_lo hβ_hi hx ha hGamma,
    simXi1_apply, simXi2_apply, Real.mul_rpow hx.le htp.le,
    show a - β = -β + a by ring, Real.rpow_add hx]
  ring

/-- Unconditional Gamma-ratio evaluation of `rlPartialY` on the bivariate power-monomial similarity
ansatz $\omega(z_1, z_2) = z_1^a z_2^b$ on `posOctant` without external $C^n$ hypotheses. -/
theorem rlPartialY_similarityAnsatz_rpow_mul_rpow {nβ : ℕ} {α β a b : ℝ}
    (hβ_lo : (nβ : ℝ) - 1 < β) (hβ_hi : β < (nβ : ℝ))
    (hb : -1 < b) (hGamma : ∀ k : ℕ, b + 1 - β ≠ -(k : ℝ))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    rlPartialY β (similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b)) p =
      p.2.2 ^ (-β) *
        (Real.Gamma (b + 1) / Real.Gamma (b + 1 - β) *
          (simXi1 α β p ^ a * simXi2 α β p ^ b)) := by
  rcases p with ⟨t, x, y⟩
  obtain ⟨ht, _, hy⟩ := hp
  have htp : 0 < t ^ (-β / α) := Real.rpow_pos_of_pos ht _
  have heq : EqOn
      (fun s : ℝ ↦ similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b) (t, x, s))
      (fun s : ℝ ↦ s ^ b * ((x * t ^ (-β / α)) ^ a * (t ^ (-β / α)) ^ b)) (Ioo 0 (y + 1)) :=
    fun s hs ↦ by
      simp only [similarityAnsatz_apply]
      rw [Real.mul_rpow hs.1.le htp.le]; ring
  rw [rlPartialY_def, rlDeriv0_congr ⟨hy, lt_add_one y⟩ heq, rlDeriv0_mul_const,
    rlDeriv0_rpow_of_Ioo hβ_lo hβ_hi hy hb hGamma,
    simXi1_apply, simXi2_apply, Real.mul_rpow hy.le htp.le,
    show b - β = -β + b by ring, Real.rpow_add hy]
  ring

/-- **Unconditional closed-form Gamma-ratio similarity reduction on bivariate power monomials**:
for $\omega(z_1, z_2) = z_1^a z_2^b$, $u = \omega(\xi_1, \xi_2)$ solves the homogeneous fractional
heat equation on `posOctant` if and only if the closed-form Gamma-ratio relation holds on
`posOctant`. -/
theorem isHomogFracHeatSolution_similarityAnsatz_rpow_mul_rpow_iff {nα nβ : ℕ} {α β a b : ℝ}
    (hα_lo : (nα : ℝ) - 1 < α) (hα_hi : α < (nα : ℝ))
    (hβ_lo : (nβ : ℝ) - 1 < β) (hβ_hi : β < (nβ : ℝ))
    (hσ : 0 < 1 - (a + b) * (β / α)) (hσα : 0 < 1 - α - (a + b) * (β / α))
    (ha : -1 < a) (hGammaA : ∀ k : ℕ, a + 1 - β ≠ -(k : ℝ))
    (hb : -1 < b) (hGammaB : ∀ k : ℕ, b + 1 - β ≠ -(k : ℝ)) :
    IsHomogFracHeatSolution α β (similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b)) posOctant ↔
      ∀ p ∈ posOctant,
        Real.Gamma (1 - (a + b) * (β / α)) / Real.Gamma (1 - α - (a + b) * (β / α)) =
          p.1 ^ α *
            (p.2.1 ^ (-β) * (Real.Gamma (a + 1) / Real.Gamma (a + 1 - β)) +
              p.2.2 ^ (-β) * (Real.Gamma (b + 1) / Real.Gamma (b + 1 - β))) := by
  rw [isHomogFracHeatSolution_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [rlPartialT_similarityAnsatz_rpow_mul_rpow hα_lo hα_hi hσ hσα hp,
    rlPartialX_similarityAnsatz_rpow_mul_rpow hβ_lo hβ_hi ha hGammaA hp,
    rlPartialY_similarityAnsatz_rpow_mul_rpow hβ_lo hβ_hi hb hGammaB hp]
  have hξ_ne : simXi1 α β p ^ a * simXi2 α β p ^ b ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (simXi1_pos α β hp) a).ne'
      (Real.rpow_pos_of_pos (simXi2_pos α β hp) b).ne'
  have ht_pos : 0 < p.1 := hp.1
  have hmul2 : p.1 ^ (-α) * p.1 ^ α = 1 := by
    rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
  set G_t := Real.Gamma (1 - (a + b) * (β / α)) / Real.Gamma (1 - α - (a + b) * (β / α))
  set G_x := Real.Gamma (a + 1) / Real.Gamma (a + 1 - β)
  set G_y := Real.Gamma (b + 1) / Real.Gamma (b + 1 - β)
  set M := simXi1 α β p ^ a * simXi2 α β p ^ b
  constructor
  · intro h
    have h' : p.1 ^ (-α) * G_t * M =
        p.1 ^ (-α) * (p.1 ^ α * (p.2.1 ^ (-β) * G_x + p.2.2 ^ (-β) * G_y)) * M := by
      calc p.1 ^ (-α) * G_t * M = p.1 ^ (-α) * (G_t * M) := by ring
        _ = p.2.1 ^ (-β) * (G_x * M) + p.2.2 ^ (-β) * (G_y * M) := h
        _ = 1 * (p.2.1 ^ (-β) * G_x + p.2.2 ^ (-β) * G_y) * M := by ring
        _ = p.1 ^ (-α) * (p.1 ^ α * (p.2.1 ^ (-β) * G_x + p.2.2 ^ (-β) * G_y)) * M := by
            rw [← mul_assoc (p.1 ^ (-α)), hmul2]
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos ht_pos (-α)).ne' (mul_right_cancel₀ hξ_ne h')
  · intro h
    calc p.1 ^ (-α) * (G_t * M)
        = (p.1 ^ (-α) * p.1 ^ α) * (p.2.1 ^ (-β) * G_x + p.2.2 ^ (-β) * G_y) * M := by
            rw [h]; ring
      _ = p.2.1 ^ (-β) * (G_x * M) + p.2.2 ^ (-β) * (G_y * M) := by rw [hmul2]; ring

/-- Annihilation of `rlPartialX` on the singular-kernel similarity profile
$\omega(z_1, z_2) = z_1^{\beta - 1}$ ($a = \beta - 1, b = 0$) for $0 < \beta < 1$. -/
theorem rlPartialX_similarityAnsatz_rpow_sub_one_eq_zero {α β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    rlPartialX β (similarityAnsatz α β (fun z₁ _ ↦ z₁ ^ (β - 1))) p = 0 := by
  rcases p with ⟨t, x, y⟩
  obtain ⟨ht, hx, _⟩ := hp
  have htp : 0 < t ^ (-β / α) := Real.rpow_pos_of_pos ht _
  have heq : EqOn (fun s : ℝ ↦ similarityAnsatz α β (fun z₁ _ ↦ z₁ ^ (β - 1)) (t, s, y))
      (fun s : ℝ ↦ s ^ (β - 1) * (t ^ (-β / α)) ^ (β - 1)) (Ioo 0 (x + 1)) := fun s hs ↦ by
    simp only [similarityAnsatz_apply]
    exact Real.mul_rpow hs.1.le htp.le
  rw [rlPartialX_def, rlDeriv0_congr ⟨hx, lt_add_one x⟩ heq,
    rlDeriv0_mul_const, rlDeriv0_rpow_sub_one_eq_zero hβ0 hβ1 hx, zero_mul]

/-- Annihilation of `rlPartialT` on the single-variable singular-kernel similarity profile
$\omega(z_1, z_2) = z_1^{\beta - 1}$ ($a = \beta - 1, b = 0$) whenever
$n_\alpha - 1 < \alpha < n_\alpha$, $k < n_\alpha$, and
$1 - \beta(\beta - 1)/\alpha = \alpha - k$. -/
theorem rlPartialT_similarityAnsatz_rpow_sub_one_eq_zero {nα k : ℕ} {α β : ℝ}
    (hα_lo : (nα : ℝ) - 1 < α) (hα_hi : α < (nα : ℝ)) (hk : k < nα)
    (hrel : 1 - β * (β - 1) / α = α - (k : ℝ)) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    rlPartialT α (similarityAnsatz α β (fun z₁ _ ↦ z₁ ^ (β - 1))) p = 0 := by
  rcases p with ⟨t, x, y⟩
  obtain ⟨ht, hx, _⟩ := hp
  have hexp : (-β / α) * (β - 1) = α - ((k : ℝ) + 1) := by
    linarith [show -β / α * (β - 1) = -(β * (β - 1) / α) by ring]
  have hlo_exp : -1 < α - ((k : ℝ) + 1) := by
    have hk1 : ((k : ℝ) + 1) ≤ (nα : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    linarith
  have heq : EqOn (fun s : ℝ ↦ similarityAnsatz α β (fun z₁ _ ↦ z₁ ^ (β - 1)) (s, x, y))
      (fun s : ℝ ↦ (s - 0) ^ (α - ((k : ℝ) + 1)) * x ^ (β - 1)) (Ioo 0 (t + 1)) := fun s hs ↦ by
    simp only [similarityAnsatz_apply, sub_zero]
    rw [Real.mul_rpow hx.le (Real.rpow_pos_of_pos hs.1 _).le, ← Real.rpow_mul hs.1.le, hexp,
      mul_comm]
  rw [rlPartialT_def, rlDeriv0_congr ⟨ht, lt_add_one t⟩ heq, rlDeriv0_mul_const,
    rlDeriv0_of_Ioo hα_lo hα_hi,
    riemannLiouvilleDerivOrder_sub_rpow_eq_zero hk hlo_exp hα_hi ht, zero_mul]

/-- **Exact self-similar power-law solution of the $(2 + 1)$-dimensional homogeneous fractional
heat equation**: for $0 < \beta < 1$, $n_\alpha - 1 < \alpha < n_\alpha$, $k < n_\alpha$, and
$1 - 2 \beta (\beta - 1) / \alpha = \alpha - k$, the bivariate singular-kernel profile
$\omega(z_1, z_2) = z_1^{\beta - 1} z_2^{\beta - 1}$ produces an exact self-similar solution
$u(t, x, y) = \omega(\xi_1, \xi_2) = x^{\beta - 1} y^{\beta - 1} t^{-2 \beta (\beta - 1) / \alpha}$
on `posOctant`. -/
theorem isHomogFracHeatSolution_similarityAnsatz_selfSimilar {nα k : ℕ} {α β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα_lo : (nα : ℝ) - 1 < α) (hα_hi : α < (nα : ℝ)) (hk : k < nα)
    (hrel : 1 - 2 * β * (β - 1) / α = α - (k : ℝ)) :
    IsHomogFracHeatSolution α β
      (similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ (β - 1) * z₂ ^ (β - 1))) posOctant := by
  rw [isHomogFracHeatSolution_iff]
  rintro ⟨t, x, y⟩ hp
  obtain ⟨ht, hx, hy⟩ := hp
  have htp : 0 < t ^ (-β / α) := Real.rpow_pos_of_pos ht _
  have hdx : rlPartialX β (similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ (β - 1) * z₂ ^ (β - 1)))
      (t, x, y) = 0 := by
    have heq : EqOn
        (fun s : ℝ ↦
          similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ (β - 1) * z₂ ^ (β - 1)) (t, s, y))
        (fun s : ℝ ↦ s ^ (β - 1) * ((t ^ (-β / α)) ^ (β - 1) * (y * t ^ (-β / α)) ^ (β - 1)))
        (Ioo 0 (x + 1)) := fun s hs ↦ by
      simp only [similarityAnsatz_apply]
      rw [Real.mul_rpow hs.1.le htp.le]; ring
    rw [rlPartialX_def, rlDeriv0_congr ⟨hx, lt_add_one x⟩ heq, rlDeriv0_mul_const,
      rlDeriv0_rpow_sub_one_eq_zero hβ0 hβ1 hx, zero_mul]
  have hdy : rlPartialY β (similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ (β - 1) * z₂ ^ (β - 1)))
      (t, x, y) = 0 := by
    have heq : EqOn
        (fun s : ℝ ↦
          similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ (β - 1) * z₂ ^ (β - 1)) (t, x, s))
        (fun s : ℝ ↦ s ^ (β - 1) * ((x * t ^ (-β / α)) ^ (β - 1) * (t ^ (-β / α)) ^ (β - 1)))
        (Ioo 0 (y + 1)) := fun s hs ↦ by
      simp only [similarityAnsatz_apply]
      rw [Real.mul_rpow hs.1.le htp.le]; ring
    rw [rlPartialY_def, rlDeriv0_congr ⟨hy, lt_add_one y⟩ heq, rlDeriv0_mul_const,
      rlDeriv0_rpow_sub_one_eq_zero hβ0 hβ1 hy, zero_mul]
  have hdt : rlPartialT α (similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ (β - 1) * z₂ ^ (β - 1)))
      (t, x, y) = 0 := by
    have hexp : (-β / α) * (β - 1) + (-β / α) * (β - 1) = α - ((k : ℝ) + 1) := by
      linarith [show (-β / α) * (β - 1) + (-β / α) * (β - 1) = -(2 * β * (β - 1) / α) by ring]
    have hlo_exp : -1 < α - ((k : ℝ) + 1) := by
      have hk1 : ((k : ℝ) + 1) ≤ (nα : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      linarith
    have heq : EqOn
        (fun s : ℝ ↦
          similarityAnsatz α β (fun z₁ z₂ ↦ z₁ ^ (β - 1) * z₂ ^ (β - 1)) (s, x, y))
        (fun s : ℝ ↦ (s - 0) ^ (α - ((k : ℝ) + 1)) * (x ^ (β - 1) * y ^ (β - 1)))
        (Ioo 0 (t + 1)) := fun s hs ↦ by
      have hsp : 0 < s ^ (-β / α) := Real.rpow_pos_of_pos hs.1 _
      simp only [similarityAnsatz_apply, sub_zero]
      rw [Real.mul_rpow hx.le hsp.le, Real.mul_rpow hy.le hsp.le, ← Real.rpow_mul hs.1.le]
      calc (x ^ (β - 1) * s ^ ((-β / α) * (β - 1))) * (y ^ (β - 1) * s ^ ((-β / α) * (β - 1)))
          = (s ^ ((-β / α) * (β - 1)) * s ^ ((-β / α) * (β - 1))) *
              (x ^ (β - 1) * y ^ (β - 1)) := by ring
        _ = s ^ (α - ((k : ℝ) + 1)) * (x ^ (β - 1) * y ^ (β - 1)) := by
            rw [← Real.rpow_add hs.1, hexp]
    rw [rlPartialT_def, rlDeriv0_congr ⟨ht, lt_add_one t⟩ heq, rlDeriv0_mul_const,
      rlDeriv0_of_Ioo hα_lo hα_hi,
      riemannLiouvilleDerivOrder_sub_rpow_eq_zero hk hlo_exp hα_hi ht, zero_mul]
  rw [hdt, hdx, hdy, add_zero]

/-- Concrete existence of a non-trivial self-similar power-law solution
$u(t, x, y) = \omega(\xi_1, \xi_2)$ on `posOctant` (with $\alpha = (1 + \sqrt{2})/2 \in (1, 2)$,
$\beta = (2 - \sqrt{2})/4 \in (0, 1)$, and $u(1, 1, 1) = 1$). -/
theorem exists_nontrivial_selfSimilar_fracHeatSolution :
    ∃ (α β : ℝ) (ω : ℝ → ℝ → ℝ),
      0 < α ∧ 0 < β ∧
        IsHomogFracHeatSolution α β (similarityAnsatz α β ω) posOctant ∧
        similarityAnsatz α β ω (1, 1, 1) = 1 := by
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < s2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2_lt2 : s2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  let α : ℝ := (1 + s2) / 2
  let β : ℝ := (2 - s2) / 4
  refine ⟨α, β, fun z₁ z₂ ↦ z₁ ^ (β - 1) * z₂ ^ (β - 1),
    by dsimp [α]; linarith, by dsimp [β]; linarith, ?_, ?_⟩
  · refine isHomogFracHeatSolution_similarityAnsatz_selfSimilar (nα := 2) (k := 0)
      (by dsimp [β]; linarith) (by dsimp [β]; linarith)
      (by norm_num; dsimp [α]; linarith) (by norm_num; dsimp [α]; linarith)
      (by omega) ?_
    have hα_ne : α ≠ 0 := by dsimp [α]; linarith
    have hprod : 2 * β * (β - 1) = -(1 / 4 : ℝ) := by dsimp [β]; nlinarith [hs2_sq]
    have hquad : α * (α - 1) = 1 / 4 := by dsimp [α]; nlinarith [hs2_sq]
    rw [hprod]
    field_simp [hα_ne]
    simp only [Nat.cast_zero, sub_zero]
    linarith
  · simp [similarityAnsatz_apply]

/-! ### Counterexample to the Literal Reduced Equation (`\eqref{heateqreduc}`) -/

/-- At $\alpha = \beta = 1/2$, $n = 1$, $\omega(z_1, z_2) = z_2$, and $(t, x, y) = (1, 1, 1)$,
the left-hand side of the paper's literal Eq. `\eqref{heateqreduc}` vanishes. -/
theorem literalPaperReducedLHS_eval_snd :
    ekDerivExp 1 (1 : ℝ) (1 / 2) ((1 / 2) / (1 / 2)) ((1 / 2) / (1 / 2)) (fun _ z₂ ↦ z₂)
      (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1)) = 0 := by
  have h1 : ((1 / 2 : ℝ) / (1 / 2)) = 1 := by norm_num
  have hxi1 : simXi1 (1 / 2) (1 / 2) (1, 1, 1) = 1 := by simp
  have hxi2 : simXi2 (1 / 2) (1 / 2) (1, 1, 1) = 1 := by simp
  rw [h1, hxi1, hxi2, ekDerivExp_def, eulerProdOp_one]
  set C : ℝ := (Real.Gamma ((1 : ℝ) - 1 / 2))⁻¹ *
    ∫ θ in Ioi (1 : ℝ),
      (θ - 1) ^ (((1 : ℝ) - 1 / 2) - 1) * θ ^ (-((1 : ℝ) + 1 / 2 + ((1 : ℝ) - 1 / 2))) *
        θ ^ (1 : ℝ)
  have hek : ekIntegralExp ((1 : ℝ) + 1 / 2) ((1 : ℝ) - 1 / 2) 1 1 (fun _ z₂ ↦ z₂) =
      fun _ w₂ ↦ C * w₂ := by
    ext w₁ w₂
    rw [ekIntegralExp_of_pos (by norm_num)]
    have hint_eq : (fun θ : ℝ ↦
          (θ - 1) ^ (((1 : ℝ) - 1 / 2) - 1) * θ ^ (-((1 : ℝ) + 1 / 2 + ((1 : ℝ) - 1 / 2))) *
            (w₂ * θ ^ (1 : ℝ))) =
        fun θ : ℝ ↦
          w₂ * ((θ - 1) ^ (((1 : ℝ) - 1 / 2) - 1) *
            θ ^ (-((1 : ℝ) + 1 / 2 + ((1 : ℝ) - 1 / 2))) * θ ^ (1 : ℝ)) := by
      ext θ; ring
    rw [hint_eq, integral_const_mul]
    dsimp [C]; ring
  have hek' : ekIntegralExp ((1 : ℝ) + 1 / 2) (((1 : ℕ) : ℝ) - 1 / 2) 1 1 (fun _ z₂ ↦ z₂) =
      fun _ w₂ ↦ C * w₂ := by
    simpa only [Nat.cast_one] using hek
  rw [hek', eulerStepOp_def]
  have hd1 : deriv (fun _ : ℝ ↦ C * 1) 1 = 0 := by simp
  have hd2 : deriv (fun w : ℝ ↦ C * w) 1 = C := by simp
  rw [hd1, hd2]; ring

/-- At $\alpha = \beta = 1/2$, $n = 1$, $\omega(z_1, z_2) = z_2$, and $(t, x, y) = (1, 1, 1)$,
the right-hand side of the paper's literal Eq. `\eqref{heateqreduc}` (with $(\gamma_1, \gamma_2) =
(1, \infty)$, i.e. $(p_1, p_2) = (1, 0)$, and weight $\tau = 1$) evaluates to $2 \Gamma(3/2)$. -/
theorem literalPaperReducedRHS_eval_snd :
    (1 : ℝ) ^ (1 / 2 : ℝ) * ((1 : ℝ) ^ (-(1 / 2 : ℝ)) + (1 : ℝ) ^ (-(1 / 2 : ℝ))) *
      ekDerivExp 1 (1 : ℝ) (1 / 2) 1 0 (fun _ z₂ ↦ z₂)
        (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1)) =
      2 * Real.Gamma (3 / 2) := by
  have hxi1 : simXi1 (1 / 2) (1 / 2) (1, 1, 1) = 1 := by simp
  have hxi2 : simXi2 (1 / 2) (1 / 2) (1, 1, 1) = 1 := by simp
  rw [hxi1, hxi2]
  have hfn : (fun _ z₂ : ℝ ↦ z₂) = fun w₁ w₂ : ℝ ↦ w₁ ^ (0 : ℝ) * w₂ ^ (1 : ℝ) := by
    ext w₁ w₂; simp
  rw [hfn, ekDerivExp_rpow_mul_rpow (by norm_num) zero_lt_one zero_lt_one
    (by norm_num) (by norm_num)]
  norm_num [Real.Gamma_one]

/-- **Refutation of the literal reduced equation (`RevisedNew.tex`, Eq. `\eqref{heateqreduc}`,
lines 377–378)**: on `posOctant`, the paper's literal reduced equation with weight $\tau = 1$ and
spatial parameters $(p_1, p_2) = (1, 0)$ fails on the smooth profile $\omega(z_1, z_2) = z_2$ at
$\alpha = \beta = 1/2$, $n = 1$, and $(t, x, y) = (1, 1, 1)$ (where the literal LHS is $0$ while
the literal RHS is $2 \Gamma(3/2) > 0$), and the literal spatial operator disagrees with the
corrected Erdélyi–Kober spatial operator ($2 \Gamma(3/2) \ne 3 / \Gamma(1/2)$). -/
theorem not_literal_paper_heateqreduc :
    ¬ (∀ p ∈ posOctant,
        ekDerivExp 1 (1 : ℝ) (1 / 2) ((1 / 2) / (1 / 2)) ((1 / 2) / (1 / 2)) (fun _ z₂ ↦ z₂)
          (simXi1 (1 / 2) (1 / 2) p) (simXi2 (1 / 2) (1 / 2) p) =
        p.1 ^ (1 / 2 : ℝ) * (p.2.1 ^ (-(1 / 2 : ℝ)) + p.2.2 ^ (-(1 / 2 : ℝ))) *
          ekDerivExp 1 (1 : ℝ) (1 / 2) 1 0 (fun _ z₂ ↦ z₂)
            (simXi1 (1 / 2) (1 / 2) p) (simXi2 (1 / 2) (1 / 2) p)) ∧
      (1 : ℝ) ^ (1 / 2 : ℝ) * ((1 : ℝ) ^ (-(1 / 2 : ℝ)) + (1 : ℝ) ^ (-(1 / 2 : ℝ))) *
          ekDerivExp 1 (1 : ℝ) (1 / 2) 1 0 (fun _ z₂ ↦ z₂)
            (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1)) ≠
        (1 : ℝ) ^ (1 / 2 : ℝ) *
          ((1 : ℝ) ^ (-(1 / 2 : ℝ)) *
              ekDerivExp 1 (1 - 1 / 2) (1 / 2) (-1) 0 (fun _ z₂ ↦ z₂)
                (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1)) +
            (1 : ℝ) ^ (-(1 / 2 : ℝ)) *
              ekDerivExp 1 (1 - 1 / 2) (1 / 2) 0 (-1) (fun _ z₂ ↦ z₂)
                (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1))) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ posOctant := by norm_num [mem_posOctant_iff]
    have h1 := h (1, 1, 1) hp
    rw [literalPaperReducedLHS_eval_snd, literalPaperReducedRHS_eval_snd] at h1
    linarith [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  · rw [literalPaperReducedRHS_eval_snd]
    have hxi1 : simXi1 (1 / 2) (1 / 2) (1, 1, 1) = 1 := by simp
    have hxi2 : simXi2 (1 / 2) (1 / 2) (1, 1, 1) = 1 := by simp
    rw [hxi1, hxi2]
    have hfn : (fun _ z₂ : ℝ ↦ z₂) = fun w₁ w₂ : ℝ ↦ w₁ ^ (0 : ℝ) * w₂ ^ (1 : ℝ) := by
      ext w₁ w₂; simp
    rw [hfn,
      ekDerivExp_rpow_mul_rpow (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by norm_num),
      ekDerivExp_rpow_mul_rpow (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by norm_num)]
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    norm_num [Real.Gamma_one, hG2]
    have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hG12_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hG12_sq : Real.Gamma (1 / 2 : ℝ) ^ 2 = Real.pi := by
      rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_nonneg]
    intro heq
    rw [hG32] at heq
    have hpi : Real.Gamma (1 / 2 : ℝ) ^ 2 = 3 := by
      have hmul := congrArg (fun r ↦ r * Real.Gamma (1 / 2 : ℝ)) heq
      field_simp [hG12_pos.ne'] at hmul
      linarith [show 2 * (1 / 2 * Real.Gamma (1 / 2)) * Real.Gamma (1 / 2) =
        Real.Gamma (1 / 2) ^ 2 by ring]
    linarith [Real.pi_gt_three]

private theorem gamma_half_inv_ne_gamma_three_halves :
    (Real.Gamma (1 / 2 : ℝ))⁻¹ ≠ Real.Gamma (3 / 2 : ℝ) := by
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hG12_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG12_sq : Real.Gamma (1 / 2 : ℝ) ^ 2 = Real.pi := by
    rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_nonneg]
  intro heq
  rw [hG32] at heq
  have hmul := congrArg (fun r ↦ r * Real.Gamma (1 / 2 : ℝ)) heq
  have h1 : (Real.Gamma (1 / 2 : ℝ))⁻¹ * Real.Gamma (1 / 2 : ℝ) = 1 :=
    inv_mul_cancel₀ hG12_pos.ne'
  rw [h1] at hmul
  have h2 : (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) = Real.pi / 2 := by
    nlinarith [hG12_sq]
  linarith [Real.pi_gt_three]

/-- **Zero-totalization refutation of literal Eq. `\eqref{pt}`**: on the smooth, everywhere
integrable constant profile $\omega(z_1, z_2) = 1$ at $\alpha = \beta = 1/2$, $n = 1$, and
$(t, x, y) = (1, 1, 1)$, the true fractional time derivative equals $\Gamma(1/2)^{-1}$ whereas
the paper's literal Eq. `\eqref{pt}` with weight $\tau = 1$ evaluates to $\Gamma(3/2)$, and
$\Gamma(1/2)^{-1} \ne \Gamma(3/2)$ since $\Gamma(1/2) \Gamma(3/2) = \pi / 2 > 1$. -/
theorem not_literal_paper_pt_const_one :
    rlPartialT (1 / 2) (similarityAnsatz (1 / 2) (1 / 2) (fun _ _ ↦ 1)) (1, 1, 1) ≠
      (1 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ekDerivExp 1 (1 : ℝ) (1 / 2) ((1 / 2) / (1 / 2)) ((1 / 2) / (1 / 2)) (fun _ _ ↦ 1)
          (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1)) := by
  have hp : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ posOctant := by norm_num [mem_posOctant_iff]
  have hfn : (fun _ _ : ℝ ↦ (1 : ℝ)) = fun z₁ z₂ : ℝ ↦ z₁ ^ (0 : ℝ) * z₂ ^ (0 : ℝ) := by
    ext _ _; simp
  have hlhs : rlPartialT (1 / 2) (similarityAnsatz (1 / 2) (1 / 2) (fun _ _ ↦ 1)) (1, 1, 1) =
      (Real.Gamma (1 / 2 : ℝ))⁻¹ := by
    rw [hfn, rlPartialT_similarityAnsatz_rpow_mul_rpow (nα := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp]
    norm_num [Real.Gamma_one]
  have hrhs : (1 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ekDerivExp 1 (1 : ℝ) (1 / 2) ((1 / 2) / (1 / 2)) ((1 / 2) / (1 / 2)) (fun _ _ ↦ 1)
        (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1)) =
      Real.Gamma (3 / 2 : ℝ) := by
    rw [ekDerivExp_const (by norm_num) (by norm_num) (by norm_num)]
    norm_num [Real.Gamma_one]
  rw [hlhs, hrhs]
  exact gamma_half_inv_ne_gamma_three_halves

/-- **Zero-totalization refutation of literal Eq. `\eqref{pxpy}`**: on the smooth, everywhere
integrable constant profile $\omega(z_1, z_2) = 1$ at $\alpha = \beta = 1/2$, $n = 1$, and
$(t, x, y) = (1, 1, 1)$, the true fractional spatial derivative $D_x^{1/2} u$ equals
$\Gamma(1/2)^{-1}$ whereas the paper's literal Eq. `\eqref{pxpy}` with weight $\tau = 1$ and
$(p_1, p_2) = (1, 0)$ evaluates to $\Gamma(3/2)$. -/
theorem not_literal_paper_px_const_one :
    rlPartialX (1 / 2) (similarityAnsatz (1 / 2) (1 / 2) (fun _ _ ↦ 1)) (1, 1, 1) ≠
      (1 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ekDerivExp 1 (1 : ℝ) (1 / 2) 1 0 (fun _ _ ↦ 1)
          (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1)) := by
  have hp : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ posOctant := by norm_num [mem_posOctant_iff]
  have hfn : (fun _ _ : ℝ ↦ (1 : ℝ)) = fun z₁ z₂ : ℝ ↦ z₁ ^ (0 : ℝ) * z₂ ^ (0 : ℝ) := by
    ext _ _; simp
  have hlhs : rlPartialX (1 / 2) (similarityAnsatz (1 / 2) (1 / 2) (fun _ _ ↦ 1)) (1, 1, 1) =
      (Real.Gamma (1 / 2 : ℝ))⁻¹ := by
    rw [hfn, rlPartialX_similarityAnsatz_rpow_mul_rpow (nβ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) hp]
    norm_num [Real.Gamma_one]
  have hrhs : (1 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ekDerivExp 1 (1 : ℝ) (1 / 2) 1 0 (fun _ _ ↦ 1)
        (simXi1 (1 / 2) (1 / 2) (1, 1, 1)) (simXi2 (1 / 2) (1 / 2) (1, 1, 1)) =
      Real.Gamma (3 / 2 : ℝ) := by
    rw [ekDerivExp_const (by norm_num) (by norm_num) (by norm_num)]
    norm_num [Real.Gamma_one]
  rw [hlhs, hrhs]
  exact gamma_half_inv_ne_gamma_three_halves

/-- **Zero-totalization refutation of the equivalence claimed by literal
Eq. `\eqref{heateqreduc}`**: on the genuinely integrable profile $\omega(z_1, z_2) = z_1^{1/2}$
(so $u(t, x, y) = x^{1/2} t^{-1/2}$, with all three exponents $-1/2, 1/2, 0 > -1$) at
$\alpha = \beta = 1/2$, $n = 1$, and $(t, x, y) = (1, 4, 4) \in \mathrm{posOctant}$, both sides
of literal Eq. `\eqref{heateqreduc}` converge and equal $2 / \Gamma(1/2)$, whereas the actual
fractional heat equation fails
($D_t^{1/2} u = 0 < \Gamma(3/2) + \Gamma(1/2)^{-1} = D_x^{1/2} u + D_y^{1/2} u$). -/
theorem not_literal_paper_heateqreduc_equiv_rpow_half :
    ¬ (rlPartialT (1 / 2)
          (similarityAnsatz (1 / 2) (1 / 2) (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))) (1, 4, 4) =
        rlPartialX (1 / 2)
          (similarityAnsatz (1 / 2) (1 / 2) (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))) (1, 4, 4) +
        rlPartialY (1 / 2)
          (similarityAnsatz (1 / 2) (1 / 2) (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))) (1, 4, 4) ↔
      ekDerivExp 1 (1 : ℝ) (1 / 2) ((1 / 2) / (1 / 2)) ((1 / 2) / (1 / 2))
          (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))
          (simXi1 (1 / 2) (1 / 2) (1, 4, 4)) (simXi2 (1 / 2) (1 / 2) (1, 4, 4)) =
        (1 : ℝ) ^ (1 / 2 : ℝ) *
          ((4 : ℝ) ^ (-(1 / 2 : ℝ)) + (4 : ℝ) ^ (-(1 / 2 : ℝ))) *
          ekDerivExp 1 (1 : ℝ) (1 / 2) 1 0 (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))
            (simXi1 (1 / 2) (1 / 2) (1, 4, 4)) (simXi2 (1 / 2) (1 / 2) (1, 4, 4))) := by
  have hp : ((1 : ℝ), (4 : ℝ), (4 : ℝ)) ∈ posOctant := by norm_num [mem_posOctant_iff]
  have hfn : (fun z₁ _ : ℝ ↦ z₁ ^ (1 / 2 : ℝ)) =
      fun z₁ z₂ : ℝ ↦ z₁ ^ (1 / 2 : ℝ) * z₂ ^ (0 : ℝ) := by
    ext z₁ _; simp
  have h4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4_neg_half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), h4_half]; norm_num
  have hxi1 : simXi1 (1 / 2) (1 / 2) (1, 4, 4) = 4 := by simp
  have hxi2 : simXi2 (1 / 2) (1 / 2) (1, 4, 4) = 4 := by simp
  have hlit : ekDerivExp 1 (1 : ℝ) (1 / 2) ((1 / 2) / (1 / 2)) ((1 / 2) / (1 / 2))
        (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))
        (simXi1 (1 / 2) (1 / 2) (1, 4, 4)) (simXi2 (1 / 2) (1 / 2) (1, 4, 4)) =
      (1 : ℝ) ^ (1 / 2 : ℝ) *
        ((4 : ℝ) ^ (-(1 / 2 : ℝ)) + (4 : ℝ) ^ (-(1 / 2 : ℝ))) *
        ekDerivExp 1 (1 : ℝ) (1 / 2) 1 0 (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))
          (simXi1 (1 / 2) (1 / 2) (1, 4, 4)) (simXi2 (1 / 2) (1 / 2) (1, 4, 4)) := by
    rw [hxi1, hxi2, hfn,
      ekDerivExp_rpow_mul_rpow (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      ekDerivExp_rpow_mul_rpow (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), h4_neg_half]
    norm_num
  have hdt : rlPartialT (1 / 2)
      (similarityAnsatz (1 / 2) (1 / 2) (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))) (1, 4, 4) = 0 := by
    have heq : EqOn
        (fun s : ℝ ↦
          similarityAnsatz (1 / 2) (1 / 2) (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ)) (s, 4, 4))
        (fun s : ℝ ↦ s ^ ((1 / 2 : ℝ) - 1) * (4 : ℝ) ^ (1 / 2 : ℝ)) (Ioo 0 ((1 : ℝ) + 1)) := by
      intro s hs
      simp only [similarityAnsatz_apply]
      rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hs.1 _).le,
        ← Real.rpow_mul hs.1.le, mul_comm]
      congr 2
      norm_num
    rw [rlPartialT_def, rlDeriv0_congr ⟨zero_lt_one, lt_add_one 1⟩ heq, rlDeriv0_mul_const,
      rlDeriv0_rpow_sub_one_eq_zero (by norm_num) (by norm_num) zero_lt_one, zero_mul]
  have hdx : rlPartialX (1 / 2)
      (similarityAnsatz (1 / 2) (1 / 2) (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))) (1, 4, 4) =
      Real.Gamma (3 / 2 : ℝ) := by
    rw [hfn, rlPartialX_similarityAnsatz_rpow_mul_rpow (nβ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) hp, hxi1, hxi2, h4_neg_half, h4_half]
    norm_num [Real.Gamma_one]; ring
  have hdy : rlPartialY (1 / 2)
      (similarityAnsatz (1 / 2) (1 / 2) (fun z₁ _ ↦ z₁ ^ (1 / 2 : ℝ))) (1, 4, 4) =
      (Real.Gamma (1 / 2 : ℝ))⁻¹ := by
    rw [hfn, rlPartialY_similarityAnsatz_rpow_mul_rpow (nβ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) hp, hxi1, hxi2, h4_neg_half, h4_half]
    norm_num [Real.Gamma_one]; ring
  intro hiff
  have hpde := hiff.mpr hlit
  rw [hdt, hdx, hdy] at hpde
  have h1 : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : 0 < (Real.Gamma (1 / 2 : ℝ))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
  linarith

end Papers.arxiv_2204_08028
