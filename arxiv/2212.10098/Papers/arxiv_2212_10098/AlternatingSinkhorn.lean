module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shitong Wu, Wenhao Ye, Hao Wu, Huihui Wu,
   Wenyi Zhang, Bo Bai, "A Communication Optimal Transport Approach to the Computation of Rate
   Distortion Functions", arXiv:2212.10098 (v1), https://arxiv.org/abs/2212.10098. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10098.CommOTModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Alternating Sinkhorn (AS) Algorithm and Dual Root Analysis

Formalizes Section III of Wu, Ye, Wu, Wu, Zhang, and Bai
(`arXiv:2212.10098v1`):

- The CommOT Lagrangian $\mathcal{L}(\mathbf{w}, \mathbf{r}; \boldsymbol{\alpha},
  \boldsymbol{\beta}, \lambda, \eta)$ (eq. (4)).
- Subsection III-A: partial derivatives with respect to $w_{ij}$, the
  exponential Gibbs–Sinkhorn representation $w_{ij} = \phi_i K_{ij} \psi_j r_j$ (eq. (5)),
  equivalence to the Sinkhorn scaling equations (eqs. (6)–(7)), the Algorithm 1 objective
  simplification, and strict antitonicity / root uniqueness of the
  distortion dual function $G(\lambda)$ (eq. (8)).
- Subsection III-B: partial derivatives with respect to $r_j$, the
  rational dual update $r_j = (\sum_i w_{ij} p_i) / (\eta - \beta_j)$ (eq. (9)), strict
  antitonicity on $(\max_j \beta_j, +\infty)$, and existence and uniqueness of the root of
  $F(\eta) = 0$ in $(\max_j \beta_j, +\infty)$ (eq. (10)).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2212_10098

section Lagrangian

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The CommOT Lagrangian function $\mathcal{L}(\mathbf{w}, \mathbf{r}; \boldsymbol{\alpha},
\boldsymbol{\beta}, \lambda, \eta)$ (eq. (4)). -/
def commOTLagrangian (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (w : X → Y → ℝ) (r : Y → ℝ)
    (α : X → ℝ) (β : Y → ℝ) (lam eta : ℝ) : ℝ :=
  commOTMatrixObj p w r +
    ∑ x : X, α x * (∑ y : Y, w x y - 1) +
    ∑ y : Y, β y * (∑ x : X, w x y * (p x).toReal - r y) +
    lam * (∑ x : X, ∑ y : Y, w x y * (p x).toReal * d x y - D) +
    eta * (∑ y : Y, r y - 1)

@[simp]
lemma commOTLagrangian_apply (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (w : X → Y → ℝ) (r : Y → ℝ)
    (α : X → ℝ) (β : Y → ℝ) (lam eta : ℝ) :
    commOTLagrangian p d D w r α β lam eta =
      commOTMatrixObj p w r +
        ∑ x : X, α x * (∑ y : Y, w x y - 1) +
        ∑ y : Y, β y * (∑ x : X, w x y * (p x).toReal - r y) +
        lam * (∑ x : X, ∑ y : Y, w x y * (p x).toReal * d x y - D) +
        eta * (∑ y : Y, r y - 1) := by
  unfold commOTLagrangian; rfl

end Lagrangian

section SubproblemWDeriv

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Partial derivative of `commOTLagrangian` with respect to entry `w x₀ y₀` at `w x₀ y₀ ≠ 0`
(Section III-A, unnumbered display before eq. (5)):
$$\frac{\partial \mathcal{L}}{\partial w_{ij}} =
  p_i (1 + \log w_{ij} - \log r_j) + \alpha_i + p_i \beta_j + \lambda p_i d_{ij}.$$ -/
theorem hasDerivAt_commOTLagrangian_w [DecidableEq X] [DecidableEq Y]
    (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (w : X → Y → ℝ) (r : Y → ℝ) (α : X → ℝ) (β : Y → ℝ) (lam eta : ℝ)
    (x₀ : X) (y₀ : Y) (hw : w x₀ y₀ ≠ 0) :
    HasDerivAt
      (fun t ↦ commOTLagrangian p d D
        (Function.update w x₀ (Function.update (w x₀) y₀ t)) r α β lam eta)
      ((p x₀).toReal * (1 + Real.log (w x₀ y₀) - Real.log (r y₀)) +
        α x₀ + (p x₀).toReal * β y₀ + lam * (p x₀).toReal * d x₀ y₀)
      (w x₀ y₀) := by
  have hdecomp : ∀ t : ℝ,
      commOTLagrangian p d D
        (Function.update w x₀ (Function.update (w x₀) y₀ t)) r α β lam eta =
      (t * (p x₀).toReal * (Real.log t - Real.log (r y₀)) +
        t * (α x₀ + (p x₀).toReal * β y₀ + lam * (p x₀).toReal * d x₀ y₀)) +
        ((∑ x ∈ Finset.univ.erase x₀, ∑ y : Y,
            (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y))) +
          (∑ y ∈ Finset.univ.erase y₀,
            (w x₀ y * (p x₀).toReal) * (Real.log (w x₀ y) - Real.log (r y))) +
          (α x₀ * (∑ y ∈ Finset.univ.erase y₀, w x₀ y - 1) +
            ∑ x ∈ Finset.univ.erase x₀, α x * (∑ y : Y, w x y - 1)) +
          (β y₀ * (∑ x ∈ Finset.univ.erase x₀, w x y₀ * (p x).toReal - r y₀) +
            ∑ y ∈ Finset.univ.erase y₀, β y * (∑ x : X, w x y * (p x).toReal - r y)) +
          lam * ((∑ x ∈ Finset.univ.erase x₀, ∑ y : Y, w x y * (p x).toReal * d x y) +
            (∑ y ∈ Finset.univ.erase y₀, w x₀ y * (p x₀).toReal * d x₀ y) - D) +
          eta * (∑ y : Y, r y - 1)) := by
    intro t
    rw [commOTLagrangian_apply, commOTMatrixObj_apply]
    have h1 :
        ∑ x : X, ∑ y : Y,
          (Function.update w x₀ (Function.update (w x₀) y₀ t) x y * (p x).toReal) *
            (Real.log (Function.update w x₀ (Function.update (w x₀) y₀ t) x y) -
              Real.log (r y)) =
        t * (p x₀).toReal * (Real.log t - Real.log (r y₀)) +
          (∑ y ∈ Finset.univ.erase y₀,
            (w x₀ y * (p x₀).toReal) * (Real.log (w x₀ y) - Real.log (r y))) +
          (∑ x ∈ Finset.univ.erase x₀, ∑ y : Y,
            (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      simp only [Function.update_self]
      have herase_y :
          ∑ y ∈ Finset.univ.erase y₀,
            (Function.update (w x₀) y₀ t y * (p x₀).toReal) *
              (Real.log (Function.update (w x₀) y₀ t y) - Real.log (r y)) =
          ∑ y ∈ Finset.univ.erase y₀,
            (w x₀ y * (p x₀).toReal) * (Real.log (w x₀ y) - Real.log (r y)) :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      have herase_x :
          ∑ x ∈ Finset.univ.erase x₀, ∑ y : Y,
            (Function.update w x₀ (Function.update (w x₀) y₀ t) x y * (p x).toReal) *
              (Real.log (Function.update w x₀ (Function.update (w x₀) y₀ t) x y) -
                Real.log (r y)) =
          ∑ x ∈ Finset.univ.erase x₀, ∑ y : Y,
            (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y)) :=
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [herase_y, herase_x, add_assoc]
    have h2 :
        ∑ x : X, α x * (∑ y : Y, Function.update w x₀ (Function.update (w x₀) y₀ t) x y - 1) =
        t * α x₀ + α x₀ * (∑ y ∈ Finset.univ.erase y₀, w x₀ y - 1) +
          ∑ x ∈ Finset.univ.erase x₀, α x * (∑ y : Y, w x y - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      simp only [Function.update_self]
      have hy : ∑ y ∈ Finset.univ.erase y₀, Function.update (w x₀) y₀ t y =
          ∑ y ∈ Finset.univ.erase y₀, w x₀ y :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      have hx : ∑ x ∈ Finset.univ.erase x₀,
          α x * (∑ y : Y, Function.update w x₀ (Function.update (w x₀) y₀ t) x y - 1) =
          ∑ x ∈ Finset.univ.erase x₀, α x * (∑ y : Y, w x y - 1) :=
        Finset.sum_congr rfl fun x hx ↦ by
          congr 1
          refine sub_left_inj.mpr (Finset.sum_congr rfl fun y _ ↦ ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hy, hx]; ring
    have h3 :
        ∑ y : Y, β y *
          (∑ x : X, Function.update w x₀ (Function.update (w x₀) y₀ t) x y * (p x).toReal - r y) =
        t * ((p x₀).toReal * β y₀) +
          β y₀ * (∑ x ∈ Finset.univ.erase x₀, w x y₀ * (p x).toReal - r y₀) +
          ∑ y ∈ Finset.univ.erase y₀, β y * (∑ x : X, w x y * (p x).toReal - r y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      simp only [Function.update_self]
      have hx : ∑ x ∈ Finset.univ.erase x₀,
          Function.update w x₀ (Function.update (w x₀) y₀ t) x y₀ * (p x).toReal =
          ∑ x ∈ Finset.univ.erase x₀, w x y₀ * (p x).toReal :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      have hy : ∑ y ∈ Finset.univ.erase y₀, β y *
          (∑ x : X, Function.update w x₀ (Function.update (w x₀) y₀ t) x y * (p x).toReal - r y) =
          ∑ y ∈ Finset.univ.erase y₀, β y * (∑ x : X, w x y * (p x).toReal - r y) :=
        Finset.sum_congr rfl fun y hy ↦ by
          congr 1
          refine sub_left_inj.mpr (Finset.sum_congr rfl fun x _ ↦ ?_)
          by_cases hx0 : x = x₀
          · subst hx0
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
          · rw [Function.update_of_ne hx0]
      rw [hx, hy]; ring
    have h4 :
        lam * (∑ x : X, ∑ y : Y,
          Function.update w x₀ (Function.update (w x₀) y₀ t) x y * (p x).toReal * d x y - D) =
        t * (lam * (p x₀).toReal * d x₀ y₀) +
          lam * ((∑ x ∈ Finset.univ.erase x₀, ∑ y : Y, w x y * (p x).toReal * d x y) +
            (∑ y ∈ Finset.univ.erase y₀, w x₀ y * (p x₀).toReal * d x₀ y) - D) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      simp only [Function.update_self]
      have hy : ∑ y ∈ Finset.univ.erase y₀,
          Function.update (w x₀) y₀ t y * (p x₀).toReal * d x₀ y =
          ∑ y ∈ Finset.univ.erase y₀, w x₀ y * (p x₀).toReal * d x₀ y :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      have hx : ∑ x ∈ Finset.univ.erase x₀, ∑ y : Y,
          Function.update w x₀ (Function.update (w x₀) y₀ t) x y * (p x).toReal * d x y =
          ∑ x ∈ Finset.univ.erase x₀, ∑ y : Y, w x y * (p x).toReal * d x y :=
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hy, hx]; ring
    rw [h1, h2, h3, h4]
    ring
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log t - Real.log (r y₀)) (w x₀ y₀)⁻¹ (w x₀ y₀) :=
    (Real.hasDerivAt_log hw).sub_const _
  have hterm1 : HasDerivAt
      (fun t : ℝ ↦ t * (p x₀).toReal * (Real.log t - Real.log (r y₀)))
      ((p x₀).toReal * (1 + Real.log (w x₀ y₀) - Real.log (r y₀))) (w x₀ y₀) := by
    have hmul := ((hasDerivAt_id (w x₀ y₀)).mul_const (p x₀).toReal).mul hlog
    convert hmul using 1
    · ext t
      simp only [Pi.mul_apply, id_eq]
    · simp only [id_eq]
      field_simp [hw]
      ring
  have hterm2 : HasDerivAt
      (fun t : ℝ ↦ t * (α x₀ + (p x₀).toReal * β y₀ + lam * (p x₀).toReal * d x₀ y₀))
      (α x₀ + (p x₀).toReal * β y₀ + lam * (p x₀).toReal * d x₀ y₀) (w x₀ y₀) := by
    simpa using (hasDerivAt_id (w x₀ y₀)).mul_const
      (α x₀ + (p x₀).toReal * β y₀ + lam * (p x₀).toReal * d x₀ y₀)
  convert (hterm1.add hterm2).add_const _ using 1
  · ext t
    exact hdecomp t
  · ring

end SubproblemWDeriv

section SinkhornScaling

variable {X Y : Type*}

/-- Dual Sinkhorn scaling vector $\phi_i = \exp(-\alpha_i / p_i - 1/2)$
(Section III-A, line 344). -/
def sinkhornPhi (p : PMF X) (α : X → ℝ) (x : X) : ℝ :=
  Real.exp (-α x / (p x).toReal - 1 / 2)

@[simp]
lemma sinkhornPhi_apply (p : PMF X) (α : X → ℝ) (x : X) :
    sinkhornPhi p α x = Real.exp (-α x / (p x).toReal - 1 / 2) := by
  unfold sinkhornPhi; rfl

theorem sinkhornPhi_pos (p : PMF X) (α : X → ℝ) (x : X) : 0 < sinkhornPhi p α x :=
  Real.exp_pos _

/-- Dual Sinkhorn scaling vector $\psi_j = \exp(-\beta_j - 1/2)$ (Section III-A, line 344). -/
def sinkhornPsi (β : Y → ℝ) (y : Y) : ℝ :=
  Real.exp (-β y - 1 / 2)

@[simp]
lemma sinkhornPsi_apply (β : Y → ℝ) (y : Y) :
    sinkhornPsi β y = Real.exp (-β y - 1 / 2) := by
  unfold sinkhornPsi; rfl

theorem sinkhornPsi_pos (β : Y → ℝ) (y : Y) : 0 < sinkhornPsi β y :=
  Real.exp_pos _

/-- Gibbs kernel $K_{ij} = \exp(-\lambda d_{ij})$ (Section III-A, line 344). -/
def gibbsKernel (d : X → Y → ℝ) (lam : ℝ) (x : X) (y : Y) : ℝ :=
  Real.exp (-lam * d x y)

@[simp]
lemma gibbsKernel_apply (d : X → Y → ℝ) (lam : ℝ) (x : X) (y : Y) :
    gibbsKernel d lam x y = Real.exp (-lam * d x y) := by
  unfold gibbsKernel; rfl

theorem gibbsKernel_pos (d : X → Y → ℝ) (lam : ℝ) (x : X) (y : Y) : 0 < gibbsKernel d lam x y :=
  Real.exp_pos _

/-- Stationarity $\partial \mathcal{L} / \partial w_{ij} = 0$ (eq. (5)) is equivalent to
$w_{ij} = \exp(-\alpha_i / p_i - \beta_j - \lambda d_{ij} - 1 + \log r_j)$. -/
theorem w_eq_exp_iff_lagrangian_w_deriv_eq_zero
    {p : PMF X} {d : X → Y → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    {α : X → ℝ} {β : Y → ℝ} {lam : ℝ} {x : X} {y : Y}
    (hp : 0 < (p x).toReal) (hw : 0 < w x y) :
    (p x).toReal * (1 + Real.log (w x y) - Real.log (r y)) +
        α x + (p x).toReal * β y + lam * (p x).toReal * d x y = 0 ↔
      w x y = Real.exp (-α x / (p x).toReal - β y - lam * d x y - 1 + Real.log (r y)) := by
  have hp_ne : (p x).toReal ≠ 0 := hp.ne'
  constructor
  · intro hstat
    have hlog : Real.log (w x y) =
        -α x / (p x).toReal - β y - lam * d x y - 1 + Real.log (r y) := by
      have hdiv :
          ((p x).toReal * (1 + Real.log (w x y) - Real.log (r y)) +
            α x + (p x).toReal * β y + lam * (p x).toReal * d x y) / (p x).toReal = 0 := by
        rw [hstat, zero_div]
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hp_ne,
        mul_div_cancel_left₀ _ hp_ne,
        show lam * (p x).toReal * d x y / (p x).toReal = lam * d x y by field_simp [hp_ne]] at hdiv
      simp only [neg_div] at hdiv ⊢
      linarith
    rw [← hlog, Real.exp_log hw]
  · intro hw_exp
    have hlog : Real.log (w x y) =
        -α x / (p x).toReal - β y - lam * d x y - 1 + Real.log (r y) := by
      rw [hw_exp, Real.log_exp]
    rw [hlog]
    field_simp [hp_ne]
    ring

/-- Product decomposition $w_{ij} = \phi_i K_{ij} \psi_j r_j$ (Section III-A, line 348). -/
theorem exp_dual_eq_sinkhorn_product
    (p : PMF X) (d : X → Y → ℝ) (α : X → ℝ) (β : Y → ℝ) (lam : ℝ)
    {r : Y → ℝ} {x : X} {y : Y} (hr : 0 < r y) :
    Real.exp (-α x / (p x).toReal - β y - lam * d x y - 1 + Real.log (r y)) =
      sinkhornPhi p α x * gibbsKernel d lam x y * sinkhornPsi β y * r y := by
  rw [sinkhornPhi_apply, gibbsKernel_apply, sinkhornPsi_apply]
  conv_rhs => rw [← Real.exp_log hr]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [neg_div]
  ring

/-- Sinkhorn row-marginal equation (eqs. (6)–(7), right half): under
$w_{ij} = \phi_i K_{ij} \psi_j r_j$, row normalization $\sum_j w_{ij} = 1$ holds iff
$\phi_i \sum_j K_{ij} \psi_j r_j = 1$. -/
theorem sinkhorn_row_equation_iff [Fintype Y]
    {K : X → Y → ℝ} {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ} (x : X) :
    (∑ y : Y, φ x * K x y * ψ y * r y = 1) ↔
      φ x * ∑ y : Y, K x y * ψ y * r y = 1 := by
  rw [Finset.mul_sum]
  refine iff_of_eq (congrArg (· = 1) (Finset.sum_congr rfl fun y _ ↦ by ring))

/-- Sinkhorn column-marginal equation (eqs. (6)–(7), left half): under
$w_{ij} = \phi_i K_{ij} \psi_j r_j$ with $r_j \neq 0$, column consistency
$\sum_i w_{ij} p_i = r_j$ holds iff $\psi_j \sum_i K_{ij} \phi_i p_i = 1$. -/
theorem sinkhorn_col_equation_iff [Fintype X]
    (p : PMF X) {K : X → Y → ℝ} {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ}
    {y : Y} (hr : r y ≠ 0) :
    (∑ x : X, (φ x * K x y * ψ y * r y) * (p x).toReal = r y) ↔
      ψ y * ∑ x : X, K x y * φ x * (p x).toReal = 1 := by
  have hsum :
      ∑ x : X, (φ x * K x y * ψ y * r y) * (p x).toReal =
        r y * (ψ y * ∑ x : X, K x y * φ x * (p x).toReal) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum]
  constructor
  · intro h
    exact mul_left_cancel₀ hr (by linarith)
  · intro h
    rw [h, mul_one]

/-- Algorithm 1 (`\label{alg:OT_rdf}`, line 472) return value simplification: under the
Gibbs–Sinkhorn factorization $w_{ij} = \phi_i K_{ij} \psi_j r_j$ with positive factors,
$\sum_{i,j} w_{ij} p_i [\log w_{ij} - \log r_j] =
\sum_{i,j} (\phi_i p_i K_{ij} \psi_j r_j) \log(\phi_i K_{ij} \psi_j)$. -/
theorem commOTMatrixObj_sinkhorn_eq [Fintype X] [Fintype Y]
    (p : PMF X) {K : X → Y → ℝ} {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ}
    (hφ : ∀ x, 0 < φ x) (hK : ∀ x y, 0 < K x y) (hψ : ∀ y, 0 < ψ y) (hr : ∀ y, 0 < r y) :
    commOTMatrixObj p (fun x y ↦ φ x * K x y * ψ y * r y) r =
      ∑ x : X, ∑ y : Y,
        (φ x * (p x).toReal * K x y * ψ y * r y) * Real.log (φ x * K x y * ψ y) := by
  rw [commOTMatrixObj_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hpos : 0 < φ x * K x y * ψ y := mul_pos (mul_pos (hφ x) (hK x y)) (hψ y)
  have hlog : Real.log (φ x * K x y * ψ y * r y) - Real.log (r y) =
      Real.log (φ x * K x y * ψ y) := by
    rw [Real.log_mul hpos.ne' (hr y).ne', add_sub_cancel_right]
  rw [hlog]
  ring

end SinkhornScaling

section DistortionDual

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The distortion-threshold dual function $G(\lambda)$ (eq. (8)):
$$G(\lambda) = \sum_{i=1}^M \sum_{j=1}^N d_{ij} p_i \phi_i \mathrm{e}^{-\lambda d_{ij}}
  \psi_j r_j - D.$$ -/
def distortionDualFn (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y,
    d x y * (p x).toReal * φ x * Real.exp (-lam * d x y) * ψ y * r y - D

@[simp]
lemma distortionDualFn_apply (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) :
    distortionDualFn p d D φ ψ r lam =
      ∑ x : X, ∑ y : Y,
        d x y * (p x).toReal * φ x * Real.exp (-lam * d x y) * ψ y * r y - D := by
  unfold distortionDualFn; rfl

/-- Derivative $G'(\lambda)$ of the distortion dual function (Section III-A, line 384):
$$G'(\lambda) = -\sum_{i=1}^M \sum_{j=1}^N \phi_i \psi_j p_i r_j d_{ij}^2
  \mathrm{e}^{-\lambda d_{ij}}.$$ -/
def distortionDualFnDeriv (p : PMF X) (d : X → Y → ℝ)
    (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) : ℝ :=
  -∑ x : X, ∑ y : Y,
    φ x * ψ y * (p x).toReal * r y * (d x y) ^ 2 * Real.exp (-lam * d x y)

@[simp]
lemma distortionDualFnDeriv_apply (p : PMF X) (d : X → Y → ℝ)
    (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) :
    distortionDualFnDeriv p d φ ψ r lam =
      -∑ x : X, ∑ y : Y,
        φ x * ψ y * (p x).toReal * r y * (d x y) ^ 2 * Real.exp (-lam * d x y) := by
  unfold distortionDualFnDeriv; rfl

/-- Differentiability of `distortionDualFn` with derivative `distortionDualFnDeriv` at every
`lam : ℝ` (Section III-A, line 384). -/
theorem hasDerivAt_distortionDualFn (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) :
    HasDerivAt (distortionDualFn p d D φ ψ r) (distortionDualFnDeriv p d φ ψ r lam) lam := by
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ x : X, ∑ y : Y,
          d x y * (p x).toReal * φ x * Real.exp (-t * d x y) * ψ y * r y)
        (∑ x : X, ∑ y : Y,
          -(φ x * ψ y * (p x).toReal * r y * (d x y) ^ 2 * Real.exp (-lam * d x y)))
        lam := by
    refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun y _ ↦ ?_
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * d x y))
        (Real.exp (-lam * d x y) * (-d x y)) lam := by
      simpa using ((hasDerivAt_id lam).neg.mul_const (d x y)).exp
    have hterm :=
      (((hexp.const_mul (d x y * (p x).toReal * φ x)).mul_const (ψ y)).mul_const (r y))
    convert hterm using 1
    ring
  convert hsum.sub_const D using 1
  · ext t; exact distortionDualFn_apply p d D φ ψ r t
  · rw [distortionDualFnDeriv_apply]
    simp only [Finset.sum_neg_distrib]

/-- Nonpositivity `G'(λ) ≤ 0` whenever `φ, ψ, r ≥ 0`. -/
theorem distortionDualFnDeriv_nonpos (p : PMF X) (d : X → Y → ℝ)
    {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ y, 0 ≤ ψ y) (hr : ∀ y, 0 ≤ r y) (lam : ℝ) :
    distortionDualFnDeriv p d φ ψ r lam ≤ 0 := by
  rw [distortionDualFnDeriv_apply, neg_nonpos]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hφ x) (hψ y)) ENNReal.toReal_nonneg) (hr y))
      (sq_nonneg _))
    (Real.exp_pos _).le

/-- Strict negativity `G'(λ) < 0` whenever `φ, ψ, r ≥ 0` and at least one active entry
`(x, y)` has positive weights and `d x y ≠ 0` (Section III-A, line 384). -/
theorem distortionDualFnDeriv_neg (p : PMF X) (d : X → Y → ℝ)
    {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ y, 0 ≤ ψ y) (hr : ∀ y, 0 ≤ r y)
    (hact : ∃ x y, 0 < φ x ∧ 0 < ψ y ∧ 0 < (p x).toReal ∧ 0 < r y ∧ d x y ≠ 0)
    (lam : ℝ) :
    distortionDualFnDeriv p d φ ψ r lam < 0 := by
  rw [distortionDualFnDeriv_apply, neg_lt_zero]
  rcases hact with ⟨x₀, y₀, hφ₀, hψ₀, hp₀, hr₀, hd₀⟩
  have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset X),
      0 ≤ ∑ y : Y, φ x * ψ y * (p x).toReal * r y * (d x y) ^ 2 * Real.exp (-lam * d x y) := by
    intro x _
    refine Finset.sum_nonneg fun y _ ↦ ?_
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hφ x) (hψ y)) ENNReal.toReal_nonneg) (hr y))
        (sq_nonneg _))
      (Real.exp_pos _).le
  have hinner_pos :
      0 < ∑ y : Y, φ x₀ * ψ y * (p x₀).toReal * r y * (d x₀ y) ^ 2 * Real.exp (-lam * d x₀ y) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y ↦
      φ x₀ * ψ y * (p x₀).toReal * r y * (d x₀ y) ^ 2 * Real.exp (-lam * d x₀ y))
      (fun y _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hφ x₀) (hψ y))
        ENNReal.toReal_nonneg) (hr y)) (sq_nonneg _)) (Real.exp_pos _).le)
      (Finset.mem_univ y₀))
    exact mul_pos
      (mul_pos (mul_pos (mul_pos (mul_pos hφ₀ hψ₀) hp₀) hr₀) (sq_pos_of_ne_zero hd₀))
      (Real.exp_pos _)
  exact lt_of_lt_of_le hinner_pos
    (Finset.single_le_sum hterm_nonneg (Finset.mem_univ x₀))

/-- Monotonicity (antitonicity) of `G(λ)` on `ℝ` (Section III-A, line 388). -/
theorem antitone_distortionDualFn (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ y, 0 ≤ ψ y) (hr : ∀ y, 0 ≤ r y) :
    Antitone (distortionDualFn p d D φ ψ r) :=
  antitone_of_deriv_nonpos
    (fun lam ↦ (hasDerivAt_distortionDualFn p d D φ ψ r lam).differentiableAt)
    (fun lam ↦ by
      rw [(hasDerivAt_distortionDualFn p d D φ ψ r lam).deriv]
      exact distortionDualFnDeriv_nonpos p d hφ hψ hr lam)

/-- Strict antitonicity of `G(λ)` on `ℝ` under nondegenerate distortion (Section III-A,
line 388). -/
theorem strictAnti_distortionDualFn (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ y, 0 ≤ ψ y) (hr : ∀ y, 0 ≤ r y)
    (hact : ∃ x y, 0 < φ x ∧ 0 < ψ y ∧ 0 < (p x).toReal ∧ 0 < r y ∧ d x y ≠ 0) :
    StrictAnti (distortionDualFn p d D φ ψ r) := by
  have hanti : StrictAntiOn (distortionDualFn p d D φ ψ r) Set.univ := by
    refine strictAntiOn_of_deriv_neg convex_univ
      (fun lam _ ↦
        (hasDerivAt_distortionDualFn p d D φ ψ r lam).continuousAt.continuousWithinAt)
      (fun lam _ ↦ ?_)
    rw [(hasDerivAt_distortionDualFn p d D φ ψ r lam).deriv]
    exact distortionDualFnDeriv_neg p d hφ hψ hr hact lam
  exact fun lam₁ lam₂ hlt ↦ hanti (Set.mem_univ lam₁) (Set.mem_univ lam₂) hlt

/-- Uniqueness of any root `G(λ) = 0` on `ℝ` under strict antitonicity. -/
theorem distortionDualFn_root_unique (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ y, 0 ≤ ψ y) (hr : ∀ y, 0 ≤ r y)
    (hact : ∃ x y, 0 < φ x ∧ 0 < ψ y ∧ 0 < (p x).toReal ∧ 0 < r y ∧ d x y ≠ 0)
    {lam₁ lam₂ : ℝ}
    (h₁ : distortionDualFn p d D φ ψ r lam₁ = 0)
    (h₂ : distortionDualFn p d D φ ψ r lam₂ = 0) :
    lam₁ = lam₂ :=
  (strictAnti_distortionDualFn p d D hφ hψ hr hact).injective (h₁.trans h₂.symm)

end DistortionDual

section SubproblemRDeriv

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Partial derivative of `commOTLagrangian` with respect to entry `r y₀` at `r y₀ ≠ 0`
(Section III-B, unnumbered display before eq. (9)):
$$\frac{\partial \mathcal{L}}{\partial r_j} =
  -\sum_{i=1}^M w_{ij} p_i \frac{1}{r_j} - \beta_j + \eta.$$ -/
theorem hasDerivAt_commOTLagrangian_r [DecidableEq Y]
    (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (w : X → Y → ℝ) (r : Y → ℝ) (α : X → ℝ) (β : Y → ℝ) (lam eta : ℝ)
    (y₀ : Y) (hr : r y₀ ≠ 0) :
    HasDerivAt
      (fun t ↦ commOTLagrangian p d D w (Function.update r y₀ t) α β lam eta)
      (-(∑ x : X, w x y₀ * (p x).toReal) * (1 / r y₀) - β y₀ + eta)
      (r y₀) := by
  have hdecomp : ∀ t : ℝ,
      commOTLagrangian p d D w (Function.update r y₀ t) α β lam eta =
      (-(∑ x : X, w x y₀ * (p x).toReal) * Real.log t + t * (eta - β y₀)) +
        ((∑ x : X, (w x y₀ * (p x).toReal) * Real.log (w x y₀)) +
          (∑ x : X, ∑ y ∈ Finset.univ.erase y₀,
            (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y))) +
          (∑ x : X, α x * (∑ y : Y, w x y - 1)) +
          (β y₀ * (∑ x : X, w x y₀ * (p x).toReal) +
            ∑ y ∈ Finset.univ.erase y₀, β y * (∑ x : X, w x y * (p x).toReal - r y)) +
          lam * (∑ x : X, ∑ y : Y, w x y * (p x).toReal * d x y - D) +
          eta * (∑ y ∈ Finset.univ.erase y₀, r y - 1)) := by
    intro t
    rw [commOTLagrangian_apply, commOTMatrixObj_apply]
    have h1 :
        ∑ x : X, ∑ y : Y,
          (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (Function.update r y₀ t y)) =
        -(∑ x : X, w x y₀ * (p x).toReal) * Real.log t +
          (∑ x : X, (w x y₀ * (p x).toReal) * Real.log (w x y₀)) +
          (∑ x : X, ∑ y ∈ Finset.univ.erase y₀,
            (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y))) := by
      have hinner : ∀ x : X,
          ∑ y : Y,
            (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (Function.update r y₀ t y)) =
          (w x y₀ * (p x).toReal) * (Real.log (w x y₀) - Real.log t) +
            ∑ y ∈ Finset.univ.erase y₀,
              (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y)) := by
        intro x
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      simp_rw [hinner, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have h2 :
        ∑ y : Y, β y * (∑ x : X, w x y * (p x).toReal - Function.update r y₀ t y) =
        -t * β y₀ + β y₀ * (∑ x : X, w x y₀ * (p x).toReal) +
          ∑ y ∈ Finset.univ.erase y₀, β y * (∑ x : X, w x y * (p x).toReal - r y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      simp only [Function.update_self]
      have hy : ∑ y ∈ Finset.univ.erase y₀,
          β y * (∑ x : X, w x y * (p x).toReal - Function.update r y₀ t y) =
          ∑ y ∈ Finset.univ.erase y₀, β y * (∑ x : X, w x y * (p x).toReal - r y) :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      rw [hy]; ring
    have h3 : eta * (∑ y : Y, Function.update r y₀ t y - 1) =
        t * eta + eta * (∑ y ∈ Finset.univ.erase y₀, r y - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      simp only [Function.update_self]
      have hy : ∑ y ∈ Finset.univ.erase y₀, Function.update r y₀ t y =
          ∑ y ∈ Finset.univ.erase y₀, r y :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      rw [hy]; ring
    rw [h1, h2, h3]; ring
  have hlog := (Real.hasDerivAt_log hr).const_mul (-(∑ x : X, w x y₀ * (p x).toReal))
  have hlin := (hasDerivAt_id (r y₀)).mul_const (eta - β y₀)
  convert (hlog.add hlin).add_const _ using 1
  · ext t
    exact hdecomp t
  · simp only [one_div]
    ring

end SubproblemRDeriv

section SubproblemR

variable {X Y : Type*} [Fintype X]

/-- Stationarity $\partial \mathcal{L} / \partial r_j = 0$ (eq. (9)) yields the explicit dual
representation $r_j = (\sum_i w_{ij} p_i) / (\eta - \beta_j)$ when $r_j \neq 0$ and
$\eta \neq \beta_j$. -/
theorem r_eq_div_iff_lagrangian_r_deriv_eq_zero
    (p : PMF X) {w : X → Y → ℝ} {r : Y → ℝ} {β : Y → ℝ} {eta : ℝ} {y : Y}
    (hr : r y ≠ 0) (heta : eta ≠ β y) :
    -(∑ x : X, w x y * (p x).toReal) * (1 / r y) - β y + eta = 0 ↔
      r y = (∑ x : X, w x y * (p x).toReal) / (eta - β y) := by
  have hsub : eta - β y ≠ 0 := sub_ne_zero.mpr heta
  rw [eq_div_iff hsub]
  constructor
  · intro h
    have hmul : (-(∑ x : X, w x y * (p x).toReal) * (1 / r y) - β y + eta) * r y = 0 := by
      rw [h, zero_mul]
    field_simp [hr] at hmul
    linarith
  · intro h
    field_simp [hr]
    linarith

variable [Fintype Y]

/-- The marginal normalization dual function $F(\eta)$ (eq. (10)):
$$F(\eta) = \sum_{j=1}^N \left[\left(\sum_{i=1}^M w_{ij} p_i\right) \Big/ (\eta - \beta_j)\right]
  - 1.$$ -/
def marginalDualFn (p : PMF X) (w : X → Y → ℝ) (β : Y → ℝ) (eta : ℝ) : ℝ :=
  ∑ y : Y, (∑ x : X, w x y * (p x).toReal) / (eta - β y) - 1

@[simp]
lemma marginalDualFn_apply (p : PMF X) (w : X → Y → ℝ) (β : Y → ℝ) (eta : ℝ) :
    marginalDualFn p w β eta =
      ∑ y : Y, (∑ x : X, w x y * (p x).toReal) / (eta - β y) - 1 := by
  unfold marginalDualFn; rfl

/-- Derivative $F'(\eta)$ of the marginal normalization dual function (Section III-B, line 428):
$$F'(\eta) = -\sum_{j=1}^N \left[\left(\sum_{i=1}^M w_{ij} p_i\right) \Big/
  (\eta - \beta_j)^2\right].$$ -/
def marginalDualFnDeriv (p : PMF X) (w : X → Y → ℝ) (β : Y → ℝ) (eta : ℝ) : ℝ :=
  -∑ y : Y, (∑ x : X, w x y * (p x).toReal) / (eta - β y) ^ 2

@[simp]
lemma marginalDualFnDeriv_apply (p : PMF X) (w : X → Y → ℝ) (β : Y → ℝ) (eta : ℝ) :
    marginalDualFnDeriv p w β eta =
      -∑ y : Y, (∑ x : X, w x y * (p x).toReal) / (eta - β y) ^ 2 := by
  unfold marginalDualFnDeriv; rfl

/-- Differentiability of `marginalDualFn` away from the poles $\{\beta_j\}_{j \in \mathcal{Y}}$
(Section III-B, line 428). -/
theorem hasDerivAt_marginalDualFn (p : PMF X) (w : X → Y → ℝ) (β : Y → ℝ) {eta : ℝ}
    (heta : ∀ y : Y, eta ≠ β y) :
    HasDerivAt (marginalDualFn p w β) (marginalDualFnDeriv p w β eta) eta := by
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ y : Y, (∑ x : X, w x y * (p x).toReal) * (t - β y)⁻¹)
        (∑ y : Y, -((∑ x : X, w x y * (p x).toReal) / (eta - β y) ^ 2))
        eta := by
    refine HasDerivAt.fun_sum fun y _ ↦ ?_
    have hsub_ne : eta - β y ≠ 0 := sub_ne_zero.mpr (heta y)
    have hden : HasDerivAt (fun t : ℝ ↦ t - β y) 1 eta := (hasDerivAt_id eta).sub_const (β y)
    have hdiv := (hden.inv hsub_ne).const_mul (∑ x : X, w x y * (p x).toReal)
    convert hdiv using 1
    ring
  convert hsum.sub_const 1 using 1
  · ext t
    rw [marginalDualFn_apply]
    simp_rw [div_eq_mul_inv]
  · rw [marginalDualFnDeriv_apply]
    simp only [Finset.sum_neg_distrib]

/-- Maximum dual multiplier $\max_{j \in \mathcal{Y}} \beta_j$ defining the upper pole
threshold for $\eta$. -/
def betaMax [Nonempty Y] (β : Y → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty β

lemma le_betaMax [Nonempty Y] (β : Y → ℝ) (y : Y) : β y ≤ betaMax β :=
  Finset.le_sup' β (Finset.mem_univ y)

theorem exists_eq_betaMax [Nonempty Y] (β : Y → ℝ) : ∃ y : Y, β y = betaMax β := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty β
  exact ⟨y, hy.symm⟩

/-- Strict negativity $F'(\eta) < 0$ on $(\max_j \beta_j, +\infty)$ when all column weights
$c_j = \sum_i w_{ij} p_i$ are positive (Section III-B, line 428). -/
theorem marginalDualFnDeriv_neg_on_Ioi [Nonempty Y]
    (p : PMF X) {w : X → Y → ℝ} (β : Y → ℝ)
    (hc : ∀ y : Y, 0 < ∑ x : X, w x y * (p x).toReal)
    {eta : ℝ} (heta : betaMax β < eta) :
    marginalDualFnDeriv p w β eta < 0 := by
  rw [marginalDualFnDeriv_apply, neg_lt_zero]
  refine Finset.sum_pos (fun y _ ↦ ?_) Finset.univ_nonempty
  have hden : 0 < eta - β y := sub_pos.mpr (lt_of_le_of_lt (le_betaMax β y) heta)
  exact div_pos (hc y) (sq_pos_of_pos hden)

/-- Strict antitonicity of `marginalDualFn` on the open half-line $(\max_j \beta_j, +\infty)$
(Section III-B, line 432). -/
theorem strictAntiOn_marginalDualFn_Ioi [Nonempty Y]
    (p : PMF X) {w : X → Y → ℝ} (β : Y → ℝ)
    (hc : ∀ y : Y, 0 < ∑ x : X, w x y * (p x).toReal) :
    StrictAntiOn (marginalDualFn p w β) (Set.Ioi (betaMax β)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · intro eta heta
    have hne : ∀ y : Y, eta ≠ β y := fun y ↦
      (lt_of_le_of_lt (le_betaMax β y) heta).ne'
    exact (hasDerivAt_marginalDualFn p w β hne).continuousAt.continuousWithinAt
  · intro eta heta
    rw [interior_Ioi] at heta
    have hne : ∀ y : Y, eta ≠ β y := fun y ↦
      (lt_of_le_of_lt (le_betaMax β y) heta).ne'
    rw [(hasDerivAt_marginalDualFn p w β hne).deriv]
    exact marginalDualFnDeriv_neg_on_Ioi p β hc heta

/-- Near the right of the pole $\max_j \beta_j$, $F(\max_j \beta_j + \varepsilon) > 0$
(Section III-B, line 436). -/
theorem exists_marginalDualFn_pos_right [Nonempty Y]
    (p : PMF X) {w : X → Y → ℝ} (β : Y → ℝ)
    (hc : ∀ y : Y, 0 < ∑ x : X, w x y * (p x).toReal) :
    ∃ eta₁ ∈ Set.Ioi (betaMax β), 0 < marginalDualFn p w β eta₁ := by
  obtain ⟨y₀, hy₀⟩ := exists_eq_betaMax β
  set c₀ := ∑ x : X, w x y₀ * (p x).toReal
  have hc₀ : 0 < c₀ := hc y₀
  refine ⟨betaMax β + c₀ / 2, by simp [Set.mem_Ioi]; linarith, ?_⟩
  rw [marginalDualFn_apply, sub_pos]
  have hterm_nonneg : ∀ y ∈ (Finset.univ : Finset Y),
      0 ≤ (∑ x : X, w x y * (p x).toReal) / (betaMax β + c₀ / 2 - β y) := by
    intro y _
    refine div_nonneg (hc y).le ?_
    have hle := le_betaMax β y
    linarith
  have hsingle := Finset.single_le_sum hterm_nonneg (Finset.mem_univ y₀)
  have hy₀_val : c₀ / (betaMax β + c₀ / 2 - β y₀) = 2 := by
    rw [hy₀]
    field_simp [hc₀.ne']
    ring
  linarith

/-- For sufficiently large $\eta > \max_j \beta_j$, $F(\eta) < 0$. -/
theorem exists_marginalDualFn_neg_large [Nonempty Y]
    (p : PMF X) {w : X → Y → ℝ} (β : Y → ℝ)
    (hc : ∀ y : Y, 0 < ∑ x : X, w x y * (p x).toReal) :
    ∃ eta₂ ∈ Set.Ioi (betaMax β), marginalDualFn p w β eta₂ < 0 := by
  set C := ∑ y : Y, ∑ x : X, w x y * (p x).toReal
  have hC : 0 < C := Finset.sum_pos (fun y _ ↦ hc y) Finset.univ_nonempty
  refine ⟨betaMax β + C + 1, by simp [Set.mem_Ioi]; linarith, ?_⟩
  rw [marginalDualFn_apply, sub_neg]
  have hterm_le : ∀ y ∈ (Finset.univ : Finset Y),
      (∑ x : X, w x y * (p x).toReal) / (betaMax β + C + 1 - β y) ≤
        (∑ x : X, w x y * (p x).toReal) / (C + 1) := by
    intro y _
    refine div_le_div_of_nonneg_left (hc y).le (by linarith) ?_
    have hle := le_betaMax β y
    linarith
  calc ∑ y : Y, (∑ x : X, w x y * (p x).toReal) / (betaMax β + C + 1 - β y)
      ≤ ∑ y : Y, (∑ x : X, w x y * (p x).toReal) / (C + 1) :=
        Finset.sum_le_sum hterm_le
    _ = C / (C + 1) := by rw [← Finset.sum_div]
    _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)

/-- **Existence and Uniqueness of the Pole-Interval Root of $F(\eta)$ (Section III-B, line 436)**:
When $\sum_{i=1}^M w_{ij} p_i > 0$ for every $j \in \mathcal{Y}$, the rational dual function
$F(\eta)$ has a unique root $\eta^* \in (\max_{j \in \mathcal{Y}} \beta_j, +\infty)$. -/
theorem existsUnique_root_marginalDualFn_Ioi [Nonempty Y]
    (p : PMF X) {w : X → Y → ℝ} (β : Y → ℝ)
    (hc : ∀ y : Y, 0 < ∑ x : X, w x y * (p x).toReal) :
    ∃! eta : ℝ, eta ∈ Set.Ioi (betaMax β) ∧ marginalDualFn p w β eta = 0 := by
  obtain ⟨eta₁, heta₁, hpos⟩ := exists_marginalDualFn_pos_right p β hc
  obtain ⟨eta₂, heta₂, hneg⟩ := exists_marginalDualFn_neg_large p β hc
  have hanti := strictAntiOn_marginalDualFn_Ioi p β hc
  have hlt : eta₁ < eta₂ := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have := hanti heta₂ heta₁ hgt
      linarith
  have hcont_on : ContinuousOn (marginalDualFn p w β) (Set.Icc eta₁ eta₂) := by
    intro eta heta
    have heta_ioi : eta ∈ Set.Ioi (betaMax β) :=
      lt_of_lt_of_le heta₁ heta.1
    have hne : ∀ y : Y, eta ≠ β y := fun y ↦
      (lt_of_le_of_lt (le_betaMax β y) heta_ioi).ne'
    exact (hasDerivAt_marginalDualFn p w β hne).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (marginalDualFn p w β eta₂) (marginalDualFn p w β eta₁) :=
    ⟨hneg.le, hpos.le⟩
  obtain ⟨eta, heta_icc, heta_root⟩ :=
    intermediate_value_Icc' hlt.le hcont_on hzero_mem
  have heta_ioi : eta ∈ Set.Ioi (betaMax β) := lt_of_lt_of_le heta₁ heta_icc.1
  refine ⟨eta, ⟨heta_ioi, heta_root⟩, ?_⟩
  rintro eta' ⟨heta'_ioi, heta'_root⟩
  exact hanti.injOn heta'_ioi heta_ioi (heta'_root.trans heta_root.symm)

/-- At the unique root $\eta^* \in (\max_j \beta_j, +\infty)$ of $F(\eta) = 0$, the updated
vector $r_j = (\sum_i w_{ij} p_i) / (\eta^* - \beta_j)$ has strictly positive entries summing
to $1$ (eqs. (9)–(10)). -/
theorem r_pos_and_sum_one_of_marginalDualFn_eq_zero [Nonempty Y]
    (p : PMF X) {w : X → Y → ℝ} {β : Y → ℝ} {eta : ℝ}
    (hc : ∀ y : Y, 0 < ∑ x : X, w x y * (p x).toReal)
    (heta : betaMax β < eta)
    (hroot : marginalDualFn p w β eta = 0) :
    (∀ y : Y, 0 < (∑ x : X, w x y * (p x).toReal) / (eta - β y)) ∧
      (∑ y : Y, (∑ x : X, w x y * (p x).toReal) / (eta - β y) = 1) := by
  refine ⟨fun y ↦ div_pos (hc y) (sub_pos.mpr (lt_of_le_of_lt (le_betaMax β y) heta)), ?_⟩
  rw [marginalDualFn_apply, sub_eq_zero] at hroot
  exact hroot

end SubproblemR

end Papers.arxiv_2212_10098
