module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16733.Model
public import Papers.arxiv_2203_16733.ObserverKernel

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Observer Inverse and Direct Backstepping Kernels and Volterra Resolvent Identities

This module defines the observer backstepping inverse kernel $P(x, y)$, the observer injection gain
$p_1(x, l) = D P(x, l)$, and the direct observer backstepping kernel $Q(x, y)$ from the global
Goursat solver in `ObserverKernel`, establishes their $C^2(\mathbb{R}^2)$ regularity, kernel PDEs,
diagonal and $x = 0$ Robin boundary conditions, global uniqueness, two-sided Volterra resolvent
identities, and uniform $C^1$/mixed-partial bounds on $[0, \bar{l}]^2$.

All results are proved under standard Lean axioms.

## Main declarations

* `goursatPullback`, `contDiff_goursatPullback`, `goursatPullback_diag`,
  `partialFst_goursatPullback_zero`, `goursatPullback_pde`, `goursatPullback_unique`:
  characteristic-coordinate pullback $K(x, y) = e^{\alpha(x - y)} G(y + x, y - x)$ with global
  $C^2$ regularity, boundary/diagonal evaluations, hyperbolic PDE, and global $C^2$ uniqueness.
* `observerKernelP`, `observerGainP1`, `observerKernelQ`: inverse and direct observer backstepping
  kernels and observer boundary-injection gain.
* `contDiff_observerKernelP`, `observerKernelP_diag`, `partialFst_observerKernelP_zero`,
  `observerKernelP_pde`: $C^2(\mathbb{R}^2)$ regularity, diagonal condition, $x = 0$ Neumann
  condition, and kernel PDE for $P$.
* `contDiff_observerKernelQ`, `observerKernelQ_diag`, `partialFst_observerKernelQ_zero`,
  `observerKernelQ_pde`: $C^2(\mathbb{R}^2)$ regularity, diagonal condition, $x = 0$ Robin
  condition, and kernel PDE for $Q$.
* `observerKernel_resolvent_PQ`, `observerKernel_resolvent_QP`, `observerKernel_box_bounds`:
  global two-sided Volterra resolvent identities relating $P$ and $Q$ and uniform bounds on
  $[0, \bar{l}]^2$.

## Source correspondence

* `BIB_CDC21.tex` (Section 3, Subsections 3.2–3.3):
  –, ,
  –.

## Source discrepancy notes

* In `\eqref{KernelPDE1}`, the sign of $a P_y$ is written $-a P_y$ rather than $+a P_y$; with
  $P(x, y) = e^{\frac{a}{2D}(x - y)} G(y + x, y - x)$, $P$ satisfies
  $D P_{yy} - D P_{xx} + a P_x + a P_y = \lambda P$.
* In `\eqref{kernelPDE2-inv}`–`\eqref{kernelPDE3-inv}`, the direct kernel boundary data are stated
  as $Q(x, x) = -\frac{\lambda}{2D} x + \gamma_1$ and $Q_x(0, y) = 0$; the Volterra resolvent
  identities $P(x, y) - Q(x, y) = \int_x^y P(x, \sigma) Q(\sigma, y)\,d\sigma =
  \int_x^y Q(x, \sigma) P(\sigma, y)\,d\sigma$ uniquely determine
  $Q(x, x) = \frac{\lambda}{2D} x + \gamma_1$ and $Q_x(0, y) = \gamma_1 Q(0, y)$.
-/

@[expose] public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Characteristic Pullback and Global Uniqueness -/

section CharacteristicPullback

/-- Characteristic-coordinate pullback $K(x, y) = e^{\alpha(x - y)} G(y + x, y - x)$ of the
four-parameter Goursat kernel $G = \mathrm{goursatKernel}\,c\,c_0\,\mu_0\,\gamma_1$. -/
noncomputable def goursatPullback (α c c₀ μ₀ γ₁ : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (α * (q.1 - q.2)) * goursatKernel c c₀ μ₀ γ₁ (q.2 + q.1, q.2 - q.1)

theorem goursatPullback_def (α c c₀ μ₀ γ₁ : ℝ) (q : ℝ × ℝ) :
    goursatPullback α c c₀ μ₀ γ₁ q =
      Real.exp (α * (q.1 - q.2)) * goursatKernel c c₀ μ₀ γ₁ (q.2 + q.1, q.2 - q.1) := rfl

@[simp, grind =]
theorem goursatPullback_apply (α c c₀ μ₀ γ₁ x y : ℝ) :
    goursatPullback α c c₀ μ₀ γ₁ (x, y) =
      Real.exp (α * (x - y)) * goursatKernel c c₀ μ₀ γ₁ (y + x, y - x) := rfl

/-- Diagonal evaluation $K(x, x) = 2 c_0 x + \gamma_1$. -/
theorem goursatPullback_diag (α c c₀ μ₀ γ₁ x : ℝ) :
    goursatPullback α c c₀ μ₀ γ₁ (x, x) = 2 * c₀ * x + γ₁ := by
  rw [goursatPullback_apply, sub_self, mul_zero, Real.exp_zero, one_mul, ← two_mul,
    goursatKernel_axis]
  ring

/-- Global $C^2(\mathbb{R}^2)$ regularity of `goursatPullback`. -/
theorem contDiff_goursatPullback (α c c₀ μ₀ γ₁ : ℝ) :
    ContDiff ℝ 2 (goursatPullback α c c₀ μ₀ γ₁) := by
  have hexp : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ Real.exp (α * (q.1 - q.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.sub contDiff_snd))
  have hchar : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ (q.2 + q.1, q.2 - q.1) :=
    (contDiff_snd.add contDiff_fst).prodMk (contDiff_snd.sub contDiff_fst)
  exact hexp.mul ((contDiff_goursatKernel c c₀ μ₀ γ₁).comp hchar)

private lemma hasDerivAt_char_fst {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (q : ℝ × ℝ) :
    HasDerivAt (fun x ↦ G (q.2 + x, q.2 - x))
      (partialFst G (q.2 + q.1, q.2 - q.1) - partialSnd G (q.2 + q.1, q.2 - q.1)) q.1 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ q.2 + x) 1 q.1 := by
    simpa using (hasDerivAt_id q.1).const_add q.2
  have h2 : HasDerivAt (fun x : ℝ ↦ q.2 - x) (-1) q.1 := by
    simpa using (hasDerivAt_id q.1).const_sub q.2
  refine (hasDerivAt_comp_curve isOpen_univ hG.contDiffOn (mem_univ (q.2 + q.1, q.2 - q.1))
    h1 h2).congr_deriv ?_
  simp only [smul_eq_mul, one_mul, neg_one_mul, sub_eq_add_neg]

private lemma hasDerivAt_char_snd {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (q : ℝ × ℝ) :
    HasDerivAt (fun y ↦ G (y + q.1, y - q.1))
      (partialFst G (q.2 + q.1, q.2 - q.1) + partialSnd G (q.2 + q.1, q.2 - q.1)) q.2 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y + q.1) 1 q.2 := by
    simpa using (hasDerivAt_id q.2).add_const q.1
  have h2 : HasDerivAt (fun y : ℝ ↦ y - q.1) 1 q.2 := by
    simpa using (hasDerivAt_id q.2).sub_const q.1
  refine (hasDerivAt_comp_curve (x := fun y ↦ y + q.1) (y := fun y ↦ y - q.1) (t := q.2)
    isOpen_univ hG.contDiffOn (mem_univ (q.2 + q.1, q.2 - q.1)) h1 h2).congr_deriv ?_
  simp only [smul_eq_mul, one_mul]

private lemma partialFst_char_pullback {α : ℝ} {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (q : ℝ × ℝ) :
    partialFst (fun p : ℝ × ℝ ↦ Real.exp (α * (p.1 - p.2)) * G (p.2 + p.1, p.2 - p.1)) q =
      Real.exp (α * (q.1 - q.2)) *
        (α * G (q.2 + q.1, q.2 - q.1) +
          partialFst G (q.2 + q.1, q.2 - q.1) - partialSnd G (q.2 + q.1, q.2 - q.1)) := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (α * (x - q.2)))
      (α * Real.exp (α * (q.1 - q.2))) q.1 := by
    simpa [mul_comm] using (((hasDerivAt_id' q.1).sub_const q.2).const_mul α).exp
  refine (hexp.mul (hasDerivAt_char_fst hG q)).deriv.trans ?_
  ring

private lemma partialSnd_char_pullback {α : ℝ} {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (q : ℝ × ℝ) :
    partialSnd (fun p : ℝ × ℝ ↦ Real.exp (α * (p.1 - p.2)) * G (p.2 + p.1, p.2 - p.1)) q =
      Real.exp (α * (q.1 - q.2)) *
        (-α * G (q.2 + q.1, q.2 - q.1) +
          partialFst G (q.2 + q.1, q.2 - q.1) + partialSnd G (q.2 + q.1, q.2 - q.1)) := by
  have hexp : HasDerivAt (fun y ↦ Real.exp (α * (q.1 - y)))
      (-α * Real.exp (α * (q.1 - q.2))) q.2 := by
    simpa [mul_comm] using (((hasDerivAt_id' q.2).const_sub q.1).const_mul α).exp
  refine (hexp.mul (hasDerivAt_char_snd hG q)).deriv.trans ?_
  ring

private lemma hasDerivAt_fst_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (q : ℝ × ℝ) :
    HasDerivAt (fun x ↦ f (x, q.2)) (partialFst f q) q.1 :=
  (hf.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
    (mem_univ q)).hasDerivAt_fst.congr_deriv (by simp)

private lemma hasDerivAt_snd_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (q : ℝ × ℝ) :
    HasDerivAt (fun y ↦ f (q.1, y)) (partialSnd f q) q.2 :=
  (hf.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
    (mem_univ q)).hasDerivAt_snd.congr_deriv (by simp)

private lemma char_wave_identity {α : ℝ} {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (q : ℝ × ℝ) :
    let K : ℝ × ℝ → ℝ := fun p ↦ Real.exp (α * (p.1 - p.2)) * G (p.2 + p.1, p.2 - p.1)
    partialSnd (partialSnd K) q - partialFst (partialFst K) q +
        2 * α * (partialFst K q + partialSnd K q) =
      4 * Real.exp (α * (q.1 - q.2)) *
        partialSnd (partialFst G) (q.2 + q.1, q.2 - q.1) := by
  intro K
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hGx1 : ContDiff ℝ 1 (partialFst G) :=
    contDiffOn_univ.mp (hG.contDiffOn.partialFst (F := G) isOpen_univ)
  have hGy1 : ContDiff ℝ 1 (partialSnd G) :=
    contDiffOn_univ.mp (hG.contDiffOn.partialSnd (F := G) isOpen_univ)
  have hH1 : ContDiff ℝ 1 (fun u : ℝ × ℝ ↦ α * G u + partialFst G u - partialSnd G u) :=
    ((contDiff_const.mul hG1).add hGx1).sub hGy1
  have hH2 : ContDiff ℝ 1 (fun u : ℝ × ℝ ↦ -α * G u + partialFst G u + partialSnd G u) :=
    ((contDiff_const.mul hG1).add hGx1).add hGy1
  have hKx_eq : partialFst K = fun p : ℝ × ℝ ↦
      Real.exp (α * (p.1 - p.2)) * (α * G (p.2 + p.1, p.2 - p.1) +
        partialFst G (p.2 + p.1, p.2 - p.1) - partialSnd G (p.2 + p.1, p.2 - p.1)) :=
    funext fun p ↦ partialFst_char_pullback hG1 p
  have hKy_eq : partialSnd K = fun p : ℝ × ℝ ↦
      Real.exp (α * (p.1 - p.2)) * (-α * G (p.2 + p.1, p.2 - p.1) +
        partialFst G (p.2 + p.1, p.2 - p.1) + partialSnd G (p.2 + p.1, p.2 - p.1)) :=
    funext fun p ↦ partialSnd_char_pullback hG1 p
  rw [hKx_eq, hKy_eq, partialFst_char_pullback hH1 q, partialSnd_char_pullback hH2 q]
  dsimp only
  set u : ℝ × ℝ := (q.2 + q.1, q.2 - q.1)
  have hGx_u : partialFst (fun p ↦ α * G p + partialFst G p - partialSnd G p) u =
      α * partialFst G u + partialFst (partialFst G) u - partialFst (partialSnd G) u := by
    have h1 := ((hasDerivAt_fst_of_contDiff hG1 u).const_mul α).add
      (hasDerivAt_fst_of_contDiff hGx1 u)
    exact (h1.sub (hasDerivAt_fst_of_contDiff hGy1 u)).deriv
  have hGy_u : partialSnd (fun p ↦ α * G p + partialFst G p - partialSnd G p) u =
      α * partialSnd G u + partialSnd (partialFst G) u - partialSnd (partialSnd G) u := by
    have h1 := ((hasDerivAt_snd_of_contDiff hG1 u).const_mul α).add
      (hasDerivAt_snd_of_contDiff hGx1 u)
    exact (h1.sub (hasDerivAt_snd_of_contDiff hGy1 u)).deriv
  have hHx_u : partialFst (fun p ↦ -α * G p + partialFst G p + partialSnd G p) u =
      -α * partialFst G u + partialFst (partialFst G) u + partialFst (partialSnd G) u := by
    have h1 := ((hasDerivAt_fst_of_contDiff hG1 u).const_mul (-α)).add
      (hasDerivAt_fst_of_contDiff hGx1 u)
    exact (h1.add (hasDerivAt_fst_of_contDiff hGy1 u)).deriv
  have hHy_u : partialSnd (fun p ↦ -α * G p + partialFst G p + partialSnd G p) u =
      -α * partialSnd G u + partialSnd (partialFst G) u + partialSnd (partialSnd G) u := by
    have h1 := ((hasDerivAt_snd_of_contDiff hG1 u).const_mul (-α)).add
      (hasDerivAt_snd_of_contDiff hGx1 u)
    exact (h1.add (hasDerivAt_snd_of_contDiff hGy1 u)).deriv
  have hschwarz : partialFst (partialSnd G) u = partialSnd (partialFst G) u :=
    partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ hG.contDiffOn (mem_univ u)
  rw [hGx_u, hGy_u, hHx_u, hHy_u, hschwarz]
  ring

/-- Robin boundary condition at $x = 0$: $\partial_x K(0, y) = (\alpha + \mu_0) K(0, y)$. -/
theorem partialFst_goursatPullback_zero (α c c₀ μ₀ γ₁ y : ℝ) :
    partialFst (goursatPullback α c c₀ μ₀ γ₁) (0, y) =
      (α + μ₀) * goursatPullback α c c₀ μ₀ γ₁ (0, y) := by
  have hG1 : ContDiff ℝ 1 (goursatKernel c c₀ μ₀ γ₁) :=
    (contDiff_goursatKernel c c₀ μ₀ γ₁).of_le (by norm_num)
  have hpull : goursatPullback α c c₀ μ₀ γ₁ = fun p : ℝ × ℝ ↦
      Real.exp (α * (p.1 - p.2)) * goursatKernel c c₀ μ₀ γ₁ (p.2 + p.1, p.2 - p.1) :=
    funext (goursatPullback_def α c c₀ μ₀ γ₁)
  rw [hpull, partialFst_char_pullback hG1 (0, y)]
  simp only [add_zero, sub_zero]
  have hdiag := goursatKernel_diag_deriv c c₀ μ₀ γ₁ y
  calc Real.exp (α * (0 - y)) *
        (α * goursatKernel c c₀ μ₀ γ₁ (y, y) +
          partialFst (goursatKernel c c₀ μ₀ γ₁) (y, y) -
          partialSnd (goursatKernel c c₀ μ₀ γ₁) (y, y))
      = Real.exp (α * (0 - y)) *
          (α * goursatKernel c c₀ μ₀ γ₁ (y, y) +
            (partialFst (goursatKernel c c₀ μ₀ γ₁) (y, y) -
              partialSnd (goursatKernel c c₀ μ₀ γ₁) (y, y))) := by ring
    _ = Real.exp (α * (0 - y)) *
          (α * goursatKernel c c₀ μ₀ γ₁ (y, y) + μ₀ * goursatKernel c c₀ μ₀ γ₁ (y, y)) := by
        rw [hdiag]
    _ = (α + μ₀) * (Real.exp (α * (0 - y)) * goursatKernel c c₀ μ₀ γ₁ (y, y)) := by ring

/-- Second-order hyperbolic PDE satisfied by `goursatPullback` everywhere on `ℝ × ℝ`. -/
theorem goursatPullback_pde (α c c₀ μ₀ γ₁ : ℝ) (q : ℝ × ℝ) :
    let K := goursatPullback α c c₀ μ₀ γ₁
    partialSnd (partialSnd K) q - partialFst (partialFst K) q +
        2 * α * (partialFst K q + partialSnd K q) = 4 * c * K q := by
  intro K
  have hpull : goursatPullback α c c₀ μ₀ γ₁ = fun p : ℝ × ℝ ↦
      Real.exp (α * (p.1 - p.2)) * goursatKernel c c₀ μ₀ γ₁ (p.2 + p.1, p.2 - p.1) :=
    funext (goursatPullback_def α c c₀ μ₀ γ₁)
  have hw := char_wave_identity (α := α) (contDiff_goursatKernel c c₀ μ₀ γ₁) q
  dsimp only [K]
  rw [hpull, hw, goursatKernel_pde]
  ring

/-- Global $C^2(\mathbb{R}^2)$ uniqueness for the characteristic pullback boundary-value problem. -/
theorem goursatPullback_unique {α c μ₀ : ℝ} {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K)
    (hpde : ∀ q, partialSnd (partialSnd K) q - partialFst (partialFst K) q +
      2 * α * (partialFst K q + partialSnd K q) = 4 * c * K q)
    (hdiag : ∀ x, K (x, x) = 0)
    (hbc0 : ∀ y, partialFst K (0, y) = (α + μ₀) * K (0, y))
    (q : ℝ × ℝ) : K q = 0 := by
  let G : ℝ × ℝ → ℝ := fun u ↦
    Real.exp (-(α * (((u.1 - u.2) / 2) - ((u.1 + u.2) / 2)))) *
      K ((u.1 - u.2) / 2, (u.1 + u.2) / 2)
  have hK_eq : K = fun p : ℝ × ℝ ↦ Real.exp (α * (p.1 - p.2)) * G (p.2 + p.1, p.2 - p.1) := by
    ext ⟨x, y⟩
    dsimp [G]
    have h1 : ((y + x) - (y - x)) / 2 = x := by ring
    have h2 : ((y + x) + (y - x)) / 2 = y := by ring
    rw [h1, h2, ← mul_assoc, ← Real.exp_add, show α * (x - y) + -(α * (x - y)) = 0 by ring,
      Real.exp_zero, one_mul]
  have hG : ContDiff ℝ 2 G := by
    have hexp : ContDiff ℝ 2 fun u : ℝ × ℝ ↦
        Real.exp (-(α * (((u.1 - u.2) / 2) - ((u.1 + u.2) / 2)))) :=
      Real.contDiff_exp.comp
        ((contDiff_const.mul (((contDiff_fst.sub contDiff_snd).div_const 2).sub
          ((contDiff_fst.add contDiff_snd).div_const 2))).neg)
    have hinv : ContDiff ℝ 2 fun u : ℝ × ℝ ↦ ((u.1 - u.2) / 2, (u.1 + u.2) / 2) :=
      ((contDiff_fst.sub contDiff_snd).div_const 2).prodMk
        ((contDiff_fst.add contDiff_snd).div_const 2)
    exact hexp.mul (hK.comp hinv)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hG_zero : ∀ u : ℝ × ℝ, G u = 0 := by
    refine goursatKernel_unique (c := c) (μ₀ := μ₀) hG ?_ ?_ ?_
    · intro ⟨ξ, η⟩
      set p : ℝ × ℝ := ((ξ - η) / 2, (ξ + η) / 2)
      have hp1 : p.2 + p.1 = ξ := by dsimp [p]; ring
      have hp2 : p.2 - p.1 = η := by dsimp [p]; ring
      have hw := char_wave_identity (α := α) hG p
      rw [← hK_eq, hp1, hp2] at hw
      have hpde_p := hpde p
      rw [hw] at hpde_p
      have hGp : G (ξ, η) = Real.exp (-(α * (p.1 - p.2))) * K p := by
        rw [hK_eq]; dsimp only; rw [hp1, hp2, ← mul_assoc, ← Real.exp_add,
          show -(α * (p.1 - p.2)) + α * (p.1 - p.2) = 0 by ring, Real.exp_zero, one_mul]
      have hpos : 0 < Real.exp (α * (p.1 - p.2)) := Real.exp_pos _
      have heq : 4 * Real.exp (α * (p.1 - p.2)) * partialSnd (partialFst G) (ξ, η) =
          4 * Real.exp (α * (p.1 - p.2)) * (c * G (ξ, η)) := by
        calc 4 * Real.exp (α * (p.1 - p.2)) * partialSnd (partialFst G) (ξ, η)
            = 4 * c * K p := hpde_p
          _ = 4 * c * (Real.exp (α * (p.1 - p.2)) * Real.exp (-(α * (p.1 - p.2)))) * K p := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ = 4 * Real.exp (α * (p.1 - p.2)) * (c * G (ξ, η)) := by rw [hGp]; ring
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hpos.ne') heq
    · intro ξ
      dsimp [G]
      rw [sub_zero, add_zero, hdiag, mul_zero]
    · intro η
      have h0 := hbc0 η
      rw [hK_eq, partialFst_char_pullback hG1 (0, η)] at h0
      dsimp only at h0
      rw [add_zero, sub_zero] at h0
      have hpos : 0 < Real.exp (α * (0 - η)) := Real.exp_pos _
      have h0' : Real.exp (α * (0 - η)) *
          (α * G (η, η) + partialFst G (η, η) - partialSnd G (η, η)) =
          Real.exp (α * (0 - η)) * ((α + μ₀) * G (η, η)) := by
        linarith
      have hlin := mul_left_cancel₀ hpos.ne' h0'
      linarith
  rw [hK_eq]
  dsimp only
  rw [hG_zero, mul_zero]

end CharacteristicPullback

/-! ### 2. Observer Inverse Kernel $P$, Gain $p_1$, Direct Kernel $Q$, and Volterra Resolvent -/

section ObserverKernels

/-- Observer inverse backstepping kernel $P(x, y)$ on $\mathbb{R}^2$. -/
noncomputable def observerKernelP (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) : ℝ :=
  goursatPullback (p.a / (2 * p.D)) (lam / (4 * p.D)) (lam / (4 * p.D))
    (-(p.a / (2 * p.D))) gamma₁ q

theorem observerKernelP_def (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) :
    observerKernelP p lam gamma₁ q =
      goursatPullback (p.a / (2 * p.D)) (lam / (4 * p.D)) (lam / (4 * p.D))
        (-(p.a / (2 * p.D))) gamma₁ q := rfl

@[simp, grind =]
theorem observerKernelP_apply (p : AxonParams) (lam gamma₁ x y : ℝ) :
    observerKernelP p lam gamma₁ (x, y) =
      goursatPullback (p.a / (2 * p.D)) (lam / (4 * p.D)) (lam / (4 * p.D))
        (-(p.a / (2 * p.D))) gamma₁ (x, y) := rfl

/-- Observer boundary-injection gain $p_1(x, l) = D P(x, l)$ (`\eqref{obulin-PDE}`). -/
noncomputable def observerGainP1 (p : AxonParams) (lam gamma₁ x l : ℝ) : ℝ :=
  p.D * observerKernelP p lam gamma₁ (x, l)

theorem observerGainP1_def (p : AxonParams) (lam gamma₁ x l : ℝ) :
    observerGainP1 p lam gamma₁ x l = p.D * observerKernelP p lam gamma₁ (x, l) := rfl

@[simp, grind =]
theorem observerGainP1_apply (p : AxonParams) (lam gamma₁ x l : ℝ) :
    observerGainP1 p lam gamma₁ x l = p.D * observerKernelP p lam gamma₁ (x, l) := rfl

/-- Observer direct backstepping kernel $Q(x, y)$ on $\mathbb{R}^2$. -/
noncomputable def observerKernelQ (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) : ℝ :=
  goursatPullback (p.a / (2 * p.D)) (-(lam / (4 * p.D))) (lam / (4 * p.D))
    (-(p.a / (2 * p.D)) + gamma₁) gamma₁ q

theorem observerKernelQ_def (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) :
    observerKernelQ p lam gamma₁ q =
      goursatPullback (p.a / (2 * p.D)) (-(lam / (4 * p.D))) (lam / (4 * p.D))
        (-(p.a / (2 * p.D)) + gamma₁) gamma₁ q := rfl

@[simp, grind =]
theorem observerKernelQ_apply (p : AxonParams) (lam gamma₁ x y : ℝ) :
    observerKernelQ p lam gamma₁ (x, y) =
      goursatPullback (p.a / (2 * p.D)) (-(lam / (4 * p.D))) (lam / (4 * p.D))
        (-(p.a / (2 * p.D)) + gamma₁) gamma₁ (x, y) := rfl

theorem contDiff_observerKernelP (p : AxonParams) (lam gamma₁ : ℝ) :
    ContDiff ℝ 2 (observerKernelP p lam gamma₁) :=
  contDiff_goursatPullback _ _ _ _ _

theorem contDiff_observerKernelQ (p : AxonParams) (lam gamma₁ : ℝ) :
    ContDiff ℝ 2 (observerKernelQ p lam gamma₁) :=
  contDiff_goursatPullback _ _ _ _ _

/-- Diagonal condition $P(x, x) = \frac{\lambda}{2D} x + \gamma_1$ (`\eqref{kernelPDE2}`). -/
theorem observerKernelP_diag (p : AxonParams) (lam gamma₁ x : ℝ) :
    observerKernelP p lam gamma₁ (x, x) = (lam / (2 * p.D)) * x + gamma₁ := by
  rw [observerKernelP_apply, goursatPullback_diag]
  have hD : p.D ≠ 0 := p.hD.ne'
  field_simp [hD]
  ring

/-- Neumann boundary condition $P_x(0, y) = 0$ (`\eqref{kernelPDE3}`). -/
@[simp]
theorem partialFst_observerKernelP_zero (p : AxonParams) (lam gamma₁ y : ℝ) :
    partialFst (observerKernelP p lam gamma₁) (0, y) = 0 := by
  have hP : observerKernelP p lam gamma₁ =
      goursatPullback (p.a / (2 * p.D)) (lam / (4 * p.D)) (lam / (4 * p.D))
        (-(p.a / (2 * p.D))) gamma₁ :=
    funext (observerKernelP_def p lam gamma₁)
  rw [hP, partialFst_goursatPullback_zero, add_neg_cancel, zero_mul]

/-- Observer inverse kernel PDE $D P_{yy} - D P_{xx} + a P_x + a P_y = \lambda P$. -/
theorem observerKernelP_pde (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) :
    let P := observerKernelP p lam gamma₁
    p.D * partialSnd (partialSnd P) q - p.D * partialFst (partialFst P) q +
        p.a * partialFst P q + p.a * partialSnd P q = lam * P q := by
  intro P
  have hw := goursatPullback_pde (p.a / (2 * p.D)) (lam / (4 * p.D)) (lam / (4 * p.D))
    (-(p.a / (2 * p.D))) gamma₁ q
  change partialSnd (partialSnd P) q - partialFst (partialFst P) q +
      2 * (p.a / (2 * p.D)) * (partialFst P q + partialSnd P q) =
    4 * (lam / (4 * p.D)) * P q at hw
  have hD : p.D ≠ 0 := p.hD.ne'
  have hmul := congrArg (p.D * ·) hw
  have h1 : p.D * (2 * (p.a / (2 * p.D))) = p.a := by field_simp [hD]
  have h2 : p.D * (4 * (lam / (4 * p.D))) = lam := by field_simp [hD]
  calc p.D * partialSnd (partialSnd P) q - p.D * partialFst (partialFst P) q +
          p.a * partialFst P q + p.a * partialSnd P q
      = p.D * (partialSnd (partialSnd P) q - partialFst (partialFst P) q +
          2 * (p.a / (2 * p.D)) * (partialFst P q + partialSnd P q)) := by
          rw [show p.D * (partialSnd (partialSnd P) q - partialFst (partialFst P) q +
              2 * (p.a / (2 * p.D)) * (partialFst P q + partialSnd P q)) =
              p.D * partialSnd (partialSnd P) q - p.D * partialFst (partialFst P) q +
              (p.D * (2 * (p.a / (2 * p.D)))) * (partialFst P q + partialSnd P q) by ring, h1]
          ring
    _ = p.D * (4 * (lam / (4 * p.D)) * P q) := hmul
    _ = lam * P q := by rw [← mul_assoc, h2]

/-- Diagonal condition $Q(x, x) = \frac{\lambda}{2D} x + \gamma_1$. -/
theorem observerKernelQ_diag (p : AxonParams) (lam gamma₁ x : ℝ) :
    observerKernelQ p lam gamma₁ (x, x) = (lam / (2 * p.D)) * x + gamma₁ := by
  rw [observerKernelQ_apply, goursatPullback_diag]
  have hD : p.D ≠ 0 := p.hD.ne'
  field_simp [hD]
  ring

/-- Robin boundary condition $Q_x(0, y) = \gamma_1 Q(0, y)$. -/
@[simp]
theorem partialFst_observerKernelQ_zero (p : AxonParams) (lam gamma₁ y : ℝ) :
    partialFst (observerKernelQ p lam gamma₁) (0, y) =
      gamma₁ * observerKernelQ p lam gamma₁ (0, y) := by
  have hQ : observerKernelQ p lam gamma₁ =
      goursatPullback (p.a / (2 * p.D)) (-(lam / (4 * p.D))) (lam / (4 * p.D))
        (-(p.a / (2 * p.D)) + gamma₁) gamma₁ :=
    funext (observerKernelQ_def p lam gamma₁)
  rw [hQ, partialFst_goursatPullback_zero, add_neg_cancel_left]

/-- Observer direct kernel PDE $D Q_{xx} - a Q_x - D Q_{yy} - a Q_y = \lambda Q$. -/
theorem observerKernelQ_pde (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) :
    let Q := observerKernelQ p lam gamma₁
    p.D * partialFst (partialFst Q) q - p.a * partialFst Q q -
        p.D * partialSnd (partialSnd Q) q - p.a * partialSnd Q q = lam * Q q := by
  intro Q
  have hw := goursatPullback_pde (p.a / (2 * p.D)) (-(lam / (4 * p.D))) (lam / (4 * p.D))
    (-(p.a / (2 * p.D)) + gamma₁) gamma₁ q
  change partialSnd (partialSnd Q) q - partialFst (partialFst Q) q +
      2 * (p.a / (2 * p.D)) * (partialFst Q q + partialSnd Q q) =
    4 * (-(lam / (4 * p.D))) * Q q at hw
  have hD : p.D ≠ 0 := p.hD.ne'
  have hmul := congrArg (p.D * ·) hw
  have h1 : p.D * (2 * (p.a / (2 * p.D))) = p.a := by field_simp [hD]
  have h2 : p.D * (4 * (-(lam / (4 * p.D)))) = -lam := by field_simp [hD]
  have h3 : p.D * (partialSnd (partialSnd Q) q - partialFst (partialFst Q) q) +
      p.a * (partialFst Q q + partialSnd Q q) = -lam * Q q := by
    calc p.D * (partialSnd (partialSnd Q) q - partialFst (partialFst Q) q) +
            p.a * (partialFst Q q + partialSnd Q q)
        = p.D * (partialSnd (partialSnd Q) q - partialFst (partialFst Q) q +
            2 * (p.a / (2 * p.D)) * (partialFst Q q + partialSnd Q q)) := by
            rw [show p.D * (partialSnd (partialSnd Q) q - partialFst (partialFst Q) q +
                2 * (p.a / (2 * p.D)) * (partialFst Q q + partialSnd Q q)) =
                p.D * (partialSnd (partialSnd Q) q - partialFst (partialFst Q) q) +
                (p.D * (2 * (p.a / (2 * p.D)))) * (partialFst Q q + partialSnd Q q) by ring, h1]
      _ = p.D * (4 * (-(lam / (4 * p.D))) * Q q) := hmul
      _ = -lam * Q q := by rw [← mul_assoc, h2]
  linarith

private lemma continuous_partialFst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialFst f) := by
  have heq : partialFst f = fun q ↦ fderiv ℝ f q (1, 0) :=
    funext fun q ↦ hf.contDiffOn.partialFst_eq_fderiv isOpen_univ le_rfl (mem_univ q)
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_partialSnd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialSnd f) := by
  have heq : partialSnd f = fun q ↦ fderiv ℝ f q (0, 1) :=
    funext fun q ↦ hf.contDiffOn.partialSnd_eq_fderiv isOpen_univ le_rfl (mem_univ q)
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff_one_partialFst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialFst f) :=
  contDiffOn_univ.mp (hf.contDiffOn.partialFst (F := f) isOpen_univ)

private lemma contDiff_one_partialSnd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialSnd f) :=
  contDiffOn_univ.mp (hf.contDiffOn.partialSnd (F := f) isOpen_univ)

private lemma contDiff_one_of_planar_hasDerivAt {f fx fy : ℝ × ℝ → ℝ}
    (hfx : ∀ q, HasDerivAt (fun x ↦ f (x, q.2)) (fx q) q.1)
    (hfy : ∀ q, HasDerivAt (fun y ↦ f (q.1, y)) (fy q) q.2)
    (hfx_cont : Continuous fx) (hfy_cont : Continuous fy) : ContDiff ℝ 1 f := by
  have hfderiv : ∀ q : ℝ × ℝ, HasFDerivAt f
      (fx q • ContinuousLinearMap.fst ℝ ℝ ℝ + fy q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro ⟨x₀, y₀⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ × ℝ ↦
        f (x₀ + h.1, y₀ + h.2) - f (x₀, y₀ + h.2) - fx (x₀, y₀) * h.1) =o[𝓝 (0 : ℝ × ℝ)] id := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hfx_cont.continuousAt (x := (x₀, y₀)))
        ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with h hh
      have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
      let g : ℝ → ℝ := fun t ↦ f (t, y₀ + h.2) - fx (x₀, y₀) * t
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
        (f' := fun t ↦ fx (t, y₀ + h.2) - fx (x₀, y₀))
        (fun t _ ↦ by
          simpa [g] using ((hfx (t, y₀ + h.2)).fun_sub
            ((hasDerivAt_id' t).const_mul (fx (x₀, y₀)))).hasDerivWithinAt)
        (fun t ht ↦ by
          have hx_dist : dist (t, y₀ + h.2) (x₀, y₀) < δ := max_lt
            (by
              rw [Real.dist_eq]
              refine (abs_sub_left_of_mem_uIcc ht).trans_lt ?_
              rw [add_sub_cancel_left]
              exact (norm_fst_le h).trans_lt hh_norm)
            (by simpa [Real.dist_eq] using (norm_snd_le h).trans_lt hh_norm)
          exact (hball hx_dist).le)
        (convex_uIcc x₀ (x₀ + h.1)) left_mem_uIcc right_mem_uIcc
      have heq : g (x₀ + h.1) - g x₀ =
          f (x₀ + h.1, y₀ + h.2) - f (x₀, y₀ + h.2) - fx (x₀, y₀) * h.1 := by simp [g]; ring
      rw [heq] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_fst_le h) hε.le)
    have h2 : (fun h : ℝ × ℝ ↦ f (x₀, y₀ + h.2) - f (x₀, y₀) - fy (x₀, y₀) * h.2)
        =o[𝓝 (0 : ℝ × ℝ)] id := by
      have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hfy (x₀, y₀))).comp_tendsto
        (continuous_snd.tendsto (0 : ℝ × ℝ))
      have hO : (Prod.snd : ℝ × ℝ → ℝ) =O[𝓝 (0 : ℝ × ℝ)] id :=
        Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ by
          simpa using norm_snd_le h⟩
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using ho.trans_isBigO hO
    refine (h1.add h2).congr (fun h ↦ ?_) (fun _ ↦ rfl)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [show (x₀, y₀) + h = (x₀ + h.1, y₀ + h.2) from Prod.ext rfl rfl]
    ring
  refine contDiff_one_iff_fderiv.mpr ⟨fun q ↦ (hfderiv q).differentiableAt, ?_⟩
  rw [show fderiv ℝ f = fun q ↦
      fx q • ContinuousLinearMap.fst ℝ ℝ ℝ + fy q • ContinuousLinearMap.snd ℝ ℝ ℝ from
    funext fun q ↦ (hfderiv q).fderiv]
  exact (hfx_cont.smul continuous_const).add (hfy_cont.smul continuous_const)

private lemma continuous_integral_param {X : Type*} [TopologicalSpace X] {F : X → ℝ → ℝ}
    {r u : X → ℝ} (hF : Continuous (Function.uncurry F)) (hr : Continuous r) (hu : Continuous u) :
    Continuous fun p ↦ ∫ s in r p..u p, F p s := by
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) hF hu
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) hF hr
  refine (continuous_sub.comp (h1.prodMk h2)).congr fun p ↦ ?_
  have hHp : Continuous (fun s ↦ F p s) := hF.comp (continuous_const.prodMk continuous_id)
  dsimp only [Function.comp_apply]
  exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hHp.intervalIntegrable 0 (r p)) (hHp.intervalIntegrable (r p) (u p)))).symm

private lemma continuous_volterra_diag_int {A B : ℝ × ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous fun q : ℝ × ℝ ↦ ∫ σ in q.1..q.2, A (q.1, σ) * B (σ, q.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  set R : ℝ := max |x₀| |y₀| + 2
  have hx0 : -R < x₀ ∧ x₀ < R := ⟨by dsimp [R]; linarith [le_max_left |x₀| |y₀|, neg_le_abs x₀],
    by dsimp [R]; linarith [le_max_left |x₀| |y₀|, le_abs_self x₀]⟩
  have hy0 : -R < y₀ ∧ y₀ < R := ⟨by dsimp [R]; linarith [le_max_right |x₀| |y₀|, neg_le_abs y₀],
    by dsimp [R]; linarith [le_max_right |x₀| |y₀|, le_abs_self y₀]⟩
  have hcontOn : ContinuousOn (Function.uncurry fun x y ↦ ∫ σ in x..y, A (x, σ) * B (σ, y))
      (Icc (-R) R ×ˢ Icc (-R) R) := by
    simpa only [smul_eq_mul, id_eq] using intervalIntegral.continuousOn_volterra_kernel_prod
      (A := -R) (B := R) (t₁ := -R) (t₂ := R) (s := id)
      (K := fun x σ ↦ A (x, σ)) (F := fun σ y ↦ B (σ, y))
      hA.continuousOn hB.continuousOn continuousOn_id (fun _ h ↦ h)
  have hmem : Icc (-R) R ×ˢ Icc (-R) R ∈ 𝓝 (x₀, y₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds hx0.1 hx0.2) (Icc_mem_nhds hy0.1 hy0.2)
  exact hcontOn.continuousAt hmem

private lemma hasDerivAt_volterra_diag_fst {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ 1 A) (hB : Continuous B) (q : ℝ × ℝ) :
    HasDerivAt (fun x ↦ ∫ σ in x..q.2, A (x, σ) * B (σ, q.2))
      (-A (q.1, q.1) * B (q.1, q.2) +
        ∫ σ in q.1..q.2, partialFst A (q.1, σ) * B (σ, q.2)) q.1 := by
  rcases q with ⟨x₀, y₀⟩
  set R : ℝ := max |x₀| |y₀| + 2
  have hx0 : x₀ ∈ Ioo (-R) R := ⟨by dsimp [R]; linarith [le_max_left |x₀| |y₀|, neg_le_abs x₀],
    by dsimp [R]; linarith [le_max_left |x₀| |y₀|, le_abs_self x₀]⟩
  have hy0 : y₀ ∈ Icc (-R) R := ⟨by dsimp [R]; linarith [le_max_right |x₀| |y₀|, neg_le_abs y₀],
    by dsimp [R]; linarith [le_max_right |x₀| |y₀|, le_abs_self y₀]⟩
  have hAx : Continuous (partialFst A) := continuous_partialFst hA
  have hd := intervalIntegral.hasDerivAt_integral_kernel_mul_lower
    (A := -R) (B := R) (b := y₀) (x₀ := x₀)
    (K := fun x σ ↦ A (x, σ) * B (σ, y₀))
    (Kx := fun x σ ↦ partialFst A (x, σ) * B (σ, y₀))
    (v := fun _ ↦ (1 : ℝ))
    (hA.continuous.mul (hB.comp (continuous_snd.prodMk continuous_const))).continuousOn
    (hAx.mul (hB.comp (continuous_snd.prodMk continuous_const))).continuousOn
    (fun x _ σ _ ↦ ((hasDerivAt_fst_of_contDiff hA (x, σ)).mul_const
      (B (σ, y₀))).hasDerivWithinAt)
    continuousOn_const hy0 hx0
  simpa only [mul_one, neg_mul] using hd

private lemma hasDerivAt_volterra_diag_snd {A B : ℝ × ℝ → ℝ}
    (hA : Continuous A) (hB : ContDiff ℝ 1 B) (q : ℝ × ℝ) :
    HasDerivAt (fun y ↦ ∫ σ in q.1..y, A (q.1, σ) * B (σ, y))
      (A (q.1, q.2) * B (q.2, q.2) +
        ∫ σ in q.1..q.2, A (q.1, σ) * partialSnd B (σ, q.2)) q.2 := by
  rcases q with ⟨x₀, y₀⟩
  set R : ℝ := max |x₀| |y₀| + 2
  have hx0 : x₀ ∈ Icc (-R) R := ⟨by dsimp [R]; linarith [le_max_left |x₀| |y₀|, neg_le_abs x₀],
    by dsimp [R]; linarith [le_max_left |x₀| |y₀|, le_abs_self x₀]⟩
  have hy0 : -R < y₀ ∧ y₀ < R := ⟨by dsimp [R]; linarith [le_max_right |x₀| |y₀|, neg_le_abs y₀],
    by dsimp [R]; linarith [le_max_right |x₀| |y₀|, le_abs_self y₀]⟩
  have hBy : Continuous (partialSnd B) := continuous_partialSnd hB
  have hd := intervalIntegral.hasDerivAt_integral_kernel_mul
    (A := -R) (B := R) (δ := 1) (x := x₀) (t₀ := y₀) (s := id) (s' := 1)
    (K := fun x σ ↦ A (x, σ)) (u := fun σ y ↦ B (σ, y)) (ut := fun σ y ↦ partialSnd B (σ, y))
    one_pos
    (hA.comp (continuous_const.prodMk continuous_id)).continuousOn
    hB.continuous.continuousOn hBy.continuousOn
    (fun σ _ y _ ↦ hasDerivAt_snd_of_contDiff hB (σ, y))
    hx0 (Icc_mem_nhds hy0.1 hy0.2) (hasDerivAt_id y₀)
  refine hd.congr_deriv ?_
  simp only [id_eq, mul_one]

private lemma volterra_diag_int_contDiff_one {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ∫ σ in q.1..q.2, A (q.1, σ) * B (σ, q.2)) := by
  have hAx : Continuous (partialFst A) := continuous_partialFst hA
  have hBy : Continuous (partialSnd B) := continuous_partialSnd hB
  refine contDiff_one_of_planar_hasDerivAt
    (hasDerivAt_volterra_diag_fst hA hB.continuous)
    (hasDerivAt_volterra_diag_snd hA.continuous hB) ?_ ?_
  · exact (((hA.continuous.comp (continuous_fst.prodMk continuous_fst)).neg.mul
      hB.continuous).add (continuous_volterra_diag_int hAx hB.continuous))
  · exact ((hA.continuous.mul
      (hB.continuous.comp (continuous_snd.prodMk continuous_snd))).add
      (continuous_volterra_diag_int hA.continuous hBy))

private lemma hasDerivAt_sub_pow (y σ : ℝ) :
    ∀ n : ℕ, HasDerivAt (fun t ↦ (y - t) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (y - σ) ^ n * (-1)) σ
  | 0 => by simpa using (hasDerivAt_id' σ).const_sub y
  | n + 1 => by
      have h0 : HasDerivAt (fun t ↦ y - t) (-1) σ := (hasDerivAt_id' σ).const_sub y
      refine ((hasDerivAt_sub_pow y σ n).mul h0).congr_deriv ?_
      simp only [Nat.cast_add, Nat.cast_one, pow_succ']
      ring

private lemma hasDerivAt_pow_sub (y σ : ℝ) :
    ∀ n : ℕ, HasDerivAt (fun t ↦ (t - y) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (σ - y) ^ n) σ
  | 0 => by simpa using (hasDerivAt_id' σ).sub_const y
  | n + 1 => by
      have h0 : HasDerivAt (fun t ↦ t - y) 1 σ := (hasDerivAt_id' σ).sub_const y
      refine ((hasDerivAt_pow_sub y σ n).mul h0).congr_deriv ?_
      simp only [Nat.cast_add, Nat.cast_one, pow_succ']
      ring

private lemma abs_integral_abs_sub_pow (x y : ℝ) (n : ℕ) :
    |∫ σ in x..y, |y - σ| ^ n| = |y - x| ^ (n + 1) / (n + 1 : ℝ) := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rcases le_total x y with hxy | hyx
  · have heq : (∫ σ in x..y, |y - σ| ^ n) = ∫ σ in x..y, (y - σ) ^ n :=
      intervalIntegral.integral_congr fun σ hs ↦ by
        rw [uIcc_of_le hxy] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have hd : ∀ σ ∈ uIcc x y,
        HasDerivAt (fun t ↦ -((y - t) ^ (n + 1) / (n + 1 : ℝ))) ((y - σ) ^ n) σ := fun σ _ ↦ by
      have h1 := (((hasDerivAt_sub_pow y σ n).div_const (n + 1 : ℝ))).neg
      refine h1.congr_deriv ?_
      simp only [Nat.cast_add, Nat.cast_one] at hn ⊢
      field_simp [hn]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id).pow n).intervalIntegrable x y)]
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_div, neg_zero, zero_sub, neg_neg, abs_of_nonneg (sub_nonneg.mpr hxy)]
    rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hxy) _) (by positivity))]
  · rw [intervalIntegral.integral_symm y x, abs_neg]
    have heq : (∫ σ in y..x, |y - σ| ^ n) = ∫ σ in y..x, (σ - y) ^ n :=
      intervalIntegral.integral_congr fun σ hs ↦ by
        rw [uIcc_of_le hyx] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
    have hd : ∀ σ ∈ uIcc y x,
        HasDerivAt (fun t ↦ (t - y) ^ (n + 1) / (n + 1 : ℝ)) ((σ - y) ^ n) σ := fun σ _ ↦ by
      have h1 := (hasDerivAt_pow_sub y σ n).div_const (n + 1 : ℝ)
      refine h1.congr_deriv ?_
      simp only [Nat.cast_add, Nat.cast_one] at hn ⊢
      field_simp [hn]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_id.sub continuous_const).pow n).intervalIntegrable y x)]
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_div, sub_zero, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
    rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hyx) _) (by positivity))]

private noncomputable def volterraResTerm (P : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => P
  | n + 1 => fun q ↦ -∫ σ in q.1..q.2, P (q.1, σ) * volterraResTerm P n (σ, q.2)

private noncomputable def volterraRes (P : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, volterraResTerm P n q

private lemma continuous_volterraResTerm {P : ℝ × ℝ → ℝ} (hP : Continuous P) (n : ℕ) :
    Continuous (volterraResTerm P n) := by
  induction n with
  | zero => exact hP
  | succ n ih => exact (continuous_volterra_diag_int hP ih).neg

private lemma volterraResTerm_factorial_bound {P : ℝ × ℝ → ℝ} {R M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ q ∈ Icc (-R) R ×ˢ Icc (-R) R, |P q| ≤ M) (n : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
    |volterraResTerm P n (x, y)| ≤ M ^ (n + 1) * |y - x| ^ n / (n.factorial : ℝ) := by
  induction n generalizing x y with
  | zero =>
    simpa [volterraResTerm] using hP (x, y) ⟨hx, hy⟩
  | succ n ih =>
    rw [volterraResTerm, abs_neg]
    have hint_dom : IntervalIntegrable
        (fun σ ↦ (M ^ (n + 2) / (n.factorial : ℝ)) * |y - σ| ^ n) volume x y :=
      (continuous_const.mul ((continuous_abs.comp (continuous_const.sub continuous_id)).pow
        n)).intervalIntegrable x y
    have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le
      (f := fun σ ↦ P (x, σ) * volterraResTerm P n (σ, y))
      ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun σ hs ↦ by
        have hσ : σ ∈ Icc (-R) R := uIcc_subset_Icc hx hy (uIoc_subset_uIcc hs)
        rw [Real.norm_eq_abs, abs_mul]
        calc |P (x, σ)| * |volterraResTerm P n (σ, y)|
            ≤ M * (M ^ (n + 1) * |y - σ| ^ n / (n.factorial : ℝ)) :=
              mul_le_mul (hP (x, σ) ⟨hx, hσ⟩) (ih hσ hy) (abs_nonneg _) hM
          _ = (M ^ (n + 2) / (n.factorial : ℝ)) * |y - σ| ^ n := by
              rw [pow_succ']; ring))
      hint_dom
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg hM _) (Nat.cast_nonneg _)),
      abs_integral_abs_sub_pow x y n] at hnorm
    refine hnorm.trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.factorial_ne_zero n, Nat.cast_add_one_ne_zero n]

private lemma volterraResTerm_box_bound {P : ℝ × ℝ → ℝ} (hP : Continuous P) {R : ℝ} (_hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ q ∈ Icc (-R) R ×ˢ Icc (-R) R,
      ‖volterraResTerm P n q‖ ≤ M * ((M * (2 * R)) ^ n / (n.factorial : ℝ)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hP.continuousOn (s := Icc (-R) R ×ˢ Icc (-R) R))
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨M, hM, fun n ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
  rw [Real.norm_eq_abs]
  have hlen : |y - x| ≤ 2 * R := (abs_sub y x).trans (by linarith [abs_le.mpr hx, abs_le.mpr hy])
  calc |volterraResTerm P n (x, y)|
      ≤ M ^ (n + 1) * |y - x| ^ n / (n.factorial : ℝ) :=
        volterraResTerm_factorial_bound hM
          (fun r hr ↦ (Real.norm_eq_abs _).symm.trans_le ((hM₀ r hr).trans (le_max_left _ _)))
          n hx hy
    _ ≤ M ^ (n + 1) * (2 * R) ^ n / (n.factorial : ℝ) := by gcongr
    _ = M * ((M * (2 * R)) ^ n / (n.factorial : ℝ)) := by rw [pow_succ', mul_pow]; ring

private lemma summable_volterraResTerm {P : ℝ × ℝ → ℝ} (hP : Continuous P) (q : ℝ × ℝ) :
    Summable fun n ↦ volterraResTerm P n q := by
  set R : ℝ := max |q.1| |q.2| + 1
  obtain ⟨M, _, hM⟩ := volterraResTerm_box_bound hP (by positivity : 0 < R)
  exact Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (M * (2 * R))).mul_left M) fun n ↦ hM n q
      ⟨abs_le.mp (by linarith [le_max_left |q.1| |q.2|]),
       abs_le.mp (by linarith [le_max_right |q.1| |q.2|])⟩

private lemma continuous_volterraRes {P : ℝ × ℝ → ℝ} (hP : Continuous P) :
    Continuous (volterraRes P) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x, y⟩
  set R : ℝ := max |x| |y| + 1
  obtain ⟨M, _, hM⟩ := volterraResTerm_box_bound hP (by positivity : 0 < R)
  have hcontOn := continuousOn_tsum (fun n ↦ (continuous_volterraResTerm hP n).continuousOn)
    ((Real.summable_pow_div_factorial (M * (2 * R))).mul_left M) hM
  refine hcontOn.continuousAt ?_
  rw [nhds_prod_eq]
  exact Filter.prod_mem_prod
    (Icc_mem_nhds (by dsimp [R]; linarith [neg_le_abs x, le_max_left |x| |y|])
      (by dsimp [R]; linarith [le_abs_self x, le_max_left |x| |y|]))
    (Icc_mem_nhds (by dsimp [R]; linarith [neg_le_abs y, le_max_right |x| |y|])
      (by dsimp [R]; linarith [le_abs_self y, le_max_right |x| |y|]))

private lemma volterraRes_eq_left {P : ℝ × ℝ → ℝ} (hP : Continuous P) (q : ℝ × ℝ) :
    volterraRes P q = P q - ∫ σ in q.1..q.2, P (q.1, σ) * volterraRes P (σ, q.2) := by
  rcases q with ⟨x, y⟩
  set R : ℝ := max |x| |y| + 1
  have hR : 0 < R := by positivity
  obtain ⟨M, _, hM⟩ := volterraResTerm_box_bound hP hR
  have hxR : x ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_left |x| |y|])
  have hyR : y ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_right |x| |y|])
  have hPbound : ∀ r ∈ Icc (-R) R ×ˢ Icc (-R) R, |P r| ≤ M := fun r hr ↦ by
    simpa [volterraResTerm] using hM 0 r hr
  have hsum_int : HasSum (fun n ↦ ∫ σ in x..y, P (x, σ) * volterraResTerm P n (σ, y))
      (∫ σ in x..y, P (x, σ) * volterraRes P (σ, y)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ M * (M * ((M * (2 * R)) ^ n / (n.factorial : ℝ))))
      (fun n ↦ (((hP.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_volterraResTerm hP n).comp
          (continuous_id.prodMk continuous_const))).continuousOn.mono
            uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (fun n ↦ ae_of_all _ fun σ hσ ↦ by
        have hσR : σ ∈ Icc (-R) R := uIcc_subset_Icc hxR hyR (uIoc_subset_uIcc hσ)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hPbound (x, σ) ⟨hxR, hσR⟩) (hM n (σ, y) ⟨hσR, hyR⟩)
          (abs_nonneg _) (le_trans (abs_nonneg _) (hPbound (x, x) ⟨hxR, hxR⟩)))
      (ae_of_all _ fun _ _ ↦
        ((Real.summable_pow_div_factorial (M * (2 * R))).mul_left M).mul_left M)
      (continuous_const.intervalIntegrable x y)
      (ae_of_all _ fun σ _ ↦ (summable_volterraResTerm hP (σ, y)).hasSum.mul_left _)
  rw [volterraRes, (summable_volterraResTerm hP (x, y)).tsum_eq_zero_add]
  have hsucc : (∑' n : ℕ, volterraResTerm P (n + 1) (x, y)) =
      -∫ σ in x..y, P (x, σ) * volterraRes P (σ, y) := by
    simp only [volterraResTerm, tsum_neg]
    exact congrArg Neg.neg hsum_int.tsum_eq
  rw [volterraResTerm, hsucc, sub_eq_add_neg]

private lemma intervalIntegral_triangle_fubini {F : ℝ × ℝ → ℝ} (hF : Continuous F) (x y : ℝ) :
    (∫ σ in x..y, ∫ τ in σ..y, F (σ, τ)) = ∫ τ in x..y, ∫ σ in x..τ, F (σ, τ) := by
  set R : ℝ := max |x| |y| + 2
  have hR : 0 < R := by dsimp [R]; positivity
  let G : ℝ × ℝ → ℝ := fun p ↦ ∫ τ in p.1..p.2, F (p.1, τ)
  have hG : Continuous G := continuous_integral_param (F := fun (p : ℝ × ℝ) τ ↦ F (p.1, τ))
    (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    continuous_fst continuous_snd
  let L : ℝ → ℝ := fun u ↦ ∫ σ in x..u, G (σ, u)
  let Rfn : ℝ → ℝ := fun u ↦ ∫ τ in x..u, ∫ σ in x..τ, F (σ, τ)
  have hderiv : ∀ u ∈ uIcc x y, HasDerivAt (fun t ↦ L t - Rfn t) 0 u := by
    intro u hu
    have huM : u ∈ Icc (-max |x| |y|) (max |x| |y|) := uIcc_subset_Icc
      (abs_le.mp (le_max_left |x| |y|))
      (abs_le.mp (le_max_right |x| |y|)) hu
    have hu1 : -max |x| |y| ≤ u := huM.1
    have hu2 : u ≤ max |x| |y| := huM.2
    have hL := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
      (F := fun σ t ↦ G (σ, t)) (Ft := fun σ t ↦ F (σ, t))
      (A := -R) (B := R) (δ := 1) (a := x) (t₀ := u) (s := id) (s' := 1)
      one_pos hG.continuousOn hF.continuousOn
      (fun σ _ t _ ↦ by
        have hFσ : Continuous fun τ ↦ F (σ, τ) := hF.comp (continuous_const.prodMk continuous_id)
        exact intervalIntegral.integral_hasDerivAt_right (hFσ.intervalIntegrable σ t)
          (hFσ.stronglyMeasurableAtFilter volume (𝓝 t)) hFσ.continuousAt)
      (abs_le.mp (by dsimp [R]; linarith [le_max_left |x| |y|]))
      (Icc_mem_nhds (by dsimp [R]; linarith) (by dsimp [R]; linarith))
      (hasDerivAt_id' u)
    have hInner : Continuous fun τ ↦ ∫ σ in x..τ, F (σ, τ) :=
      continuous_integral_param (F := fun τ σ ↦ F (σ, τ))
        (hF.comp (continuous_snd.prodMk continuous_fst)) continuous_const continuous_id
    have hR_d := intervalIntegral.integral_hasDerivAt_right (hInner.intervalIntegrable x u)
      (hInner.stronglyMeasurableAtFilter volume (𝓝 u)) hInner.continuousAt
    refine (hL.sub hR_d).congr_deriv ?_
    simp [G]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_const.intervalIntegrable x y)
  simp only [intervalIntegral.integral_zero, L, Rfn, intervalIntegral.integral_same, sub_self,
    sub_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

private lemma volterraResTerm_comm {P : ℝ × ℝ → ℝ} (hP : Continuous P) (n : ℕ) (x y : ℝ) :
    (∫ σ in x..y, P (x, σ) * volterraResTerm P n (σ, y)) =
      ∫ σ in x..y, volterraResTerm P n (x, σ) * P (σ, y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    set Qn := volterraResTerm P n
    have hQn : Continuous Qn := continuous_volterraResTerm hP n
    have hF : Continuous fun p : ℝ × ℝ ↦ P (x, p.1) * (Qn (p.1, p.2) * P (p.2, y)) :=
      (hP.comp (continuous_const.prodMk continuous_fst)).mul
        ((hQn.comp (continuous_fst.prodMk continuous_snd)).mul
          (hP.comp (continuous_snd.prodMk continuous_const)))
    have hfub := intervalIntegral_triangle_fubini hF x y
    have hlhs : (∫ σ in x..y, ∫ τ in σ..y, P (x, σ) * (Qn (σ, τ) * P (τ, y))) =
        -(∫ σ in x..y, P (x, σ) * volterraResTerm P (n + 1) (σ, y)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      have hcomm : (∫ τ in σ..y, Qn (σ, τ) * P (τ, y)) =
          -volterraResTerm P (n + 1) (σ, y) := by
        rw [← ih σ y]; simp [volterraResTerm, Qn]
      rw [hcomm]; ring
    have hrhs : (∫ τ in x..y, ∫ σ in x..τ, P (x, σ) * (Qn (σ, τ) * P (τ, y))) =
        -(∫ τ in x..y, volterraResTerm P (n + 1) (x, τ) * P (τ, y)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hmul : (∫ σ in x..τ, P (x, σ) * (Qn (σ, τ) * P (τ, y))) =
          (∫ σ in x..τ, P (x, σ) * Qn (σ, τ)) * P (τ, y) := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun σ _ ↦ by ring
      rw [hmul]
      simp [volterraResTerm, Qn]
    rw [hlhs, hrhs] at hfub
    exact neg_inj.mp hfub

private lemma volterraRes_eq_right {P : ℝ × ℝ → ℝ} (hP : Continuous P) (q : ℝ × ℝ) :
    volterraRes P q = P q - ∫ σ in q.1..q.2, volterraRes P (q.1, σ) * P (σ, q.2) := by
  rcases q with ⟨x, y⟩
  set R : ℝ := max |x| |y| + 1
  have hR : 0 < R := by positivity
  obtain ⟨M, _, hM⟩ := volterraResTerm_box_bound hP hR
  have hxR : x ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_left |x| |y|])
  have hyR : y ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_right |x| |y|])
  have hPbound : ∀ r ∈ Icc (-R) R ×ˢ Icc (-R) R, |P r| ≤ M := fun r hr ↦ by
    simpa [volterraResTerm] using hM 0 r hr
  have hsum_left : HasSum (fun n ↦ ∫ σ in x..y, P (x, σ) * volterraResTerm P n (σ, y))
      (∫ σ in x..y, P (x, σ) * volterraRes P (σ, y)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ M * (M * ((M * (2 * R)) ^ n / (n.factorial : ℝ))))
      (fun n ↦ (((hP.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_volterraResTerm hP n).comp
          (continuous_id.prodMk continuous_const))).continuousOn.mono
            uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (fun n ↦ ae_of_all _ fun σ hσ ↦ by
        have hσR : σ ∈ Icc (-R) R := uIcc_subset_Icc hxR hyR (uIoc_subset_uIcc hσ)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hPbound (x, σ) ⟨hxR, hσR⟩) (hM n (σ, y) ⟨hσR, hyR⟩)
          (abs_nonneg _) (le_trans (abs_nonneg _) (hPbound (x, x) ⟨hxR, hxR⟩)))
      (ae_of_all _ fun _ _ ↦
        ((Real.summable_pow_div_factorial (M * (2 * R))).mul_left M).mul_left M)
      (continuous_const.intervalIntegrable x y)
      (ae_of_all _ fun σ _ ↦ (summable_volterraResTerm hP (σ, y)).hasSum.mul_left _)
  have hsum_right : HasSum (fun n ↦ ∫ σ in x..y, volterraResTerm P n (x, σ) * P (σ, y))
      (∫ σ in x..y, volterraRes P (x, σ) * P (σ, y)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (M * ((M * (2 * R)) ^ n / (n.factorial : ℝ))) * M)
      (fun n ↦ ((((continuous_volterraResTerm hP n).comp
        (continuous_const.prodMk continuous_id)).mul
          (hP.comp (continuous_id.prodMk continuous_const))).continuousOn.mono
            uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (fun n ↦ ae_of_all _ fun σ hσ ↦ by
        have hσR : σ ∈ Icc (-R) R := uIcc_subset_Icc hxR hyR (uIoc_subset_uIcc hσ)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM n (x, σ) ⟨hxR, hσR⟩) (hPbound (σ, y) ⟨hσR, hyR⟩)
          (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) (hPbound (x, x) ⟨hxR, hxR⟩))
            (by positivity)))
      (ae_of_all _ fun _ _ ↦
        ((Real.summable_pow_div_factorial (M * (2 * R))).mul_left M).mul_right M)
      (continuous_const.intervalIntegrable x y)
      (ae_of_all _ fun σ _ ↦ (summable_volterraResTerm hP (x, σ)).hasSum.mul_right _)
  have hint_eq : (∫ σ in x..y, P (x, σ) * volterraRes P (σ, y)) =
      ∫ σ in x..y, volterraRes P (x, σ) * P (σ, y) := by
    have hfun : (fun n ↦ ∫ σ in x..y, P (x, σ) * volterraResTerm P n (σ, y)) =
        fun n ↦ ∫ σ in x..y, volterraResTerm P n (x, σ) * P (σ, y) :=
      funext fun n ↦ volterraResTerm_comm hP n x y
    rw [hfun] at hsum_left
    exact hsum_left.unique hsum_right
  rw [volterraRes_eq_left hP (x, y), hint_eq]

private lemma volterraRes_contDiff_two {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 2 P) :
    ContDiff ℝ 2 (volterraRes P) := by
  set Q := volterraRes P
  have hQ0 : Continuous Q := continuous_volterraRes hP.continuous
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by norm_num)
  have hPx1 : ContDiff ℝ 1 (partialFst P) := contDiff_one_partialFst hP
  have hPy1 : ContDiff ℝ 1 (partialSnd P) := contDiff_one_partialSnd hP
  have hQx_d : ∀ q : ℝ × ℝ, HasDerivAt (fun x ↦ Q (x, q.2))
      (partialFst P q + P (q.1, q.1) * Q q -
        ∫ σ in q.1..q.2, partialFst P (q.1, σ) * Q (σ, q.2)) q.1 := by
    intro q
    have heq : (fun x ↦ Q (x, q.2)) = fun x ↦
        P (x, q.2) - ∫ σ in x..q.2, P (x, σ) * Q (σ, q.2) :=
      funext fun x ↦ volterraRes_eq_left hP.continuous (x, q.2)
    rw [heq]
    refine ((hasDerivAt_fst_of_contDiff hP1 q).sub
      (hasDerivAt_volterra_diag_fst hP1 hQ0 q)).congr_deriv ?_
    ring
  have hQy_d : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ Q (q.1, y))
      (partialSnd P q - Q q * P (q.2, q.2) -
        ∫ σ in q.1..q.2, Q (q.1, σ) * partialSnd P (σ, q.2)) q.2 := by
    intro q
    have heq : (fun y ↦ Q (q.1, y)) = fun y ↦
        P (q.1, y) - ∫ σ in q.1..y, Q (q.1, σ) * P (σ, y) :=
      funext fun y ↦ volterraRes_eq_right hP.continuous (q.1, y)
    rw [heq]
    refine ((hasDerivAt_snd_of_contDiff hP1 q).sub
      (hasDerivAt_volterra_diag_snd hQ0 hP1 q)).congr_deriv ?_
    ring
  have hQ1 : ContDiff ℝ 1 Q := contDiff_one_of_planar_hasDerivAt hQx_d hQy_d
    (((hPx1.continuous.add ((hP.continuous.comp (continuous_fst.prodMk continuous_fst)).mul
      hQ0)).sub (continuous_volterra_diag_int hPx1.continuous hQ0)))
    (((hPy1.continuous.sub (hQ0.mul
      (hP.continuous.comp (continuous_snd.prodMk continuous_snd)))).sub
      (continuous_volterra_diag_int hQ0 hPy1.continuous)))
  have hQx_eq : partialFst Q = fun q : ℝ × ℝ ↦
      partialFst P q + P (q.1, q.1) * Q q -
        ∫ σ in q.1..q.2, partialFst P (q.1, σ) * Q (σ, q.2) :=
    funext fun q ↦ (hQx_d q).deriv
  have hQy_eq : partialSnd Q = fun q : ℝ × ℝ ↦
      partialSnd P q - Q q * P (q.2, q.2) -
        ∫ σ in q.1..q.2, Q (q.1, σ) * partialSnd P (σ, q.2) :=
    funext fun q ↦ (hQy_d q).deriv
  have hQx1 : ContDiff ℝ 1 (partialFst Q) := by
    rw [hQx_eq]
    exact (hPx1.add ((hP1.comp (contDiff_fst.prodMk contDiff_fst)).mul hQ1)).sub
      (volterra_diag_int_contDiff_one hPx1 hQ1)
  have hQy1 : ContDiff ℝ 1 (partialSnd Q) := by
    rw [hQy_eq]
    exact (hPy1.sub (hQ1.mul (hP1.comp (contDiff_snd.prodMk contDiff_snd)))).sub
      (volterra_diag_int_contDiff_one hQ1 hPy1)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_fderiv]
  refine ⟨hQ1.differentiable one_ne_zero, fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [show fderiv ℝ Q = fun q ↦
      partialFst Q q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialSnd Q q • ContinuousLinearMap.snd ℝ ℝ ℝ from
    funext fun q ↦ (hQ1.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ (mem_univ q)).fderiv]
  exact (hQx1.smul contDiff_const).add (hQy1.smul contDiff_const)

private lemma volterra_kernel_pde_identity (p : AxonParams) (lam : ℝ) {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAdiag : ∀ x, partialFst A (x, x) + partialSnd A (x, x) = lam / (2 * p.D))
    (hBdiag : ∀ x, partialFst B (x, x) + partialSnd B (x, x) = lam / (2 * p.D))
    (hpdeA : ∀ q, p.D * partialSnd (partialSnd A) q - p.D * partialFst (partialFst A) q +
      p.a * partialFst A q + p.a * partialSnd A q = lam * A q)
    (q : ℝ × ℝ) :
    let I : ℝ × ℝ → ℝ := fun r ↦ ∫ σ in r.1..r.2, A (r.1, σ) * B (σ, r.2)
    let LB : ℝ × ℝ → ℝ := fun r ↦
      p.D * partialFst (partialFst B) r - p.a * partialFst B r -
        p.D * partialSnd (partialSnd B) r - p.a * partialSnd B r
    p.D * partialSnd (partialSnd I) q - p.D * partialFst (partialFst I) q +
        p.a * partialFst I q + p.a * partialSnd I q - lam * I q =
      lam * A q + lam * B q - ∫ σ in q.1..q.2, A (q.1, σ) * LB (σ, q.2) := by
  intro I LB
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by norm_num)
  have hB1 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  have hAx1 : ContDiff ℝ 1 (partialFst A) := contDiff_one_partialFst hA
  have hAy1 : ContDiff ℝ 1 (partialSnd A) := contDiff_one_partialSnd hA
  have hBx1 : ContDiff ℝ 1 (partialFst B) := contDiff_one_partialFst hB
  have hBy1 : ContDiff ℝ 1 (partialSnd B) := contDiff_one_partialSnd hB
  have hIx_eq : partialFst I = fun r : ℝ × ℝ ↦
      -A (r.1, r.1) * B (r.1, r.2) + ∫ σ in r.1..r.2, partialFst A (r.1, σ) * B (σ, r.2) :=
    funext fun r ↦ (hasDerivAt_volterra_diag_fst hA1 hB.continuous r).deriv
  have hIy_eq : partialSnd I = fun r : ℝ × ℝ ↦
      A (r.1, r.2) * B (r.2, r.2) + ∫ σ in r.1..r.2, A (r.1, σ) * partialSnd B (σ, r.2) :=
    funext fun r ↦ (hasDerivAt_volterra_diag_snd hA.continuous hB1 r).deriv
  have hAdiag_d : HasDerivAt (fun x ↦ A (x, x)) (lam / (2 * p.D)) q.1 := by
    refine (hasDerivAt_comp_curve isOpen_univ hA1.contDiffOn (mem_univ (q.1, q.1))
      (hasDerivAt_id q.1) (hasDerivAt_id q.1)).congr_deriv ?_
    simp only [smul_eq_mul, one_mul]; exact hAdiag q.1
  have hBdiag_d : HasDerivAt (fun y ↦ B (y, y)) (lam / (2 * p.D)) q.2 := by
    refine (hasDerivAt_comp_curve isOpen_univ hB1.contDiffOn (mem_univ (q.2, q.2))
      (hasDerivAt_id q.2) (hasDerivAt_id q.2)).congr_deriv ?_
    simp only [smul_eq_mul, one_mul]; exact hBdiag q.2
  have hIxx : partialFst (partialFst I) q =
      -(lam / (2 * p.D)) * B q - A (q.1, q.1) * partialFst B q -
        partialFst A (q.1, q.1) * B q +
        ∫ σ in q.1..q.2, partialFst (partialFst A) (q.1, σ) * B (σ, q.2) := by
    rw [hIx_eq, partialFst_def]
    have h1 : HasDerivAt (fun x ↦ -A (x, x) * B (x, q.2))
        (-(lam / (2 * p.D)) * B q - A (q.1, q.1) * partialFst B q) q.1 := by
      refine (hAdiag_d.neg.mul (hasDerivAt_fst_of_contDiff hB1 q)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have h2 := hasDerivAt_volterra_diag_fst hAx1 hB.continuous q
    refine (h1.add h2).deriv.trans ?_
    ring
  have hIyy : partialSnd (partialSnd I) q =
      partialSnd A q * B (q.2, q.2) + A q * (lam / (2 * p.D)) +
        A q * partialSnd B (q.2, q.2) +
        ∫ σ in q.1..q.2, A (q.1, σ) * partialSnd (partialSnd B) (σ, q.2) := by
    rw [hIy_eq, partialSnd_def]
    have h1 : HasDerivAt (fun y ↦ A (q.1, y) * B (y, y))
        (partialSnd A q * B (q.2, q.2) + A q * (lam / (2 * p.D))) q.2 :=
      ((hasDerivAt_snd_of_contDiff hA1 q).mul hBdiag_d).congr_deriv rfl
    have h2 := hasDerivAt_volterra_diag_snd hA.continuous hBy1 q
    refine (h1.add h2).deriv.trans ?_
    ring
  let Φ : ℝ → ℝ := fun σ ↦
    p.D * (A (q.1, σ) * partialFst B (σ, q.2) - partialSnd A (q.1, σ) * B (σ, q.2)) -
      p.a * (A (q.1, σ) * B (σ, q.2))
  let Ψ : ℝ → ℝ := fun σ ↦
    p.D * (A (q.1, σ) * partialSnd (partialSnd B) (σ, q.2) -
      partialFst (partialFst A) (q.1, σ) * B (σ, q.2)) +
      p.a * (partialFst A (q.1, σ) * B (σ, q.2) + A (q.1, σ) * partialSnd B (σ, q.2)) -
      lam * (A (q.1, σ) * B (σ, q.2)) + A (q.1, σ) * LB (σ, q.2)
  have hΦ_deriv : ∀ σ ∈ uIcc q.1 q.2, HasDerivAt Φ (Ψ σ) σ := by
    intro σ _
    have dA := hasDerivAt_snd_of_contDiff hA1 (q.1, σ)
    have dAy := hasDerivAt_snd_of_contDiff hAy1 (q.1, σ)
    have dB := hasDerivAt_fst_of_contDiff hB1 (σ, q.2)
    have dBx := hasDerivAt_fst_of_contDiff hBx1 (σ, q.2)
    have hd := (((dA.mul dBx).sub (dAy.mul dB)).const_mul p.D).sub ((dA.mul dB).const_mul p.a)
    refine hd.congr_deriv ?_
    have hA_eq := hpdeA (q.1, σ)
    dsimp only [Ψ, LB]
    linear_combination -B (σ, q.2) * hA_eq
  have hAy2 : Continuous (partialSnd (partialSnd A)) := continuous_partialSnd hAy1
  have hAx2 : Continuous (partialFst (partialFst A)) := continuous_partialFst hAx1
  have hBx2 : Continuous (partialFst (partialFst B)) := continuous_partialFst hBx1
  have hBy2 : Continuous (partialSnd (partialSnd B)) := continuous_partialSnd hBy1
  have hA_s : Continuous fun σ ↦ A (q.1, σ) :=
    hA.continuous.comp (continuous_const.prodMk continuous_id)
  have hAx_s : Continuous fun σ ↦ partialFst A (q.1, σ) :=
    hAx1.continuous.comp (continuous_const.prodMk continuous_id)
  have hAx2_s : Continuous fun σ ↦ partialFst (partialFst A) (q.1, σ) :=
    hAx2.comp (continuous_const.prodMk continuous_id)
  have hB_s : Continuous fun σ ↦ B (σ, q.2) :=
    hB.continuous.comp (continuous_id.prodMk continuous_const)
  have hBx_s : Continuous fun σ ↦ partialFst B (σ, q.2) :=
    hBx1.continuous.comp (continuous_id.prodMk continuous_const)
  have hBx2_s : Continuous fun σ ↦ partialFst (partialFst B) (σ, q.2) :=
    hBx2.comp (continuous_id.prodMk continuous_const)
  have hBy_s : Continuous fun σ ↦ partialSnd B (σ, q.2) :=
    hBy1.continuous.comp (continuous_id.prodMk continuous_const)
  have hBy2_s : Continuous fun σ ↦ partialSnd (partialSnd B) (σ, q.2) :=
    hBy2.comp (continuous_id.prodMk continuous_const)
  have hLB_s : Continuous fun σ ↦ LB (σ, q.2) :=
    (((continuous_const.mul hBx2_s).sub (continuous_const.mul hBx_s)).sub
      (continuous_const.mul hBy2_s)).sub (continuous_const.mul hBy_s)
  have hΨ_cont : Continuous Ψ :=
    (((continuous_const.mul ((hA_s.mul hBy2_s).sub (hAx2_s.mul hB_s))).add
      (continuous_const.mul ((hAx_s.mul hB_s).add (hA_s.mul hBy_s)))).sub
      (continuous_const.mul (hA_s.mul hB_s))).add (hA_s.mul hLB_s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
    (hΨ_cont.intervalIntegrable q.1 q.2)
  have hint_comb : (∫ σ in q.1..q.2, Ψ σ) =
      p.D * (∫ σ in q.1..q.2, A (q.1, σ) * partialSnd (partialSnd B) (σ, q.2)) -
        p.D * (∫ σ in q.1..q.2, partialFst (partialFst A) (q.1, σ) * B (σ, q.2)) +
        p.a * (∫ σ in q.1..q.2, partialFst A (q.1, σ) * B (σ, q.2)) +
        p.a * (∫ σ in q.1..q.2, A (q.1, σ) * partialSnd B (σ, q.2)) -
        lam * (∫ σ in q.1..q.2, A (q.1, σ) * B (σ, q.2)) +
        ∫ σ in q.1..q.2, A (q.1, σ) * LB (σ, q.2) := by
    have h1 : IntervalIntegrable (fun σ ↦ A (q.1, σ) * partialSnd (partialSnd B) (σ, q.2))
        volume q.1 q.2 := (hA_s.mul hBy2_s).intervalIntegrable (μ := volume) q.1 q.2
    have h2 : IntervalIntegrable (fun σ ↦ partialFst (partialFst A) (q.1, σ) * B (σ, q.2))
        volume q.1 q.2 := (hAx2_s.mul hB_s).intervalIntegrable (μ := volume) q.1 q.2
    have h3 : IntervalIntegrable (fun σ ↦ partialFst A (q.1, σ) * B (σ, q.2))
        volume q.1 q.2 := (hAx_s.mul hB_s).intervalIntegrable (μ := volume) q.1 q.2
    have h4 : IntervalIntegrable (fun σ ↦ A (q.1, σ) * partialSnd B (σ, q.2))
        volume q.1 q.2 := (hA_s.mul hBy_s).intervalIntegrable (μ := volume) q.1 q.2
    have h5 : IntervalIntegrable (fun σ ↦ A (q.1, σ) * B (σ, q.2))
        volume q.1 q.2 := (hA_s.mul hB_s).intervalIntegrable (μ := volume) q.1 q.2
    have h6 : IntervalIntegrable (fun σ ↦ A (q.1, σ) * LB (σ, q.2))
        volume q.1 q.2 := (hA_s.mul hLB_s).intervalIntegrable (μ := volume) q.1 q.2
    dsimp only [Ψ]
    rw [intervalIntegral.integral_add
        (((h1.sub h2).const_mul p.D).add ((h3.add h4).const_mul p.a) |>.sub (h5.const_mul lam)) h6,
      intervalIntegral.integral_sub
        (((h1.sub h2).const_mul p.D).add ((h3.add h4).const_mul p.a)) (h5.const_mul lam),
      intervalIntegral.integral_add ((h1.sub h2).const_mul p.D) ((h3.add h4).const_mul p.a),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_add h3 h4]
    ring
  have hD : p.D ≠ 0 := p.hD.ne'
  have hD_cancel : p.D * (lam / (2 * p.D)) = lam / 2 := by field_simp [hD]
  have hIx_q := congrFun hIx_eq q
  have hIy_q := congrFun hIy_eq q
  dsimp only [I] at hIx_q hIy_q ⊢
  rw [hIyy, hIxx, hIx_q, hIy_q]
  have hdiagA := hAdiag q.1
  have hdiagB := hBdiag q.2
  dsimp only [Φ] at hftc
  linear_combination hftc - hint_comb + (p.D * B q) * hdiagA + (p.D * A q) * hdiagB +
    (2 * A q + 2 * B q) * hD_cancel

private lemma volterra_homog_eq_zero {P E : ℝ × ℝ → ℝ} (hP : Continuous P) (hE : Continuous E)
    (heq : ∀ q, E q = -∫ σ in q.1..q.2, P (q.1, σ) * E (σ, q.2)) (q : ℝ × ℝ) : E q = 0 := by
  set R : ℝ := max |q.1| |q.2| + 1
  have hR : 0 < R := by positivity
  obtain ⟨MP₀, hMP₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hP.continuousOn (s := Icc (-R) R ×ˢ Icc (-R) R))
  obtain ⟨ME₀, hME₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hE.continuousOn (s := Icc (-R) R ×ˢ Icc (-R) R))
  set MP : ℝ := max MP₀ 0
  set ME : ℝ := max ME₀ 0
  have hMP : 0 ≤ MP := le_max_right _ _
  have hME : 0 ≤ ME := le_max_right _ _
  have hiter : ∀ n : ℕ, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      |E (x, y)| ≤ ME * MP ^ n * |y - x| ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (Real.norm_eq_abs _).symm.trans_le ((hME₀ (x, y) ⟨hx, hy⟩).trans (le_max_left _ _))
    | succ n ih =>
      intro x hx y hy
      rw [heq (x, y), abs_neg]
      have hint_dom : IntervalIntegrable
          (fun σ ↦ (ME * MP ^ (n + 1) / (n.factorial : ℝ)) * |y - σ| ^ n) volume x y :=
        (continuous_const.mul ((continuous_abs.comp (continuous_const.sub continuous_id)).pow
          n)).intervalIntegrable x y
      have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le
        (f := fun σ ↦ P (x, σ) * E (σ, y))
        ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun σ hs ↦ by
          have hσ : σ ∈ Icc (-R) R := uIcc_subset_Icc hx hy (uIoc_subset_uIcc hs)
          rw [Real.norm_eq_abs, abs_mul]
          have hPσ : |P (x, σ)| ≤ MP :=
            (Real.norm_eq_abs _).symm.trans_le ((hMP₀ (x, σ) ⟨hx, hσ⟩).trans (le_max_left _ _))
          calc |P (x, σ)| * |E (σ, y)|
              ≤ MP * (ME * MP ^ n * |y - σ| ^ n / (n.factorial : ℝ)) :=
                mul_le_mul hPσ (ih σ hσ y hy) (abs_nonneg _) hMP
            _ = (ME * MP ^ (n + 1) / (n.factorial : ℝ)) * |y - σ| ^ n := by
                rw [pow_succ']; ring))
        hint_dom
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg hME (pow_nonneg hMP _)) (Nat.cast_nonneg _)),
        abs_integral_abs_sub_pow x y n] at hnorm
      refine hnorm.trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [Nat.factorial_ne_zero n, Nat.cast_add_one_ne_zero n]
  have hq1 : q.1 ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_left |q.1| |q.2|])
  have hq2 : q.2 ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_right |q.1| |q.2|])
  have hlen : |q.2 - q.1| ≤ 2 * R :=
    (abs_sub q.2 q.1).trans (by linarith [abs_le.mpr hq1, abs_le.mpr hq2])
  have htend : Tendsto (fun n : ℕ ↦ ME * ((MP * (2 * R)) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (MP * (2 * R))).tendsto_atTop_zero.const_mul ME
  refine abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_))
  calc |E q| ≤ ME * MP ^ n * |q.2 - q.1| ^ n / (n.factorial : ℝ) := hiter n q.1 hq1 q.2 hq2
    _ ≤ ME * MP ^ n * (2 * R) ^ n / (n.factorial : ℝ) := by gcongr
    _ = ME * ((MP * (2 * R)) ^ n / (n.factorial : ℝ)) := by
        simp only [mul_pow]; ring

private lemma observerKernelQ_eq_volterraRes (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) :
    observerKernelQ p lam gamma₁ q = volterraRes (observerKernelP p lam gamma₁) q := by
  let P := observerKernelP p lam gamma₁
  let Q := observerKernelQ p lam gamma₁
  let Qr := volterraRes P
  have hP := contDiff_observerKernelP p lam gamma₁
  have hQ := contDiff_observerKernelQ p lam gamma₁
  have hQr := volterraRes_contDiff_two hP
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by norm_num)
  have hQr1 : ContDiff ℝ 1 Qr := hQr.of_le (by norm_num)
  have hQr_diag : ∀ x, Qr (x, x) = (lam / (2 * p.D)) * x + gamma₁ := fun x ↦ by
    dsimp [Qr, P]
    rw [volterraRes_eq_left hP.continuous, intervalIntegral.integral_same, sub_zero,
      observerKernelP_diag]
  have hPdiag_d : ∀ x, partialFst P (x, x) + partialSnd P (x, x) = lam / (2 * p.D) := by
    intro x
    have hd : HasDerivAt (fun t ↦ P (t, t)) (lam / (2 * p.D)) x := by
      have heq : (fun t ↦ P (t, t)) = fun t ↦ (lam / (2 * p.D)) * t + gamma₁ :=
        funext (observerKernelP_diag p lam gamma₁)
      rw [heq]
      simpa using ((hasDerivAt_id' x).const_mul (lam / (2 * p.D))).add_const gamma₁
    have hd2 := hasDerivAt_comp_curve isOpen_univ hP1.contDiffOn (mem_univ (x, x))
      (hasDerivAt_id x) (hasDerivAt_id x)
    simp only [smul_eq_mul, one_mul] at hd2
    exact hd2.unique hd
  have hQrdiag_d : ∀ x, partialFst Qr (x, x) + partialSnd Qr (x, x) = lam / (2 * p.D) := by
    intro x
    have hd : HasDerivAt (fun t ↦ Qr (t, t)) (lam / (2 * p.D)) x := by
      have heq : (fun t ↦ Qr (t, t)) = fun t ↦ (lam / (2 * p.D)) * t + gamma₁ :=
        funext hQr_diag
      rw [heq]
      simpa using ((hasDerivAt_id' x).const_mul (lam / (2 * p.D))).add_const gamma₁
    have hd2 := hasDerivAt_comp_curve isOpen_univ hQr1.contDiffOn (mem_univ (x, x))
      (hasDerivAt_id x) (hasDerivAt_id x)
    simp only [smul_eq_mul, one_mul] at hd2
    exact hd2.unique hd
  have hQr_pde : ∀ r, p.D * partialFst (partialFst Qr) r - p.a * partialFst Qr r -
      p.D * partialSnd (partialSnd Qr) r - p.a * partialSnd Qr r = lam * Qr r := by
    let E : ℝ × ℝ → ℝ := fun r ↦
      (p.D * partialFst (partialFst Qr) r - p.a * partialFst Qr r -
        p.D * partialSnd (partialSnd Qr) r - p.a * partialSnd Qr r) - lam * Qr r
    have hQr_x2 : ContDiff ℝ 1 (partialFst Qr) := contDiff_one_partialFst hQr
    have hQr_y2 : ContDiff ℝ 1 (partialSnd Qr) := contDiff_one_partialSnd hQr
    have hE_cont : Continuous E :=
      ((((continuous_const.mul (continuous_partialFst hQr_x2)).sub
        (continuous_const.mul hQr_x2.continuous)).sub
        (continuous_const.mul (continuous_partialSnd hQr_y2))).sub
        (continuous_const.mul hQr_y2.continuous)).sub
        (continuous_const.mul hQr.continuous)
    have hE_eq : ∀ r, E r = -∫ σ in r.1..r.2, P (r.1, σ) * E (σ, r.2) := by
      intro r
      let I : ℝ × ℝ → ℝ := fun u ↦ ∫ σ in u.1..u.2, P (u.1, σ) * Qr (σ, u.2)
      have hI_eq : I = fun u ↦ P u - Qr u := funext fun u ↦ by
        dsimp [I, Qr]; rw [volterraRes_eq_left hP.continuous]; ring
      have hI_id := volterra_kernel_pde_identity p lam hP hQr hPdiag_d hQrdiag_d
        (observerKernelP_pde p lam gamma₁) r
      have hpP := observerKernelP_pde p lam gamma₁ r
      have hIx : partialFst I r = partialFst P r - partialFst Qr r := by
        rw [hI_eq]
        exact ((hasDerivAt_fst_of_contDiff hP1 r).sub (hasDerivAt_fst_of_contDiff hQr1 r)).deriv
      have hIy : partialSnd I r = partialSnd P r - partialSnd Qr r := by
        rw [hI_eq]
        exact ((hasDerivAt_snd_of_contDiff hP1 r).sub (hasDerivAt_snd_of_contDiff hQr1 r)).deriv
      have hPx1 : ContDiff ℝ 1 (partialFst P) := contDiff_one_partialFst hP
      have hPy1 : ContDiff ℝ 1 (partialSnd P) := contDiff_one_partialSnd hP
      have hIxx : partialFst (partialFst I) r =
          partialFst (partialFst P) r - partialFst (partialFst Qr) r := by
        have heq : partialFst I = fun u ↦ partialFst P u - partialFst Qr u :=
          funext fun u ↦ by
            rw [hI_eq]
            exact ((hasDerivAt_fst_of_contDiff hP1 u).sub (hasDerivAt_fst_of_contDiff hQr1 u)).deriv
        rw [heq]
        exact ((hasDerivAt_fst_of_contDiff hPx1 r).sub
          (hasDerivAt_fst_of_contDiff hQr_x2 r)).deriv
      have hIyy : partialSnd (partialSnd I) r =
          partialSnd (partialSnd P) r - partialSnd (partialSnd Qr) r := by
        have heq : partialSnd I = fun u ↦ partialSnd P u - partialSnd Qr u :=
          funext fun u ↦ by
            rw [hI_eq]
            exact ((hasDerivAt_snd_of_contDiff hP1 u).sub (hasDerivAt_snd_of_contDiff hQr1 u)).deriv
        rw [heq]
        exact ((hasDerivAt_snd_of_contDiff hPy1 r).sub
          (hasDerivAt_snd_of_contDiff hQr_y2 r)).deriv
      have hint_split : (∫ σ in r.1..r.2, P (r.1, σ) *
          (p.D * partialFst (partialFst Qr) (σ, r.2) - p.a * partialFst Qr (σ, r.2) -
            p.D * partialSnd (partialSnd Qr) (σ, r.2) - p.a * partialSnd Qr (σ, r.2))) =
          lam * I r + ∫ σ in r.1..r.2, P (r.1, σ) * E (σ, r.2) := by
        have hP_s : Continuous fun σ ↦ P (r.1, σ) :=
          hP.continuous.comp (continuous_const.prodMk continuous_id)
        have hQr_s : Continuous fun σ ↦ Qr (σ, r.2) :=
          hQr.continuous.comp (continuous_id.prodMk continuous_const)
        have hE_s : Continuous fun σ ↦ E (σ, r.2) :=
          hE_cont.comp (continuous_id.prodMk continuous_const)
        have h1 : IntervalIntegrable (fun σ ↦ P (r.1, σ) * (lam * Qr (σ, r.2))) volume r.1 r.2 :=
          (hP_s.mul (hQr_s.const_mul lam)).intervalIntegrable (μ := volume) r.1 r.2
        have h2 : IntervalIntegrable (fun σ ↦ P (r.1, σ) * E (σ, r.2)) volume r.1 r.2 :=
          (hP_s.mul hE_s).intervalIntegrable (μ := volume) r.1 r.2
        have hfun : (fun σ ↦ P (r.1, σ) *
            (p.D * partialFst (partialFst Qr) (σ, r.2) - p.a * partialFst Qr (σ, r.2) -
              p.D * partialSnd (partialSnd Qr) (σ, r.2) - p.a * partialSnd Qr (σ, r.2))) =
            fun σ ↦ P (r.1, σ) * (lam * Qr (σ, r.2)) + P (r.1, σ) * E (σ, r.2) := by
          ext σ; dsimp [E]; ring
        rw [hfun, intervalIntegral.integral_add (μ := volume) h1 h2]
        have hmul_lam : (∫ σ in r.1..r.2, P (r.1, σ) * (lam * Qr (σ, r.2))) = lam * I r := by
          dsimp [I]
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun σ _ ↦ by ring
        rw [hmul_lam]
      dsimp only [I] at hI_id hIx hIy hIxx hIyy hint_split
      rw [hIyy, hIxx, hIy, hIx, hint_split] at hI_id
      have hIr : (∫ σ in r.1..r.2, P (r.1, σ) * Qr (σ, r.2)) = P r - Qr r := congrFun hI_eq r
      dsimp only [E]
      linarith
    intro r
    exact sub_eq_zero.mp (volterra_homog_eq_zero hP.continuous hE_cont hE_eq r)
  have hQr_bc0 : ∀ y, partialFst Qr (0, y) = gamma₁ * Qr (0, y) := by
    intro y
    have heq : (fun x ↦ Qr (x, y)) = fun x ↦ P (x, y) - ∫ σ in x..y, P (x, σ) * Qr (σ, y) :=
      funext fun x ↦ volterraRes_eq_left hP.continuous (x, y)
    have hderiv : partialFst Qr (0, y) = partialFst P (0, y) -
        (-P (0, 0) * Qr (0, y) + ∫ σ in (0 : ℝ)..y, partialFst P (0, σ) * Qr (σ, y)) := by
      rw [partialFst_def, heq]
      exact ((hasDerivAt_fst_of_contDiff hP1 (0, y)).sub
        (hasDerivAt_volterra_diag_fst hP1 hQr.continuous (0, y))).deriv
    rw [hderiv]
    change partialFst (observerKernelP p lam gamma₁) (0, y) -
        (-observerKernelP p lam gamma₁ (0, 0) * Qr (0, y) +
          ∫ σ in (0 : ℝ)..y, partialFst (observerKernelP p lam gamma₁) (0, σ) * Qr (σ, y)) =
      gamma₁ * Qr (0, y)
    rw [partialFst_observerKernelP_zero, observerKernelP_diag]
    simp only [mul_zero, zero_add, partialFst_observerKernelP_zero, zero_mul,
      intervalIntegral.integral_zero]
    ring
  have hdiff_zero : Q q - Qr q = 0 := by
    refine goursatPullback_unique (α := p.a / (2 * p.D)) (c := -(lam / (4 * p.D)))
      (μ₀ := -(p.a / (2 * p.D)) + gamma₁) (hQ.sub hQr) ?_ ?_ ?_ q
    · intro r
      have hD : p.D ≠ 0 := p.hD.ne'
      have h1 : p.D * (2 * (p.a / (2 * p.D))) = p.a := by field_simp [hD]
      have h2 : p.D * (4 * (-(lam / (4 * p.D)))) = -lam := by field_simp [hD]
      have hQ1 : ContDiff ℝ 1 Q := hQ.of_le (by norm_num)
      have hRx : partialFst (fun u ↦ Q u - Qr u) r = partialFst Q r - partialFst Qr r :=
        ((hasDerivAt_fst_of_contDiff hQ1 r).sub (hasDerivAt_fst_of_contDiff hQr1 r)).deriv
      have hRy : partialSnd (fun u ↦ Q u - Qr u) r = partialSnd Q r - partialSnd Qr r :=
        ((hasDerivAt_snd_of_contDiff hQ1 r).sub (hasDerivAt_snd_of_contDiff hQr1 r)).deriv
      have hQx2 : ContDiff ℝ 1 (partialFst Q) := contDiff_one_partialFst hQ
      have hQy2 : ContDiff ℝ 1 (partialSnd Q) := contDiff_one_partialSnd hQ
      have hQrx2 : ContDiff ℝ 1 (partialFst Qr) := contDiff_one_partialFst hQr
      have hQry2 : ContDiff ℝ 1 (partialSnd Qr) := contDiff_one_partialSnd hQr
      have hRxx : partialFst (partialFst (fun u ↦ Q u - Qr u)) r =
          partialFst (partialFst Q) r - partialFst (partialFst Qr) r := by
        have heq : partialFst (fun u ↦ Q u - Qr u) = fun u ↦ partialFst Q u - partialFst Qr u :=
          funext fun u ↦
            ((hasDerivAt_fst_of_contDiff hQ1 u).sub (hasDerivAt_fst_of_contDiff hQr1 u)).deriv
        rw [heq]
        exact ((hasDerivAt_fst_of_contDiff hQx2 r).sub
          (hasDerivAt_fst_of_contDiff hQrx2 r)).deriv
      have hRyy : partialSnd (partialSnd (fun u ↦ Q u - Qr u)) r =
          partialSnd (partialSnd Q) r - partialSnd (partialSnd Qr) r := by
        have heq : partialSnd (fun u ↦ Q u - Qr u) = fun u ↦ partialSnd Q u - partialSnd Qr u :=
          funext fun u ↦
            ((hasDerivAt_snd_of_contDiff hQ1 u).sub (hasDerivAt_snd_of_contDiff hQr1 u)).deriv
        rw [heq]
        exact ((hasDerivAt_snd_of_contDiff hQy2 r).sub
          (hasDerivAt_snd_of_contDiff hQry2 r)).deriv
      have hpQ := observerKernelQ_pde p lam gamma₁ r
      have hpQr := hQr_pde r
      have hbig : p.D * (partialSnd (partialSnd (fun u ↦ Q u - Qr u)) r -
          partialFst (partialFst (fun u ↦ Q u - Qr u)) r +
          2 * (p.a / (2 * p.D)) * (partialFst (fun u ↦ Q u - Qr u) r +
            partialSnd (fun u ↦ Q u - Qr u) r)) =
          p.D * (4 * (-(lam / (4 * p.D))) * (Q r - Qr r)) := by
        rw [hRyy, hRxx, hRy, hRx]
        calc p.D * ((partialSnd (partialSnd Q) r - partialSnd (partialSnd Qr) r) -
              (partialFst (partialFst Q) r - partialFst (partialFst Qr) r) +
              2 * (p.a / (2 * p.D)) * ((partialFst Q r - partialFst Qr r) +
                (partialSnd Q r - partialSnd Qr r)))
            = -(p.D * partialFst (partialFst Q) r -
                (p.D * (2 * (p.a / (2 * p.D)))) * partialFst Q r -
                p.D * partialSnd (partialSnd Q) r -
                (p.D * (2 * (p.a / (2 * p.D)))) * partialSnd Q r) +
              (p.D * partialFst (partialFst Qr) r -
                (p.D * (2 * (p.a / (2 * p.D)))) * partialFst Qr r -
                p.D * partialSnd (partialSnd Qr) r -
                (p.D * (2 * (p.a / (2 * p.D)))) * partialSnd Qr r) := by ring
          _ = -(p.D * partialFst (partialFst Q) r - p.a * partialFst Q r -
                p.D * partialSnd (partialSnd Q) r - p.a * partialSnd Q r) +
              (p.D * partialFst (partialFst Qr) r - p.a * partialFst Qr r -
                p.D * partialSnd (partialSnd Qr) r - p.a * partialSnd Qr r) := by
              rw [h1]
          _ = -(lam * Q r) + lam * Qr r := by rw [hpQ, hpQr]
          _ = p.D * (4 * (-(lam / (4 * p.D))) * (Q r - Qr r)) := by rw [← mul_assoc, h2]; ring
      exact mul_left_cancel₀ hD hbig
    · intro x
      change observerKernelQ p lam gamma₁ (x, x) - Qr (x, x) = 0
      rw [observerKernelQ_diag, hQr_diag, sub_self]
    · intro y
      have hQ1 : ContDiff ℝ 1 Q := hQ.of_le (by norm_num)
      have hRx0 : partialFst (fun u ↦ Q u - Qr u) (0, y) =
          partialFst Q (0, y) - partialFst Qr (0, y) :=
        ((hasDerivAt_fst_of_contDiff hQ1 (0, y)).sub
          (hasDerivAt_fst_of_contDiff hQr1 (0, y))).deriv
      rw [hRx0, add_neg_cancel_left]
      change partialFst (observerKernelQ p lam gamma₁) (0, y) - partialFst Qr (0, y) =
        gamma₁ * (observerKernelQ p lam gamma₁ (0, y) - Qr (0, y))
      rw [partialFst_observerKernelQ_zero, hQr_bc0]
      ring
  exact sub_eq_zero.mp hdiff_zero

/-- Two-sided Volterra resolvent identity
$P(x, y) - Q(x, y) = \int_x^y P(x, \sigma) Q(\sigma, y)\,d\sigma$ everywhere on $\mathbb{R}^2$. -/
theorem observerKernel_resolvent_PQ (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) :
    observerKernelP p lam gamma₁ q - observerKernelQ p lam gamma₁ q =
      ∫ σ in q.1..q.2, observerKernelP p lam gamma₁ (q.1, σ) *
        observerKernelQ p lam gamma₁ (σ, q.2) := by
  have hQ : observerKernelQ p lam gamma₁ = volterraRes (observerKernelP p lam gamma₁) :=
    funext (observerKernelQ_eq_volterraRes p lam gamma₁)
  rw [hQ, volterraRes_eq_left (contDiff_observerKernelP p lam gamma₁).continuous]
  ring

/-- Two-sided Volterra resolvent identity
$P(x, y) - Q(x, y) = \int_x^y Q(x, \sigma) P(\sigma, y)\,d\sigma$ everywhere on $\mathbb{R}^2$. -/
theorem observerKernel_resolvent_QP (p : AxonParams) (lam gamma₁ : ℝ) (q : ℝ × ℝ) :
    observerKernelP p lam gamma₁ q - observerKernelQ p lam gamma₁ q =
      ∫ σ in q.1..q.2, observerKernelQ p lam gamma₁ (q.1, σ) *
        observerKernelP p lam gamma₁ (σ, q.2) := by
  have hQ : observerKernelQ p lam gamma₁ = volterraRes (observerKernelP p lam gamma₁) :=
    funext (observerKernelQ_eq_volterraRes p lam gamma₁)
  rw [hQ, volterraRes_eq_right (contDiff_observerKernelP p lam gamma₁).continuous]
  ring

/-- Uniform bounds on `[0, l_bar] × [0, l_bar]` for $P$, $Q$, and their first and mixed partial
derivatives. -/
theorem observerKernel_box_bounds (p : AxonParams) (lam gamma₁ l_bar : ℝ) :
    let P := observerKernelP p lam gamma₁
    let Q := observerKernelQ p lam gamma₁
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ Icc 0 l_bar ×ˢ Icc 0 l_bar,
      |P q| ≤ M ∧ |partialFst P q| ≤ M ∧ |partialSnd P q| ≤ M ∧
      |Q q| ≤ M ∧ |partialFst Q q| ≤ M ∧ |partialSnd Q q| ≤ M ∧
      |partialFst (partialSnd Q) q| ≤ M := by
  intro P Q
  have hP := contDiff_observerKernelP p lam gamma₁
  have hQ := contDiff_observerKernelQ p lam gamma₁
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by norm_num)
  have hQ1 : ContDiff ℝ 1 Q := hQ.of_le (by norm_num)
  have hQy1 : ContDiff ℝ 1 (partialSnd Q) := contDiff_one_partialSnd hQ
  have hK : IsCompact (Icc 0 l_bar ×ˢ Icc 0 l_bar) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (continuous_partialFst hP1).continuousOn
  obtain ⟨M₃, hM₃⟩ := hK.exists_bound_of_continuousOn (continuous_partialSnd hP1).continuousOn
  obtain ⟨M₄, hM₄⟩ := hK.exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨M₅, hM₅⟩ := hK.exists_bound_of_continuousOn (continuous_partialFst hQ1).continuousOn
  obtain ⟨M₆, hM₆⟩ := hK.exists_bound_of_continuousOn (continuous_partialSnd hQ1).continuousOn
  obtain ⟨M₇, hM₇⟩ := hK.exists_bound_of_continuousOn (continuous_partialFst hQy1).continuousOn
  set M : ℝ := max 1 (max M₁ (max M₂ (max M₃ (max M₄ (max M₅ (max M₆ M₇))))))
  have hb : ∀ {X : ℝ}, X ≤ M₇ ∨ X ≤ M₆ ∨ X ≤ M₅ ∨ X ≤ M₄ ∨ X ≤ M₃ ∨ X ≤ M₂ ∨ X ≤ M₁ → X ≤ M := by
    intro X hX; dsimp [M]; simp only [le_max_iff]; tauto
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun q hq ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact ⟨hb (.inr (.inr (.inr (.inr (.inr (.inr (hM₁ q hq))))))),
    hb (.inr (.inr (.inr (.inr (.inr (.inl (hM₂ q hq))))))),
    hb (.inr (.inr (.inr (.inr (.inl (hM₃ q hq)))))),
    hb (.inr (.inr (.inr (.inl (hM₄ q hq))))), hb (.inr (.inr (.inl (hM₅ q hq)))),
    hb (.inr (.inl (hM₆ q hq))), hb (.inl (hM₇ q hq))⟩

end ObserverKernels

end Papers.arxiv_2203_16733

end
