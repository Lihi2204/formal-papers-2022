module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: K. Mahesh Krishna, "C*-algebraic Smale Mean Value
Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture", arXiv:2206.08154
(2022-06-16; Vestnik KRAUNC 54(2), 2026, pp. 38-47, DOI:
10.26117/2079-6641-2026-54-2-38-47), https://arxiv.org/abs/2206.08154.
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Algebra.DualNumber
public import Papers.arxiv_2206_08154.Conjectures

import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Counterexamples for Higher Degree, Banach Algebras, and Non-Commutative C⋆-Algebras

This module formalizes three families of counterexamples demonstrating the sharp boundaries of
the degree-$2$ results in Sections 2 and 3 of K. Mahesh Krishna, *C\*-algebraic Smale Mean Value
Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture* (`arXiv:2206.08154`,
`SMALE.tex`):
1. **Degree-$3$ obstruction over $C(\overline{\mathbb{D}}, \mathbb{C})$**: over the commutative
   unital C⋆-algebra `DiskAlg := ContinuousMap (Metric.closedBall (0 : ℂ) 1) ℂ`, the monic cubic
   $P(z) = (z - 1)(z - 2\zeta)(z + 1 + 2\zeta)$ satisfies $P'(0) \ne 0$ yet has no critical point
   $w \in C(\overline{\mathbb{D}}, \mathbb{C})$ because
   $3w(\zeta)^2 = 4(\zeta - \zeta_0)(\zeta - \overline{\zeta_0})$ has no continuous square root
   along a loop encircling $\zeta_0 = -\frac{1}{4} + i\frac{\sqrt{3}}{4}$. Likewise, the
   normalized cubic $P(z) = z(z - b_1(\zeta))(z - b_1(\zeta)^{-1})$ with
   $b_1(\zeta) = e^{i\pi/6} + \frac{1}{2}\zeta$ satisfies $P(0) = 0$ and $P'(0) = 1$ yet has no
   critical point in $C(\overline{\mathbb{D}}, \mathbb{C})$. Hence all C⋆-algebraic and
   Banach-algebraic conjectures at degree $n = 3$ fail over $C(\overline{\mathbb{D}}, \mathbb{C})$.
2. **Degree-$2$ Banach-algebraic Dubinin–Sugawa counterexample**: over the complex dual numbers
   `DualNumber ℂ` ($\mathbb{C}[\varepsilon]/(\varepsilon^2)$) equipped with the $\ell^1$-norm
   $\|u + v\varepsilon\| = |u| + |v|$, the polynomial $P(z) = z^2$ at $z = \varepsilon$ has
   $P'(\varepsilon) = 2\varepsilon \ne 0$ ($\|P'(\varepsilon)\| = 2$) and unique critical point
   $w = 0$ with $P(\varepsilon) - P(0) = \varepsilon^2 = 0$, refuting
   `BanachDubininSugawaConjecture (DualNumber ℂ) 2`.
3. **Degree-$2$ non-commutative C⋆-algebra counterexample**: over $M_2(\mathbb{C})$ with the
   operator $2$-norm, for $a_0 = -E_{01}$, $a_1 = -E_{10}$, $z = 0$, and unique critical point
   $c = \frac{1}{2}(a_0 + a_1)$, $\|P(z) - P(c)\| / \|z - c\| = 3/2 > 1 = \|P'(z)\|$, showing
   that commutativity in Theorem 2.4 cannot be dropped.

## Main declarations

* `Papers.arxiv_2206_08154.no_continuous_periodic_sqrt`: non-existence of a continuous
  $2\pi$-periodic square root of $t \mapsto e^{it}$.
* `Papers.arxiv_2206_08154.DiskAlg`, `Papers.arxiv_2206_08154.diskCubicRoots`,
  `Papers.arxiv_2206_08154.diskCubic_deriv_zero_ne`,
  `Papers.arxiv_2206_08154.diskCubic_no_crit`: degree-$3$ polynomial over
  $C(\overline{\mathbb{D}}, \mathbb{C})$ with $P'(0) \ne 0$ and no critical point.
* `Papers.arxiv_2206_08154.cstarSmaleWeak_disk_false`,
  `Papers.arxiv_2206_08154.cstarSmaleSharp_disk_false`,
  `Papers.arxiv_2206_08154.cstarSmale_disk_false`,
  `Papers.arxiv_2206_08154.cstarSmalePointwise_disk_false`,
  `Papers.arxiv_2206_08154.cstarStrongSmaleWeak_disk_false`,
  `Papers.arxiv_2206_08154.cstarStrongSmaleSharp_disk_false`,
  `Papers.arxiv_2206_08154.cstarStrongSmale_disk_false`,
  `Papers.arxiv_2206_08154.cstarStrongSmalePointwise_disk_false`,
  `Papers.arxiv_2206_08154.cstarHigherOrderSmale_disk_false`,
  `Papers.arxiv_2206_08154.cstarDubininSugawa_disk_false`,
  `Papers.arxiv_2206_08154.cstarStrongDubininSugawa_disk_false`: refutation of the degree-$3$
  C⋆-algebraic Smale, higher-order Smale, and Dubinin–Sugawa conjectures over `DiskAlg`.
* `Papers.arxiv_2206_08154.banachSmaleWeak_disk_false`,
  `Papers.arxiv_2206_08154.banachSmaleSharp_disk_false`,
  `Papers.arxiv_2206_08154.banachSmale_disk_false`,
  `Papers.arxiv_2206_08154.banachSmalePointwise_disk_false`,
  `Papers.arxiv_2206_08154.banachHigherOrderSmale_disk_false`,
  `Papers.arxiv_2206_08154.banachDubininSugawa_disk_false`,
  `Papers.arxiv_2206_08154.banachMilesLeightonPilgrim_disk_false`: refutation of all degree-$3$
  Banach-algebraic conjectures (Remark 3.4(i)) over `DiskAlg`.
* `Papers.arxiv_2206_08154.diskNormCubicRoots`,
  `Papers.arxiv_2206_08154.cstarMilesLeightonPilgrim_disk_false`: normalized cubic over
  `DiskAlg` with no critical point, refuting `CStarMilesLeightonPilgrimConjecture DiskAlg 3`.
* `Papers.arxiv_2206_08154.banachDubininSugawa_degTwo_dualNumbers_false`: refutation of the
  degree-$2$ Banach-algebraic Dubinin–Sugawa conjecture over `DualNumber ℂ`.
* `Papers.arxiv_2206_08154.noncommFactoredPoly`,
  `Papers.arxiv_2206_08154.noncommFactoredPolyDeriv`,
  `Papers.arxiv_2206_08154.noncommFactoredPoly_eq_factoredPoly`,
  `Papers.arxiv_2206_08154.noncommFactoredPolyDeriv_eq_factoredPolyDeriv`,
  `Papers.arxiv_2206_08154.noncomm_matrix_degTwo_smale_fails`,
  `Papers.arxiv_2206_08154.theorem_2_4_noncomm_literal_false`: degree-$2$ non-commutative
  counterexample over $M_2(\mathbb{C})$ refuting the literal omission of commutativity in
  Theorem 2.4, together with commutative-ring compatibility theorems.

## Source correspondence

Corresponds to the scope and remarks of Sections 2 and 3 of
`SMALE.tex` (Theorem 2.4 `\label{CH}`, Conjectures `\label{CSMALE}`, and Remark 3.4(i)).

## Formalization notes

All counterexamples in this module establish strict sharpness of the hypotheses in Sections 2 and 3
(including `Papers.arxiv_2206_08154.theorem_2_4_noncomm_literal_false` on omitting
commutativity in Theorem 2.4; see `Papers/arxiv_2206_08154/README.md` under
`## Formalization Notes` for all source statement and proof discrepancies).
-/

public section

open Filter
open scoped ComplexOrder Topology

namespace Papers.arxiv_2206_08154

private lemma complex_sqrt_eq_zero {z : ℂ} (h : Complex.sqrt z = 0) : z = 0 := by
  rw [← Complex.sq_sqrt z, h]
  norm_num

section PeriodicSqrt

/-- No continuous $2\pi$-periodic function $f : \mathbb{R} \to \mathbb{C}$ satisfies
$f(t)^2 = e^{it}$ for all $t \in \mathbb{R}$. -/
theorem no_continuous_periodic_sqrt (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_per : f (2 * Real.pi) = f 0)
    (hf_sq : ∀ t : ℝ, f t ^ 2 = Complex.exp (Complex.I * t)) : False := by
  let q : ℝ → ℂ := fun t ↦ f t * Complex.exp (-Complex.I * (t : ℂ) / 2)
  have hq_cont : Continuous q :=
    hf_cont.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).div_const 2))
  have hq_sq : ∀ t : ℝ, q t ^ 2 = 1 := by
    intro t
    dsimp [q]
    rw [mul_pow, hf_sq t, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : Complex.I * (t : ℂ) + (2 : ℕ) * (-Complex.I * (t : ℂ) / 2) = 0 := by
      push_cast; ring
    rw [hexp, Complex.exp_zero]
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let V : Set ℂ := {z : ℂ | z.re < 0}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV_open : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun z hzU hzV ↦ by
    change 0 < z.re at hzU
    change z.re < 0 at hzV
    linarith
  have hq_range : Set.range q ⊆ U ∪ V := by
    rintro _ ⟨t, rfl⟩
    rcases sq_eq_one_iff.mp (hq_sq t) with h1 | hm1
    · exact Or.inl (by simp [U, h1])
    · exact Or.inr (by simp [V, hm1])
  have hconn : IsPreconnected (Set.range q) := by
    rw [← Set.image_univ]
    exact (isConnected_univ.image q hq_cont.continuousOn).isPreconnected
  have hq_eq : q (2 * Real.pi) = q 0 := by
    rcases hconn.subset_or_subset hU_open hV_open hUV_disj hq_range with hsub | hsub
    · have h2pi : q (2 * Real.pi) = 1 :=
        (sq_eq_one_iff.mp (hq_sq (2 * Real.pi))).resolve_right fun hm ↦ by
          have := hsub ⟨2 * Real.pi, rfl⟩; simp [U, hm] at this; norm_num at this
      have h0 : q 0 = 1 :=
        (sq_eq_one_iff.mp (hq_sq 0)).resolve_right fun hm ↦ by
          have := hsub ⟨0, rfl⟩; simp [U, hm] at this; norm_num at this
      rw [h2pi, h0]
    · have h2pi : q (2 * Real.pi) = -1 :=
        (sq_eq_one_iff.mp (hq_sq (2 * Real.pi))).resolve_left fun h1 ↦ by
          have := hsub ⟨2 * Real.pi, rfl⟩; simp [V, h1] at this; norm_num at this
      have h0 : q 0 = -1 :=
        (sq_eq_one_iff.mp (hq_sq 0)).resolve_left fun h1 ↦ by
          have := hsub ⟨0, rfl⟩; simp [V, h1] at this; norm_num at this
      rw [h2pi, h0]
  have hq0 : q 0 = f 0 := by simp [q]
  have hq2pi : q (2 * Real.pi) = -f 0 := by
    dsimp [q]
    rw [hf_per]
    have hexp : -Complex.I * ((2 * Real.pi : ℝ) : ℂ) / 2 = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hf0_zero : f 0 = 0 := by
    have hneg : -f 0 = f 0 := by rw [← hq2pi, ← hq0, hq_eq]
    have h2 : (2 : ℂ) * f 0 = 0 := by linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hf0_sq := hf_sq 0
  rw [hf0_zero] at hf0_sq
  simp at hf0_sq

end PeriodicSqrt

section DiskAlgebraCubic

/-- The commutative unital C⋆-algebra $C(\overline{\mathbb{D}}, \mathbb{C})$ of continuous
complex-valued functions on the closed unit disk. -/
abbrev DiskAlg : Type := ContinuousMap (Metric.closedBall (0 : ℂ) 1) ℂ

scoped instance instNormOneClassDiskAlg : NormOneClass DiskAlg where
  norm_one := by
    have : Nonempty (Metric.closedBall (0 : ℂ) 1) :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    exact norm_one

open scoped Papers.arxiv_2206_08154

private def diskRootZero : DiskAlg := ⟨fun _ ↦ 1, continuous_const⟩
private def diskRootOne : DiskAlg :=
    ⟨fun ζ ↦ 2 * (ζ : ℂ), continuous_const.mul continuous_subtype_val⟩
private def diskRootTwo : DiskAlg :=
  ⟨fun ζ ↦ -1 - 2 * (ζ : ℂ), continuous_const.sub (continuous_const.mul continuous_subtype_val)⟩

/-- Roots $(1, 2\zeta, -1 - 2\zeta)$ of the cubic $P(z) = (z - 1)(z - 2\zeta)(z + 1 + 2\zeta)$ in
$C(\overline{\mathbb{D}}, \mathbb{C})$. -/
def diskCubicRoots : Fin 3 → DiskAlg := ![diskRootZero, diskRootOne, diskRootTwo]

private lemma diskCubic_deriv_eval (w : DiskAlg) (ζ : Metric.closedBall (0 : ℂ) 1) :
    factoredPolyDeriv diskCubicRoots w ζ =
      3 * w ζ ^ 2 - (1 + 2 * (ζ : ℂ) + 4 * (ζ : ℂ) ^ 2) := by
  simp only [diskCubicRoots, factoredPolyDeriv_three, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.sub_apply, diskRootZero, diskRootOne, diskRootTwo,
    ContinuousMap.coe_mk]
  ring

/-- For `diskCubicRoots`, $P'(0) \ne 0$ in $C(\overline{\mathbb{D}}, \mathbb{C})$. -/
theorem diskCubic_deriv_zero_ne : factoredPolyDeriv diskCubicRoots 0 ≠ 0 := by
  intro h0
  have hev := DFunLike.congr_fun h0 ⟨0, by simp⟩
  rw [diskCubic_deriv_eval] at hev
  simp at hev

private noncomputable def diskCubicCenter : ℂ := -1 / 4 + Complex.I * (Real.sqrt 3 / 4)

private lemma diskCubic_poly_factor (z : ℂ) :
    1 + 2 * z + 4 * z ^ 2 = 4 * (z - diskCubicCenter) * (z - star diskCubicCenter) := by
  have hstar : star diskCubicCenter = -1 / 4 - Complex.I * (Real.sqrt 3 / 4) := by
    simp [diskCubicCenter, sub_eq_add_neg]
  rw [hstar]
  dsimp [diskCubicCenter]
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc 1 + 2 * z + 4 * z ^ 2
      = 4 * (z + 1 / 4) ^ 2 + 3 / 4 := by ring
    _ = 4 * (z + 1 / 4) ^ 2 + ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 := by rw [hsq3]
    _ = 4 * (z - (-1 / 4 + Complex.I * (↑(Real.sqrt 3) / 4))) *
          (z - (-1 / 4 - Complex.I * (↑(Real.sqrt 3) / 4))) := by
        calc 4 * (z + 1 / 4) ^ 2 + ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4
            = 4 * (z - (-1 / 4 + Complex.I * (↑(Real.sqrt 3) / 4))) *
                (z - (-1 / 4 - Complex.I * (↑(Real.sqrt 3) / 4))) +
              ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * (1 + Complex.I ^ 2) / 4 := by ring
          _ = 4 * (z - (-1 / 4 + Complex.I * (↑(Real.sqrt 3) / 4))) *
                (z - (-1 / 4 - Complex.I * (↑(Real.sqrt 3) / 4))) := by
              rw [Complex.I_sq]; ring

private noncomputable def diskCubicLoop (t : ℝ) : ℂ :=
  diskCubicCenter + (1 / 4 : ℂ) * Complex.exp (Complex.I * t)

private lemma norm_diskCubicCenter : ‖diskCubicCenter‖ = 1 / 2 := by
  have hnsq : Complex.normSq diskCubicCenter = 1 / 4 := by
    rw [Complex.normSq_apply]
    simp only [diskCubicCenter, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero, Complex.add_im, Complex.neg_im,
      Complex.div_ofNat_im, Complex.one_im, neg_zero, zero_div, Complex.mul_im, one_mul, zero_add]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsq : ‖diskCubicCenter‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, hnsq]; norm_num
  nlinarith [norm_nonneg diskCubicCenter]

private lemma diskCubicLoop_mem (t : ℝ) : diskCubicLoop t ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  dsimp [diskCubicLoop]
  have hexp_norm : ‖(1 / 4 : ℂ) * Complex.exp (Complex.I * t)‖ = 1 / 4 := by
    rw [norm_mul, Complex.norm_exp]; simp
  calc ‖diskCubicCenter + (1 / 4 : ℂ) * Complex.exp (Complex.I * t)‖
      ≤ ‖diskCubicCenter‖ + ‖(1 / 4 : ℂ) * Complex.exp (Complex.I * t)‖ := norm_add_le _ _
    _ = 1 / 2 + 1 / 4 := by rw [norm_diskCubicCenter, hexp_norm]
    _ ≤ 1 := by norm_num

private lemma diskCubicLoop_sub_star_im_pos (t : ℝ) :
    0 < (diskCubicLoop t - star diskCubicCenter).im := by
  have him_e : ((1 / 4 : ℂ) * Complex.exp (Complex.I * t)).im = Real.sin t / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul,
      mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re, div_eq_inv_mul]
  have him_eq : (diskCubicLoop t - star diskCubicCenter).im =
      Real.sqrt 3 / 2 + Real.sin t / 4 := by
    rw [Complex.sub_im]
    dsimp [diskCubicLoop]
    rw [him_e]
    simp [diskCubicCenter]
    ring
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [Real.neg_one_le_sin t]

/-- The cubic `diskCubicRoots` has no critical point
$w \in C(\overline{\mathbb{D}}, \mathbb{C})$. -/
theorem diskCubic_no_crit : ¬ ∃ w : DiskAlg, factoredPolyDeriv diskCubicRoots w = 0 := by
  rintro ⟨w, hw⟩
  let γ_ball : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t ↦ ⟨diskCubicLoop t, diskCubicLoop_mem t⟩
  have hγ_cont : Continuous diskCubicLoop :=
    continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  let g : ℝ → ℂ := fun t ↦ diskCubicLoop t - star diskCubicCenter
  have hg_im_pos : ∀ t : ℝ, 0 < (g t).im := diskCubicLoop_sub_star_im_pos
  have hg_ne : ∀ t : ℝ, g t ≠ 0 := fun t h0 ↦ by
    have := hg_im_pos t; rw [h0] at this; simp at this
  have hsqrt_g_cont : Continuous (fun t ↦ Complex.sqrt (g t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Complex.continuousAt_sqrt (Or.inr (ne_of_gt (hg_im_pos t)))).comp
      (hγ_cont.continuousAt.sub (continuousAt_const (y := star diskCubicCenter)))
  let f : ℝ → ℂ := fun t ↦ ((Real.sqrt 3 : ℝ) : ℂ) * w (γ_ball t) / Complex.sqrt (g t)
  have hf_cont : Continuous f :=
    (continuous_const.mul (w.continuous.comp (hγ_cont.subtype_mk _))).div
      hsqrt_g_cont (fun t h0 ↦ hg_ne t (complex_sqrt_eq_zero h0))
  have hγ_per : diskCubicLoop (2 * Real.pi) = diskCubicLoop 0 := by
    dsimp [diskCubicLoop]
    have hexp : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_two_pi_mul_I]; simp
  have hf_per : f (2 * Real.pi) = f 0 := by
    have hgb : γ_ball (2 * Real.pi) = γ_ball 0 := Subtype.ext hγ_per
    have hg2 : g (2 * Real.pi) = g 0 := by simp [g, hγ_per]
    dsimp [f]; rw [hgb, hg2]
  have hf_sq : ∀ t : ℝ, f t ^ 2 = Complex.exp (Complex.I * t) := by
    intro t
    have hw_ev := DFunLike.congr_fun hw (γ_ball t)
    rw [diskCubic_deriv_eval] at hw_ev
    simp only [ContinuousMap.zero_apply, sub_eq_zero] at hw_ev
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hnum : (((Real.sqrt 3 : ℝ) : ℂ) * w (γ_ball t)) ^ 2 =
        4 * (diskCubicLoop t - diskCubicCenter) * g t := by
      calc (((Real.sqrt 3 : ℝ) : ℂ) * w (γ_ball t)) ^ 2
          = ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * w (γ_ball t) ^ 2 := by ring
        _ = 3 * w (γ_ball t) ^ 2 := by rw [hsq3]
        _ = 1 + 2 * diskCubicLoop t + 4 * diskCubicLoop t ^ 2 := hw_ev
        _ = 4 * (diskCubicLoop t - diskCubicCenter) * g t := diskCubic_poly_factor _
    dsimp [f]
    rw [div_pow, hnum, Complex.sq_sqrt (g t), mul_div_cancel_right₀ _ (hg_ne t)]
    dsimp [diskCubicLoop]; ring
  exact no_continuous_periodic_sqrt f hf_cont hf_per hf_sq

/-- Weak C⋆-algebraic Smale Mean Value Conjecture fails at $n = 3$
over `DiskAlg`. -/
theorem cstarSmaleWeak_disk_false : ¬ CStarSmaleConjectureWeak DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (cstarSmaleConjectureWeak_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

/-- Sharp C⋆-algebraic Smale Mean Value Conjecture fails at $n = 3$
over `DiskAlg`. -/
theorem cstarSmaleSharp_disk_false : ¬ CStarSmaleConjectureSharp DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (cstarSmaleConjectureSharp_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

/-- Combined C⋆-algebraic Smale Mean Value Conjecture fails at $n = 3$
over `DiskAlg`. -/
theorem cstarSmale_disk_false : ¬ CStarSmaleConjecture DiskAlg 3 := by
  intro h
  rcases (cstarSmaleConjecture_def DiskAlg 3).mp h with hw | hs
  · exact cstarSmaleWeak_disk_false hw
  · exact cstarSmaleSharp_disk_false hs

/-- Pointwise-disjunction C⋆-algebraic Smale Mean Value Conjecture fails at
$n = 3$ over `DiskAlg`. -/
theorem cstarSmalePointwise_disk_false : ¬ CStarSmaleConjecturePointwise DiskAlg 3 :=
  fun h ↦ cstarSmale_disk_false (cstarSmaleConjecturePointwise_iff.mp h)

/-- Weak strong-order Smale Conjecture fails at $n = 3$
over `DiskAlg`. -/
theorem cstarStrongSmaleWeak_disk_false : ¬ CStarStrongSmaleConjectureWeak DiskAlg 3 :=
  fun h ↦ cstarSmaleWeak_disk_false (cstarStrongSmaleWeak_implies_cstarSmaleWeak h)

/-- Sharp strong-order Smale Conjecture fails at $n = 3$
over `DiskAlg`. -/
theorem cstarStrongSmaleSharp_disk_false : ¬ CStarStrongSmaleConjectureSharp DiskAlg 3 :=
  fun h ↦ cstarSmaleSharp_disk_false (cstarStrongSmaleSharp_implies_cstarSmaleSharp h)

/-- Combined strong-order Smale Conjecture fails at $n = 3$
over `DiskAlg`. -/
theorem cstarStrongSmale_disk_false : ¬ CStarStrongSmaleConjecture DiskAlg 3 :=
  fun h ↦ cstarSmale_disk_false (cstarStrongSmale_implies_cstarSmale h)

/-- Pointwise-disjunction strong-order Smale Conjecture fails at
$n = 3$ over `DiskAlg`. -/
theorem cstarStrongSmalePointwise_disk_false :
    ¬ CStarStrongSmaleConjecturePointwise DiskAlg 3 :=
  fun h ↦ cstarStrongSmale_disk_false (cstarStrongSmaleConjecturePointwise_iff.mp h)

/-- Higher Order C⋆-algebraic Smale Conjecture fails at $n = 3$
over `DiskAlg`. -/
theorem cstarHigherOrderSmale_disk_false : ¬ CStarHigherOrderSmaleConjecture DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (cstarHigherOrderSmaleConjecture_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

/-- C⋆-algebraic Dubinin–Sugawa Conjecture fails at $n = 3$ over `DiskAlg`. -/
theorem cstarDubininSugawa_disk_false : ¬ CStarDubininSugawaConjecture DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (cstarDubininSugawaConjecture_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

/-- Strong-order C⋆-algebraic Dubinin–Sugawa Conjecture fails at
$n = 3$ over `DiskAlg`. -/
theorem cstarStrongDubininSugawa_disk_false : ¬ CStarStrongDubininSugawaConjecture DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (cstarStrongDubininSugawaConjecture_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

/-- Weak Banach-algebraic Smale Mean Value Conjecture (`\label{CSMALE}`, Remark 3.4(i)) fails at
$n = 3$ over `DiskAlg`. -/
theorem banachSmaleWeak_disk_false : ¬ BanachSmaleConjectureWeak DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (banachSmaleConjectureWeak_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

/-- Sharp Banach-algebraic Smale Mean Value Conjecture (`\label{CSMALE}`, Remark 3.4(i)) fails at
$n = 3$ over `DiskAlg`. -/
theorem banachSmaleSharp_disk_false : ¬ BanachSmaleConjectureSharp DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (banachSmaleConjectureSharp_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

/-- Combined Banach-algebraic Smale Mean Value Conjecture (`\label{CSMALE}`, Remark 3.4(i)) fails
at $n = 3$ over `DiskAlg`. -/
theorem banachSmale_disk_false : ¬ BanachSmaleConjecture DiskAlg 3 := by
  intro h
  rcases (banachSmaleConjecture_def DiskAlg 3).mp h with hw | hs
  · exact banachSmaleWeak_disk_false hw
  · exact banachSmaleSharp_disk_false hs

/-- Pointwise-disjunction Banach-algebraic Smale Mean Value Conjecture
(`\label{CSMALE}`, Remark 3.4(i)) fails at $n = 3$ over `DiskAlg`. -/
theorem banachSmalePointwise_disk_false : ¬ BanachSmaleConjecturePointwise DiskAlg 3 :=
  fun h ↦ banachSmale_disk_false (banachSmaleConjecturePointwise_iff.mp h)

/-- Higher Order Banach-algebraic Smale Conjecture (`\label{HIGHERMEAN}`, Remark 3.4(i)) fails at
$n = 3$ over `DiskAlg`. -/
theorem banachHigherOrderSmale_disk_false : ¬ BanachHigherOrderSmaleConjecture DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (banachHigherOrderSmaleConjecture_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

/-- Banach-algebraic Dubinin–Sugawa Conjecture (`\label{DUALSMALE}`, Remark 3.4(i)) fails at
$n = 3$ over `DiskAlg`. -/
theorem banachDubininSugawa_disk_false : ¬ BanachDubininSugawaConjecture DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _⟩ := (banachDubininSugawaConjecture_def DiskAlg 3).mp h (by omega)
    diskCubicRoots 0 diskCubic_deriv_zero_ne
  exact diskCubic_no_crit ⟨w, hw⟩

end DiskAlgebraCubic

section DiskAlgebraDynamics

private noncomputable def diskRootShift : DiskAlg :=
  ⟨fun ζ ↦ Complex.exp (Complex.I * (Real.pi / 6)) + (1 / 2 : ℂ) * (ζ : ℂ),
    continuous_const.add (continuous_const.mul continuous_subtype_val)⟩

private lemma diskRootShift_norm_ge (ζ : Metric.closedBall (0 : ℂ) 1) :
    (1 / 2 : ℝ) ≤ ‖diskRootShift ζ‖ := by
  have hζ : ‖(ζ : ℂ)‖ ≤ 1 := by
    have h := ζ.property
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hhalf : ‖(1 / 2 : ℂ) * (ζ : ℂ)‖ ≤ 1 / 2 := by rw [norm_mul]; norm_num; linarith
  have homega : ‖Complex.exp (Complex.I * (Real.pi / 6))‖ = 1 := by rw [Complex.norm_exp]; simp
  have htri : ‖Complex.exp (Complex.I * (Real.pi / 6))‖ ≤
      ‖diskRootShift ζ‖ + ‖(1 / 2 : ℂ) * (ζ : ℂ)‖ := by
    simpa [diskRootShift, add_sub_cancel_right] using
      norm_add_le (diskRootShift ζ) (-((1 / 2 : ℂ) * (ζ : ℂ)))
  linarith

private lemma diskRootShift_ne_zero (ζ : Metric.closedBall (0 : ℂ) 1) :
    diskRootShift ζ ≠ 0 := by
  intro h0; have := diskRootShift_norm_ge ζ; rw [h0, norm_zero] at this; norm_num at this

private noncomputable def diskRootInv : DiskAlg :=
  ⟨fun ζ ↦ (diskRootShift ζ)⁻¹, diskRootShift.continuous.inv₀ diskRootShift_ne_zero⟩

/-- Normalized cubic roots $(0, b_1(\zeta), b_1(\zeta)^{-1})$ in
$C(\overline{\mathbb{D}}, \mathbb{C})$ where $b_1(\zeta) = e^{i\pi/6} + \frac{1}{2}\zeta$. -/
noncomputable def diskNormCubicRoots : Fin 3 → DiskAlg := ![0, diskRootShift, diskRootInv]

/-- The normalized cubic `diskNormCubicRoots` satisfies $P(0) = 0$. -/
theorem diskNormCubic_eval_zero : factoredPoly diskNormCubicRoots 0 = 0 := by
  simp [diskNormCubicRoots, factoredPoly_three]

/-- The normalized cubic `diskNormCubicRoots` satisfies $P'(0) = 1$. -/
theorem diskNormCubic_deriv_zero : factoredPolyDeriv diskNormCubicRoots 0 = 1 := by
  ext ζ
  simp only [diskNormCubicRoots, factoredPolyDeriv_three, ContinuousMap.mul_apply,
    ContinuousMap.one_apply, zero_sub, sub_zero, zero_mul, add_zero, neg_mul_neg,
    diskRootInv, ContinuousMap.coe_mk]
  exact mul_inv_cancel₀ (diskRootShift_ne_zero ζ)

private lemma diskNormCubic_deriv_eval (w : DiskAlg) (ζ : Metric.closedBall (0 : ℂ) 1) :
    factoredPolyDeriv diskNormCubicRoots w ζ =
      3 * w ζ ^ 2 - 2 * (diskRootShift ζ + diskRootInv ζ) * w ζ + 1 := by
  have hprod1 : diskRootShift ζ * diskRootInv ζ = 1 := mul_inv_cancel₀ (diskRootShift_ne_zero ζ)
  simp only [diskNormCubicRoots, factoredPolyDeriv_three, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.sub_apply, sub_zero]
  linear_combination hprod1

private lemma exp_I_mul_real (x : ℝ) :
    Complex.exp (Complex.I * x) = Real.cos x + Real.sin x * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma exp_neg_I_mul_real (x : ℝ) :
    Complex.exp (-Complex.I * x) = Real.cos x - Real.sin x * Complex.I := by
  rw [show -Complex.I * x = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
    exp_I_mul_real, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma cos_five_pi_div_six : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
  rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_six]
  ring

private lemma i_mul_pi_div_six :
    Complex.I * ((Real.pi : ℂ) / 6) = Complex.I * ((Real.pi / 6 : ℝ) : ℂ) := by
  push_cast; ring

private lemma neg_i_mul_pi_div_six :
    -Complex.I * ((Real.pi : ℂ) / 6) = -Complex.I * ((Real.pi / 6 : ℝ) : ℂ) := by
  push_cast; ring

private lemma i_mul_five_pi_div_six :
    Complex.I * (5 * (Real.pi : ℂ) / 6) = Complex.I * ((5 * Real.pi / 6 : ℝ) : ℂ) := by
  push_cast; ring

private lemma neg_i_mul_five_pi_div_six :
    -Complex.I * (5 * (Real.pi : ℂ) / 6) = -Complex.I * ((5 * Real.pi / 6 : ℝ) : ℂ) := by
  push_cast; ring

private lemma quartic_cyclotomic_factor {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 * ((z + z⁻¹) ^ 2 - 3) =
      (z - Complex.exp (Complex.I * (Real.pi / 6))) *
      (z - Complex.exp (-Complex.I * (Real.pi / 6))) *
      (z - Complex.exp (Complex.I * (5 * Real.pi / 6))) *
      (z - Complex.exp (-Complex.I * (5 * Real.pi / 6))) := by
  have hsum1 : Complex.exp (Complex.I * (Real.pi / 6)) +
      Complex.exp (-Complex.I * (Real.pi / 6)) = ((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [i_mul_pi_div_six, neg_i_mul_pi_div_six, exp_I_mul_real, exp_neg_I_mul_real,
      Real.cos_pi_div_six]
    push_cast; ring
  have hsum5 : Complex.exp (Complex.I * (5 * Real.pi / 6)) +
      Complex.exp (-Complex.I * (5 * Real.pi / 6)) = -((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [i_mul_five_pi_div_six, neg_i_mul_five_pi_div_six, exp_I_mul_real, exp_neg_I_mul_real,
      cos_five_pi_div_six]
    push_cast; ring
  have hprod1 : Complex.exp (Complex.I * (Real.pi / 6)) *
      Complex.exp (-Complex.I * (Real.pi / 6)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hprod5 : Complex.exp (Complex.I * (5 * Real.pi / 6)) *
      Complex.exp (-Complex.I * (5 * Real.pi / 6)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hmul_inv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hq1 : (z - Complex.exp (Complex.I * (Real.pi / 6))) *
      (z - Complex.exp (-Complex.I * (Real.pi / 6))) =
      z ^ 2 - ((Real.sqrt 3 : ℝ) : ℂ) * z + 1 := by
    calc (z - Complex.exp (Complex.I * (Real.pi / 6))) *
          (z - Complex.exp (-Complex.I * (Real.pi / 6)))
        = z ^ 2 - (Complex.exp (Complex.I * (Real.pi / 6)) +
            Complex.exp (-Complex.I * (Real.pi / 6))) * z +
          Complex.exp (Complex.I * (Real.pi / 6)) *
            Complex.exp (-Complex.I * (Real.pi / 6)) := by ring
      _ = z ^ 2 - ((Real.sqrt 3 : ℝ) : ℂ) * z + 1 := by rw [hsum1, hprod1]
  have hq5 : (z - Complex.exp (Complex.I * (5 * Real.pi / 6))) *
      (z - Complex.exp (-Complex.I * (5 * Real.pi / 6))) =
      z ^ 2 + ((Real.sqrt 3 : ℝ) : ℂ) * z + 1 := by
    calc (z - Complex.exp (Complex.I * (5 * Real.pi / 6))) *
          (z - Complex.exp (-Complex.I * (5 * Real.pi / 6)))
        = z ^ 2 - (Complex.exp (Complex.I * (5 * Real.pi / 6)) +
            Complex.exp (-Complex.I * (5 * Real.pi / 6))) * z +
          Complex.exp (Complex.I * (5 * Real.pi / 6)) *
            Complex.exp (-Complex.I * (5 * Real.pi / 6)) := by ring
      _ = z ^ 2 + ((Real.sqrt 3 : ℝ) : ℂ) * z + 1 := by rw [hsum5, hprod5]; ring
  calc z ^ 2 * ((z + z⁻¹) ^ 2 - 3)
      = (z ^ 2 + z * z⁻¹) ^ 2 - 3 * z ^ 2 := by ring
    _ = (z ^ 2 + 1) ^ 2 - ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * z ^ 2 := by rw [hmul_inv, hsq3]
    _ = (z ^ 2 - ((Real.sqrt 3 : ℝ) : ℂ) * z + 1) *
          (z ^ 2 + ((Real.sqrt 3 : ℝ) : ℂ) * z + 1) := by ring
    _ = (z - Complex.exp (Complex.I * (Real.pi / 6))) *
          (z - Complex.exp (-Complex.I * (Real.pi / 6))) *
          (z - Complex.exp (Complex.I * (5 * Real.pi / 6))) *
          (z - Complex.exp (-Complex.I * (5 * Real.pi / 6))) := by rw [← hq1, ← hq5]; ring

private lemma unitCircle_mem (t : ℝ)
    : Complex.exp (Complex.I * t) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]; simp

private lemma normCubic_f2_im_pos (t : ℝ) :
    0 < (diskRootShift ⟨Complex.exp (Complex.I * t), unitCircle_mem t⟩ -
      Complex.exp (-Complex.I * (Real.pi / 6))).im := by
  have him : (diskRootShift ⟨Complex.exp (Complex.I * t), unitCircle_mem t⟩ -
      Complex.exp (-Complex.I * (Real.pi / 6))).im = 1 + Real.sin t / 2 := by
    dsimp [diskRootShift]
    rw [i_mul_pi_div_six, neg_i_mul_pi_div_six, exp_I_mul_real, exp_I_mul_real,
      exp_neg_I_mul_real, Real.sin_pi_div_six]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
      Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.div_ofNat_re, Complex.one_re]
    ring
  linarith [Real.neg_one_le_sin t]

private lemma normCubic_re_pos_aux (t : ℝ) : 0 < Real.sqrt 3 + Real.cos t / 2 := by
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [Real.neg_one_le_cos t]

private lemma diskRootShift_re_unitCircle (t : ℝ) :
    (diskRootShift ⟨Complex.exp (Complex.I * t), unitCircle_mem t⟩).re =
      Real.sqrt 3 / 2 + Real.cos t / 2 := by
  dsimp [diskRootShift]
  rw [i_mul_pi_div_six, exp_I_mul_real, exp_I_mul_real, Real.cos_pi_div_six]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, Complex.div_ofNat_re, Complex.one_re,
    Complex.div_ofNat_im, Complex.one_im, zero_div]
  ring

private lemma exp_I_five_pi_div_six_re :
    (Complex.exp (Complex.I * (5 * Real.pi / 6))).re = -Real.sqrt 3 / 2 := by
  rw [i_mul_five_pi_div_six, exp_I_mul_real, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    cos_five_pi_div_six]
  ring

private lemma exp_neg_I_five_pi_div_six_re :
    (Complex.exp (-Complex.I * (5 * Real.pi / 6))).re = -Real.sqrt 3 / 2 := by
  rw [neg_i_mul_five_pi_div_six, exp_neg_I_mul_real, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    cos_five_pi_div_six]
  ring

private lemma normCubic_f3_re_pos (t : ℝ) :
    0 < (diskRootShift ⟨Complex.exp (Complex.I * t), unitCircle_mem t⟩ -
      Complex.exp (Complex.I * (5 * Real.pi / 6))).re := by
  rw [Complex.sub_re, diskRootShift_re_unitCircle, exp_I_five_pi_div_six_re]
  have hre : Real.sqrt 3 / 2 + Real.cos t / 2 - -Real.sqrt 3 / 2 =
      Real.sqrt 3 + Real.cos t / 2 := by ring
  rw [hre]
  exact normCubic_re_pos_aux t

private lemma normCubic_f4_re_pos (t : ℝ) :
    0 < (diskRootShift ⟨Complex.exp (Complex.I * t), unitCircle_mem t⟩ -
      Complex.exp (-Complex.I * (5 * Real.pi / 6))).re := by
  rw [Complex.sub_re, diskRootShift_re_unitCircle, exp_neg_I_five_pi_div_six_re]
  have hre : Real.sqrt 3 / 2 + Real.cos t / 2 - -Real.sqrt 3 / 2 =
      Real.sqrt 3 + Real.cos t / 2 := by ring
  rw [hre]
  exact normCubic_re_pos_aux t

/-- The normalized cubic `diskNormCubicRoots` has no critical point
$w \in C(\overline{\mathbb{D}}, \mathbb{C})$. -/
theorem diskNormCubic_no_crit :
    ¬ ∃ w : DiskAlg, factoredPolyDeriv diskNormCubicRoots w = 0 := by
  rintro ⟨w, hw⟩
  let γ_ball : ℝ → Metric.closedBall (0 : ℂ) 1 :=
    fun t ↦ ⟨Complex.exp (Complex.I * t), unitCircle_mem t⟩
  have hγ_cont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * t)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hγ_ball_cont : Continuous γ_ball := hγ_cont.subtype_mk _
  let b : ℝ → ℂ := fun t ↦ diskRootShift (γ_ball t)
  have hb_cont : Continuous b := diskRootShift.continuous.comp hγ_ball_cont
  let z2 : ℝ → ℂ := fun t ↦ b t - Complex.exp (-Complex.I * (Real.pi / 6))
  let z3 : ℝ → ℂ := fun t ↦ b t - Complex.exp (Complex.I * (5 * Real.pi / 6))
  let z4 : ℝ → ℂ := fun t ↦ b t - Complex.exp (-Complex.I * (5 * Real.pi / 6))
  have hz2_ne : ∀ t : ℝ, z2 t ≠ 0 := fun t h0 ↦ by
    have := normCubic_f2_im_pos t; change 0 < (z2 t).im at this; rw [h0] at this; simp at this
  have hz3_ne : ∀ t : ℝ, z3 t ≠ 0 := fun t h0 ↦ by
    have := normCubic_f3_re_pos t; change 0 < (z3 t).re at this; rw [h0] at this; simp at this
  have hz4_ne : ∀ t : ℝ, z4 t ≠ 0 := fun t h0 ↦ by
    have := normCubic_f4_re_pos t; change 0 < (z4 t).re at this; rw [h0] at this; simp at this
  have hsqrt_comp : ∀ (u : ℝ → ℂ), Continuous u →
      (∀ t : ℝ, 0 ≤ (u t).re ∨ (u t).im ≠ 0) →
      Continuous (fun t ↦ Complex.sqrt (u t)) := fun u hu hmem ↦
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := Complex.sqrt) (f := u)
        (Complex.continuousAt_sqrt (hmem t)) hu.continuousAt
  have hsq2_cont := hsqrt_comp z2 (hb_cont.sub continuous_const) fun t ↦
    Or.inr (ne_of_gt (normCubic_f2_im_pos t))
  have hsq3_cont := hsqrt_comp z3 (hb_cont.sub continuous_const) fun t ↦
    Or.inl (le_of_lt (normCubic_f3_re_pos t))
  have hsq4_cont := hsqrt_comp z4 (hb_cont.sub continuous_const) fun t ↦
    Or.inl (le_of_lt (normCubic_f4_re_pos t))
  let denom : ℝ → ℂ := fun t ↦ Complex.sqrt (z2 t) * Complex.sqrt (z3 t) * Complex.sqrt (z4 t)
  have hdenom_ne : ∀ t : ℝ, denom t ≠ 0 := fun t ↦
    mul_ne_zero (mul_ne_zero (fun h ↦ hz2_ne t (complex_sqrt_eq_zero h))
      (fun h ↦ hz3_ne t (complex_sqrt_eq_zero h)))
      (fun h ↦ hz4_ne t (complex_sqrt_eq_zero h))
  let u : ℝ → ℂ := fun t ↦ 3 * w (γ_ball t) - (b t + (b t)⁻¹)
  have hu_cont : Continuous u :=
    (continuous_const.mul (w.continuous.comp hγ_ball_cont)).sub
      (hb_cont.add (hb_cont.inv₀ fun t ↦ diskRootShift_ne_zero (γ_ball t)))
  let f : ℝ → ℂ := fun t ↦ ((Real.sqrt 2 : ℝ) : ℂ) * b t * u t / denom t
  have hf_cont : Continuous f :=
    ((continuous_const.mul hb_cont).mul hu_cont).div
      ((hsq2_cont.mul hsq3_cont).mul hsq4_cont) hdenom_ne
  have hγ_per : γ_ball (2 * Real.pi) = γ_ball 0 := by
    apply Subtype.ext
    have hexp : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    simp only [γ_ball, hexp, Complex.exp_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
  have hf_per : f (2 * Real.pi) = f 0 := by dsimp [f, u, denom, z2, z3, z4, b]; rw [hγ_per]
  have hf_sq : ∀ t : ℝ, f t ^ 2 = Complex.exp (Complex.I * t) := by
    intro t
    have hw_ev := DFunLike.congr_fun hw (γ_ball t)
    rw [diskNormCubic_deriv_eval] at hw_ev
    simp only [ContinuousMap.zero_apply] at hw_ev
    have hu_sq : u t ^ 2 = (b t + (b t)⁻¹) ^ 2 - 3 := by
      have hinv : diskRootInv (γ_ball t) = (b t)⁻¹ := rfl
      rw [hinv] at hw_ev; dsimp [u]; linear_combination 3 * hw_ev
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hfac := quartic_cyclotomic_factor (diskRootShift_ne_zero (γ_ball t))
    change (b t) ^ 2 * ((b t + (b t)⁻¹) ^ 2 - 3) =
      (b t - Complex.exp (Complex.I * (Real.pi / 6))) * z2 t * z3 t * z4 t at hfac
    have hnum : (((Real.sqrt 2 : ℝ) : ℂ) * b t * u t) ^ 2 =
        2 * (b t - Complex.exp (Complex.I * (Real.pi / 6))) * (z2 t * z3 t * z4 t) := by
      calc (((Real.sqrt 2 : ℝ) : ℂ) * b t * u t) ^ 2
          = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (b t ^ 2 * u t ^ 2) := by ring
        _ = 2 * (b t ^ 2 * ((b t + (b t)⁻¹) ^ 2 - 3)) := by rw [hsq2, hu_sq]
        _ = 2 * (b t - Complex.exp (Complex.I * (Real.pi / 6))) * (z2 t * z3 t * z4 t) := by
            rw [hfac]; ring
    have hden_sq : denom t ^ 2 = z2 t * z3 t * z4 t := by
      dsimp [denom]
      rw [mul_pow, mul_pow, Complex.sq_sqrt (z2 t), Complex.sq_sqrt (z3 t), Complex.sq_sqrt (z4 t)]
    dsimp [f]
    rw [div_pow, hnum, hden_sq,
      mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero (hz2_ne t) (hz3_ne t)) (hz4_ne t))]
    have hb_sub : b t - Complex.exp (Complex.I * (Real.pi / 6)) =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * t) := by simp [b, diskRootShift, γ_ball]
    rw [hb_sub]; ring
  exact no_continuous_periodic_sqrt f hf_cont hf_per hf_sq

/-- The C⋆-algebraic Miles–Leighton–Pilgrim Dynamics Conjecture fails at
degree $n = 3$ over $C(\overline{\mathbb{D}}, \mathbb{C})$. -/
theorem cstarMilesLeightonPilgrim_disk_false :
    ¬ CStarMilesLeightonPilgrimConjecture DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _, _⟩ := (cstarMilesLeightonPilgrimConjecture_def DiskAlg 3).mp h (by omega)
    diskNormCubicRoots diskNormCubic_eval_zero diskNormCubic_deriv_zero
  exact diskNormCubic_no_crit ⟨w, hw⟩

/-- The Banach-algebraic Miles–Leighton–Pilgrim Dynamics Conjecture (`\label{DYNAMIC}`,
Remark 3.4(i)) fails at degree $n = 3$ over $C(\overline{\mathbb{D}}, \mathbb{C})$. -/
theorem banachMilesLeightonPilgrim_disk_false :
    ¬ BanachMilesLeightonPilgrimConjecture DiskAlg 3 := by
  intro h
  obtain ⟨w, hw, _, _⟩ := (banachMilesLeightonPilgrimConjecture_def DiskAlg 3).mp h (by omega)
    diskNormCubicRoots diskNormCubic_eval_zero diskNormCubic_deriv_zero
  exact diskNormCubic_no_crit ⟨w, hw⟩

end DiskAlgebraDynamics

section DualNumbersBanach

private lemma dualNumber_two_fst : (2 : DualNumber ℂ).fst = 2 := by
  simpa using TrivSqZeroExt.fst_natCast (R := ℂ) (M := ℂ) 2

private lemma dualNumber_two_snd : (2 : DualNumber ℂ).snd = 0 := by
  simpa using TrivSqZeroExt.snd_natCast (R := ℂ) (M := ℂ) 2

/-- The Banach-algebraic Dubinin–Sugawa Dual Mean Value Conjecture (`\label{DUALSMALE}`,
Remark 3.4(i)) fails at degree $n = 2$ over the complex dual numbers `DualNumber ℂ`. -/
theorem banachDubininSugawa_degTwo_dualNumbers_false :
    ¬ BanachDubininSugawaConjecture (DualNumber ℂ) 2 := by
  intro h
  let eps : DualNumber ℂ := DualNumber.eps
  let a : Fin 2 → DualNumber ℂ := ![0, 0]
  have hderiv_eps : factoredPolyDeriv a eps = (2 : DualNumber ℂ) * eps := by
    dsimp [a]
    rw [factoredPolyDeriv_two]
    ring
  have hderiv_ne : factoredPolyDeriv a eps ≠ 0 := by
    rw [hderiv_eps]
    intro h0
    have hsnd := congrArg TrivSqZeroExt.snd h0
    rw [DualNumber.snd_mul, dualNumber_two_fst, DualNumber.snd_eps,
      dualNumber_two_snd, TrivSqZeroExt.snd_zero, mul_one, zero_mul, add_zero] at hsnd
    norm_num at hsnd
  obtain ⟨w, hw, hle⟩ := (banachDubininSugawaConjecture_def (DualNumber ℂ) 2).mp h (by omega)
    a eps hderiv_ne
  have hw0 : w = 0 := by
    dsimp [a] at hw
    rw [factoredPolyDeriv_two] at hw
    have hw2 : (2 : DualNumber ℂ) * w = 0 := by linear_combination hw
    apply TrivSqZeroExt.ext
    · have hfst := congrArg TrivSqZeroExt.fst hw2
      rw [TrivSqZeroExt.fst_mul, dualNumber_two_fst, TrivSqZeroExt.fst_zero] at hfst
      exact (mul_eq_zero.mp hfst).resolve_left (by norm_num)
    · have hsnd := congrArg TrivSqZeroExt.snd hw2
      rw [DualNumber.snd_mul, dualNumber_two_fst, dualNumber_two_snd,
        TrivSqZeroExt.snd_zero, zero_mul, add_zero] at hsnd
      exact (mul_eq_zero.mp hsnd).resolve_left (by norm_num)
  subst hw0
  have hp_eps : factoredPoly a eps = 0 := by
    dsimp [a, eps]
    rw [factoredPoly_two, sub_zero, DualNumber.eps_mul_eps]
  have hp_zero : factoredPoly a 0 = 0 := by
    dsimp [a]; rw [factoredPoly_two]; simp
  have hnorm_deriv : ‖factoredPolyDeriv a eps‖ = 2 := by
    rw [hderiv_eps, TrivSqZeroExt.norm_def, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero,
      norm_zero, zero_add, DualNumber.snd_mul, dualNumber_two_fst, DualNumber.snd_eps,
      dualNumber_two_snd, mul_one, zero_mul, add_zero]
    norm_num
  rw [hp_eps, hp_zero, hnorm_deriv] at hle
  norm_num at hle

end DualNumbersBanach

section NonCommutativeMatrix

open scoped Matrix.Norms.L2Operator

/-- Monic factored polynomial $P(z) = \prod_{i=0}^{n-1} (z - a_i)$ over an arbitrary (possibly
non-commutative) unital ring `A`. -/
def noncommFactoredPoly {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (z : A) : A :=
  (List.ofFn fun i : Fin n ↦ z - a i).prod

/-- Formal derivative $P'(z) = \sum_{j=0}^{n-1} \prod_{i \ne j} (z - a_i)$ of a factored
polynomial over an arbitrary (possibly non-commutative) unital ring `A`. -/
def noncommFactoredPolyDeriv {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (z : A) : A :=
  ∑ j : Fin n, ((List.ofFn fun i : Fin n ↦ z - a i).eraseIdx j).prod

/-- Over a commutative ring `A`, `noncommFactoredPoly` agrees with `factoredPoly`. -/
@[simp]
theorem noncommFactoredPoly_eq_factoredPoly {A : Type*} [CommRing A] {n : ℕ}
    (a : Fin n → A) (z : A) :
    noncommFactoredPoly a z = factoredPoly a z := by
  rw [noncommFactoredPoly, factoredPoly_def, List.prod_ofFn]

/-- Over a commutative ring `A`, `noncommFactoredPolyDeriv` agrees with `factoredPolyDeriv`. -/
@[simp]
theorem noncommFactoredPolyDeriv_eq_factoredPolyDeriv {A : Type*} [CommRing A] {n : ℕ}
    (a : Fin n → A) (z : A) :
    noncommFactoredPolyDeriv a z = factoredPolyDeriv a z := by
  rw [noncommFactoredPolyDeriv, factoredPolyDeriv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlen : (j : ℕ) < (List.finRange n).length := by simp
  have hget : (List.finRange n)[(j : ℕ)] = j := by simp
  have herase : (List.finRange n).eraseIdx j = (List.finRange n).erase j := by
    conv_rhs => rw [← hget]
    exact ((List.nodup_finRange n).erase_getElem j hlen).symm
  rw [List.ofFn_eq_map, List.eraseIdx_map, herase, Finset.prod_eq_multiset_prod,
    Finset.erase_val, Fin.univ_def, Multiset.coe_erase, Multiset.map_coe, Multiset.prod_coe]

@[simp]
theorem noncommFactoredPoly_two {A : Type*} [Ring A] (a b z : A) :
    noncommFactoredPoly ![a, b] z = (z - a) * (z - b) := by
  simp [noncommFactoredPoly]

@[simp]
theorem noncommFactoredPolyDeriv_two {A : Type*} [Ring A] (a b z : A) :
    noncommFactoredPolyDeriv ![a, b] z = 2 * z - (a + b) := by
  simp only [noncommFactoredPolyDeriv, Fin.sum_univ_two, List.ofFn_succ, Fin.isValue,
    Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, List.ofFn_zero,
    Fin.val_zero, List.eraseIdx_cons_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.val_one, List.eraseIdx_cons_succ]
  rw [two_mul, sub_add_sub_comm, add_comm b a]

private lemma l2OpNorm_swapMatrix :
    ‖(!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
  have hU_star : star U = U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  have hU_sq : U * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_sq : ‖U‖ ^ 2 = 1 := by
    calc ‖U‖ ^ 2 = ‖U‖ * ‖U‖ := sq ‖U‖
      _ = ‖star U * U‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖U * U‖ := by rw [hU_star]
      _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by rw [hU_sq]
      _ = 1 := norm_one
  nlinarith [norm_nonneg U]

private lemma l2OpNorm_diagThreeQuarters :
    ‖(!![(3 / 4 : ℂ), 0; 0, -1 / 4] : Matrix (Fin 2) (Fin 2) ℂ)‖ = 3 / 4 := by
  have hdiag : (!![(3 / 4 : ℂ), 0; 0, -1 / 4] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![3 / 4, -1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  norm_num [Fin.univ_succ]

/-- Over the non-commutative C⋆-algebra $M_2(\mathbb{C})$ (with the operator $2$-norm), for
$a_0 = -E_{01}$, $a_1 = -E_{10}$, $z = 0$, and unique critical point $c = \frac{1}{2}(a_0 + a_1)$,
we have $P'(c) = 0$, $P'(z) \ne 0$, $c$ is the unique critical point of $P$, and every critical
point $w$ satisfies $\|P(z) - P(w)\| / \|z - w\| = \frac{3}{2} > 1 = \|P'(z)\|$, showing that
commutativity in Theorem 2.4 is essential. -/
theorem noncomm_matrix_degTwo_smale_fails :
    let a₀ : Matrix (Fin 2) (Fin 2) ℂ := -Matrix.single 0 1 (1 : ℂ)
    let a₁ : Matrix (Fin 2) (Fin 2) ℂ := -Matrix.single 1 0 (1 : ℂ)
    let z : Matrix (Fin 2) (Fin 2) ℂ := 0
    let c : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • (a₀ + a₁)
    noncommFactoredPolyDeriv ![a₀, a₁] c = 0 ∧
      noncommFactoredPolyDeriv ![a₀, a₁] z ≠ 0 ∧
      ‖noncommFactoredPolyDeriv ![a₀, a₁] z‖ <
        ‖noncommFactoredPoly ![a₀, a₁] z - noncommFactoredPoly ![a₀, a₁] c‖ / ‖z - c‖ ∧
      (∀ w : Matrix (Fin 2) (Fin 2) ℂ, noncommFactoredPolyDeriv ![a₀, a₁] w = 0 → w = c) ∧
      (∀ w : Matrix (Fin 2) (Fin 2) ℂ, noncommFactoredPolyDeriv ![a₀, a₁] w = 0 →
        ‖noncommFactoredPolyDeriv ![a₀, a₁] z‖ <
          ‖noncommFactoredPoly ![a₀, a₁] z - noncommFactoredPoly ![a₀, a₁] w‖ / ‖z - w‖) := by
  intro a₀ a₁ z c
  have hc_deriv : noncommFactoredPolyDeriv ![a₀, a₁] c = 0 := by
    rw [noncommFactoredPolyDeriv_two, two_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [c, a₀, a₁] <;> norm_num
  have hz_deriv_eq : noncommFactoredPolyDeriv ![a₀, a₁] z = !![(0 : ℂ), 1; 1, 0] := by
    rw [noncommFactoredPolyDeriv_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [z, a₀, a₁]
  have hz_deriv_ne : noncommFactoredPolyDeriv ![a₀, a₁] z ≠ 0 := by
    rw [hz_deriv_eq]; intro h0; have := congrFun (congrFun h0 0) 1; simp at this
  have hdiff_eq :
      noncommFactoredPoly ![a₀, a₁] z - noncommFactoredPoly ![a₀, a₁] c =
        !![(3 / 4 : ℂ), 0; 0, -1 / 4] := by
    rw [noncommFactoredPoly_two, noncommFactoredPoly_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [z, c, a₀, a₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hzc_eq : z - c = (1 / 2 : ℂ) • (!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [z, c, a₀, a₁]
  have hnorm_deriv : ‖noncommFactoredPolyDeriv ![a₀, a₁] z‖ = 1 := by
    rw [hz_deriv_eq, l2OpNorm_swapMatrix]
  have hnorm_diff :
      ‖noncommFactoredPoly ![a₀, a₁] z - noncommFactoredPoly ![a₀, a₁] c‖ = 3 / 4 := by
    rw [hdiff_eq, l2OpNorm_diagThreeQuarters]
  have hnorm_zc : ‖z - c‖ = 1 / 2 := by
    rw [hzc_eq, norm_smul, l2OpNorm_swapMatrix, mul_one,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hfail_c : ‖noncommFactoredPolyDeriv ![a₀, a₁] z‖ <
      ‖noncommFactoredPoly ![a₀, a₁] z - noncommFactoredPoly ![a₀, a₁] c‖ / ‖z - c‖ := by
    rw [hnorm_deriv, hnorm_diff, hnorm_zc]
    norm_num
  have hw_uniq : ∀ w : Matrix (Fin 2) (Fin 2) ℂ, noncommFactoredPolyDeriv ![a₀, a₁] w = 0 →
      w = c := by
    intro w hw
    rw [noncommFactoredPolyDeriv_two, two_mul] at hw
    ext i j
    have hij := congrFun (congrFun hw i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, c,
      smul_eq_mul] at hij ⊢
    linear_combination (1 / 2 : ℂ) * hij
  exact ⟨hc_deriv, hz_deriv_ne, hfail_c, hw_uniq, fun w hw ↦ hw_uniq w hw ▸ hfail_c⟩

/-- Refutation of the literal omission of commutativity in Theorem 2.4 (`\label{CH}`,
`SMALE.tex:264`): over the non-commutative unital C⋆-algebra $M_2(\mathbb{C})$, there exist
roots `a : Fin 2 → M₂(ℂ)` and a non-critical point `z` such that every critical point `w` of
`noncommFactoredPoly a` violates `‖P(z) - P(w)‖ / ‖z - w‖ ≤ ‖P'(z)‖`. -/
theorem theorem_2_4_noncomm_literal_false :
    ¬ ∀ (A : Type) [CStarAlgebra A] (a : Fin 2 → A) (z : A),
      noncommFactoredPolyDeriv a z ≠ 0 →
      ∃ w : A, noncommFactoredPolyDeriv a w = 0 ∧
        ‖noncommFactoredPoly a z - noncommFactoredPoly a w‖ / ‖z - w‖ ≤
          ‖noncommFactoredPolyDeriv a z‖ := by
  intro h
  let a₀ : Matrix (Fin 2) (Fin 2) ℂ := -Matrix.single 0 1 (1 : ℂ)
  let a₁ : Matrix (Fin 2) (Fin 2) ℂ := -Matrix.single 1 0 (1 : ℂ)
  let z : Matrix (Fin 2) (Fin 2) ℂ := 0
  obtain ⟨_, hz_deriv_ne, _, _, hfail⟩ := noncomm_matrix_degTwo_smale_fails
  obtain ⟨w, hw, hle⟩ := h (Matrix (Fin 2) (Fin 2) ℂ) ![a₀, a₁] z hz_deriv_ne
  exact (not_le_of_gt (hfail w hw)) hle

end NonCommutativeMatrix

end Papers.arxiv_2206_08154
