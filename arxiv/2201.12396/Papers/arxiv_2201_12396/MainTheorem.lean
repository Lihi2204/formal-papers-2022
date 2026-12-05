module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, "Tubular Surfaces Whose
   Gauss Map N Satisfies $\Delta^{II}N = \Lambda N$", arXiv:2201.12396 (v1),
   https://arxiv.org/abs/2201.12396. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import Papers.arxiv_2201_12396.AnchorRing
public import Papers.arxiv_2201_12396.TubeGeometry

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Classification of Tubular Surfaces in $\mathbb{E}^3$ with Coordinate Finite $II$-Type Gauss Map

This module proves the main classification results of Al-Zoubi (`arXiv:2201.12396v1`):
no anchor ring and no regular tubular surface around a unit-speed positive-curvature space curve
in $\mathbb{E}^3$ has a Gauss map of coordinate finite type with respect to the second fundamental
form ($\Delta^{II}\mathbf{N} = A\mathbf{N}$ for a constant $3 \times 3$ matrix $A$).

## Main declarations

- `Papers.arxiv_2201_12396.trigPoly_coeffs_eq_zero_of_eq_zero_on_Ioo`: linear independence of
  $1$ and $\sin\phi$ over $\mathbb{R}[\cos\phi]$ on any nonempty open interval $(a, b)$.
- `not_hasCoordFiniteSecondFundGaussMap_anchorRingParam`: **Corollary 1**, proving that every
  anchor ring `anchorRingParam R r` ($0 < r < R$) is of
  coordinate infinite $II$-type Gauss map.
- `Papers.arxiv_2201_12396.tubeBeta_eq_zero_of_hasCoordFiniteSecondFundGaussMap`: Case II
  reduction, proving that $\Delta^{II}\mathbf{N} = A\mathbf{N}$ forces
  $\beta = \kappa'\cos\phi + \kappa\tau\sin\phi \equiv 0$ (hence $\kappa' = 0$ and $\tau = 0$).
- `Papers.arxiv_2201_12396.not_hasCoordFiniteSecondFundGaussMap_tubeParam`: **Main Theorem**
  (Section 3, lines 417--419), proving that every regular tubular surface around a unit-speed
  positive-curvature curve in $\mathbb{E}^3$ is of coordinate infinite $II$-type Gauss map.
- `Papers.arxiv_2201_12396.exists_admissible_twisted_tube`: non-vacuity witness on a genuine
  non-planar circular helix (`InnerProductGeometry.circularHelix (3/5) (4/5)`).
- `Papers.arxiv_2201_12396.eq20_counterexample_circularHelix`: compiling counterexample on
  `circularHelix (3/5) (4/5)` disproving intermediate equation  (line 400).

## Source correspondence

Corresponds to Section 3 (`Tubes in \mathbb{E}^3`, lines 363--419) of
`main.tex` (`arXiv:2201.12396v1`):
- Equations-- and **Corollary 1** (, lines
  376--393): `not_hasCoordFiniteSecondFundGaussMap_anchorRingParam`.
- Case II polynomial reduction (, , lines 395--416):
  `trigPoly_coeffs_eq_zero_of_eq_zero_on_Ioo`,
  `tubeBeta_eq_zero_of_hasCoordFiniteSecondFundGaussMap`.
- **Main Theorem** (lines 417--419): `not_hasCoordFiniteSecondFundGaussMap_tubeParam`.

## Formalization Notes

In Case II (lines 395--410 of `main.tex`), the author treats
$\delta = 1 - r\kappa\cos\phi$ and $\beta = \kappa'\cos\phi + \kappa\tau\sin\phi$ in as if their
coefficients were independent of $\phi$, falsely concluding that $\kappa\delta(1 + (1 -
4\delta)\cos^2\phi) h_i = 0$ holds identically.
`eq20_counterexample_circularHelix` exhibits an explicit non-planar unit-speed curve where the
left-hand side of evaluates to $-9/40 \neq 0$. Our proof of
`tubeBeta_eq_zero_of_hasCoordFiniteSecondFundGaussMap` and
`not_hasCoordFiniteSecondFundGaussMap_tubeParam` avoids by taking inner products
with the Frenet frame $\{\mathbf{t}, \mathbf{h}, \mathbf{b}\}$ and expanding all $\cos\phi$ and
$\sin\phi$ factors explicitly via `trigPoly_coeffs_eq_zero_of_eq_zero_on_Ioo`.
-/

public section

open InnerProductGeometry ParametricSurface Set WithLp
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2201_12396

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Trigonometric polynomial uniqueness on open intervals -/

private lemma exists_subinterval_sin_ne_zero_of_sin_ne_zero {a b ϕ₀ : ℝ}
    (hϕ₀ : ϕ₀ ∈ Ioo a b) (hsin₀ : Real.sin ϕ₀ ≠ 0) :
    ∃ a' b', a' < b' ∧ Ioo a' b' ⊆ Ioo a b ∧ ∀ ϕ ∈ Ioo a' b', Real.sin ϕ ≠ 0 := by
  have hopen : IsOpen {ϕ : ℝ | Real.sin ϕ ≠ 0} :=
    Real.continuous_sin.isOpen_preimage _ isOpen_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hsin₀)
  refine ⟨max a (ϕ₀ - δ / 2), min b (ϕ₀ + δ / 2), ?_, ?_, ?_⟩
  · refine lt_min ?_ ?_
    · exact max_lt (lt_trans hϕ₀.1 hϕ₀.2) (by linarith [hϕ₀.2])
    · exact max_lt (by linarith [hϕ₀.1]) (by linarith)
  · intro ϕ hϕ
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hϕ.1, lt_of_lt_of_le hϕ.2 (min_le_left _ _)⟩
  · intro ϕ hϕ
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlo : ϕ₀ - δ / 2 < ϕ := lt_of_le_of_lt (le_max_right _ _) hϕ.1
    have hhi : ϕ < ϕ₀ + δ / 2 := lt_of_lt_of_le hϕ.2 (min_le_right _ _)
    constructor <;> linarith

private lemma exists_subinterval_sin_ne_zero {a b : ℝ} (hab : a < b) :
    ∃ a' b', a' < b' ∧ Ioo a' b' ⊆ Ioo a b ∧ ∀ ϕ ∈ Ioo a' b', Real.sin ϕ ≠ 0 := by
  set ϕ₀ := (a + b) / 2
  have hϕ₀ : ϕ₀ ∈ Ioo a b := ⟨by simp only [ϕ₀]; linarith, by simp only [ϕ₀]; linarith⟩
  by_cases hsin₀ : Real.sin ϕ₀ ≠ 0
  · exact exists_subinterval_sin_ne_zero_of_sin_ne_zero hϕ₀ hsin₀
  · rw [ne_eq, not_not] at hsin₀
    have hcos₀ : Real.cos ϕ₀ ≠ 0 := by
      intro hc
      have h1 := Real.sin_sq_add_cos_sq ϕ₀
      rw [hsin₀, hc] at h1
      norm_num at h1
    have hopen : IsOpen {ϕ : ℝ | Real.cos ϕ ≠ 0} :=
      Real.continuous_cos.isOpen_preimage _ isOpen_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hcos₀)
    set η := min (δ / 2) ((b - ϕ₀) / 2)
    have hη : 0 < η := lt_min (by linarith) (by linarith [hϕ₀.2])
    set ϕ₁ := ϕ₀ + η
    have hϕ₁ : ϕ₁ ∈ Ioo a b := ⟨by linarith [hϕ₀.1], by
      have : η ≤ (b - ϕ₀) / 2 := min_le_right _ _
      linarith [hϕ₀.2]⟩
    have hsin₁ : Real.sin ϕ₁ ≠ 0 := by
      intro hsin₁
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero (by linarith : ϕ₀ < ϕ₁)
        Real.continuous_sin.continuousOn (hsin₀.trans hsin₁.symm)
      rw [Real.deriv_sin] at hderiv
      exact hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hηδ : η ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hc.1, hc.2]) hderiv
    exact exists_subinterval_sin_ne_zero_of_sin_ne_zero hϕ₁ hsin₁

private lemma cos_injOn_of_sin_ne_zero {a' b' : ℝ}
    (hsin : ∀ ϕ ∈ Ioo a' b', Real.sin ϕ ≠ 0) :
    Set.InjOn Real.cos (Ioo a' b') := by
  intro ϕ₁ hϕ₁ ϕ₂ hϕ₂ hcos
  rcases lt_trichotomy ϕ₁ ϕ₂ with hlt | heq | hgt
  · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hlt Real.continuous_cos.continuousOn hcos
    rw [Real.deriv_cos] at hderiv
    exact False.elim (hsin c ⟨lt_trans hϕ₁.1 hc.1, lt_trans hc.2 hϕ₂.2⟩ (neg_eq_zero.mp hderiv))
  · exact heq
  · obtain ⟨c, hc, hderiv⟩ :=
      exists_deriv_eq_zero hgt Real.continuous_cos.continuousOn hcos.symm
    rw [Real.deriv_cos] at hderiv
    exact False.elim (hsin c ⟨lt_trans hϕ₂.1 hc.1, lt_trans hc.2 hϕ₁.2⟩ (neg_eq_zero.mp hderiv))

/-- If $Q_1(\cos\phi) + Q_2(\cos\phi)\sin\phi = 0$ for all $\phi \in (a, b)$ with $a < b$, then
both polynomials $Q_1, Q_2 \in \mathbb{R}[X]$ vanish identically. -/
theorem trigPoly_coeffs_eq_zero_of_eq_zero_on_Ioo {Q₁ Q₂ : Polynomial ℝ} {a b : ℝ}
    (hab : a < b)
    (h : ∀ ϕ ∈ Ioo a b,
      Polynomial.eval (Real.cos ϕ) Q₁ + Polynomial.eval (Real.cos ϕ) Q₂ * Real.sin ϕ = 0) :
    Q₁ = 0 ∧ Q₂ = 0 := by
  obtain ⟨a', b', ha'b', hsub, hsin⟩ := exists_subinterval_sin_ne_zero hab
  set P : Polynomial ℝ := Polynomial.C 1 - Polynomial.X ^ 2
  set R : Polynomial ℝ := Q₁ ^ 2 - P * Q₂ ^ 2
  have hP_fac : P = (Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C (1 : ℝ))) *
      (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    simp only [P, map_neg, map_one]
    ring
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval 0) h0
    simp [P] at h1
  have hR_root : ∀ ϕ ∈ Ioo a' b', R.IsRoot (Real.cos ϕ) := by
    intro ϕ hϕ
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_pow]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hev := h ϕ (hsub hϕ)
    have hq1 : Polynomial.eval (Real.cos ϕ) Q₁ =
        -(Polynomial.eval (Real.cos ϕ) Q₂ * Real.sin ϕ) := eq_neg_of_add_eq_zero_left hev
    rw [hq1]
    have htrig := Real.sin_sq_add_cos_sq ϕ
    linear_combination (Polynomial.eval (Real.cos ϕ) Q₂) ^ 2 * htrig
  have hinf : Set.Infinite {x : ℝ | R.IsRoot x} := by
    refine ((Set.Ioo_infinite ha'b').image (cos_injOn_of_sin_ne_zero hsin)).mono ?_
    rintro _ ⟨ϕ, hϕ, rfl⟩
    exact hR_root ϕ hϕ
  have hR0 : R = 0 := Polynomial.eq_zero_of_infinite_isRoot R hinf
  have hsq : Q₁ ^ 2 = P * Q₂ ^ 2 := sub_eq_zero.mp hR0
  have hQ₂0 : Q₂ = 0 := by
    by_contra hQ₂_ne
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro hQ₁0
      rw [hQ₁0, zero_pow (by norm_num)] at hsq
      exact mul_ne_zero hP_ne (pow_ne_zero 2 hQ₂_ne) hsq.symm
    have hmult_lhs : R.rootMultiplicity 1 = 0 := by simp [hR0]
    have hm_lhs : (Q₁ ^ 2).rootMultiplicity 1 = 2 * Q₁.rootMultiplicity 1 := by
      rw [sq, Polynomial.rootMultiplicity_mul (mul_self_ne_zero.mpr hQ₁_ne)]
      ring
    have hm_rhs : (P * Q₂ ^ 2).rootMultiplicity 1 =
        P.rootMultiplicity 1 + 2 * Q₂.rootMultiplicity 1 := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hP_ne (pow_ne_zero 2 hQ₂_ne)),
        sq, Polynomial.rootMultiplicity_mul (mul_self_ne_zero.mpr hQ₂_ne)]
      ring
    have hmP : P.rootMultiplicity 1 = 1 := by
      have hmP_eq : P.rootMultiplicity 1 =
          ((Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C (1 : ℝ))) *
            (Polynomial.X - Polynomial.C (-1 : ℝ))).rootMultiplicity 1 :=
        congrArg (Polynomial.rootMultiplicity 1) hP_fac
      have hfac_ne : (Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C (1 : ℝ))) *
          (Polynomial.X - Polynomial.C (-1 : ℝ)) ≠ 0 := by
        rw [← hP_fac]; exact hP_ne
      rw [hmP_eq, Polynomial.rootMultiplicity_mul hfac_ne]
      have h1 : (Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C (1 : ℝ))).rootMultiplicity 1 =
          1 := by
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num))
          (Polynomial.X_sub_C_ne_zero 1)), Polynomial.rootMultiplicity_X_sub_C_self]
        have hc : (Polynomial.C (-1 : ℝ)).rootMultiplicity 1 = 0 := by
          apply Polynomial.rootMultiplicity_eq_zero
          rw [Polynomial.IsRoot, Polynomial.eval_C]
          norm_num
        rw [hc, zero_add]
      have h2 : (Polynomial.X - Polynomial.C (-1 : ℝ)).rootMultiplicity 1 = 0 := by
        apply Polynomial.rootMultiplicity_eq_zero
        rw [Polynomial.IsRoot]
        simp
      rw [h1, h2]
    have heq := congrArg (Polynomial.rootMultiplicity 1) hsq
    rw [hm_lhs, hm_rhs, hmP] at heq
    omega
  have hQ₁0 : Q₁ = 0 := by
    rw [hQ₂0, zero_pow (by norm_num), mul_zero] at hsq
    exact mul_self_eq_zero.mp (by rwa [← sq])
  exact ⟨hQ₁0, hQ₂0⟩

/-! ### Corollary 1: Anchor rings have coordinate infinite $II$-type Gauss map -/

/-- **Corollary 1** (, Section 3, lines 391--393): every anchor ring
`anchorRingParam R r` ($0 < r < R$) is of coordinate infinite-type Gauss map with respect to the
second fundamental form on any nonempty open subset $W \subseteq \mathbb{R}^2$ where
$\cos\phi \neq 0$. -/
theorem not_hasCoordFiniteSecondFundGaussMap_anchorRingParam {R r : ℝ}
    (hr : 0 < r) (hR : r < R) {W : Set ℝ²} (hWopen : IsOpen W) (hWne : W.Nonempty)
    (hWcos : ∀ p ∈ W, Real.cos (p 1) ≠ 0) :
    ¬ HasCoordFiniteSecondFundGaussMap (anchorRingParam R r) W := by
  rw [hasCoordFiniteSecondFundGaussMap_iff]
  rintro ⟨A, hA⟩
  obtain ⟨p₀, hp₀⟩ := hWne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hp₀)
  have hmem : ∀ u ϕ : ℝ, |u - p₀ 0| < ε / 2 → |ϕ - p₀ 1| < ε / 2 →
      (toLp 2 ![u, ϕ] : ℝ²) ∈ W := by
    intro u ϕ hu hϕ
    apply hball
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hε2 : |ε / 2| = ε / 2 := abs_of_pos (by linarith)
    have hsq1 : |u - p₀ 0| ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_abs, hε2]; exact hu)
    have hsq2 : |ϕ - p₀ 1| ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_abs, hε2]; exact hϕ)
    have hsum : |u - p₀ 0| ^ 2 + |ϕ - p₀ 1| ^ 2 < ε ^ 2 := by nlinarith
    calc Real.sqrt (|u - p₀ 0| ^ 2 + |ϕ - p₀ 1| ^ 2)
        < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
      _ = ε := Real.sqrt_sq hε.le
  have hrow2 : ∀ u ϕ : ℝ, |u - p₀ 0| < ε / 2 → |ϕ - p₀ 1| < ε / 2 →
      -(((4 * (R + r * Real.cos ϕ) - R) * Real.sin ϕ) / (2 * r * (R + r * Real.cos ϕ))) =
        A 2 0 * (Real.cos u * Real.cos ϕ) + A 2 1 * (Real.sin u * Real.cos ϕ) +
          A 2 2 * Real.sin ϕ := by
    intro u ϕ hu hϕ
    set q : ℝ² := toLp 2 ![u, ϕ]
    have hqW : q ∈ W := hmem u ϕ hu hϕ
    have hcosq : Real.cos (q 1) ≠ 0 := hWcos q hqW
    have h2 := congrArg (fun v : ℝ³ ↦ ofLp v 2) (hA q hqW)
    rw [beltramiSecondParamVec_unitNormal_anchorRingParam_two hr hR hcosq,
      unitNormal_anchorRingParam hr hR q] at h2
    simp only [q, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at h2
    linarith
  have hu0 : |p₀ 0 - p₀ 0| < ε / 2 := by simp [hε]
  set δu := min (ε / 4) 1
  have hδu : 0 < δu := lt_min (by linarith) zero_lt_one
  have hu1 : |(p₀ 0 + δu) - p₀ 0| < ε / 2 := by
    rw [add_sub_cancel_left, abs_of_pos hδu]
    have : δu ≤ ε / 4 := min_le_left _ _
    linarith
  have hsimpl : ∀ ϕ ∈ Ioo (p₀ 1 - ε / 2) (p₀ 1 + ε / 2),
      ((3 * R + 2 * r * R * A 2 2) + r * (4 + 2 * r * A 2 2) * Real.cos ϕ) * Real.sin ϕ = 0 := by
    intro ϕ hϕ
    have hϕabs : |ϕ - p₀ 1| < ε / 2 := abs_lt.mpr ⟨by linarith [hϕ.1], by linarith [hϕ.2]⟩
    have e0 := hrow2 (p₀ 0) ϕ hu0 hϕabs
    have hΞ : 0 < R + r * Real.cos ϕ := by nlinarith [Real.neg_one_le_cos ϕ]
    have hden : 2 * r * (R + r * Real.cos ϕ) ≠ 0 := mul_ne_zero (by positivity) hΞ.ne'
    have e0' : (-((4 * (R + r * Real.cos ϕ) - R) * Real.sin ϕ)) / (2 * r * (R + r * Real.cos ϕ)) =
        A 2 0 * (Real.cos (p₀ 0) * Real.cos ϕ) + A 2 1 * (Real.sin (p₀ 0) * Real.cos ϕ) +
          A 2 2 * Real.sin ϕ := by
      rw [neg_div]; exact e0
    have hcleared : -((4 * (R + r * Real.cos ϕ) - R) * Real.sin ϕ) =
        2 * r * (R + r * Real.cos ϕ) *
          (A 2 0 * (Real.cos (p₀ 0) * Real.cos ϕ) + A 2 1 * (Real.sin (p₀ 0) * Real.cos ϕ) +
            A 2 2 * Real.sin ϕ) := by
      have hdiv := (div_eq_iff hden).mp e0'
      linear_combination hdiv
    set C₀ := A 2 0 * Real.cos (p₀ 0) + A 2 1 * Real.sin (p₀ 0)
    have hC₀ : C₀ = 0 := by
      have hϕ0 : |p₀ 1 - p₀ 1| < ε / 2 := by simp [hε]
      have hcos0 : Real.cos (p₀ 1) ≠ 0 := hWcos p₀ hp₀
      have e_at := hrow2 (p₀ 0) (p₀ 1) hu0 hϕ0
      set δu' := min (ε / 8) (1 / 2 : ℝ)
      have hδu' : 0 < δu' := lt_min (by linarith) (by norm_num)
      have hu2 : |(p₀ 0 + 2 * δu') - p₀ 0| < ε / 2 := by
        rw [add_sub_cancel_left, abs_of_pos (by linarith)]
        have : δu' ≤ ε / 8 := min_le_left _ _
        linarith
      have hu1' : |(p₀ 0 + δu') - p₀ 0| < ε / 2 := by
        rw [add_sub_cancel_left, abs_of_pos hδu']
        have : δu' ≤ ε / 8 := min_le_left _ _
        linarith
      have e_1 := hrow2 (p₀ 0 + δu') (p₀ 1) hu1' hϕ0
      have e_2 := hrow2 (p₀ 0 + 2 * δu') (p₀ 1) hu2 hϕ0
      have h1_eq : A 2 0 * Real.cos (p₀ 0 + δu') + A 2 1 * Real.sin (p₀ 0 + δu') = C₀ := by
        have hdiff := e_1.symm.trans e_at
        have hd : (A 2 0 * Real.cos (p₀ 0 + δu') + A 2 1 * Real.sin (p₀ 0 + δu') - C₀) *
            Real.cos (p₀ 1) = 0 := by
          simp only [C₀]; linear_combination hdiff
        exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hcos0)
      have h2_eq : A 2 0 * Real.cos (p₀ 0 + 2 * δu') + A 2 1 * Real.sin (p₀ 0 + 2 * δu') = C₀ := by
        have hdiff := e_2.symm.trans e_at
        have hd : (A 2 0 * Real.cos (p₀ 0 + 2 * δu') + A 2 1 * Real.sin (p₀ 0 + 2 * δu') - C₀) *
            Real.cos (p₀ 1) = 0 := by
          simp only [C₀]; linear_combination hdiff
        exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hcos0)
      have htrig_add :
          (Real.cos (p₀ 0 + 2 * δu') - Real.cos (p₀ 0 + δu')) -
            (Real.cos (p₀ 0 + δu') - Real.cos (p₀ 0)) =
          2 * (Real.cos δu' - 1) * Real.cos (p₀ 0 + δu') ∧
          (Real.sin (p₀ 0 + 2 * δu') - Real.sin (p₀ 0 + δu')) -
            (Real.sin (p₀ 0 + δu') - Real.sin (p₀ 0)) =
          2 * (Real.cos δu' - 1) * Real.sin (p₀ 0 + δu') := by
        have hc_plus : Real.cos (p₀ 0 + 2 * δu') =
            Real.cos ((p₀ 0 + δu') + δu') := by congr 1; ring
        have hc_minus : Real.cos (p₀ 0) =
            Real.cos ((p₀ 0 + δu') - δu') := by congr 1; ring
        have hs_plus : Real.sin (p₀ 0 + 2 * δu') =
            Real.sin ((p₀ 0 + δu') + δu') := by congr 1; ring
        have hs_minus : Real.sin (p₀ 0) =
            Real.sin ((p₀ 0 + δu') - δu') := by congr 1; ring
        rw [hc_plus, hc_minus, hs_plus, hs_minus]
        rw [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_add, Real.sin_add]
        constructor
        · ring
        · rw [Real.cos_add, Real.sin_add]; ring
      have hcos_ne_one : Real.cos δu' ≠ 1 := by
        have hδle : δu' ≤ 1 / 2 := min_le_right _ _
        have hcos_lt : Real.cos δu' < Real.cos 0 :=
          Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.two_le_pi]) hδu'
        simpa using hcos_lt.ne
      have hC_mid : 2 * (Real.cos δu' - 1) * C₀ = 0 := by
        calc 2 * (Real.cos δu' - 1) * C₀
            = 2 * (Real.cos δu' - 1) *
                (A 2 0 * Real.cos (p₀ 0 + δu') + A 2 1 * Real.sin (p₀ 0 + δu')) := by rw [h1_eq]
          _ = A 2 0 * ((Real.cos (p₀ 0 + 2 * δu') - Real.cos (p₀ 0 + δu')) -
                (Real.cos (p₀ 0 + δu') - Real.cos (p₀ 0))) +
              A 2 1 * ((Real.sin (p₀ 0 + 2 * δu') - Real.sin (p₀ 0 + δu')) -
                (Real.sin (p₀ 0 + δu') - Real.sin (p₀ 0))) := by
                rw [htrig_add.1, htrig_add.2]; ring
          _ = ((A 2 0 * Real.cos (p₀ 0 + 2 * δu') + A 2 1 * Real.sin (p₀ 0 + 2 * δu')) -
                (A 2 0 * Real.cos (p₀ 0 + δu') + A 2 1 * Real.sin (p₀ 0 + δu'))) -
              ((A 2 0 * Real.cos (p₀ 0 + δu') + A 2 1 * Real.sin (p₀ 0 + δu')) - C₀) := by ring
          _ = 0 := by rw [h2_eq, h1_eq]; ring
      exact (mul_eq_zero.mp hC_mid).resolve_left
        (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hcos_ne_one))
    have hA_term : A 2 0 * (Real.cos (p₀ 0) * Real.cos ϕ) +
        A 2 1 * (Real.sin (p₀ 0) * Real.cos ϕ) = C₀ * Real.cos ϕ := by
      simp only [C₀]; ring
    rw [hA_term, hC₀, zero_mul, zero_add] at hcleared
    linear_combination -hcleared
  set Q₂ : Polynomial ℝ :=
    Polynomial.C (3 * R + 2 * r * R * A 2 2) +
      Polynomial.C (r * (4 + 2 * r * A 2 2)) * Polynomial.X
  have hQ₂0 : Q₂ = 0 := (trigPoly_coeffs_eq_zero_of_eq_zero_on_Ioo (Q₁ := 0) (Q₂ := Q₂)
    (by linarith : p₀ 1 - ε / 2 < p₀ 1 + ε / 2)
    (fun ϕ hϕ ↦ by
      simp only [Q₂, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, zero_add]
      exact hsimpl ϕ hϕ)).2
  have hev0 : 3 * R + 2 * r * R * A 2 2 = 0 := by
    have h0 := congrArg (Polynomial.eval 0) hQ₂0
    simpa [Q₂] using h0
  have hev1 : (3 * R + 2 * r * R * A 2 2) + r * (4 + 2 * r * A 2 2) = 0 := by
    have h1 := congrArg (Polynomial.eval 1) hQ₂0
    simpa [Q₂] using h1
  have hR_pos : 0 < R := lt_trans hr hR
  nlinarith

/-! ### Case II reduction and Main Theorem (lines 417--419) -/

/-- **Case II reduction** (, Section 3, lines 395--416): if a tubular surface
`tubeParam γ r` around a $C^5$ unit-speed positive-curvature curve $\gamma$ on an open set $U$
has coordinate finite $II$-type Gauss map on an open set $W \subseteq U \times \{\phi \mid \cos\phi
\neq 0\}$, then $\beta(u, \phi) = \kappa'(u)\cos\phi + \kappa(u)\tau(u)\sin\phi = 0$ (and
$\kappa'(u) = 0$, $\tau(u) = 0$) for every $u$ occurring in $W$. -/
theorem tubeBeta_eq_zero_of_hasCoordFiniteSecondFundGaussMap {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {W : Set ℝ²} (hWopen : IsOpen W)
    (hWsub : ∀ p ∈ W, p 0 ∈ U ∧ Real.cos (p 1) ≠ 0)
    (hfin : HasCoordFiniteSecondFundGaussMap (tubeParam γ r) W)
    {p₀ : ℝ²} (hp₀ : p₀ ∈ W) :
    deriv (frenetCurvature γ) (p₀ 0) = 0 ∧ frenetTorsion γ (p₀ 0) = 0 ∧
      ∀ ϕ : ℝ, tubeBeta γ (toLp 2 ![p₀ 0, ϕ]) = 0 := by
  rw [hasCoordFiniteSecondFundGaussMap_iff] at hfin
  obtain ⟨A, hA⟩ := hfin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hp₀)
  set u₀ := p₀ 0
  have hu₀U : u₀ ∈ U := (hWsub p₀ hp₀).1
  have hreg : deriv γ u₀ ≠ 0 := by
    intro h0; have := hspd u₀ hu₀U; rw [h0, norm_zero] at this; norm_num at this
  have hacc : curveNormalAccel γ u₀ ≠ 0 := by
    intro h0
    have := hκ u₀ hu₀U
    rw [frenetCurvature_of_unitSpeed
      ((hγ.contDiffAt (hU.mem_nhds hu₀U)).of_le (by norm_num))
      (Filter.Eventually.mono (hU.mem_nhds hu₀U) hspd),
      ← curveNormalAccel_of_unitSpeed
      ((hγ.contDiffAt (hU.mem_nhds hu₀U)).of_le (by norm_num))
      (Filter.Eventually.mono (hU.mem_nhds hu₀U) hspd), h0, norm_zero] at this
    exact lt_irrefl 0 this
  have hT1 : ‖curveTangent γ u₀‖ = 1 := norm_curveTangent hreg
  have hN1 : ‖principalNormal γ u₀‖ = 1 := norm_principalNormal hacc
  have hB1 : ‖curveBinormal γ u₀‖ = 1 := norm_curveBinormal hreg hacc
  set κ₀ := frenetCurvature γ u₀
  set κ'₀ := deriv (frenetCurvature γ) u₀
  set τ₀ := frenetTorsion γ u₀
  set c₁ := -⟪toLp 2 (A *ᵥ ofLp (principalNormal γ u₀)), curveTangent γ u₀⟫
  set c₂ := -⟪toLp 2 (A *ᵥ ofLp (curveBinormal γ u₀)), curveTangent γ u₀⟫
  have hlin_t : ∀ ϕ : ℝ,
      ⟪toLp 2 (A *ᵥ ofLp (unitNormal (tubeParam γ r) (toLp 2 ![u₀, ϕ]))), curveTangent γ u₀⟫ =
        c₁ * Real.cos ϕ + c₂ * Real.sin ϕ := by
    intro ϕ
    rw [unitNormal_tubeParam hU hγ hspd hκ hr (p := toLp 2 ![u₀, ϕ]) (by simpa [u₀] using hu₀U)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, u₀]
    have hmv : toLp 2 (A *ᵥ ofLp ((-Real.cos ϕ) • principalNormal γ u₀ -
          Real.sin ϕ • curveBinormal γ u₀)) =
        (-Real.cos ϕ) • toLp 2 (A *ᵥ ofLp (principalNormal γ u₀)) -
          Real.sin ϕ • toLp 2 (A *ᵥ ofLp (curveBinormal γ u₀)) := by
      ext i
      simp only [ofLp_sub, ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hmv, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    simp only [c₁, c₂]
    ring
  have hpoly_t : ∀ ϕ ∈ Ioo (p₀ 1 - ε) (p₀ 1 + ε),
      (κ'₀ * Real.cos ϕ - 2 * κ₀ * c₁ * (1 - r * κ₀ * Real.cos ϕ) ^ 2 * Real.cos ϕ ^ 2) +
        (κ₀ * τ₀ - 2 * κ₀ * c₂ * (1 - r * κ₀ * Real.cos ϕ) ^ 2 * Real.cos ϕ) * Real.sin ϕ = 0 := by
    intro ϕ hϕ
    set q : ℝ² := toLp 2 ![u₀, ϕ]
    have hqW : q ∈ W := by
      apply hball
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [q, u₀, Real.dist_eq, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sqrt_sq (abs_nonneg _), abs_lt]
      exact ⟨by linarith [hϕ.1], by linarith [hϕ.2]⟩
    have hcos_ne : Real.cos ϕ ≠ 0 := by
      have := (hWsub q hqW).2
      simpa [q] using this
    have hδ_pos : 0 < 1 - r * κ₀ * Real.cos ϕ := by
      have := tubeDelta_pos hκ hr (p := q) (by simpa [q, u₀] using hu₀U)
      simpa [tubeDelta_def, q, u₀, κ₀] using this
    have hinner := congrArg (fun v : ℝ³ ↦ ⟪v, curveTangent γ u₀⟫) (hA q hqW)
    rw [beltramiSecondParamVec_unitNormal_tubeParam hU hγ hspd hκ hr
        (by simpa [q, u₀] using hu₀U) (by simpa [q] using hcos_ne),
      hlin_t ϕ] at hinner
    simp only [q, u₀, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hT1, one_pow, mul_one,
      inner_principalNormal_curveTangent, inner_curveBinormal_curveTangent, mul_zero,
      add_zero] at hinner
    rw [tubeBeta_def, tubeDelta_def] at hinner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hinner
    change (κ'₀ * Real.cos ϕ + κ₀ * τ₀ * Real.sin ϕ) /
        (2 * κ₀ * (1 - r * κ₀ * Real.cos ϕ) ^ 2 * Real.cos ϕ) =
      c₁ * Real.cos ϕ + c₂ * Real.sin ϕ at hinner
    have hden : 2 * κ₀ * (1 - r * κ₀ * Real.cos ϕ) ^ 2 * Real.cos ϕ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hκ u₀ hu₀U).ne')
        (pow_ne_zero 2 hδ_pos.ne')) hcos_ne
    have hcleared : κ'₀ * Real.cos ϕ + κ₀ * τ₀ * Real.sin ϕ =
        2 * κ₀ * (1 - r * κ₀ * Real.cos ϕ) ^ 2 * Real.cos ϕ *
          (c₁ * Real.cos ϕ + c₂ * Real.sin ϕ) := by
      have hdiv := (div_eq_iff hden).mp hinner
      linear_combination hdiv
    linear_combination hcleared
  set Q₁ : Polynomial ℝ :=
    Polynomial.C κ'₀ * Polynomial.X -
      Polynomial.C (2 * κ₀ * c₁) * (Polynomial.C 1 - Polynomial.C (r * κ₀) * Polynomial.X) ^ 2 *
        Polynomial.X ^ 2
  set Q₂ : Polynomial ℝ :=
    Polynomial.C (κ₀ * τ₀) -
      Polynomial.C (2 * κ₀ * c₂) * (Polynomial.C 1 - Polynomial.C (r * κ₀) * Polynomial.X) ^ 2 *
        Polynomial.X
  obtain ⟨hQ₁0, hQ₂0⟩ := trigPoly_coeffs_eq_zero_of_eq_zero_on_Ioo (Q₁ := Q₁) (Q₂ := Q₂)
    (by linarith : p₀ 1 - ε < p₀ 1 + ε)
    (fun ϕ hϕ ↦ by
      simp only [Q₁, Q₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      exact hpoly_t ϕ hϕ)
  have hτ0 : τ₀ = 0 := by
    have hev0 := congrArg (Polynomial.eval 0) hQ₂0
    simp only [Q₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, sub_zero] at hev0
    exact (mul_eq_zero.mp hev0).resolve_left (show κ₀ ≠ 0 from (hκ u₀ hu₀U).ne')
  have hκ'0 : κ'₀ = 0 := by
    have hfac : Polynomial.X * (Polynomial.C κ'₀ -
        Polynomial.C (2 * κ₀ * c₁) * (Polynomial.C 1 - Polynomial.C (r * κ₀) * Polynomial.X) ^ 2 *
          Polynomial.X) = 0 := by
      linear_combination hQ₁0
    have hfac0 := (mul_eq_zero.mp hfac).resolve_left Polynomial.X_ne_zero
    have hev0 := congrArg (Polynomial.eval 0) hfac0
    simpa using hev0
  refine ⟨hκ'0, hτ0, fun ϕ ↦ ?_⟩
  simp [tubeBeta_def, u₀, κ'₀, τ₀, hκ'0, hτ0]

/-- **Main Theorem** (Section 3, lines 417--419 of `arXiv:2201.12396v1`): every regular tubular
surface `tubeParam γ r` around a $C^5$ unit-speed positive-curvature curve $\gamma$ on an open
set $U \subseteq \mathbb{R}$ is of coordinate infinite-type Gauss map with respect to the second
fundamental form on any nonempty open subset $W \subseteq U \times \{\phi \mid \cos\phi \neq 0\}$.
-/
theorem not_hasCoordFiniteSecondFundGaussMap_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {W : Set ℝ²} (hWopen : IsOpen W) (hWne : W.Nonempty)
    (hWsub : ∀ p ∈ W, p 0 ∈ U ∧ Real.cos (p 1) ≠ 0) :
    ¬ HasCoordFiniteSecondFundGaussMap (tubeParam γ r) W := by
  intro hfin
  obtain ⟨p₀, hp₀⟩ := hWne
  obtain ⟨_, _, hβ0⟩ := tubeBeta_eq_zero_of_hasCoordFiniteSecondFundGaussMap
    hU hγ hspd hκ hr hWopen hWsub hfin hp₀
  rw [hasCoordFiniteSecondFundGaussMap_iff] at hfin
  obtain ⟨A, hA⟩ := hfin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hp₀)
  set u₀ := p₀ 0
  have hu₀U : u₀ ∈ U := (hWsub p₀ hp₀).1
  have hreg : deriv γ u₀ ≠ 0 := by
    intro h0; have := hspd u₀ hu₀U; rw [h0, norm_zero] at this; norm_num at this
  have hacc : curveNormalAccel γ u₀ ≠ 0 := by
    intro h0
    have := hκ u₀ hu₀U
    rw [frenetCurvature_of_unitSpeed
      ((hγ.contDiffAt (hU.mem_nhds hu₀U)).of_le (by norm_num))
      (Filter.Eventually.mono (hU.mem_nhds hu₀U) hspd),
      ← curveNormalAccel_of_unitSpeed
      ((hγ.contDiffAt (hU.mem_nhds hu₀U)).of_le (by norm_num))
      (Filter.Eventually.mono (hU.mem_nhds hu₀U) hspd), h0, norm_zero] at this
    exact lt_irrefl 0 this
  have hN1 : ‖principalNormal γ u₀‖ = 1 := norm_principalNormal hacc
  set κ₀ := frenetCurvature γ u₀
  set d₁ := -⟪toLp 2 (A *ᵥ ofLp (principalNormal γ u₀)), principalNormal γ u₀⟫
  set d₂ := -⟪toLp 2 (A *ᵥ ofLp (curveBinormal γ u₀)), principalNormal γ u₀⟫
  have hlin_h : ∀ ϕ : ℝ,
      ⟪toLp 2 (A *ᵥ ofLp (unitNormal (tubeParam γ r) (toLp 2 ![u₀, ϕ]))), principalNormal γ u₀⟫ =
        d₁ * Real.cos ϕ + d₂ * Real.sin ϕ := by
    intro ϕ
    rw [unitNormal_tubeParam hU hγ hspd hκ hr (p := toLp 2 ![u₀, ϕ]) (by simpa [u₀] using hu₀U)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, u₀]
    have hmv : toLp 2 (A *ᵥ ofLp ((-Real.cos ϕ) • principalNormal γ u₀ -
          Real.sin ϕ • curveBinormal γ u₀)) =
        (-Real.cos ϕ) • toLp 2 (A *ᵥ ofLp (principalNormal γ u₀)) -
          Real.sin ϕ • toLp 2 (A *ᵥ ofLp (curveBinormal γ u₀)) := by
      ext i
      simp only [ofLp_sub, ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hmv, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    simp only [d₁, d₂]
    ring
  have hpoly_h : ∀ ϕ ∈ Ioo (p₀ 1 - ε) (p₀ 1 + ε),
      (1 + Real.cos ϕ ^ 2 -
          (4 + 2 * r * d₁) * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ ^ 2) +
        (-2 * r * d₂ * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ) * Real.sin ϕ = 0 := by
    intro ϕ hϕ
    set q : ℝ² := toLp 2 ![u₀, ϕ]
    have hqW : q ∈ W := by
      apply hball
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [q, u₀, Real.dist_eq, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sqrt_sq (abs_nonneg _), abs_lt]
      exact ⟨by linarith [hϕ.1], by linarith [hϕ.2]⟩
    have hcos_ne : Real.cos ϕ ≠ 0 := by
      have := (hWsub q hqW).2
      simpa [q] using this
    have hδ_pos : 0 < 1 - r * κ₀ * Real.cos ϕ := by
      have := tubeDelta_pos hκ hr (p := q) (by simpa [q, u₀] using hu₀U)
      simpa [tubeDelta_def, q, u₀, κ₀] using this
    have hinner := congrArg (fun v : ℝ³ ↦ ⟪v, principalNormal γ u₀⟫) (hA q hqW)
    rw [beltramiSecondParamVec_unitNormal_tubeParam hU hγ hspd hκ hr
        (by simpa [q, u₀] using hu₀U) (by simpa [q] using hcos_ne),
      hlin_h ϕ] at hinner
    simp only [q, u₀, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hN1, one_pow, mul_one,
      inner_curveTangent_principalNormal, inner_curveBinormal_principalNormal, mul_zero,
      zero_add, add_zero] at hinner
    rw [tubeDelta_def] at hinner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hinner
    change Real.sin ϕ ^ 2 / (2 * r * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ) +
        Real.cos ϕ / (r * (1 - r * κ₀ * Real.cos ϕ)) - 2 * Real.cos ϕ / r =
      d₁ * Real.cos ϕ + d₂ * Real.sin ϕ at hinner
    have hcleared : Real.sin ϕ ^ 2 + 2 * Real.cos ϕ ^ 2 -
        4 * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ ^ 2 =
        2 * r * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ *
          (d₁ * Real.cos ϕ + d₂ * Real.sin ϕ) := by
      have hmul := congrArg (· * (2 * r * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ)) hinner
      have h_lhs :
          (Real.sin ϕ ^ 2 / (2 * r * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ) +
              Real.cos ϕ / (r * (1 - r * κ₀ * Real.cos ϕ)) - 2 * Real.cos ϕ / r) *
            (2 * r * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ) =
          Real.sin ϕ ^ 2 + 2 * Real.cos ϕ ^ 2 -
            4 * (1 - r * κ₀ * Real.cos ϕ) * Real.cos ϕ ^ 2 := by
        field_simp [hr.1.ne', hδ_pos.ne', hcos_ne]
        ring
      rw [h_lhs] at hmul
      linarith
    have htrig := Real.sin_sq_add_cos_sq ϕ
    linear_combination hcleared - htrig
  set Q₁ : Polynomial ℝ :=
    Polynomial.C 1 + Polynomial.X ^ 2 -
      Polynomial.C (4 + 2 * r * d₁) * (Polynomial.C 1 - Polynomial.C (r * κ₀) * Polynomial.X) *
        Polynomial.X ^ 2
  set Q₂ : Polynomial ℝ :=
    -Polynomial.C (2 * r * d₂) * (Polynomial.C 1 - Polynomial.C (r * κ₀) * Polynomial.X) *
      Polynomial.X
  obtain ⟨hQ₁0, _⟩ := trigPoly_coeffs_eq_zero_of_eq_zero_on_Ioo (Q₁ := Q₁) (Q₂ := Q₂)
    (by linarith : p₀ 1 - ε < p₀ 1 + ε)
    (fun ϕ hϕ ↦ by
      simp only [Q₁, Q₂, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      linarith [hpoly_h ϕ hϕ])
  have hev0 := congrArg (Polynomial.eval 0) hQ₁0
  simp [Q₁] at hev0

/-! ### Non-vacuity witness and erratum counterexample on a twisted circular helix -/

private lemma deriv_circularHelix_unit (u : ℝ) :
    deriv (circularHelix (3 / 5) (4 / 5)) u =
      toLp 2 ![-(3 / 5) * Real.sin u, (3 / 5) * Real.cos u, 4 / 5] := by
  let e0 : ℝ³ := toLp 2 ![1, 0, 0]
  let e1 : ℝ³ := toLp 2 ![0, 1, 0]
  let e2 : ℝ³ := toLp 2 ![0, 0, 1]
  have heq : circularHelix (3 / 5) (4 / 5) =
      fun t ↦ ((3 / 5 : ℝ) * Real.cos t) • e0 + ((3 / 5 : ℝ) * Real.sin t) • e1 +
        ((4 / 5 : ℝ) * t) • e2 := by
    funext t
    ext i; fin_cases i <;>
      simp [circularHelix_def, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have hd : HasDerivAt
      (fun t ↦ ((3 / 5 : ℝ) * Real.cos t) • e0 + ((3 / 5 : ℝ) * Real.sin t) • e1 +
        ((4 / 5 : ℝ) * t) • e2)
      (((-(3 / 5 : ℝ) * Real.sin u)) • e0 + (((3 / 5 : ℝ) * Real.cos u)) • e1 +
        (4 / 5 : ℝ) • e2) u := by
    have h0 := ((Real.hasDerivAt_cos u).const_mul (3 / 5 : ℝ)).smul_const e0
    have h1 := ((Real.hasDerivAt_sin u).const_mul (3 / 5 : ℝ)).smul_const e1
    have h2 := ((hasDerivAt_id u).const_mul (4 / 5 : ℝ)).smul_const e2
    convert (h0.add h1).add h2 using 1
    · funext y; simp [id_eq]
    · simp
  rw [hd.deriv]
  ext i; fin_cases i <;>
    simp [e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma norm_deriv_circularHelix_unit (u : ℝ) :
    ‖deriv (circularHelix (3 / 5) (4 / 5)) u‖ = 1 := by
  have hsq : ‖deriv (circularHelix (3 / 5) (4 / 5)) u‖ ^ 2 = 1 := by
    rw [deriv_circularHelix_unit, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    have htrig := Real.sin_sq_add_cos_sq u
    linear_combination (9 / 25 : ℝ) * htrig
  nlinarith [norm_nonneg (deriv (circularHelix (3 / 5) (4 / 5)) u)]

/-- **Non-vacuity witness**: the unit-speed twisted circular helix `circularHelix (3/5) (4/5)`
($\kappa = 3/5 > 0$, $\tau = 4/5 \neq 0$) with tube radius $r = 5/6$ satisfies all standing and
local hypotheses of `not_hasCoordFiniteSecondFundGaussMap_tubeParam` on
$U = \mathbb{R}$ and $W = \mathbb{R} \times (-\pi/2, \pi/2)$. -/
theorem exists_admissible_twisted_tube :
    ∃ (γ : ℝ → ℝ³) (U : Set ℝ) (r : ℝ) (W : Set ℝ²),
      IsOpen U ∧ ContDiffOn ℝ 5 γ U ∧ IsUnitSpeedOn γ U ∧
      IsPositiveCurvatureOn γ U ∧ IsAdmissibleTubeRadius γ r U ∧
      (∀ u ∈ U, frenetTorsion γ u ≠ 0) ∧
      IsOpen W ∧ W.Nonempty ∧ (∀ p ∈ W, p 0 ∈ U ∧ Real.cos (p 1) ≠ 0) ∧
      ¬ HasCoordFiniteSecondFundGaussMap (tubeParam γ r) W := by
  refine ⟨circularHelix (3 / 5) (4 / 5), univ, 5 / 6,
    {p : ℝ² | p 1 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)},
    isOpen_univ, (contDiff_circularHelix (3 / 5) (4 / 5)).contDiffOn,
    fun u _ ↦ norm_deriv_circularHelix_unit u, ?_, ?_, ?_,
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1),
    ⟨0, by simp [Real.pi_pos]⟩, ?_, ?_⟩
  · intro u _
    rw [frenetCurvature_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5) u]
    norm_num
  · refine ⟨by norm_num, fun u _ ↦ ?_⟩
    rw [frenetCurvature_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5) u]
    norm_num
  · intro u _
    rw [frenetTorsion_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5) u]
    norm_num
  · intro p hp
    exact ⟨mem_univ _, (Real.cos_pos_of_mem_Ioo hp).ne'⟩
  · exact not_hasCoordFiniteSecondFundGaussMap_tubeParam isOpen_univ
      (contDiff_circularHelix (3 / 5) (4 / 5)).contDiffOn
      (fun u _ ↦ norm_deriv_circularHelix_unit u)
      (fun u _ ↦ by
        rw [frenetCurvature_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5) u]; norm_num)
      ⟨by norm_num, fun u _ ↦ by
        rw [frenetCurvature_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5) u]; norm_num⟩
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
      ⟨0, by simp [Real.pi_pos]⟩
      (fun p hp ↦ ⟨mem_univ _, (Real.cos_pos_of_mem_Ioo hp).ne'⟩)

/-- **Erratum counterexample for**: on the genuine unit-speed twisted circular
helix `circularHelix (3/5) (4/5)` ($\kappa = 3/5$, $\tau = 4/5$) with tube radius $r = 5/6$ at
$(u, \phi) = (0, \pi/3)$, we have $\beta(0, \pi/3) = (6\sqrt{3})/25 \neq 0$, $\delta(0, \pi/3) =
3/4$, and $h_1(0) = -1$, so the left-hand side of
$\kappa\delta(1 + (1 - 4\delta)\cos^2\phi) h_1$ equals $-9/40 \neq 0$. -/
theorem eq20_counterexample_circularHelix :
    let γ := circularHelix (3 / 5) (4 / 5)
    let r : ℝ := 5 / 6
    let p : ℝ² := toLp 2 ![0, Real.pi / 3]
    tubeBeta γ p ≠ 0 ∧
      frenetCurvature γ (p 0) * tubeDelta γ r p *
        (1 + (1 - 4 * tubeDelta γ r p) * Real.cos (p 1) ^ 2) *
        (principalNormal γ (p 0) 0) = -(9 / 40) := by
  dsimp only
  have hκ0 : frenetCurvature (circularHelix (3 / 5) (4 / 5)) 0 = 3 / 5 := by
    rw [frenetCurvature_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5) 0]; norm_num
  have hτ0 : frenetTorsion (circularHelix (3 / 5) (4 / 5)) 0 = 4 / 5 := by
    rw [frenetTorsion_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5) 0]; norm_num
  have hκ'0 : deriv (frenetCurvature (circularHelix (3 / 5) (4 / 5))) 0 = 0 := by
    have hconst : frenetCurvature (circularHelix (3 / 5) (4 / 5)) = fun _ ↦ (3 / 5 : ℝ) := by
      funext t
      rw [frenetCurvature_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5) t]; norm_num
    rw [hconst, deriv_const']
  have hN0 : principalNormal (circularHelix (3 / 5) (4 / 5)) 0 0 = -1 := by
    let e0 : ℝ³ := toLp 2 ![1, 0, 0]
    let e1 : ℝ³ := toLp 2 ![0, 1, 0]
    have hderiv_eq : deriv (circularHelix (3 / 5) (4 / 5)) =
        fun t ↦ (-(3 / 5 : ℝ) * Real.sin t) • e0 + ((3 / 5 : ℝ) * Real.cos t) • e1 +
          toLp 2 ![0, 0, 4 / 5] := by
      funext t
      rw [deriv_circularHelix_unit]
      ext i; fin_cases i <;>
        simp [e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hacc_eq : curveNormalAccel (circularHelix (3 / 5) (4 / 5)) 0 =
        toLp 2 ![-(3 / 5), 0, 0] := by
      rw [curveNormalAccel_of_unitSpeed ((contDiff_circularHelix (3 / 5) (4 / 5)).contDiffAt)
        (Filter.Eventually.of_forall norm_deriv_circularHelix_unit), hderiv_eq]
      have hd : HasDerivAt
          (fun t ↦ (-(3 / 5 : ℝ) * Real.sin t) • e0 + ((3 / 5 : ℝ) * Real.cos t) • e1 +
            toLp 2 ![0, 0, (4 / 5 : ℝ)])
          ((-(3 / 5 : ℝ) * Real.cos 0) • e0 + (-(3 / 5 : ℝ) * Real.sin 0) • e1 + 0) 0 := by
        have h0 := ((Real.hasDerivAt_sin 0).const_mul (-(3 / 5 : ℝ))).smul_const e0
        have h1 := ((Real.hasDerivAt_cos 0).const_mul (3 / 5 : ℝ)).smul_const e1
        convert (h0.add h1).add (hasDerivAt_const 0 (toLp 2 ![0, 0, (4 / 5 : ℝ)])) using 1
        simp
      rw [hd.deriv]
      ext i; fin_cases i <;>
        simp [e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnorm_acc : ‖toLp 2 ![-(3 / 5 : ℝ), 0, 0]‖ = 3 / 5 := by
      have hsq : ‖toLp 2 ![-(3 / 5 : ℝ), 0, 0]‖ ^ 2 = (3 / 5) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one]
        norm_num
      nlinarith [norm_nonneg (toLp 2 ![-(3 / 5 : ℝ), 0, 0])]
    rw [principalNormal_def, hacc_eq, hnorm_acc]
    simp [Matrix.cons_val_zero]
  refine ⟨?_, ?_⟩
  · rw [tubeBeta_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hκ'0, hκ0, hτ0, Real.sin_pi_div_three, zero_mul, zero_add]
    positivity
  · rw [tubeDelta_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hκ0, hN0, Real.cos_pi_div_three]
    norm_num

end Papers.arxiv_2201_12396
