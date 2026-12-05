module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Long-term properties of finite-correlation time isotropic stochastic systems",
   arXiv:2203.00478, https://arxiv.org/abs/2203.00478, DOI:
   https://doi.org/10.1103/PhysRevE.105.054130. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00478.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iwasawa Flow Equations and Gauge Covariant Derivatives

This module formalizes Section 1 (`\ref{0-2}`, `\ref{Volterra}`) and Section 3 of Il'yn, Kopyev,
Sirota, and Zybin (`arXiv:2203.00478`):

* **Continuous linear matrix IVP (`\ref{0-2}`, `\ref{Volterra}`)**:
  For every continuous matrix-valued path $\mathbf{A} : \mathbb{R} \to \mathrm{M}_d(\mathbb{R})$,
  there exists a unique global differentiable solution $\mathbf{Q} : \mathbb{R} \to
  \mathrm{M}_d(\mathbb{R})$ to $\partial_t \mathbf{Q}(t) = \mathbf{A}(t)\mathbf{Q}(t)$ with
  $\mathbf{Q}(0) = \mathbf{1}$ (`existsUnique_matrixLinearIVP_solution`).
* **Evolution equation and Iwasawa component ODEs (`\ref{3-4a}`–`\ref{3-7}`)**:
  Differentiating the real Iwasawa factorization
  $\mathbf{Q}(t) = \mathbf{R}(t)\mathbf{D}(t)\mathbf{Z}(t)$ along a solution to
  $\partial_t \mathbf{Q} = \mathbf{A}\mathbf{Q}$ yields
  $(\partial_t \mathbf{Q})\mathbf{Q}^{-1} = \mathbf{R}(\boldsymbol{\xi} + \boldsymbol{\zeta}
    + \boldsymbol{\theta})\mathbf{R}^{-1}$,
  where $\boldsymbol{\xi} = \mathrm{diagPart}(\mathbf{X})$,
  $\boldsymbol{\zeta} = \mathrm{strictUpperPart}(\mathbf{X})$, and
  $\boldsymbol{\theta} = \mathrm{skewPart}(\mathbf{X})$ for
  $\mathbf{X} = \mathbf{R}^{-1}\mathbf{A}\mathbf{R}$, decoupling the component ODEs
  $\partial_t \mathbf{D} = \boldsymbol{\xi}\mathbf{D}$,
  $\partial_t \mathbf{Z} = \mathbf{D}^{-1}\boldsymbol{\zeta}\mathbf{D}\mathbf{Z}$, and
  $\partial_t \mathbf{R} = \mathbf{R}\boldsymbol{\theta}$.
* **Diagonal exponential solution and GLE reduction (`\ref{w-xi-def}`)**:
  Solving the decoupled scalar equations $\partial_t D_k = \xi_k D_k$ with $D_k(0) = 1$ gives
  $D_k(T) = \exp(\int_0^T \xi_k(t)\,dt)$, reducing the generalized Lyapunov exponent
  $w_D(\eta)$ to the log-rate functional $w_\xi(\eta)$ (`iwasawaGLE_eq_diagGLE_of_ode`).
* **Gauge covariant derivative conjugation (`\ref{deriv-of-RFR}`, `\ref{long-deriv}`,
  `\ref{4-8}`)**:
  Whenever $\partial_t \mathbf{R} = \mathbf{R}\boldsymbol{\theta}$ with $\mathbf{R}(t)$
  invertible, time differentiation intertwines conjugation by $\mathbf{R}(t)$ with the gauge
  covariant derivative $D_t \mathbf{F} = \partial_t \mathbf{F} + [\boldsymbol{\theta}, \mathbf{F}]$
  to all orders.

## Main declarations

* `matrixLinearIVP_unique`, `existsUnique_matrixLinearIVP_solution`:
  Global existence and uniqueness for `\partial_t Q = A Q`, `Q(0) = 1`
  (`\ref{0-2}`, `\ref{Volterra}`).
* `iwasawa_evolution_conjugate`, `iwasawa_components_eq_lieParts`,
  `iwasawa_diag_ode`, `iwasawa_diagEntry_ode`, `iwasawa_unitriangular_ode`,
  `iwasawa_orthogonal_ode`:
  Iwasawa evolution equations (`\ref{3-4a}`–`\ref{3-7}`).
* `iwasawaDiagEntry_eq_exp_integral`, `diagGLE`, `iwasawaGLE_eq_diagGLE`,
  `iwasawaGLE_eq_diagGLE_of_ode`:
  Reduction of `w_D(\eta)` to `w_\xi(\eta)` (`\ref{w-xi-def}`).
* `deriv_conj_eq_conj_gaugeCovDeriv`, `iterDeriv_conj_eq_conj_iterGaugeCovDeriv`:
  Arbitrary-order gauge covariant derivative conjugation (`\ref{deriv-of-RFR}`, `\ref{4-8}`).

## Source correspondence

* `main.tex`:
  `\ref{0-2}`, `\ref{Volterra}`, `\ref{3-4a}`, `\ref{xi-zeta-theta-def}`, `\ref{3-5}`, `\ref{3-6}`,
  `\ref{3-7}`, `\ref{w-xi-def}`, `\ref{deriv-of-RFR}`, `\ref{long-deriv}`, `\ref{4-8}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Interval Matrix NNReal

namespace Papers.arxiv_2203_00478

/-! ### 0. Existence and Uniqueness for the Continuous Linear Matrix IVP (`\ref{0-2}`) -/

section MatrixLinearIVP

private abbrev MatPi (d : ℕ) := Fin d → Fin d → ℝ

private def ofMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : MatPi d := fun i j ↦ M i j

private def toMat {d : ℕ} (X : MatPi d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of X

private lemma norm_matMul_le {d : ℕ} (A B : MatPi d) :
    ‖ofMat (toMat A * toMat B)‖ ≤ (d : ℝ) * ‖A‖ * ‖B‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  change |(toMat A * toMat B) i j| ≤ (d : ℝ) * ‖A‖ * ‖B‖
  rw [Matrix.mul_apply]
  calc
    |∑ k : Fin d, A i k * B k j| ≤ ∑ k : Fin d, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, ‖A‖ * ‖B‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        have hA : |A i k| ≤ ‖A‖ :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (A i) k).trans (norm_le_pi_norm A i)
        have hB : |B k j| ≤ ‖B‖ :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (B k) j).trans (norm_le_pi_norm B k)
        exact mul_le_mul hA hB (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖A‖ * ‖B‖ := by
        simp [mul_assoc]

private lemma pi_hasDerivAt_of_matrix {d : ℕ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℝ} {f' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun x ↦ ofMat (f x)) (ofMat f') t := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

private lemma matrix_hasDerivAt_of_pi {d : ℕ}
    {f : ℝ → MatPi d} {f' : MatPi d} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun x ↦ toMat (f x)) (toMat f') t := by
  change HasDerivAt (fun x (i : Fin d) (j : Fin d) ↦ toMat (f x) i j) (fun i j ↦ toMat f' i j) t
  rw [hasDerivAt_pi] at h ⊢
  intro i
  rw [hasDerivAt_pi]
  intro j
  exact hasDerivAt_pi.mp (h i) j

private lemma matrix_hasDerivWithinAt_of_pi {d : ℕ}
    {f : ℝ → MatPi d} {f' : MatPi d} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun x ↦ toMat (f x)) (toMat f') s t := by
  change HasDerivWithinAt (fun x (i : Fin d) (j : Fin d) ↦ toMat (f x) i j)
    (fun i j ↦ toMat f' i j) s t
  rw [hasDerivWithinAt_pi] at h ⊢
  intro i
  rw [hasDerivWithinAt_pi]
  intro j
  exact hasDerivWithinAt_pi.mp (h i) j

private lemma matrix_continuousOn_of_pi {d : ℕ}
    {f : ℝ → MatPi d} {s : Set ℝ}
    (h : ContinuousOn f s) :
    ContinuousOn (fun x ↦ toMat (f x)) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    continuousOn_pi.mp (continuousOn_pi.mp h i) j

private lemma continuous_ofMat {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : Continuous A) :
    Continuous (fun t ↦ ofMat (A t)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hA)

private lemma continuous_matMul_const {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : Continuous A) (X : MatPi d) (i j : Fin d) :
    Continuous (fun t ↦ (A t * toMat X) i j) := by
  simp only [Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      exact ((((continuous_apply m).comp (continuous_apply i)).comp hA).mul continuous_const).add ih

private lemma matSub_apply_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (X Y : MatPi d) :
    ofMat (A * toMat X) - ofMat (A * toMat Y) =
      ofMat (toMat (ofMat A) * toMat (X - Y)) := by
  ext i j
  simp [ofMat, toMat, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]

/-- Global uniqueness on `ℝ` for `\partial_t Q = A Q` with `Q(0) = 1` (`\ref{0-2}`). -/
theorem matrixLinearIVP_unique {d : ℕ}
    {A Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : Continuous A)
    (h1_0 : Q₁ 0 = 1) (h2_0 : Q₂ 0 = 1)
    (hode₁ : ∀ t, HasDerivAt Q₁ (A t * Q₁ t) t)
    (hode₂ : ∀ t, HasDerivAt Q₂ (A t * Q₂ t) t) :
    Q₁ = Q₂ := by
  funext t
  let a : ℝ := -(|t| + 1)
  let b : ℝ := |t| + 1
  have hA_pi : Continuous (fun s ↦ ofMat (A s)) := continuous_ofMat hA
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA_pi.norm.continuousOn (s := Set.Icc a b))
  let K : ℝ≥0 := ⟨(d : ℝ) * max K0 0, by positivity⟩
  have hlip : ∀ s ∈ Set.Ioo a b,
      LipschitzOnWith K (fun (X : MatPi d) ↦ ofMat (A s * toMat X)) Set.univ := by
    intro s hs
    refine LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, matSub_apply_eq]
    calc
      ‖ofMat (toMat (ofMat (A s)) * toMat (X - Y))‖
          ≤ (d : ℝ) * ‖ofMat (A s)‖ * ‖X - Y‖ := norm_matMul_le _ _
      _ ≤ (K : ℝ) * ‖X - Y‖ := by
          have hAs : ‖ofMat (A s)‖ ≤ max K0 0 :=
            le_trans (by simpa [Real.norm_eq_abs] using hK0 s ⟨hs.1.le, hs.2.le⟩) (le_max_left K0 0)
          have h1 : (d : ℝ) * ‖ofMat (A s)‖ ≤ (K : ℝ) :=
            mul_le_mul_of_nonneg_left hAs (Nat.cast_nonneg d)
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo a b := by
    dsimp [a, b]
    constructor <;> linarith [abs_nonneg t]
  have ht_mem : t ∈ Set.Ioo a b := by
    dsimp [a, b]
    exact abs_lt.mp (by linarith)
  have heq_on := ODE_solution_unique_of_mem_Ioo hlip h0_mem
    (fun s _ ↦ ⟨pi_hasDerivAt_of_matrix (hode₁ s), trivial⟩)
    (fun s _ ↦ ⟨pi_hasDerivAt_of_matrix (hode₂ s), trivial⟩)
    (congrArg ofMat (h1_0.trans h2_0.symm))
  have hval := heq_on ht_mem
  ext i j
  exact congrFun (congrFun hval i) j

private lemma exists_matPiIVP_on_Icc_symm {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : Continuous A) (R : ℝ) (hR : 0 ≤ R) :
    ∃ Q : ℝ → MatPi d,
      ContinuousOn Q (Set.Icc (-R) R) ∧
      Q 0 = ofMat 1 ∧
      ∀ t ∈ Set.Icc (-R) R, HasDerivWithinAt Q (ofMat (A t * toMat (Q t))) (Set.Icc (-R) R) t := by
  have hA_pi : Continuous (fun t ↦ ofMat (A t)) := continuous_ofMat hA
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA_pi.norm.continuousOn (s := Set.Icc (-R) R))
  let M : ℝ≥0 := ⟨(d : ℝ) * max K0 1 + 1, by positivity⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    change (0 : ℝ) < (d : ℝ) * max K0 1 + 1
    positivity
  have hA_bound : ∀ t ∈ Set.Icc (-R) R, (d : ℝ) * ‖ofMat (A t)‖ ≤ (M : ℝ) := by
    intro t ht
    have hAt : ‖ofMat (A t)‖ ≤ max K0 1 :=
      le_trans (by simpa [Real.norm_eq_abs] using hK0 t ht) (le_max_left K0 1)
    change (d : ℝ) * ‖ofMat (A t)‖ ≤ (d : ℝ) * max K0 1 + 1
    have hmul : (d : ℝ) * ‖ofMat (A t)‖ ≤ (d : ℝ) * max K0 1 :=
      mul_le_mul_of_nonneg_left hAt (Nat.cast_nonneg d)
    linarith
  let δ : ℝ := (2 * (M : ℝ))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  have hstep : ∀ (n : ℕ), ∃ Q : ℝ → MatPi d,
      ContinuousOn Q (Set.Icc (-min ((n : ℝ) * δ) R) (min ((n : ℝ) * δ) R)) ∧
      Q 0 = ofMat 1 ∧
      ∀ t ∈ Set.Icc (-min ((n : ℝ) * δ) R) (min ((n : ℝ) * δ) R),
        HasDerivWithinAt Q (ofMat (A t * toMat (Q t)))
          (Set.Icc (-min ((n : ℝ) * δ) R) (min ((n : ℝ) * δ) R)) t := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun _ ↦ ofMat 1, continuousOn_const, rfl, fun t ht ↦ ?_⟩
        simp only [Nat.cast_zero, zero_mul, min_eq_left hR, neg_zero, Set.Icc_self,
          Set.mem_singleton_iff] at ht ⊢
        subst ht
        rw [hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
        convert tendsto_pure_nhds _ (0 : ℝ)
        simp
    | succ k ih =>
        obtain ⟨Qk, hQk_cont, hQk_0, hQk_ode⟩ := ih
        let tk : ℝ := min ((k : ℝ) * δ) R
        let tk1 : ℝ := min (((k + 1 : ℕ) : ℝ) * δ) R
        change ContinuousOn Qk (Set.Icc (-tk) tk) at hQk_cont
        change ∀ t ∈ Set.Icc (-tk) tk,
          HasDerivWithinAt Qk (ofMat (A t * toMat (Qk t))) (Set.Icc (-tk) tk) t at hQk_ode
        have htk_nonneg : 0 ≤ tk := le_min (by positivity) hR
        have htk_le : tk ≤ tk1 := min_le_min_right R (by
          push_cast
          nlinarith [hδ_pos])
        have htk1_le_R : tk1 ≤ R := min_le_right _ _
        have hdt_le : tk1 - tk ≤ δ := by
          dsimp only [tk, tk1]
          by_cases h1 : ((k + 1 : ℕ) : ℝ) * δ ≤ R
          · have h0 : (k : ℝ) * δ ≤ R := le_trans (by push_cast; nlinarith [hδ_pos]) h1
            rw [min_eq_left h1, min_eq_left h0]
            push_cast
            linarith
          · push Not at h1
            rw [min_eq_right h1.le]
            rcases le_total ((k : ℝ) * δ) R with h0 | h0
            · rw [min_eq_left h0]
              push_cast at h1
              linarith
            · rw [min_eq_right h0, sub_self]
              exact hδ_pos.le
        let xR : MatPi d := Qk tk
        let aR : ℝ≥0 := ⟨‖xR‖ + 1, by positivity⟩
        let LR : ℝ≥0 := M * (aR + ⟨‖xR‖, norm_nonneg _⟩)
        have hplR : IsPicardLindelof (fun t (X : MatPi d) ↦ ofMat (A t * toMat X))
            ⟨tk, ⟨le_rfl, htk_le⟩⟩ xR aR 0 LR M :=
          { lipschitzOnWith := fun t ht ↦ by
              refine LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ ?_
              rw [dist_eq_norm, dist_eq_norm, matSub_apply_eq]
              calc
                ‖ofMat (toMat (ofMat (A t)) * toMat (X - Y))‖
                    ≤ (d : ℝ) * ‖ofMat (A t)‖ * ‖X - Y‖ := norm_matMul_le _ _
                _ ≤ (M : ℝ) * ‖X - Y‖ :=
                    mul_le_mul_of_nonneg_right
                      (hA_bound t ⟨by linarith [ht.1, htk_nonneg, htk1_le_R], ht.2.trans htk1_le_R⟩)
                      (norm_nonneg _)
            continuousOn := fun X _ ↦
              continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
                (continuous_matMul_const hA X i j).continuousOn
            norm_le := fun t ht X hX ↦ by
              rw [Metric.mem_closedBall, dist_eq_norm] at hX
              have hX_norm : ‖X‖ ≤ (aR : ℝ) + ‖xR‖ := by
                have htri : ‖X‖ ≤ ‖xR‖ + ‖X - xR‖ := norm_le_insert' X xR
                linarith
              have heq : ofMat (A t * toMat X) = ofMat (toMat (ofMat (A t)) * toMat X) := rfl
              rw [heq]
              calc
                ‖ofMat (toMat (ofMat (A t)) * toMat X)‖
                    ≤ (d : ℝ) * ‖ofMat (A t)‖ * ‖X‖ := norm_matMul_le _ _
                _ ≤ (M : ℝ) * ((aR : ℝ) + ‖xR‖) :=
                    mul_le_mul
                      (hA_bound t ⟨by linarith [ht.1, htk_nonneg, htk1_le_R], ht.2.trans htk1_le_R⟩)
                      hX_norm (norm_nonneg _) M.coe_nonneg
            mul_max_le := by
              simp only [NNReal.coe_zero, sub_zero, sub_self, max_eq_left (sub_nonneg.mpr htk_le)]
              change (M : ℝ) * ((‖xR‖ + 1) + ‖xR‖) * (tk1 - tk) ≤ ‖xR‖ + 1
              calc
                (M : ℝ) * ((‖xR‖ + 1) + ‖xR‖) * (tk1 - tk)
                    ≤ (M : ℝ) * ((‖xR‖ + 1) + ‖xR‖) * δ :=
                      mul_le_mul_of_nonneg_left hdt_le (by positivity)
                _ = ‖xR‖ + 1 / 2 := by
                      dsimp only [δ]
                      field_simp [hM_pos.ne']
                      ring
                _ ≤ ‖xR‖ + 1 := by linarith }
        obtain ⟨YR, hYR_init, hYR_ode⟩ := hplR.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
        let xL : MatPi d := Qk (-tk)
        let aL : ℝ≥0 := ⟨‖xL‖ + 1, by positivity⟩
        let LL : ℝ≥0 := M * (aL + ⟨‖xL‖, norm_nonneg _⟩)
        have hplL : IsPicardLindelof (fun t (X : MatPi d) ↦ ofMat (A t * toMat X))
            ⟨-tk, ⟨neg_le_neg htk_le, le_rfl⟩⟩ xL aL 0 LL M :=
          { lipschitzOnWith := fun t ht ↦ by
              refine LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ ?_
              rw [dist_eq_norm, dist_eq_norm, matSub_apply_eq]
              calc
                ‖ofMat (toMat (ofMat (A t)) * toMat (X - Y))‖
                    ≤ (d : ℝ) * ‖ofMat (A t)‖ * ‖X - Y‖ := norm_matMul_le _ _
                _ ≤ (M : ℝ) * ‖X - Y‖ :=
                    mul_le_mul_of_nonneg_right
                      (hA_bound t ⟨by linarith [ht.1, htk1_le_R],
                        by linarith [ht.2, htk_nonneg, htk1_le_R]⟩)
                      (norm_nonneg _)
            continuousOn := fun X _ ↦
              continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
                (continuous_matMul_const hA X i j).continuousOn
            norm_le := fun t ht X hX ↦ by
              rw [Metric.mem_closedBall, dist_eq_norm] at hX
              have hX_norm : ‖X‖ ≤ (aL : ℝ) + ‖xL‖ := by
                have htri : ‖X‖ ≤ ‖xL‖ + ‖X - xL‖ := norm_le_insert' X xL
                linarith
              have heq : ofMat (A t * toMat X) = ofMat (toMat (ofMat (A t)) * toMat X) := rfl
              rw [heq]
              calc
                ‖ofMat (toMat (ofMat (A t)) * toMat X)‖
                    ≤ (d : ℝ) * ‖ofMat (A t)‖ * ‖X‖ := norm_matMul_le _ _
                _ ≤ (M : ℝ) * ((aL : ℝ) + ‖xL‖) :=
                    mul_le_mul
                      (hA_bound t ⟨by linarith [ht.1, htk1_le_R],
                        by linarith [ht.2, htk_nonneg, htk1_le_R]⟩)
                      hX_norm (norm_nonneg _) M.coe_nonneg
            mul_max_le := by
              simp only [NNReal.coe_zero, sub_zero, sub_self,
                max_eq_right (sub_nonneg.mpr (neg_le_neg htk_le))]
              change (M : ℝ) * ((‖xL‖ + 1) + ‖xL‖) * (-tk - -tk1) ≤ ‖xL‖ + 1
              calc
                (M : ℝ) * ((‖xL‖ + 1) + ‖xL‖) * (-tk - -tk1)
                    ≤ (M : ℝ) * ((‖xL‖ + 1) + ‖xL‖) * δ :=
                      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = ‖xL‖ + 1 / 2 := by
                      dsimp only [δ]
                      field_simp [hM_pos.ne']
                      ring
                _ ≤ ‖xL‖ + 1 := by linarith }
        obtain ⟨YL, hYL_init, hYL_ode⟩ := hplL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
        let Qmid : ℝ → MatPi d := fun t ↦ if t ≤ tk then Qk t else YR t
        let Q : ℝ → MatPi d := fun t ↦ if t < -tk then YL t else Qmid t
        have hQ_eq_Qk : ∀ t ∈ Set.Icc (-tk) tk, Q t = Qk t := by
          intro t ht
          dsimp only [Q, Qmid]
          split_ifs
          · linarith [ht.1]
          · rfl
          · linarith [ht.2]
        have hQ_eq_YR : ∀ t ∈ Set.Icc tk tk1, Q t = YR t := by
          intro t ht
          dsimp only [Q, Qmid]
          split_ifs with h1 h2
          · linarith [ht.1, htk_nonneg]
          · have heq : t = tk := le_antisymm h2 ht.1
            subst heq
            exact hYR_init.symm
          · rfl
        have hQ_eq_YL : ∀ t ∈ Set.Icc (-tk1) (-tk), Q t = YL t := by
          intro t ht
          dsimp only [Q, Qmid]
          split_ifs with h1 h2
          · rfl
          · have heq : t = -tk := le_antisymm ht.2 (not_lt.mp h1)
            subst heq
            exact hYL_init.symm
          · linarith [ht.2, htk_nonneg]
        have hunion1 : Set.Icc (-tk) tk1 = Set.Icc (-tk) tk ∪ Set.Icc tk tk1 :=
          (Set.Icc_union_Icc_eq_Icc (by linarith) htk_le).symm
        have hunion : Set.Icc (-tk1) tk1 = Set.Icc (-tk1) (-tk) ∪ Set.Icc (-tk) tk1 :=
          (Set.Icc_union_Icc_eq_Icc (neg_le_neg htk_le) (by linarith)).symm
        have hQ_cont1 : ContinuousOn Q (Set.Icc (-tk) tk1) := by
          rw [hunion1]
          refine (hQk_cont.congr fun t ht ↦ hQ_eq_Qk t ht).union_of_isClosed ?_
            isClosed_Icc isClosed_Icc
          exact ContinuousOn.congr (fun t ht ↦ (hYR_ode t ht).continuousWithinAt)
            (fun t ht ↦ hQ_eq_YR t ht)
        have hQ_cont : ContinuousOn Q (Set.Icc (-tk1) tk1) := by
          rw [hunion]
          refine (ContinuousOn.congr (fun t ht ↦ (hYL_ode t ht).continuousWithinAt)
            (fun t ht ↦ hQ_eq_YL t ht)).union_of_isClosed hQ_cont1 isClosed_Icc isClosed_Icc
        refine ⟨Q, hQ_cont, ?_, fun t ht ↦ ?_⟩
        · rw [hQ_eq_Qk 0 ⟨neg_nonpos.mpr htk_nonneg, htk_nonneg⟩, hQk_0]
        · have hd_mid : ∀ s ∈ Set.Icc (-tk) tk1,
              HasDerivWithinAt Q (ofMat (A s * toMat (Q s))) (Set.Icc (-tk) tk1) s := by
            intro s hs
            rw [hunion1]
            rcases le_total s tk with hle_s | hge_s
            · have hd1 : HasDerivWithinAt Q (ofMat (A s * toMat (Q s))) (Set.Icc (-tk) tk) s := by
                rw [hQ_eq_Qk s ⟨hs.1, hle_s⟩]
                exact (hQk_ode s ⟨hs.1, hle_s⟩).congr_of_mem (s := Set.Icc (-tk) tk)
                  (fun u hu ↦ hQ_eq_Qk u hu) ⟨hs.1, hle_s⟩
              rcases lt_or_eq_of_le hle_s with hlt_s | rfl
              · have hnhds : Set.Icc (-tk) tk ∈ 𝓝[Set.Icc (-tk) tk ∪ Set.Icc tk tk1] s :=
                  Filter.mem_of_superset
                    (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt_s))
                      self_mem_nhdsWithin)
                    fun _ ⟨hu, hm⟩ ↦ hm.elim id fun h ↦ absurd (h.1.trans_lt hu) (lt_irrefl _)
                exact hd1.mono_of_mem_nhdsWithin hnhds
              · have hd2 :
                    HasDerivWithinAt Q (ofMat (A tk * toMat (Q tk))) (Set.Icc tk tk1) tk := by
                  rw [hQ_eq_YR tk ⟨le_rfl, htk_le⟩]
                  exact (hYR_ode tk ⟨le_rfl, htk_le⟩).congr_of_mem (s := Set.Icc tk tk1)
                    (fun u hu ↦ hQ_eq_YR u hu) ⟨le_rfl, htk_le⟩
                exact hd1.union hd2
            · have hd2 : HasDerivWithinAt Q (ofMat (A s * toMat (Q s))) (Set.Icc tk tk1) s := by
                rw [hQ_eq_YR s ⟨hge_s, hs.2⟩]
                exact (hYR_ode s ⟨hge_s, hs.2⟩).congr_of_mem (s := Set.Icc tk tk1)
                  (fun u hu ↦ hQ_eq_YR u hu) ⟨hge_s, hs.2⟩
              rcases lt_or_eq_of_le hge_s with hlt_s | rfl
              · have hnhds : Set.Icc tk tk1 ∈ 𝓝[Set.Icc (-tk) tk ∪ Set.Icc tk tk1] s :=
                  Filter.mem_of_superset
                    (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt_s))
                      self_mem_nhdsWithin)
                    fun _ ⟨hu, hm⟩ ↦ hm.elim
                      (fun h ↦ absurd (hu.trans_le h.2) (lt_irrefl _)) id
                exact hd2.mono_of_mem_nhdsWithin hnhds
              · have hd1 :
                    HasDerivWithinAt Q (ofMat (A tk * toMat (Q tk))) (Set.Icc (-tk) tk) tk := by
                  rw [hQ_eq_Qk tk ⟨hs.1, le_rfl⟩]
                  exact (hQk_ode tk ⟨hs.1, le_rfl⟩).congr_of_mem (s := Set.Icc (-tk) tk)
                    (fun u hu ↦ hQ_eq_Qk u hu) ⟨hs.1, le_rfl⟩
                exact hd1.union hd2
          rw [hunion]
          rcases le_total t (-tk) with hle_t | hge_t
          · have hdL : HasDerivWithinAt Q (ofMat (A t * toMat (Q t))) (Set.Icc (-tk1) (-tk)) t := by
              rw [hQ_eq_YL t ⟨ht.1, hle_t⟩]
              exact (hYL_ode t ⟨ht.1, hle_t⟩).congr_of_mem (s := Set.Icc (-tk1) (-tk))
                (fun u hu ↦ hQ_eq_YL u hu) ⟨ht.1, hle_t⟩
            rcases lt_or_eq_of_le hle_t with hlt_t | rfl
            · have hnhds :
                  Set.Icc (-tk1) (-tk) ∈ 𝓝[Set.Icc (-tk1) (-tk) ∪ Set.Icc (-tk) tk1] t :=
                Filter.mem_of_superset
                  (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt_t))
                    self_mem_nhdsWithin)
                  fun _ ⟨hu, hm⟩ ↦ hm.elim id fun h ↦ absurd (h.1.trans_lt hu) (lt_irrefl _)
              exact hdL.mono_of_mem_nhdsWithin hnhds
            · exact hdL.union
                (hd_mid (-tk) ⟨le_rfl, (neg_nonpos.mpr htk_nonneg).trans (htk_nonneg.trans htk_le)⟩)
          · have hdR := hd_mid t ⟨hge_t, ht.2⟩
            rcases lt_or_eq_of_le hge_t with hlt_t | rfl
            · have hnhds :
                  Set.Icc (-tk) tk1 ∈ 𝓝[Set.Icc (-tk1) (-tk) ∪ Set.Icc (-tk) tk1] t :=
                Filter.mem_of_superset
                  (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt_t))
                    self_mem_nhdsWithin)
                  fun _ ⟨hu, hm⟩ ↦ hm.elim
                    (fun h ↦ absurd (hu.trans_le h.2) (lt_irrefl _)) id
              exact hdR.mono_of_mem_nhdsWithin hnhds
            · have hdL :
                  HasDerivWithinAt Q (ofMat (A (-tk) * toMat (Q (-tk)))) (Set.Icc (-tk1) (-tk))
                    (-tk) := by
                rw [hQ_eq_YL (-tk) ⟨ht.1, le_rfl⟩]
                exact (hYL_ode (-tk) ⟨ht.1, le_rfl⟩).congr_of_mem (s := Set.Icc (-tk1) (-tk))
                  (fun u hu ↦ hQ_eq_YL u hu) ⟨ht.1, le_rfl⟩
              exact hdL.union hdR
  obtain ⟨N, hN⟩ := exists_nat_ge (R / δ)
  have hNR : R ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hN
  obtain ⟨Q_pi, hQ_cont, hQ_0, hQ_ode⟩ := hstep N
  have hmin : min ((N : ℝ) * δ) R = R := min_eq_right hNR
  rw [hmin] at hQ_cont hQ_ode
  exact ⟨Q_pi, hQ_cont, hQ_0, hQ_ode⟩

/-- **Global existence and uniqueness for the continuous linear matrix IVP
(`\ref{0-2}`, `\ref{Volterra}`, lines 130–138):**
for every continuous `A : ℝ → Matrix (Fin d) (Fin d) ℝ`, there exists a unique differentiable
`Q : ℝ → Matrix (Fin d) (Fin d) ℝ` satisfying `Q 0 = 1` and `\partial_t Q(t) = A(t) Q(t)` for all
`t ∈ ℝ`. -/
theorem existsUnique_matrixLinearIVP_solution {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : Continuous A) :
    ∃! Q : ℝ → Matrix (Fin d) (Fin d) ℝ,
      Q 0 = 1 ∧ ∀ t : ℝ, HasDerivAt Q (A t * Q t) t := by
  have hex_ball : ∀ n : ℕ, ∃ Qn : ℝ → MatPi d,
      Qn 0 = ofMat 1 ∧
      ∀ t ∈ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivAt Qn (ofMat (A t * toMat (Qn t))) t := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨Qn, _, hQn_0, hQn_ode⟩ := exists_matPiIVP_on_Icc_symm hA R hR
    refine ⟨Qn, hQn_0, fun t ht ↦ ?_⟩
    exact (hQn_ode t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  choose Qn hQn_0 hQn_ode using hex_ball
  let Q_pi : ℝ → MatPi d := fun t ↦ Qn ⌊|t|⌋₊ t
  have hQ_agree : ∀ (n m : ℕ) (t : ℝ),
      t ∈ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) →
      t ∈ Set.Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) →
      Qn n t = Qn m t := by
    intro n m t htn htm
    let k : ℕ := min n m
    let a : ℝ := -((k : ℝ) + 1)
    let b : ℝ := (k : ℝ) + 1
    have hA_pi : Continuous (fun s ↦ ofMat (A s)) := continuous_ofMat hA
    obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hA_pi.norm.continuousOn (s := Set.Icc a b))
    let K : ℝ≥0 := ⟨(d : ℝ) * max K0 0, by positivity⟩
    have hlip : ∀ s ∈ Set.Ioo a b,
        LipschitzOnWith K (fun (X : MatPi d) ↦ ofMat (A s * toMat X)) Set.univ := by
      intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, matSub_apply_eq]
      calc
        ‖ofMat (toMat (ofMat (A s)) * toMat (X - Y))‖
            ≤ (d : ℝ) * ‖ofMat (A s)‖ * ‖X - Y‖ := norm_matMul_le _ _
        _ ≤ (K : ℝ) * ‖X - Y‖ := by
            have hAs : ‖ofMat (A s)‖ ≤ max K0 0 :=
              le_trans (by simpa [Real.norm_eq_abs] using hK0 s ⟨hs.1.le, hs.2.le⟩)
                (le_max_left K0 0)
            have h1 : (d : ℝ) * ‖ofMat (A s)‖ ≤ (K : ℝ) :=
              mul_le_mul_of_nonneg_left hAs (Nat.cast_nonneg d)
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h0_mem : (0 : ℝ) ∈ Set.Ioo a b := by
      dsimp [a, b]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_le_n : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (min_le_left n m)
      linarith
    have hk_le_m : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (min_le_right n m)
      linarith
    have hsub_n : ∀ s ∈ Set.Ioo a b, s ∈ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsub_m : ∀ s ∈ Set.Ioo a b, s ∈ Set.Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heq_on := ODE_solution_unique_of_mem_Ioo hlip h0_mem
      (fun s hs ↦ ⟨hQn_ode n s (hsub_n s hs), trivial⟩)
      (fun s hs ↦ ⟨hQn_ode m s (hsub_m s hs), trivial⟩)
      ((hQn_0 n).trans (hQn_0 m).symm)
    have ht_ab : t ∈ Set.Ioo a b := by
      dsimp [a, b, k]
      rcases le_total n m with hnm | hmn
      · rw [Nat.min_eq_left hnm]; exact htn
      · rw [Nat.min_eq_right hmn]; exact htm
    exact heq_on ht_ab
  have hQ_pi_0 : Q_pi 0 = ofMat 1 := by
    simp [Q_pi, hQn_0]
  have hQ_pi_ode : ∀ t : ℝ, HasDerivAt Q_pi (ofMat (A t * toMat (Q_pi t))) t := by
    intro t
    let n : ℕ := ⌊|t|⌋₊
    have hlt : |t| < (n : ℝ) + 1 := Nat.lt_floor_add_one |t|
    have ht_mem : t ∈ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := abs_lt.mp hlt
    have hd_n : HasDerivAt (Qn n) (ofMat (A t * toMat (Qn n t))) t := hQn_ode n t ht_mem
    refine hd_n.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    have hs_mem : s ∈ Set.Ioo (-(⌊|s|⌋₊ + 1 : ℝ)) (⌊|s|⌋₊ + 1 : ℝ) :=
      abs_lt.mp (Nat.lt_floor_add_one |s|)
    exact hQ_agree ⌊|s|⌋₊ n s hs_mem hs
  let Q : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ toMat (Q_pi t)
  have hQ_0 : Q 0 = 1 := by
    ext i j
    exact congrFun (congrFun hQ_pi_0 i) j
  have hQ_ode : ∀ t : ℝ, HasDerivAt Q (A t * Q t) t := fun t ↦
    matrix_hasDerivAt_of_pi (hQ_pi_ode t)
  exact ⟨Q, ⟨hQ_0, hQ_ode⟩, fun Q' ⟨hQ'_0, hQ'_ode⟩ ↦
    matrixLinearIVP_unique hA hQ'_0 hQ_0 hQ'_ode hQ_ode⟩

end MatrixLinearIVP

/-! ### Private Matrix Calculus and Linear Algebra Helpers -/

section MatrixCalculusHelpers

open scoped Matrix.Norms.Frobenius

private lemma matrix_hasDerivAt_iff {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} :
    HasDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := by
  change HasDerivAt (fun s (i : Fin d) (j : Fin d) ↦ A s i j) (fun i j ↦ A' i j) t ↔ _
  rw [hasDerivAt_pi]
  exact forall_congr' fun i ↦ hasDerivAt_pi

private lemma matrix_differentiableAt_iff {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} :
    DifferentiableAt ℝ A t ↔ ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t := by
  change DifferentiableAt ℝ (fun s (i : Fin d) (j : Fin d) ↦ A s i j) t ↔ _
  rw [differentiableAt_pi]
  exact forall_congr' fun i ↦ differentiableAt_pi

private lemma matrix_deriv_apply {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hA : DifferentiableAt ℝ A t) (i j : Fin d) :
    deriv A t i j = deriv (fun s ↦ A s i j) t :=
  ((matrix_hasDerivAt_iff.mp hA.hasDerivAt i j).deriv).symm

private lemma matrix_hasDerivAt_mul {d : ℕ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' B' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  refine matrix_hasDerivAt_iff.mpr fun i j ↦ ?_
  have hsum : HasDerivAt (∑ k : Fin d, fun s ↦ A s i k * B s k j)
      (∑ k : Fin d, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.sum (u := Finset.univ) (A := fun k s ↦ A s i k * B s k j) fun k _ ↦
      (matrix_hasDerivAt_iff.mp hA i k).mul (matrix_hasDerivAt_iff.mp hB k j)
  convert hsum using 1
  · ext s
    simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Finset.sum_add_distrib]

private lemma matrix_differentiableAt_mul {d : ℕ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) :
    DifferentiableAt ℝ (fun s ↦ A s * B s) t :=
  (matrix_hasDerivAt_mul hA.hasDerivAt hB.hasDerivAt).differentiableAt

private lemma matrix_deriv_mul {d : ℕ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) :
    deriv (fun s ↦ A s * B s) t = deriv A t * B t + A t * deriv B t :=
  (matrix_hasDerivAt_mul hA.hasDerivAt hB.hasDerivAt).deriv

private lemma matrix_hasDerivAt_transpose {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s)ᵀ) A'ᵀ t :=
  matrix_hasDerivAt_iff.mpr fun i j ↦ matrix_hasDerivAt_iff.mp hA j i

private lemma matrix_differentiableAt_transpose {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hA : DifferentiableAt ℝ A t) :
    DifferentiableAt ℝ (fun s ↦ (A s)ᵀ) t :=
  (matrix_hasDerivAt_transpose hA.hasDerivAt).differentiableAt

private lemma matrix_deriv_transpose {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hA : DifferentiableAt ℝ A t) :
    deriv (fun s ↦ (A s)ᵀ) t = (deriv A t)ᵀ :=
  (matrix_hasDerivAt_transpose hA.hasDerivAt).deriv

private lemma differentiableAt_finset_prod_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {t : ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma matrix_differentiableAt_det {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hA : DifferentiableAt ℝ A t) :
    DifferentiableAt ℝ (fun s ↦ (A s).det) t := by
  have heq : (fun s ↦ (A s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, A s (σ i) i := by
    ext s
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  refine (differentiableAt_const _).mul (differentiableAt_finset_prod_real Finset.univ fun i _ ↦ ?_)
  exact matrix_differentiableAt_iff.mp hA (σ i) i

private lemma matrix_differentiableAt_inv {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hA : DifferentiableAt ℝ A t) (hunit : IsUnit (A t)) :
    DifferentiableAt ℝ (fun s ↦ (A s)⁻¹) t := by
  have hdet_diff : DifferentiableAt ℝ (fun s ↦ (A s).det) t := matrix_differentiableAt_det hA
  have hdet_ne : (A t).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (A t)).mp hunit).ne_zero
  have hdet_inv : DifferentiableAt ℝ (fun s ↦ ((A s).det)⁻¹) t := hdet_diff.fun_inv hdet_ne
  refine matrix_differentiableAt_iff.mpr fun i j ↦ ?_
  have hadj_ij : DifferentiableAt ℝ (fun s ↦ (A s).adjugate i j) t := by
    have hrow : DifferentiableAt ℝ (fun s ↦ (A s).updateRow j (Pi.single i 1)) t := by
      refine matrix_differentiableAt_iff.mpr fun r c ↦ ?_
      by_cases hr : r = j
      · subst hr
        simp [Matrix.updateRow_self, differentiableAt_const]
      · simp [Matrix.updateRow_ne hr, matrix_differentiableAt_iff.mp hA r c]
    simpa only [Matrix.adjugate_apply] using matrix_differentiableAt_det hrow
  have hentry : (fun s ↦ (A s)⁻¹ i j) = fun s ↦ ((A s).det)⁻¹ * (A s).adjugate i j := by
    ext s
    simp [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [hentry]
  exact hdet_inv.mul hadj_ij

private lemma matrix_deriv_inv {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hA : DifferentiableAt ℝ A t) (hunit : IsUnit (A t)) :
    deriv (fun s ↦ (A s)⁻¹) t = -((A t)⁻¹ * deriv A t * (A t)⁻¹) := by
  have hdet_diff : DifferentiableAt ℝ (fun s ↦ (A s).det) t := matrix_differentiableAt_det hA
  have hdet_ne : (A t).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (A t)).mp hunit).ne_zero
  have hev : (fun s ↦ A s * (A s)⁻¹) =ᶠ[𝓝 t] fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    filter_upwards [hdet_diff.continuousAt.eventually_ne hdet_ne] with s hs
    exact Matrix.mul_nonsing_inv (A s) (Ne.isUnit hs)
  have hconst : deriv (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) t = 0 :=
    deriv_const t (1 : Matrix (Fin d) (Fin d) ℝ)
  have hderiv1 : deriv (fun s ↦ A s * (A s)⁻¹) t = 0 := hev.deriv_eq.trans hconst
  rw [matrix_deriv_mul hA (matrix_differentiableAt_inv hA hunit)] at hderiv1
  have hdet_unit : IsUnit (A t).det := (Matrix.isUnit_iff_isUnit_det (A t)).mp hunit
  have hmul := congrArg (fun M ↦ (A t)⁻¹ * M) hderiv1
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (A t) hdet_unit, Matrix.one_mul] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

private lemma isUnit_of_diagonal_ne_zero {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → ℝ} (hD : D = Matrix.diagonal v) (hv : ∀ i, v i ≠ 0) :
    IsUnit D := by
  rw [Matrix.isUnit_iff_isUnit_det, hD, Matrix.det_diagonal]
  exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv i)

private lemma diagonal_inv_eq {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → ℝ} (hD : D = Matrix.diagonal v) (hv : ∀ i, v i ≠ 0) :
    D⁻¹ = Matrix.diagonal fun i ↦ (v i)⁻¹ := by
  have hunit := isUnit_of_diagonal_ne_zero (D := D) hD hv
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hunit
  have hmul : D * Matrix.diagonal (fun i ↦ (v i)⁻¹) = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact mul_inv_cancel₀ (hv i)
    · rfl
  calc
    D⁻¹ = D⁻¹ * (D * Matrix.diagonal fun i ↦ (v i)⁻¹) := by rw [hmul, Matrix.mul_one]
    _ = (D⁻¹ * D) * Matrix.diagonal fun i ↦ (v i)⁻¹ := by rw [Matrix.mul_assoc]
    _ = Matrix.diagonal fun i ↦ (v i)⁻¹ := by rw [Matrix.nonsing_inv_mul D hdet, Matrix.one_mul]

private lemma isUnit_of_unitriangular {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ i, Z i i = 1) (hupper : ∀ i j, j < i → Z i j = 0) :
    IsUnit Z := by
  have htri : Z.IsUpperTriangular := fun _ _ hji ↦ hupper _ _ hji
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

private lemma upperTriangular_inv {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ i, Z i i = 1) (hupper : ∀ i j, j < i → Z i j = 0) :
    ∀ i j, j < i → Z⁻¹ i j = 0 := by
  have hunit := isUnit_of_unitriangular hdiag hupper
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hunit
  have hmul : Z⁻¹ * Z = 1 := Matrix.nonsing_inv_mul Z hdet
  intro i j hji
  obtain ⟨m, hm⟩ : ∃ m, j.1 = m := ⟨j.1, rfl⟩
  induction m using Nat.strong_induction_on generalizing j with
  | ind m ih =>
      subst hm
      have hentry : (Z⁻¹ * Z) i j = 0 := by
        rw [hmul, Matrix.one_apply_ne hji.ne']
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hentry
      rw [hdiag j, mul_one] at hentry
      have hrest : ∑ k ∈ Finset.univ.erase j, Z⁻¹ i k * Z k j = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        rcases lt_trichotomy k j with hlt | rfl | hgt
        · rw [ih k.1 hlt k (lt_trans hlt hji) rfl, zero_mul]
        · exact absurd rfl hkj
        · rw [hupper k j hgt, mul_zero]
      linarith

end MatrixCalculusHelpers

/-! ### 1. Evolution Equation and Iwasawa Component ODEs -/

section IwasawaFlowODEs

open scoped Matrix.Norms.Frobenius

/-- Matrix evolution identity `(\partial_t Q) Q^{-1} = R (\xi + \zeta + \theta) R^{-1}` for the
product `Q = R * D * Z` (`\ref{3-4a}`, `\ref{xi-zeta-theta-def}`). -/
theorem iwasawa_evolution_conjugate {d : ℕ}
    {R D Z : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hR_diff : DifferentiableAt ℝ R t) (hD_diff : DifferentiableAt ℝ D t)
    (hZ_diff : DifferentiableAt ℝ Z t)
    (hR_unit : IsUnit (R t)) (hD_unit : IsUnit (D t)) (hZ_unit : IsUnit (Z t)) :
    let Q := fun s ↦ R s * D s * Z s
    let ξ := deriv D t * (D t)⁻¹
    let ζ := D t * deriv Z t * (Z t)⁻¹ * (D t)⁻¹
    let θ := (R t)⁻¹ * deriv R t
    deriv Q t * (Q t)⁻¹ = R t * (ξ + ζ + θ) * (R t)⁻¹ := by
  intro Q ξ ζ θ
  have hR_det : IsUnit (R t).det := (Matrix.isUnit_iff_isUnit_det (R t)).mp hR_unit
  have hD_det : IsUnit (D t).det := (Matrix.isUnit_iff_isUnit_det (D t)).mp hD_unit
  have hZ_det : IsUnit (Z t).det := (Matrix.isUnit_iff_isUnit_det (Z t)).mp hZ_unit
  have hQ_inv : (Q t)⁻¹ = (Z t)⁻¹ * (D t)⁻¹ * (R t)⁻¹ := by
    have hmul : Q t * ((Z t)⁻¹ * (D t)⁻¹ * (R t)⁻¹) = 1 := by
      dsimp only [Q]
      calc
        R t * D t * Z t * ((Z t)⁻¹ * (D t)⁻¹ * (R t)⁻¹)
            = R t * D t * (Z t * (Z t)⁻¹) * (D t)⁻¹ * (R t)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = R t * (D t * (D t)⁻¹) * (R t)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (Z t) hZ_det, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = R t * (R t)⁻¹ := by rw [Matrix.mul_nonsing_inv (D t) hD_det, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv (R t) hR_det
    have hQ_unit : IsUnit (Q t) := (hR_unit.mul hD_unit).mul hZ_unit
    have hQ_det : IsUnit (Q t).det := (Matrix.isUnit_iff_isUnit_det (Q t)).mp hQ_unit
    rw [← Matrix.mul_one (Q t)⁻¹, ← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (Q t) hQ_det, Matrix.one_mul]
  have hQ_deriv : deriv Q t =
      deriv R t * D t * Z t + R t * deriv D t * Z t + R t * D t * deriv Z t := by
    have hRD : DifferentiableAt ℝ (fun s ↦ R s * D s) t :=
      matrix_differentiableAt_mul hR_diff hD_diff
    change deriv (fun s ↦ (R s * D s) * Z s) t = _
    rw [matrix_deriv_mul hRD hZ_diff, matrix_deriv_mul hR_diff hD_diff, Matrix.add_mul]
  have hterm1 : (deriv R t * D t * Z t) * ((Z t)⁻¹ * (D t)⁻¹ * (R t)⁻¹) =
      R t * θ * (R t)⁻¹ := by
    calc
      (deriv R t * D t * Z t) * ((Z t)⁻¹ * (D t)⁻¹ * (R t)⁻¹)
          = deriv R t * D t * (Z t * (Z t)⁻¹) * (D t)⁻¹ * (R t)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = deriv R t * (D t * (D t)⁻¹) * (R t)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (Z t) hZ_det, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (R t * (R t)⁻¹) * deriv R t * (R t)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (D t) hD_det, Matrix.mul_one,
              Matrix.mul_nonsing_inv (R t) hR_det, Matrix.one_mul]
      _ = R t * θ * (R t)⁻¹ := by
            dsimp only [θ]
            simp only [Matrix.mul_assoc]
  have hterm2 : (R t * deriv D t * Z t) * ((Z t)⁻¹ * (D t)⁻¹ * (R t)⁻¹) =
      R t * ξ * (R t)⁻¹ := by
    calc
      (R t * deriv D t * Z t) * ((Z t)⁻¹ * (D t)⁻¹ * (R t)⁻¹)
          = R t * deriv D t * (Z t * (Z t)⁻¹) * (D t)⁻¹ * (R t)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = R t * ξ * (R t)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (Z t) hZ_det, Matrix.mul_one]
            dsimp only [ξ]
            simp only [Matrix.mul_assoc]
  have hterm3 : (R t * D t * deriv Z t) * ((Z t)⁻¹ * (D t)⁻¹ * (R t)⁻¹) =
      R t * ζ * (R t)⁻¹ := by
    dsimp only [ζ]
    simp only [Matrix.mul_assoc]
  rw [hQ_deriv, hQ_inv, Matrix.add_mul, Matrix.add_mul, hterm1, hterm2, hterm3]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- The logarithmic diagonal velocity `\xi = (\partial_t D) D^{-1}` is a diagonal matrix
(`\ref{xi-zeta-theta-def}`). -/
theorem iwasawa_xi_isDiag {d : ℕ}
    {D : ℝ → Matrix (Fin d) (Fin d) ℝ} {dDiag : ℝ → Fin d → ℝ} {t : ℝ}
    (hD_diag : ∀ s, D s = Matrix.diagonal (dDiag s))
    (hd_ne : ∀ i, dDiag t i ≠ 0) :
    let ξ := deriv D t * (D t)⁻¹
    ∀ i j, i ≠ j → ξ i j = 0 := by
  intro ξ i j hij
  dsimp only [ξ]
  rw [diagonal_inv_eq (hD_diag t) hd_ne, Matrix.mul_diagonal]
  by_cases hdiff : DifferentiableAt ℝ D t
  · rw [matrix_deriv_apply hdiff i j]
    have hzero : (fun s ↦ D s i j) = fun _ ↦ (0 : ℝ) := by
      ext s
      simp [hD_diag s, hij]
    simp [hzero]
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    simp

/-- Entrywise formula `\xi = \mathrm{diag}(\partial_t d_i / d_i)` when `D` is differentiable at
`t` (`\ref{xi-zeta-theta-def}`). -/
theorem iwasawa_xi_eq_diagonal {d : ℕ}
    {D : ℝ → Matrix (Fin d) (Fin d) ℝ} {dDiag : ℝ → Fin d → ℝ} {t : ℝ}
    (hD_diag : ∀ s, D s = Matrix.diagonal (dDiag s))
    (hD_diff : DifferentiableAt ℝ D t)
    (hd_ne : ∀ i, dDiag t i ≠ 0) :
    deriv D t * (D t)⁻¹ =
      Matrix.diagonal fun i ↦ deriv (fun s ↦ dDiag s i) t / dDiag t i := by
  ext i j
  rw [diagonal_inv_eq (hD_diag t) hd_ne, Matrix.mul_diagonal, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    rw [matrix_deriv_apply hD_diff i i, div_eq_mul_inv]
    have hdiag_i : (fun s ↦ D s i i) = fun s ↦ dDiag s i := by
      ext s
      simp [hD_diag s]
    rw [hdiag_i]
  · rw [matrix_deriv_apply hD_diff i j]
    have hzero : (fun s ↦ D s i j) = fun _ ↦ (0 : ℝ) := by
      ext s
      simp [hD_diag s, hij]
    simp [hzero]

/-- The conjugated unitriangular velocity `\zeta = D (\partial_t Z) Z^{-1} D^{-1}` is strictly
upper triangular (`\ref{xi-zeta-theta-def}`). -/
theorem iwasawa_zeta_strictUpper {d : ℕ}
    {D Z : ℝ → Matrix (Fin d) (Fin d) ℝ} {dDiag : ℝ → Fin d → ℝ} {t : ℝ}
    (hD_diag : ∀ s, D s = Matrix.diagonal (dDiag s))
    (hd_ne : ∀ i, dDiag t i ≠ 0)
    (hZ_diag : ∀ s i, Z s i i = 1)
    (hZ_upper : ∀ s i j, j < i → Z s i j = 0) :
    let ζ := D t * deriv Z t * (Z t)⁻¹ * (D t)⁻¹
    ∀ i j, j ≤ i → ζ i j = 0 := by
  intro ζ i j hji
  dsimp only [ζ]
  have hdZ_strict : ∀ a b, b ≤ a → deriv Z t a b = 0 := by
    intro a b hba
    by_cases hdiff : DifferentiableAt ℝ Z t
    · rw [matrix_deriv_apply hdiff a b]
      rcases lt_or_eq_of_le hba with hlt | rfl
      · have hzero : (fun s ↦ Z s a b) = fun _ ↦ (0 : ℝ) := funext fun s ↦ hZ_upper s a b hlt
        simp [hzero]
      · have hone : (fun s ↦ Z s b b) = fun _ ↦ (1 : ℝ) := funext fun s ↦ hZ_diag s b
        simp [hone]
    · rw [deriv_zero_of_not_differentiableAt hdiff]
      rfl
  have hZinv_upper : ∀ a b, b < a → (Z t)⁻¹ a b = 0 :=
    upperTriangular_inv (hZ_diag t) (hZ_upper t)
  rw [diagonal_inv_eq (hD_diag t) hd_ne, hD_diag t,
    Matrix.mul_assoc (Matrix.diagonal (dDiag t)), Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hprod : (deriv Z t * (Z t)⁻¹) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k ≤ i
    · rw [hdZ_strict i k hki, zero_mul]
    · have hik : i < k := lt_of_not_ge hki
      rw [hZinv_upper k j (lt_of_le_of_lt hji hik), mul_zero]
  simp [hprod]

/-- The angular velocity `\theta = R^{-1} (\partial_t R)` along a smooth path in `O(d)` is
skew-symmetric (`\ref{xi-zeta-theta-def}`). -/
theorem iwasawa_theta_skew {d : ℕ}
    {R : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hR_diff : DifferentiableAt ℝ R t)
    (hR_orth : ∀ s, R s * (R s)ᵀ = 1) :
    let θ := (R t)⁻¹ * deriv R t
    θᵀ = -θ := by
  intro θ
  have hRtR : (R t)ᵀ * R t = 1 := mul_eq_one_comm.mp (hR_orth t)
  have hR_inv : (R t)⁻¹ = (R t)ᵀ := Matrix.inv_eq_right_inv (hR_orth t)
  have hderiv_orth : deriv (fun s ↦ R s * (R s)ᵀ) t = 0 := by
    have hone : (fun s ↦ R s * (R s)ᵀ) = fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) :=
      funext hR_orth
    rw [hone]
    exact deriv_const t (1 : Matrix (Fin d) (Fin d) ℝ)
  rw [matrix_deriv_mul hR_diff (matrix_differentiableAt_transpose hR_diff),
    matrix_deriv_transpose hR_diff] at hderiv_orth
  have hmul := congrArg (fun M ↦ (R t)ᵀ * M * R t) hderiv_orth
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.mul_assoc] at hmul
  have hleft : (R t)ᵀ * (deriv R t * ((R t)ᵀ * R t)) = (R t)ᵀ * deriv R t := by
    rw [hRtR, Matrix.mul_one]
  have hright : (R t)ᵀ * (R t * ((deriv R t)ᵀ * R t)) = (deriv R t)ᵀ * R t := by
    rw [← Matrix.mul_assoc (R t)ᵀ (R t), hRtR, Matrix.one_mul]
  rw [hleft, hright] at hmul
  dsimp only [θ]
  rw [hR_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_right hmul

/-- Uniqueness of the Lie decomposition `X = \xi + \zeta + \theta` identifies the Iwasawa
velocities with `diagPart X`, `strictUpperPart X`, and `skewPart X` (`\ref{3-4a}`). -/
theorem iwasawa_components_eq_lieParts {d : ℕ}
    {R D Z A : ℝ → Matrix (Fin d) (Fin d) ℝ} {dDiag : ℝ → Fin d → ℝ} {t : ℝ}
    (hR_diff : DifferentiableAt ℝ R t) (hD_diff : DifferentiableAt ℝ D t)
    (hZ_diff : DifferentiableAt ℝ Z t)
    (hR_orth : ∀ s, R s * (R s)ᵀ = 1)
    (hD_diag : ∀ s, D s = Matrix.diagonal (dDiag s))
    (hd_ne : ∀ i, dDiag t i ≠ 0)
    (hZ_diag : ∀ s i, Z s i i = 1)
    (hZ_upper : ∀ s i j, j < i → Z s i j = 0)
    (hODE : deriv (fun s ↦ R s * D s * Z s) t = A t * (R t * D t * Z t)) :
    let ξ := deriv D t * (D t)⁻¹
    let ζ := D t * deriv Z t * (Z t)⁻¹ * (D t)⁻¹
    let θ := (R t)⁻¹ * deriv R t
    let X := (R t)⁻¹ * A t * R t
    ξ = diagPart X ∧ ζ = strictUpperPart X ∧ θ = skewPart X := by
  intro ξ ζ θ X
  have hRtR : (R t)ᵀ * R t = 1 := mul_eq_one_comm.mp (hR_orth t)
  have hR_unit : IsUnit (R t) := ⟨⟨R t, (R t)ᵀ, hR_orth t, hRtR⟩, rfl⟩
  have hD_unit : IsUnit (D t) := isUnit_of_diagonal_ne_zero (hD_diag t) hd_ne
  have hZ_unit : IsUnit (Z t) := isUnit_of_unitriangular (hZ_diag t) (hZ_upper t)
  have hQ_unit : IsUnit (R t * D t * Z t) := (hR_unit.mul hD_unit).mul hZ_unit
  have hQ_det : IsUnit (R t * D t * Z t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ_unit
  have hR_det : IsUnit (R t).det := (Matrix.isUnit_iff_isUnit_det (R t)).mp hR_unit
  have hA : A t = deriv (fun s ↦ R s * D s * Z s) t * (R t * D t * Z t)⁻¹ := by
    rw [hODE, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_det, Matrix.mul_one]
  have hconj := iwasawa_evolution_conjugate hR_diff hD_diff hZ_diff hR_unit hD_unit hZ_unit
  dsimp only at hconj
  have hX : ξ + ζ + θ = X := by
    dsimp only [X]
    rw [hA, hconj]
    symm
    calc
      (R t)⁻¹ * (R t * (deriv D t * (D t)⁻¹ + D t * deriv Z t * (Z t)⁻¹ * (D t)⁻¹ +
          (R t)⁻¹ * deriv R t) * (R t)⁻¹) * R t
          = ((R t)⁻¹ * R t) * (deriv D t * (D t)⁻¹ + D t * deriv Z t * (Z t)⁻¹ * (D t)⁻¹ +
              (R t)⁻¹ * deriv R t) * ((R t)⁻¹ * R t) := by
            simp only [Matrix.mul_assoc]
      _ = deriv D t * (D t)⁻¹ + D t * deriv Z t * (Z t)⁻¹ * (D t)⁻¹ +
            (R t)⁻¹ * deriv R t := by
            rw [Matrix.nonsing_inv_mul (R t) hR_det, Matrix.one_mul, Matrix.mul_one]
  exact lie_decomposition_unique hX
    (iwasawa_xi_isDiag hD_diag hd_ne)
    (iwasawa_zeta_strictUpper hD_diag hd_ne hZ_diag hZ_upper)
    (iwasawa_theta_skew hR_diff hR_orth)

/-- Decoupled evolution equation `\partial_t D = \xi D` for the positive diagonal factor
(`\ref{3-5}`). -/
theorem iwasawa_diag_ode {d : ℕ} {D : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hD_unit : IsUnit (D t)) :
    deriv D t = (deriv D t * (D t)⁻¹) * D t := by
  have hD_det : IsUnit (D t).det := (Matrix.isUnit_iff_isUnit_det (D t)).mp hD_unit
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (D t) hD_det, Matrix.mul_one]

/-- Scalar ODE `\partial_t d_k = \xi_{kk} d_k` for each diagonal entry (`\ref{3-5}`). -/
theorem iwasawa_diagEntry_ode {d : ℕ}
    {D : ℝ → Matrix (Fin d) (Fin d) ℝ} {dDiag : ℝ → Fin d → ℝ} {t : ℝ}
    (hD_diag : ∀ s, D s = Matrix.diagonal (dDiag s))
    (hD_diff : DifferentiableAt ℝ D t)
    (hd_ne : ∀ i, dDiag t i ≠ 0) (k : Fin d) :
    deriv (fun s ↦ dDiag s k) t = (deriv D t * (D t)⁻¹) k k * dDiag t k := by
  rw [iwasawa_xi_eq_diagonal hD_diag hD_diff hd_ne, Matrix.diagonal_apply_eq,
    div_mul_cancel₀ _ (hd_ne k)]

/-- Evolution equation `\partial_t Z = D^{-1} \zeta D Z` for the upper unitriangular factor
(`\ref{3-6}`). -/
theorem iwasawa_unitriangular_ode {d : ℕ}
    {D Z : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hD_unit : IsUnit (D t)) (hZ_unit : IsUnit (Z t)) :
    deriv Z t = (D t)⁻¹ * (D t * deriv Z t * (Z t)⁻¹ * (D t)⁻¹) * D t * Z t := by
  have hD_det : IsUnit (D t).det := (Matrix.isUnit_iff_isUnit_det (D t)).mp hD_unit
  have hZ_det : IsUnit (Z t).det := (Matrix.isUnit_iff_isUnit_det (Z t)).mp hZ_unit
  symm
  calc
    (D t)⁻¹ * (D t * deriv Z t * (Z t)⁻¹ * (D t)⁻¹) * D t * Z t
        = ((D t)⁻¹ * D t) * deriv Z t * ((Z t)⁻¹ * ((D t)⁻¹ * D t) * Z t) := by
          simp only [Matrix.mul_assoc]
    _ = deriv Z t := by
          rw [Matrix.nonsing_inv_mul (D t) hD_det, Matrix.one_mul, Matrix.mul_one,
            Matrix.nonsing_inv_mul (Z t) hZ_det, Matrix.mul_one]

/-- Evolution equation `\partial_t R = R \theta` for the orthogonal factor (`\ref{3-7}`). -/
theorem iwasawa_orthogonal_ode {d : ℕ} {R : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hR_unit : IsUnit (R t)) :
    deriv R t = R t * ((R t)⁻¹ * deriv R t) := by
  have hR_det : IsUnit (R t).det := (Matrix.isUnit_iff_isUnit_det (R t)).mp hR_unit
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (R t) hR_det, Matrix.one_mul]

end IwasawaFlowODEs

/-! ### 2. Diagonal Exponential Solution and Reduction of Multi-Dimensional GLE -/

section DiagonalGLEReduction

/-- Exponential solution `d_k(T) = \exp(\int_0^T \xi_k(t)\,dt)` to the scalar multiplicative
ODE `\partial_t d_k = \xi_k d_k` with `d_k(0) = 1` (`\ref{3-5}`). -/
theorem iwasawaDiagEntry_eq_exp_integral {d : ℕ}
    (dDiag ξ_vec : ℝ → Fin d → ℝ) (k : Fin d)
    (hpos : ∀ t, 0 < dDiag t k)
    (hdiff : Differentiable ℝ (fun s ↦ dDiag s k))
    (hcont : Continuous (fun t ↦ ξ_vec t k))
    (hode : ∀ t, deriv (fun s ↦ dDiag s k) t = ξ_vec t k * dDiag t k)
    (h0 : dDiag 0 k = 1) (T : ℝ) :
    dDiag T k = Real.exp (∫ t in (0 : ℝ)..T, ξ_vec t k) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (dDiag t k) - ∫ s in (0 : ℝ)..t, ξ_vec s k
  have hg_deriv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hlog : HasDerivAt (fun s ↦ Real.log (dDiag s k)) (ξ_vec t k) t := by
      have h1 := (hdiff t).hasDerivAt.log (hpos t).ne'
      rw [hode t, mul_div_cancel_right₀ _ (hpos t).ne'] at h1
      exact h1
    have hint : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, ξ_vec s k) (ξ_vec t k) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    have hsub := hlog.sub hint
    rw [sub_self] at hsub
    exact hsub
  have hg_const : g T = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) T 0
  have hg0 : g 0 = 0 := by
    simp [g, h0]
  have hlogT : Real.log (dDiag T k) = ∫ s in (0 : ℝ)..T, ξ_vec s k :=
    sub_eq_zero.mp (hg_const.trans hg0)
  rw [← hlogT, Real.exp_log (hpos T)]

/-- Generalized Lyapunov exponent written in terms of the Iwasawa logarithmic growth rates
`\xi_k` (`\ref{w-xi-def}`):
`w_\xi(\eta) = \lim_{T \to \infty} \frac{1}{T} \ln \mathbb{E}[\exp(\int_0^T \sum_k \xi_k(t)
\eta_k\,dt)]`. -/
@[expose] def diagGLE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (ξ_vec : ℝ → Fin d → Ω → ℝ) (η : Fin d → ℝ) : ℝ :=
  limUnder atTop fun T : ℝ ↦
    T⁻¹ * Real.log (∫ ω, Real.exp (∫ t in (0 : ℝ)..T, ∑ k : Fin d, ξ_vec t k ω * η k) ∂μ)

/-- Unfolding lemma for `diagGLE`. -/
theorem diagGLE_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (ξ_vec : ℝ → Fin d → Ω → ℝ) (η : Fin d → ℝ) :
    diagGLE μ ξ_vec η =
      limUnder atTop fun T : ℝ ↦
        T⁻¹ * Real.log (∫ ω, Real.exp (∫ t in (0 : ℝ)..T, ∑ k : Fin d, ξ_vec t k ω * η k) ∂μ) :=
  rfl

/-- Reduction of the Iwasawa diagonal GLE `w_D(\eta)` to the log-rate functional `w_\xi(\eta)`
whenever `D_k(T) = \exp(\int_0^T \xi_k(t)\,dt)` (`\ref{w-xi-def}`). -/
theorem iwasawaGLE_eq_diagGLE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (Q : ℝ → Ω → GL (Fin d) ℝ) (ξ_vec : ℝ → Fin d → Ω → ℝ) (η : Fin d → ℝ)
    (hdiag : ∀ T ω k, iwasawaDiagEntry (Q T ω) k = Real.exp (∫ t in (0 : ℝ)..T, ξ_vec t k ω))
    (hint : ∀ T ω k, IntervalIntegrable (fun t ↦ ξ_vec t k ω) volume 0 T) :
    iwasawaGLE μ Q η = diagGLE μ ξ_vec η := by
  rw [iwasawaGLE_def, diagGLE_def]
  congr 1
  ext T
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hprod : ∏ k : Fin d, iwasawaDiagEntry (Q T ω) k ^ η k =
      Real.exp (∑ k : Fin d, ∫ t in (0 : ℝ)..T, ξ_vec t k ω * η k) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hdiag T ω k, ← Real.exp_mul, ← intervalIntegral.integral_mul_const (η k)]
  have hsum_int : ∀ s : Finset (Fin d),
      (∑ k ∈ s, ∫ t in (0 : ℝ)..T, ξ_vec t k ω * η k) =
        ∫ t in (0 : ℝ)..T, ∑ k ∈ s, ξ_vec t k ω * η k := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        have hadd := intervalIntegral.integral_add ((hint T ω a).mul_const (η a))
          (IntervalIntegrable.sum s fun k _ ↦ (hint T ω k).mul_const (η k))
        simp only [Finset.sum_apply] at hadd
        rw [Finset.sum_insert ha, ih, ← hadd]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp [Finset.sum_insert ha]
  rw [hprod, hsum_int Finset.univ]

/-- Reduction of `iwasawaGLE` to `diagGLE` directly from the diagonal ODEs
`\partial_t D_k = \xi_k D_k` with `D_k(0) = 1` (`\ref{3-5}`, `\ref{w-xi-def}`). -/
theorem iwasawaGLE_eq_diagGLE_of_ode {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (Q : ℝ → Ω → GL (Fin d) ℝ) (ξ_vec : ℝ → Fin d → Ω → ℝ) (η : Fin d → ℝ)
    (hdiff : ∀ ω k, Differentiable ℝ (fun s ↦ iwasawaDiagEntry (Q s ω) k))
    (hcont : ∀ ω k, Continuous (fun t ↦ ξ_vec t k ω))
    (hode : ∀ t ω k,
      deriv (fun s ↦ iwasawaDiagEntry (Q s ω) k) t =
        ξ_vec t k ω * iwasawaDiagEntry (Q t ω) k)
    (h0 : ∀ ω k, iwasawaDiagEntry (Q 0 ω) k = 1) :
    iwasawaGLE μ Q η = diagGLE μ ξ_vec η :=
  iwasawaGLE_eq_diagGLE μ Q ξ_vec η
    (fun T ω k ↦
      iwasawaDiagEntry_eq_exp_integral (fun s j ↦ iwasawaDiagEntry (Q s ω) j)
        (fun s j ↦ ξ_vec s j ω) k (fun s ↦ iwasawaDiagEntry_pos (Q s ω) k)
        (hdiff ω k) (hcont ω k) (fun s ↦ hode s ω k) (h0 ω k) T)
    (fun T ω k ↦ (hcont ω k).intervalIntegrable 0 T)

end DiagonalGLEReduction

/-! ### 3. Gauge Covariant Derivative Conjugation -/

section GaugeCovariantConjugation

open scoped ContDiff Matrix.Norms.Frobenius

/-- First-order gauge covariant derivative conjugation identity
`\partial_t (R(t) F(t) R(t)^{-1}) = R(t) (D_t F(t)) R(t)^{-1}` along any invertible solution
to `\partial_t R = R \theta` (`\ref{deriv-of-RFR}`, `\ref{long-deriv}`). -/
theorem deriv_conj_eq_conj_gaugeCovDeriv {d : ℕ}
    {R θ F : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hR_diff : DifferentiableAt ℝ R t)
    (hR_unit : IsUnit (R t))
    (hR_ode : deriv R t = R t * θ t)
    (hF_diff : DifferentiableAt ℝ F t) :
    deriv (fun s ↦ R s * F s * (R s)⁻¹) t = R t * gaugeCovDeriv θ F t * (R t)⁻¹ := by
  have hR_det : IsUnit (R t).det := (Matrix.isUnit_iff_isUnit_det (R t)).mp hR_unit
  have hRinv_diff : DifferentiableAt ℝ (fun s ↦ (R s)⁻¹) t :=
    matrix_differentiableAt_inv hR_diff hR_unit
  have hRinv_deriv : deriv (fun s ↦ (R s)⁻¹) t = -(θ t * (R t)⁻¹) := by
    rw [matrix_deriv_inv hR_diff hR_unit, hR_ode]
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (R t) hR_det, Matrix.one_mul]
  have hRF_diff : DifferentiableAt ℝ (fun s ↦ R s * F s) t :=
    matrix_differentiableAt_mul hR_diff hF_diff
  rw [matrix_deriv_mul hRF_diff hRinv_diff, matrix_deriv_mul hR_diff hF_diff, hR_ode, hRinv_deriv]
  rw [gaugeCovDeriv_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

private lemma iterGaugeCovDeriv_contDiff {d : ℕ}
    {θ F : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hF : ContDiff ℝ ∞ F) (p : ℕ) :
    ContDiff ℝ ∞ (iterGaugeCovDeriv θ p F) := by
  induction p with
  | zero => exact hF
  | succ p ih =>
      rw [iterGaugeCovDeriv_succ]
      have hd : ContDiff ℝ ∞ (deriv (iterGaugeCovDeriv θ p F)) :=
        (contDiff_infty_iff_deriv.mp ih).2
      have hcomm : ContDiff ℝ ∞
          (fun s ↦ θ s * iterGaugeCovDeriv θ p F s - iterGaugeCovDeriv θ p F s * θ s) :=
        (hθ.mul ih).sub (ih.mul hθ)
      exact hd.add hcomm

/-- Arbitrary-order gauge covariant derivative conjugation identity
`\partial_t^p (R(t) F(t) R(t)^{-1}) = R(t) (D_t^p F(t)) R(t)^{-1}` (`\ref{4-8}`). -/
theorem iterDeriv_conj_eq_conj_iterGaugeCovDeriv {d : ℕ}
    {R θ F : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hR_diff : Differentiable ℝ R)
    (hR_unit : ∀ s, IsUnit (R s))
    (hR_ode : ∀ s, deriv R s = R s * θ s)
    (hθ : ContDiff ℝ ∞ θ)
    (hF : ContDiff ℝ ∞ F)
    (p : ℕ) (t : ℝ) :
    iteratedDeriv p (fun s ↦ R s * F s * (R s)⁻¹) t =
      R t * iterGaugeCovDeriv θ p F t * (R t)⁻¹ := by
  induction p generalizing t with
  | zero =>
      simp only [iteratedDeriv_zero, iterGaugeCovDeriv_zero]
  | succ p ih =>
      rw [iteratedDeriv_succ, iterGaugeCovDeriv_succ]
      have hfun : iteratedDeriv p (fun s ↦ R s * F s * (R s)⁻¹) =
          fun s ↦ R s * iterGaugeCovDeriv θ p F s * (R s)⁻¹ :=
        funext ih
      rw [hfun]
      have hG_diff : DifferentiableAt ℝ (iterGaugeCovDeriv θ p F) t :=
        ((iterGaugeCovDeriv_contDiff hθ hF p).differentiable (by simp)) t
      exact deriv_conj_eq_conj_gaugeCovDeriv (hR_diff t) (hR_unit t) (hR_ode t) hG_diff

end GaugeCovariantConjugation

end Papers.arxiv_2203_00478
