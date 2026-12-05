module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01390.SimplexMesh
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Compact

/-!
# Discrete Nonlinear ROF Variational System and Newton Linearization

This module formalizes the finite element discretization `\eqref{eq:weakhfull}` of the regularized
primal-dual ROF system (together with its unconditional existence and uniqueness), the discrete
Newton residual system `\eqref{eq:weakhnewton}`, step update `\eqref{eq:updateh}`, symmetric
bilinear form $a_{\mathbf{r}}$, residual functional $\ell$, and variational equivalence
`\eqref{eq:weakh}` from Section 3 of Xue-Cheng Tai, Ragnar Winther, Xiaodi
Zhang, and Weiying Zheng, *A Uniform Preconditioner for a Newton Algorithm for Total-Variation
Minimization and Minimum-surface Problems* (`arXiv:2208.01390v1`).

## Main declarations

* `Papers.arxiv_2208_01390.SolvesDiscreteROF`,
  `Papers.arxiv_2208_01390.solvesDiscreteROF_iff_minimizes_regROFEnergy`, and
  `Papers.arxiv_2208_01390.existsUnique_solvesDiscreteROF`: the discrete nonlinear primal-dual
  system `\eqref{eq:weakhfull}` and its unconditional unique solvability.
* `Papers.arxiv_2208_01390.discreteResidualP`, `Papers.arxiv_2208_01390.discreteResidualU`,
  `Papers.arxiv_2208_01390.discreteResidualLam`, `Papers.arxiv_2208_01390.discreteNewtonRhs`,
  `Papers.arxiv_2208_01390.discreteNewtonStepUpdate`,
  `Papers.arxiv_2208_01390.SolvesDiscreteNewtonStep`,
  `Papers.arxiv_2208_01390.discreteSaddleForm`,
  `Papers.arxiv_2208_01390.discreteSaddleForm_symm`, and
  `Papers.arxiv_2208_01390.solvesDiscreteNewtonStep_iff`: the discrete Newton linearization
  `\eqref{eq:weakhnewton}`--`\eqref{eq:weakh}` and symmetry of $a_{\mathbf{r}}$.

## Source correspondence

* Section 3 (`\label{sec:fem}`, `ROF20211230.tex`, lines 304--396):
  * `\eqref{eq:weakhfull}` (lines 308--317): `SolvesDiscreteROF`,
    `solvesDiscreteROF_iff_minimizes_regROFEnergy`, `existsUnique_solvesDiscreteROF`.
  * `\eqref{eq:weakhnewton}`--`\eqref{eq:weakh}` (lines 325--392): `discreteResidualP`,
    `discreteResidualU`, `discreteResidualLam`, `SolvesDiscreteNewtonStep`,
    `discreteNewtonStepUpdate`, `discreteSaddleForm`, `discreteNewtonRhs`,
    `discreteSaddleForm_symm`, `solvesDiscreteNewtonStep_iff`.

## Formalization Notes

None. Note that while `ROF20211230.tex` (lines 315--317) assumes without proof that the discrete
nonlinear system `\eqref{eq:weakhfull}` has a unique solution, `existsUnique_solvesDiscreteROF`
proves unique solvability unconditionally from strict convexity and coercivity of `regROFEnergy`
on the finite-dimensional space $U_h$ combined with $\nabla U_h \subseteq \mathbf{V}_h$.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

section DiscreteFormulation

/-- The discrete nonlinear primal-dual finite element system `\eqref{eq:weakhfull}`
(`ROF20211230.tex`, lines 308--314) for
$(\mathbf{p}_h, u_h, \boldsymbol{\lambda}_h) \in \mathbf{V}_h \times U_h \times \mathbf{W}_h$. -/
def SolvesDiscreteROF {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_h : piecewiseConstVecSubspace Ω mesh)
    (u_h : lagrangeP1Subspace Ω mesh)
    (lam_h : multiplierFESubspace Ω mesh) : Prop :=
  (∀ q_h : piecewiseConstVecSubspace Ω mesh,
      ⟪regFluxLp Ω α β hβ p_h.1, q_h.1⟫_ℝ - ⟪lam_h.1, q_h.1⟫_ℝ = 0) ∧
    (∀ v_h : lagrangeP1Subspace Ω mesh,
      ⟪TauCeti.W1p.value u_h.1, TauCeti.W1p.value v_h.1⟫_ℝ +
          ⟪lam_h.1, TauCeti.W1p.gradient v_h.1⟫_ℝ =
        ⟪f, TauCeti.W1p.value v_h.1⟫_ℝ) ∧
    (∀ mu_h : multiplierFESubspace Ω mesh,
      -⟪p_h.1, mu_h.1⟫_ℝ + ⟪TauCeti.W1p.gradient u_h.1, mu_h.1⟫_ℝ = 0)

/-- Definitional formula for `SolvesDiscreteROF`. -/
theorem solvesDiscreteROF_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_h : piecewiseConstVecSubspace Ω mesh)
    (u_h : lagrangeP1Subspace Ω mesh)
    (lam_h : multiplierFESubspace Ω mesh) :
    SolvesDiscreteROF Ω mesh α β hβ f p_h u_h lam_h =
      ((∀ q_h : piecewiseConstVecSubspace Ω mesh,
          ⟪regFluxLp Ω α β hβ p_h.1, q_h.1⟫_ℝ - ⟪lam_h.1, q_h.1⟫_ℝ = 0) ∧
        (∀ v_h : lagrangeP1Subspace Ω mesh,
          ⟪TauCeti.W1p.value u_h.1, TauCeti.W1p.value v_h.1⟫_ℝ +
              ⟪lam_h.1, TauCeti.W1p.gradient v_h.1⟫_ℝ =
            ⟪f, TauCeti.W1p.value v_h.1⟫_ℝ) ∧
        (∀ mu_h : multiplierFESubspace Ω mesh,
          -⟪p_h.1, mu_h.1⟫_ℝ + ⟪TauCeti.W1p.gradient u_h.1, mu_h.1⟫_ℝ = 0)) :=
  by rfl

private lemma regROFEnergy_eq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (α β : ℝ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Ω 2) :
    regROFEnergy Ω α β f u =
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient u x)) +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.value u - f‖ ^ 2 := by
  rw [regROFEnergy_def, integral_sub_sq_eq_norm_sq]

private lemma hasDerivAt_congr_pair {f g : ℝ → ℝ} {a b x : ℝ}
    (hfg : f = g) (hab : a = b) (h : HasDerivAt f a x) : HasDerivAt g b x := by
  subst hfg; subst hab; exact h

private lemma hasDerivAt_regROFEnergy_subspace {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Ω 2) :
    HasDerivAt (fun t : ℝ ↦ regROFEnergy Ω α β f (u + t • v))
      (⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ +
        ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ) 0 := by
  have htv_eq :
      (fun t : ℝ ↦
        α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient (u + t • v) x)) =
      fun t : ℝ ↦
        α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient u x + t • TauCeti.W1p.gradient v x) := by
    ext t
    congr 1
    refine integral_congr_ae ?_
    have hgrad : TauCeti.W1p.gradient (u + t • v) =
        TauCeti.W1p.gradient u + t • TauCeti.W1p.gradient v := by
      rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
    rw [hgrad]
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u) (t • TauCeti.W1p.gradient v),
      Lp.coeFn_smul t (TauCeti.W1p.gradient v)] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
  have htv_val :
      α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪regUnitFlux β (TauCeti.W1p.gradient u x), TauCeti.W1p.gradient v x⟫_ℝ =
        ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ :=
    calc
      α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪regUnitFlux β (TauCeti.W1p.gradient u x), TauCeti.W1p.gradient v x⟫_ℝ
        = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            α * ⟪regUnitFlux β (TauCeti.W1p.gradient u x), TauCeti.W1p.gradient v x⟫_ℝ :=
          (integral_const_mul α _).symm
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u) x, TauCeti.W1p.gradient v x⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [regFluxLp_ae Ω α β hβ (TauCeti.W1p.gradient u)] with x hx
          exact (real_inner_smul_left _ _ α).symm.trans
            (congrArg (⟪·, _⟫_ℝ) ((regFlux_def α β _).symm.trans hx.symm))
      _ = ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ := rfl
  have htv_deriv :
      HasDerivAt (fun t : ℝ ↦
          α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient (u + t • v) x))
        ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ 0 :=
    hasDerivAt_congr_pair htv_eq.symm htv_val
      ((hasDerivAt_tvIntegral Ω hβ
        (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)).const_mul α)
  have hfid_eq :
      (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u + t • v) - f‖ ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (‖TauCeti.W1p.value u - f‖ ^ 2 +
        2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ * t +
        ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2) := by
    ext t
    let a := TauCeti.W1p.value u - f
    let b := TauCeti.W1p.value v
    have hval : TauCeti.W1p.value (u + t • v) - f = a + t • b := by
      dsimp only [a, b]
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
      abel
    have hexp : ‖a + t • b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ * t + ‖b‖ ^ 2 * t ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    exact congrArg ((1 / 2 : ℝ) * ·) ((congrArg (fun z ↦ ‖z‖ ^ 2) hval).trans hexp)
  have hfid_deriv :
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u + t • v) - f‖ ^ 2)
        ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ 0 := by
    have hlin : HasDerivAt
        (fun t : ℝ ↦ ‖TauCeti.W1p.value u - f‖ ^ 2 +
          2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ * t)
        (2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (‖TauCeti.W1p.value u - f‖ ^ 2)).fun_add
        ((hasDerivAt_id' 0).const_mul
          (2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ))
      simpa only [zero_add, mul_one] using h
    have hquad : HasDerivAt (fun t : ℝ ↦ ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2) 0 0 := by
      have h := ((hasDerivAt_id' 0).pow 2).const_mul (‖TauCeti.W1p.value v‖ ^ 2)
      have h' : HasDerivAt (fun t : ℝ ↦ ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2)
          (‖TauCeti.W1p.value v‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1)) 0 := by
        simpa only [Pi.pow_apply] using h
      exact hasDerivAt_congr_pair rfl (by ring) h'
    have hcomb : HasDerivAt
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (‖TauCeti.W1p.value u - f‖ ^ 2 +
          2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ * t +
          ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2))
        ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ 0 :=
      hasDerivAt_congr_pair rfl (by ring) ((hlin.fun_add hquad).const_mul (1 / 2 : ℝ))
    exact hasDerivAt_congr_pair hfid_eq.symm rfl hcomb
  have hφ_eq : (fun t : ℝ ↦ regROFEnergy Ω α β f (u + t • v)) = fun t : ℝ ↦
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient (u + t • v) x)) +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u + t • v) - f‖ ^ 2 := by
    ext t
    exact regROFEnergy_eq Ω α β f (u + t • v)
  exact hasDerivAt_congr_pair hφ_eq.symm rfl (htv_deriv.fun_add hfid_deriv)

/-- Equivalence between `\eqref{eq:weakhfull}` and minimizing `regROFEnergy` over $U_h$ together
with $\mathbf{p}_h = \nabla u_h$ and
$\boldsymbol{\lambda}_h = \alpha \mathbf{p}_h / |\mathbf{p}_h|_\beta$. -/
theorem solvesDiscreteROF_iff_minimizes_regROFEnergy {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_h : piecewiseConstVecSubspace Ω mesh)
    (u_h : lagrangeP1Subspace Ω mesh)
    (lam_h : multiplierFESubspace Ω mesh) :
    SolvesDiscreteROF Ω mesh α β hβ f p_h u_h lam_h ↔
      p_h.1 = TauCeti.W1p.gradient u_h.1 ∧
        lam_h.1 = regFluxLp Ω α β hβ p_h.1 ∧
        ∀ v_h : lagrangeP1Subspace Ω mesh,
          regROFEnergy Ω α β f u_h.1 ≤ regROFEnergy Ω α β f v_h.1 := by
  have hgrad_mem : TauCeti.W1p.gradient u_h.1 ∈ piecewiseConstVecSubspace Ω mesh :=
    gradient_mem_piecewiseConstVecSubspace hmesh u_h.2
  have hflux_mem : regFluxLp Ω α β hβ p_h.1 ∈ piecewiseConstVecSubspace Ω mesh :=
    regFluxLp_mem_piecewiseConstVecSubspace α hβ p_h.2
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hp : p_h.1 = TauCeti.W1p.gradient u_h.1 := by
      have hdiff := h3 ⟨TauCeti.W1p.gradient u_h.1 - p_h.1, sub_mem hgrad_mem p_h.2⟩
      have hsq : ⟪TauCeti.W1p.gradient u_h.1 - p_h.1,
          TauCeti.W1p.gradient u_h.1 - p_h.1⟫_ℝ = 0 := by
        rw [inner_sub_left]
        dsimp only at hdiff
        linarith only [hdiff]
      exact (sub_eq_zero.mp (inner_self_eq_zero.mp hsq)).symm
    have hlam : lam_h.1 = regFluxLp Ω α β hβ p_h.1 := by
      have hdiff := h1 ⟨regFluxLp Ω α β hβ p_h.1 - lam_h.1, sub_mem hflux_mem lam_h.2⟩
      have hsq : ⟪regFluxLp Ω α β hβ p_h.1 - lam_h.1,
          regFluxLp Ω α β hβ p_h.1 - lam_h.1⟫_ℝ = 0 := by
        rw [inner_sub_left]
        dsimp only at hdiff
        linarith only [hdiff]
      exact (sub_eq_zero.mp (inner_self_eq_zero.mp hsq)).symm
    refine ⟨hp, hlam, fun v_h ↦ ?_⟩
    have htv := tvIntegral_sub_ge_inner Ω hα.le hβ
      (TauCeti.W1p.gradient u_h.1) (TauCeti.W1p.gradient v_h.1)
    have hfid :
        ⟪TauCeti.W1p.value u_h.1 - f,
            TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1⟫_ℝ ≤
          (1 / 2 : ℝ) * ‖TauCeti.W1p.value v_h.1 - f‖ ^ 2 -
            (1 / 2 : ℝ) * ‖TauCeti.W1p.value u_h.1 - f‖ ^ 2 := by
      have hid :
          ‖TauCeti.W1p.value v_h.1 - f‖ ^ 2 - ‖TauCeti.W1p.value u_h.1 - f‖ ^ 2 =
            2 * ⟪TauCeti.W1p.value u_h.1 - f,
                TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1⟫_ℝ +
              ‖TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1‖ ^ 2 := by
        have hsplit : TauCeti.W1p.value v_h.1 - f =
            (TauCeti.W1p.value u_h.1 - f) +
              (TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1) := by abel
        rw [hsplit, norm_add_sq_real]
        ring
      linarith only [hid, sq_nonneg ‖TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1‖]
    have hel := h2 (v_h - u_h)
    have hval_sub : TauCeti.W1p.value (v_h - u_h).1 =
        TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1 := by
      change TauCeti.W1p.value (v_h.1 - u_h.1) = _
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
    have hgrad_sub : TauCeti.W1p.gradient (v_h - u_h).1 =
        TauCeti.W1p.gradient v_h.1 - TauCeti.W1p.gradient u_h.1 :=
      TauCeti.W1p.gradient_sub v_h.1 u_h.1
    have hel1 : ⟪TauCeti.W1p.value u_h.1, TauCeti.W1p.value (v_h - u_h).1⟫_ℝ =
        ⟪TauCeti.W1p.value u_h.1, TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1⟫_ℝ :=
      congrArg (⟪TauCeti.W1p.value u_h.1, ·⟫_ℝ) hval_sub
    have hel2 : ⟪lam_h.1, TauCeti.W1p.gradient (v_h - u_h).1⟫_ℝ =
        ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u_h.1),
          TauCeti.W1p.gradient v_h.1 - TauCeti.W1p.gradient u_h.1⟫_ℝ :=
      congrArg₂ (⟪·, ·⟫_ℝ) (hlam.trans (congrArg (regFluxLp Ω α β hβ) hp)) hgrad_sub
    have hel3 : ⟪f, TauCeti.W1p.value (v_h - u_h).1⟫_ℝ =
        ⟪f, TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1⟫_ℝ :=
      congrArg (⟪f, ·⟫_ℝ) hval_sub
    have hzero : ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u_h.1),
          TauCeti.W1p.gradient v_h.1 - TauCeti.W1p.gradient u_h.1⟫_ℝ +
        ⟪TauCeti.W1p.value u_h.1 - f,
          TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1⟫_ℝ = 0 := by
      have hsub_in := inner_sub_left (𝕜 := ℝ) (TauCeti.W1p.value u_h.1) f
        (TauCeti.W1p.value v_h.1 - TauCeti.W1p.value u_h.1)
      linarith only [hel, hel1, hel2, hel3, hsub_in]
    linarith only [htv, hfid, hzero,
      regROFEnergy_eq Ω α β f u_h.1, regROFEnergy_eq Ω α β f v_h.1]
  · rintro ⟨hp, hlam, hmin⟩
    refine ⟨fun q_h ↦ by rw [hlam, sub_self], fun v_h ↦ ?_, fun mu_h ↦ by rw [hp]; ring⟩
    have hloc : IsLocalMin (fun t : ℝ ↦ regROFEnergy Ω α β f (u_h.1 + t • v_h.1)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (u_h + t • v_h)
    have hzero : ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u_h.1), TauCeti.W1p.gradient v_h.1⟫_ℝ +
        ⟪TauCeti.W1p.value u_h.1 - f, TauCeti.W1p.value v_h.1⟫_ℝ = 0 := by
      rw [← (hasDerivAt_regROFEnergy_subspace Ω α hβ f u_h.1 v_h.1).deriv]
      exact hloc.deriv_eq_zero
    have hlam_in : ⟪lam_h.1, TauCeti.W1p.gradient v_h.1⟫_ℝ =
        ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u_h.1), TauCeti.W1p.gradient v_h.1⟫_ℝ :=
      congrArg (⟪·, TauCeti.W1p.gradient v_h.1⟫_ℝ) (hlam.trans (congrArg (regFluxLp Ω α β hβ) hp))
    have hsub_in := inner_sub_left (𝕜 := ℝ) (TauCeti.W1p.value u_h.1) f (TauCeti.W1p.value v_h.1)
    linarith only [hzero, hlam_in, hsub_in]

private lemma integral_norm_le_volumeReal_add_one_mul_norm {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g x‖) ≤
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) + 1) * ‖g‖ := by
  by_cases hg0 : ‖g‖ = 0
  · have hg_eq : g = 0 := norm_eq_zero.mp hg0
    subst hg_eq
    have hae : (fun x ↦ ‖(0 : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x‖) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
      simpa using congrArg norm hx
    rw [integral_congr_ae hae]
    simp
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    have hint1 : Integrable (fun x ↦ ‖g x‖)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp g).integrable one_le_two).norm
    have hint2 : Integrable (fun x ↦ ‖g‖ + ‖g‖⁻¹ * ‖g x‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (integrable_const ‖g‖).add
        ((((Lp.memLp g).norm).integrable_sq).const_mul ‖g‖⁻¹)
    have hpt : ∀ x, ‖g x‖ ≤ ‖g‖ + ‖g‖⁻¹ * ‖g x‖ ^ 2 := fun x ↦ by
      have hsq : 0 ≤ (‖g x‖ - ‖g‖) ^ 2 := sq_nonneg _
      have hprod : ‖g x‖ * ‖g‖ ≤ ‖g‖ ^ 2 + ‖g x‖ ^ 2 := by nlinarith [norm_nonneg (g x)]
      have hdiv := (le_div_iff₀ hg_pos).mpr hprod
      calc
        ‖g x‖ ≤ (‖g‖ ^ 2 + ‖g x‖ ^ 2) / ‖g‖ := hdiv
        _ = ‖g‖ + ‖g‖⁻¹ * ‖g x‖ ^ 2 := by field_simp [hg_pos.ne']
    calc
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g x‖)
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (‖g‖ + ‖g‖⁻¹ * ‖g x‖ ^ 2) :=
          integral_mono hint1 hint2 hpt
      _ = (∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g‖) +
          ‖g‖⁻¹ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g x‖ ^ 2 := by
          rw [integral_add (integrable_const _)
            ((((Lp.memLp g).norm).integrable_sq).const_mul _),
            integral_const_mul]
      _ = volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * ‖g‖ + ‖g‖⁻¹ * ‖g‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Lp.integral_norm_sq_eq_norm_sq]
      _ = (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) + 1) * ‖g‖ := by
          field_simp [hg_pos.ne']

private lemma continuous_regROFEnergy_subspace {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Continuous (fun v : lagrangeP1Subspace Ω mesh ↦ regROFEnergy Ω α β f v.1) := by
  let E_h : lagrangeP1Subspace Ω mesh → ℝ := fun v ↦ regROFEnergy Ω α β f v.1
  refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let C_vol := volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) + 1
  have hCvol_pos : 0 < C_vol := by dsimp [C_vol]; positivity
  let L₁ := α * C_vol
  let L₂ := ‖TauCeti.W1p.value u.1 - f‖ + 1
  let δ := min 1 (ε / (L₁ + L₂ + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
  rw [Real.dist_eq]
  have huv_norm : ‖v.1 - u.1‖ < δ := by
    have : ‖v - u‖ < δ := by simpa [dist_eq_norm] using hv
    exact this
  have huv_le1 : ‖v.1 - u.1‖ ≤ 1 := huv_norm.le.trans (min_le_left _ _)
  have htv_diff : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (regNorm β (TauCeti.W1p.gradient v.1 x) - regNorm β (TauCeti.W1p.gradient u.1 x))| ≤
      C_vol * ‖v.1 - u.1‖ := by
    have hint_v := integrable_regNorm_gradient Ω hβ.le v.1
    have hint_u := integrable_regNorm_gradient Ω hβ.le u.1
    let g_diff := TauCeti.W1p.gradient (v.1 - u.1)
    have hg_sub : TauCeti.W1p.gradient v.1 - TauCeti.W1p.gradient u.1 = g_diff :=
      (TauCeti.W1p.gradient_sub v.1 u.1).symm
    have hae_g : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ‖TauCeti.W1p.gradient v.1 x - TauCeti.W1p.gradient u.1 x‖ = ‖g_diff x‖ := by
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient v.1) (TauCeti.W1p.gradient u.1)] with
        x hx
      rw [← hg_sub, hx, Pi.sub_apply]
    calc
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (regNorm β (TauCeti.W1p.gradient v.1 x) -
            regNorm β (TauCeti.W1p.gradient u.1 x))|
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            |regNorm β (TauCeti.W1p.gradient v.1 x) -
              regNorm β (TauCeti.W1p.gradient u.1 x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g_diff x‖ := by
          refine integral_mono_ae (hint_v.sub hint_u).abs
            ((Lp.memLp g_diff).integrable one_le_two).norm ?_
          filter_upwards [hae_g] with x hx
          exact (abs_regNorm_sub_le hβ.le _ _).trans_eq hx
      _ ≤ C_vol * ‖g_diff‖ := integral_norm_le_volumeReal_add_one_mul_norm Ω g_diff
      _ ≤ C_vol * ‖v.1 - u.1‖ :=
          mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le _) hCvol_pos.le
  have hquad_diff : |(1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
      (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2| ≤ L₂ * ‖v.1 - u.1‖ := by
    let dval := TauCeti.W1p.value (v.1 - u.1)
    have hd_le : ‖dval‖ ≤ ‖v.1 - u.1‖ := TauCeti.W1p.norm_value_le _
    have hsplit : TauCeti.W1p.value v.1 - f = (TauCeti.W1p.value u.1 - f) + dval := by
      have hsub_val : dval = TauCeti.W1p.value v.1 - TauCeti.W1p.value u.1 := by
        dsimp [dval]
        rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      rw [hsub_val]
      abel
    have hexp : (1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
        (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2 =
        ⟪TauCeti.W1p.value u.1 - f, dval⟫_ℝ + (1 / 2) * ‖dval‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]; ring
    rw [hexp]
    calc
      |⟪TauCeti.W1p.value u.1 - f, dval⟫_ℝ + (1 / 2) * ‖dval‖ ^ 2|
        ≤ |⟪TauCeti.W1p.value u.1 - f, dval⟫_ℝ| + |(1 / 2) * ‖dval‖ ^ 2| :=
          abs_add_le _ _
      _ = |⟪TauCeti.W1p.value u.1 - f, dval⟫_ℝ| + (1 / 2) * ‖dval‖ ^ 2 := by
          rw [abs_of_nonneg (show (0 : ℝ) ≤ (1 / 2) * ‖dval‖ ^ 2 by positivity)]
      _ ≤ ‖TauCeti.W1p.value u.1 - f‖ * ‖dval‖ + ‖dval‖ * ‖dval‖ := by
          refine add_le_add (abs_real_inner_le_norm _ _) ?_
          have hsq : (1 / 2 : ℝ) * ‖dval‖ ^ 2 ≤ ‖dval‖ * ‖dval‖ := by
            nlinarith only [norm_nonneg dval]
          exact hsq
      _ ≤ L₂ * ‖v.1 - u.1‖ := by
          have hd_le1 : ‖dval‖ ≤ 1 := hd_le.trans huv_le1
          have hd_sq : ‖dval‖ * ‖dval‖ ≤ 1 * ‖dval‖ :=
            mul_le_mul_of_nonneg_right hd_le1 (norm_nonneg dval)
          have hsum_d : ‖TauCeti.W1p.value u.1 - f‖ * ‖dval‖ + ‖dval‖ * ‖dval‖ ≤
              L₂ * ‖dval‖ := by
            dsimp [L₂]
            linarith only [hd_sq]
          exact hsum_d.trans (mul_le_mul_of_nonneg_left hd_le (by dsimp [L₂]; positivity))
  have hE_v : E_h v =
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient v.1 x)) +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 :=
    regROFEnergy_eq Ω α β f v.1
  have hE_u : E_h u =
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient u.1 x)) +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2 :=
    regROFEnergy_eq Ω α β f u.1
  have hint_sub :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (regNorm β (TauCeti.W1p.gradient v.1 x) - regNorm β (TauCeti.W1p.gradient u.1 x))) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient v.1 x)) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient u.1 x)) :=
    integral_sub (integrable_regNorm_gradient Ω hβ.le v.1)
      (integrable_regNorm_gradient Ω hβ.le u.1)
  have hE_sub : E_h v - E_h u =
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (regNorm β (TauCeti.W1p.gradient v.1 x) - regNorm β (TauCeti.W1p.gradient u.1 x))) +
        ((1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
          (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2) :=
    calc
      E_h v - E_h u
        = (α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient v.1 x)) +
            (1 / 2 : ℝ) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2) -
          (α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient u.1 x)) +
            (1 / 2 : ℝ) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2) :=
          congrArg₂ Sub.sub hE_v hE_u
      _ = (α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient v.1 x)) -
            α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient u.1 x))) +
          ((1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
            (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2) :=
          add_sub_add_comm _ _ _ _
      _ = α * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient v.1 x)) -
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient u.1 x))) +
          ((1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
            (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2) :=
          congrArg (· + _) (mul_sub α _ _).symm
      _ = α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (regNorm β (TauCeti.W1p.gradient v.1 x) - regNorm β (TauCeti.W1p.gradient u.1 x))) +
          ((1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
            (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2) :=
          congrArg (fun z ↦ α * z + _) hint_sub.symm
  calc
    |E_h v - E_h u|
      = |α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (regNorm β (TauCeti.W1p.gradient v.1 x) - regNorm β (TauCeti.W1p.gradient u.1 x))) +
          ((1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
            (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2)| :=
        congrArg abs hE_sub
    _ ≤ |α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (regNorm β (TauCeti.W1p.gradient v.1 x) - regNorm β (TauCeti.W1p.gradient u.1 x)))| +
          |(1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
            (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2| :=
        abs_add_le _ _
    _ = α * |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (regNorm β (TauCeti.W1p.gradient v.1 x) - regNorm β (TauCeti.W1p.gradient u.1 x))| +
          |(1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 -
            (1 / 2) * ‖TauCeti.W1p.value u.1 - f‖ ^ 2| :=
        congrArg (· + _) ((abs_mul _ _).trans (congrArg (· * _) (abs_of_pos hα)))
    _ ≤ (L₁ + L₂) * ‖v.1 - u.1‖ :=
      (add_le_add (mul_le_mul_of_nonneg_left htv_diff hα.le) hquad_diff).trans_eq
        (by dsimp only [L₁]; ring)
    _ < (L₁ + L₂ + 1) * δ := by
      have hpos_L : 0 ≤ L₁ + L₂ := by dsimp only [L₁, L₂]; positivity
      have hle_mul : (L₁ + L₂) * ‖v.1 - u.1‖ ≤ (L₁ + L₂) * δ :=
        mul_le_mul_of_nonneg_left huv_norm.le hpos_L
      linarith only [hle_mul, hδ_pos]
    _ ≤ ε := by
      have hle : δ ≤ ε / (L₁ + L₂ + 1) := min_le_right _ _
      have hpos : 0 < L₁ + L₂ + 1 := by dsimp only [L₁, L₂]; positivity
      exact (mul_le_mul_of_nonneg_left hle hpos.le).trans_eq (mul_div_cancel₀ ε hpos.ne')

/-- Unconditional existence and uniqueness of the discrete nonlinear solution to
`\eqref{eq:weakhfull}` (`ROF20211230.tex`, lines 308--317) on any conforming simplex mesh for
$\alpha > 0, \beta > 0$. -/
theorem existsUnique_solvesDiscreteROF {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! sol : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
        multiplierFESubspace Ω mesh,
      SolvesDiscreteROF Ω mesh α β hβ f sol.1 sol.2.1 sol.2.2 := by
  have : FiniteDimensional ℝ (lagrangeP1Subspace Ω mesh) :=
    finiteDimensional_lagrangeP1Subspace hmesh
  have : ProperSpace (lagrangeP1Subspace Ω mesh) := FiniteDimensional.proper ℝ _
  let E_h : lagrangeP1Subspace Ω mesh → ℝ := fun v ↦ regROFEnergy Ω α β f v.1
  have hE_cont : Continuous E_h := continuous_regROFEnergy_subspace Ω mesh hα hβ f
  have hCh_pos : 0 < meshInverseConst mesh + 1 :=
    add_pos_of_nonneg_of_pos (meshInverseConst_nonneg mesh) zero_lt_one
  let c_tv := α / (meshInverseConst mesh + 1)
  have hctv_pos : 0 < c_tv := div_pos hα hCh_pos
  have htv_lower : ∀ v : lagrangeP1Subspace Ω mesh,
      c_tv * ‖TauCeti.W1p.gradient v.1‖ ≤
        α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient v.1 x) := by
    intro v
    have hg_mem : TauCeti.W1p.gradient v.1 ∈ piecewiseConstVecSubspace Ω mesh :=
      gradient_mem_piecewiseConstVecSubspace hmesh v.2
    have hae_bd := ae_norm_le_meshInverseConst_mul_norm hmesh hg_mem
    have hM_pos : 0 ≤ (meshInverseConst mesh + 1) * ‖TauCeti.W1p.gradient v.1‖ := by positivity
    by_cases hg0 : ‖TauCeti.W1p.gradient v.1‖ = 0
    · rw [hg0, mul_zero]
      exact mul_nonneg hα.le (integral_nonneg fun _ ↦ (regNorm_pos hβ _).le)
    have hnorm_sq : ‖TauCeti.W1p.gradient v.1‖ ^ 2 ≤
        ((meshInverseConst mesh + 1) * ‖TauCeti.W1p.gradient v.1‖) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient v.1 x) := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient v.1), ← integral_const_mul]
      refine integral_mono_ae
        (((Lp.memLp (TauCeti.W1p.gradient v.1)).norm).integrable_sq)
        ((integrable_regNorm_gradient Ω hβ.le v.1).const_mul _) ?_
      filter_upwards [hae_bd] with x hx
      have h1 : ‖TauCeti.W1p.gradient v.1 x‖ ≤
          (meshInverseConst mesh + 1) * ‖TauCeti.W1p.gradient v.1‖ :=
        hx.trans (by linarith only [norm_nonneg (TauCeti.W1p.gradient v.1)])
      have h2 : ‖TauCeti.W1p.gradient v.1 x‖ ≤ regNorm β (TauCeti.W1p.gradient v.1 x) := by
        calc
          ‖TauCeti.W1p.gradient v.1 x‖
            = Real.sqrt (‖TauCeti.W1p.gradient v.1 x‖ ^ 2) :=
                (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ regNorm β (TauCeti.W1p.gradient v.1 x) := by
                rw [regNorm_def]
                exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hβ.le)
      calc
        ‖TauCeti.W1p.gradient v.1 x‖ ^ 2
          = ‖TauCeti.W1p.gradient v.1 x‖ * ‖TauCeti.W1p.gradient v.1 x‖ := sq _
        _ ≤ ((meshInverseConst mesh + 1) * ‖TauCeti.W1p.gradient v.1‖) *
              regNorm β (TauCeti.W1p.gradient v.1 x) :=
            mul_le_mul h1 h2 (norm_nonneg _) hM_pos
    have hdiv : ‖TauCeti.W1p.gradient v.1‖ / (meshInverseConst mesh + 1) ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient v.1 x) := by
      rw [div_le_iff₀ hCh_pos]
      have hg_pos : 0 < ‖TauCeti.W1p.gradient v.1‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      nlinarith only [hnorm_sq, hg_pos]
    calc
      c_tv * ‖TauCeti.W1p.gradient v.1‖ =
          α * (‖TauCeti.W1p.gradient v.1‖ / (meshInverseConst mesh + 1)) := by
        dsimp [c_tv]; ring
      _ ≤ α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient v.1 x) :=
          mul_le_mul_of_nonneg_left hdiv hα.le
  let R := max (2 * ((E_h 0 + 1) / c_tv)) (2 * (‖f‖ + Real.sqrt (2 * (E_h 0 + 1))))
  have hE0_nn : 0 ≤ E_h 0 := by
    change 0 ≤ regROFEnergy Ω α β f (0 : lagrangeP1Subspace Ω mesh).1
    rw [regROFEnergy_eq]
    exact add_nonneg (mul_nonneg hα.le (integral_nonneg fun _ ↦ (regNorm_pos hβ _).le))
      (by positivity)
  have hR_nonneg : 0 ≤ R := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨u_min, _, hu_ball⟩ :=
    (isCompact_closedBall (0 : lagrangeP1Subspace Ω mesh) R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR_nonneg) hE_cont.continuousOn
  have hu_global : ∀ v : lagrangeP1Subspace Ω mesh, E_h u_min ≤ E_h v := by
    intro v
    by_cases hv : v ∈ Metric.closedBall (0 : lagrangeP1Subspace Ω mesh) R
    · exact hu_ball hv
    · have hv_gt : R < ‖v.1‖ := by
        have : R < ‖v‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
        exact this
      have h0_mem : (0 : lagrangeP1Subspace Ω mesh) ∈ Metric.closedBall 0 R := by
        simp [hR_nonneg]
      refine (hu_ball h0_mem).trans ?_
      have hv_sum : ‖v.1‖ ≤ ‖TauCeti.W1p.value v.1‖ + ‖TauCeti.W1p.gradient v.1‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient v.1
      have hEv_eq : E_h v =
          α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient v.1 x)) +
            (1 / 2 : ℝ) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 :=
        regROFEnergy_eq Ω α β f v.1
      by_cases hcase : R / 2 < ‖TauCeti.W1p.gradient v.1‖
      · have hR1 : 2 * ((E_h 0 + 1) / c_tv) ≤ R := le_max_left _ _
        have hg_gt : (E_h 0 + 1) / c_tv < ‖TauCeti.W1p.gradient v.1‖ := by
          linarith only [hcase, hR1]
        have htv_gt : E_h 0 + 1 < c_tv * ‖TauCeti.W1p.gradient v.1‖ := by
          rw [mul_comm]
          exact (div_lt_iff₀ hctv_pos).mp hg_gt
        have hEv : c_tv * ‖TauCeti.W1p.gradient v.1‖ ≤ E_h v := by
          have htl := htv_lower v
          have hsq0 := sq_nonneg ‖TauCeti.W1p.value v.1 - f‖
          linarith only [hEv_eq, htl, hsq0]
        linarith only [htv_gt, hEv]
      · have hcase' : ‖TauCeti.W1p.gradient v.1‖ ≤ R / 2 := le_of_not_gt hcase
        have hval_gt : R / 2 < ‖TauCeti.W1p.value v.1‖ := by
          linarith only [hv_gt, hv_sum, hcase']
        have hR2 : 2 * (‖f‖ + Real.sqrt (2 * (E_h 0 + 1))) ≤ R := le_max_right _ _
        have hsub_gt : Real.sqrt (2 * (E_h 0 + 1)) < ‖TauCeti.W1p.value v.1 - f‖ := by
          have htri : ‖TauCeti.W1p.value v.1‖ ≤ ‖TauCeti.W1p.value v.1 - f‖ + ‖f‖ := by
            simpa using norm_add_le (TauCeti.W1p.value v.1 - f) f
          linarith only [hval_gt, hR2, htri]
        have hsq_gt : 2 * (E_h 0 + 1) < ‖TauCeti.W1p.value v.1 - f‖ ^ 2 := by
          have hnn : 0 ≤ Real.sqrt (2 * (E_h 0 + 1)) := Real.sqrt_nonneg _
          calc
            2 * (E_h 0 + 1)
              = Real.sqrt (2 * (E_h 0 + 1)) * Real.sqrt (2 * (E_h 0 + 1)) :=
                  (Real.mul_self_sqrt (by positivity)).symm
            _ < ‖TauCeti.W1p.value v.1 - f‖ * ‖TauCeti.W1p.value v.1 - f‖ :=
                  mul_lt_mul'' hsub_gt hsub_gt hnn hnn
            _ = ‖TauCeti.W1p.value v.1 - f‖ ^ 2 := (sq _).symm
        have hEv : (1 / 2) * ‖TauCeti.W1p.value v.1 - f‖ ^ 2 ≤ E_h v := by
          have htv_nn : 0 ≤ α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient v.1 x) :=
            mul_nonneg hα.le (integral_nonneg fun _ ↦ (regNorm_pos hβ _).le)
          linarith only [hEv_eq, htv_nn]
        linarith only [hsq_gt, hEv]
  let p_min : piecewiseConstVecSubspace Ω mesh :=
    ⟨TauCeti.W1p.gradient u_min.1, gradient_mem_piecewiseConstVecSubspace hmesh u_min.2⟩
  let lam_min : multiplierFESubspace Ω mesh :=
    ⟨regFluxLp Ω α β hβ p_min.1, regFluxLp_mem_piecewiseConstVecSubspace α hβ p_min.2⟩
  refine ⟨(p_min, u_min, lam_min), ?_, ?_⟩
  · exact (solvesDiscreteROF_iff_minimizes_regROFEnergy hmesh hα hβ f p_min u_min lam_min).mpr
      ⟨rfl, rfl, hu_global⟩
  · rintro ⟨p', u', lam'⟩ hsol'
    obtain ⟨hp', hlam', hmin'⟩ :=
      (solvesDiscreteROF_iff_minimizes_regROFEnergy hmesh hα hβ f p' u' lam').mp hsol'
    have hu_eq : u' = u_min := by
      by_contra hne
      have hne_val : u'.1 ≠ u_min.1 := fun h ↦ hne (Subtype.ext h)
      have hsc := (strictConvexOn_regROFEnergy Ω hα hβ f).2 trivial trivial hne_val
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hsc
      let mid : lagrangeP1Subspace Ω mesh := (1 / 2 : ℝ) • u' + (1 / 2 : ℝ) • u_min
      have hmid_le : E_h u_min ≤ E_h mid := hu_global mid
      have heq_E : E_h u' = E_h u_min := le_antisymm (hmin' u_min) (hu_global u')
      dsimp [E_h, mid] at hmid_le heq_E
      linarith only [hsc, hmid_le, heq_E]
    subst hu_eq
    have hp_eq : p' = p_min := Subtype.ext hp'
    subst hp_eq
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext hlam'))

/-- Residual functional $R_{\mathbf{p}}^n(\mathbf{q}_h)$ (`ROF20211230.tex`, line 336). -/
noncomputable def discreteResidualP {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β) (p_n : piecewiseConstVecSubspace Ω mesh)
    (lam_n : multiplierFESubspace Ω mesh)
    (q_h : piecewiseConstVecSubspace Ω mesh) : ℝ :=
  ⟪-regFluxLp Ω α β hβ p_n.1 + lam_n.1, q_h.1⟫_ℝ

/-- Definitional formula for `discreteResidualP`. -/
theorem discreteResidualP_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β) (p_n : piecewiseConstVecSubspace Ω mesh)
    (lam_n : multiplierFESubspace Ω mesh) (q_h : piecewiseConstVecSubspace Ω mesh) :
    discreteResidualP Ω mesh α β hβ p_n lam_n q_h =
      ⟪-regFluxLp Ω α β hβ p_n.1 + lam_n.1, q_h.1⟫_ℝ := by rfl

/-- Residual functional $R_u^n(v_h)$ (`ROF20211230.tex`, line 337). -/
noncomputable def discreteResidualU {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_n : lagrangeP1Subspace Ω mesh) (lam_n : multiplierFESubspace Ω mesh)
    (v_h : lagrangeP1Subspace Ω mesh) : ℝ :=
  ⟪f - TauCeti.W1p.value u_n.1, TauCeti.W1p.value v_h.1⟫_ℝ -
    ⟪lam_n.1, TauCeti.W1p.gradient v_h.1⟫_ℝ

/-- Definitional formula for `discreteResidualU`. -/
theorem discreteResidualU_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_n : lagrangeP1Subspace Ω mesh) (lam_n : multiplierFESubspace Ω mesh)
    (v_h : lagrangeP1Subspace Ω mesh) :
    discreteResidualU Ω mesh f u_n lam_n v_h =
      ⟪f - TauCeti.W1p.value u_n.1, TauCeti.W1p.value v_h.1⟫_ℝ -
        ⟪lam_n.1, TauCeti.W1p.gradient v_h.1⟫_ℝ := by rfl

/-- Residual functional $R_{\boldsymbol{\lambda}}^n(\boldsymbol{\mu}_h)$ (`ROF20211230.tex`,
line 338). -/
noncomputable def discreteResidualLam {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (p_n : piecewiseConstVecSubspace Ω mesh) (u_n : lagrangeP1Subspace Ω mesh)
    (mu_h : multiplierFESubspace Ω mesh) : ℝ :=
  ⟪p_n.1 - TauCeti.W1p.gradient u_n.1, mu_h.1⟫_ℝ

/-- Definitional formula for `discreteResidualLam`. -/
theorem discreteResidualLam_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (p_n : piecewiseConstVecSubspace Ω mesh) (u_n : lagrangeP1Subspace Ω mesh)
    (mu_h : multiplierFESubspace Ω mesh) :
    discreteResidualLam Ω mesh p_n u_n mu_h =
      ⟪p_n.1 - TauCeti.W1p.gradient u_n.1, mu_h.1⟫_ℝ := by rfl

/-- Combined discrete Newton residual functional
$\ell(\mathbf{q}_h, v_h, \boldsymbol{\mu}_h) =
R_{\mathbf{p}}^n(\mathbf{q}_h) + R_u^n(v_h) + R_{\boldsymbol{\lambda}}^n(\boldsymbol{\mu}_h)$
(`ROF20211230.tex`, line 353). -/
noncomputable def discreteNewtonRhs {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh)
    (y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) : ℝ :=
  discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 y_h.1 +
    discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 y_h.2.1 +
    discreteResidualLam Ω mesh x_n.1 x_n.2.1 y_h.2.2

/-- Definitional formula for `discreteNewtonRhs`. -/
theorem discreteNewtonRhs_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x_n y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    discreteNewtonRhs Ω mesh α β hβ f x_n y_h =
      discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 y_h.1 +
        discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 y_h.2.1 +
        discreteResidualLam Ω mesh x_n.1 x_n.2.1 y_h.2.2 :=
  by rfl

/-- Discrete Newton step update `\eqref{eq:updateh}` (`ROF20211230.tex`, line 343). -/
noncomputable def discreteNewtonStepUpdate {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (x_n dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh :=
  x_n + dx_n

@[simp]
theorem discreteNewtonStepUpdate_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (x_n dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    discreteNewtonStepUpdate Ω mesh x_n dx_n = x_n + dx_n :=
  by rfl

/-- The componentwise discrete Newton residual system `\eqref{eq:weakhnewton}`
(`ROF20211230.tex`, lines 328--333). -/
def SolvesDiscreteNewtonStep {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x_n dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) : Prop :=
  (∀ q_h : piecewiseConstVecSubspace Ω mesh,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪α • newtonMatrix β (x_n.1.1 x) (dx_n.1.1 x), q_h.1 x⟫_ℝ) -
        ⟪dx_n.2.2.1, q_h.1⟫_ℝ =
      discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 q_h) ∧
    (∀ v_h : lagrangeP1Subspace Ω mesh,
      ⟪TauCeti.W1p.value dx_n.2.1.1, TauCeti.W1p.value v_h.1⟫_ℝ +
        ⟪dx_n.2.2.1, TauCeti.W1p.gradient v_h.1⟫_ℝ =
      discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 v_h) ∧
    (∀ mu_h : multiplierFESubspace Ω mesh,
      -⟪dx_n.1.1, mu_h.1⟫_ℝ + ⟪TauCeti.W1p.gradient dx_n.2.1.1, mu_h.1⟫_ℝ =
      discreteResidualLam Ω mesh x_n.1 x_n.2.1 mu_h)

/-- The linearized saddle-point bilinear form $a_{\mathbf{r}}(\cdot, \cdot)$ on
$X_h = \mathbf{V}_h \times U_h \times \mathbf{W}_h$ (`ROF20211230.tex`, lines 348--350). -/
noncomputable def discreteSaddleForm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (x_h y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪α • newtonMatrix β (r.1 x) (x_h.1.1 x), y_h.1.1 x⟫_ℝ) -
    ⟪x_h.2.2.1, y_h.1.1⟫_ℝ +
    ⟪TauCeti.W1p.value x_h.2.1.1, TauCeti.W1p.value y_h.2.1.1⟫_ℝ +
    ⟪x_h.2.2.1, TauCeti.W1p.gradient y_h.2.1.1⟫_ℝ -
    ⟪x_h.1.1, y_h.2.2.1⟫_ℝ +
    ⟪TauCeti.W1p.gradient x_h.2.1.1, y_h.2.2.1⟫_ℝ

/-- Definitional formula for `discreteSaddleForm`. -/
theorem discreteSaddleForm_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (x_h y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    discreteSaddleForm Ω mesh α β r x_h y_h =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪α • newtonMatrix β (r.1 x) (x_h.1.1 x), y_h.1.1 x⟫_ℝ) -
        ⟪x_h.2.2.1, y_h.1.1⟫_ℝ +
        ⟪TauCeti.W1p.value x_h.2.1.1, TauCeti.W1p.value y_h.2.1.1⟫_ℝ +
        ⟪x_h.2.2.1, TauCeti.W1p.gradient y_h.2.1.1⟫_ℝ -
        ⟪x_h.1.1, y_h.2.2.1⟫_ℝ +
        ⟪TauCeti.W1p.gradient x_h.2.1.1, y_h.2.2.1⟫_ℝ :=
  by rfl

/-- Symmetry of $a_{\mathbf{r}}(\cdot, \cdot)$ (`ROF20211230.tex`, lines 390--392). -/
theorem discreteSaddleForm_symm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (α β : ℝ) (r : piecewiseConstVecSubspace Ω mesh)
    (x_h y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    discreteSaddleForm Ω mesh α β r x_h y_h =
      discreteSaddleForm Ω mesh α β r y_h x_h := by
  dsimp only [discreteSaddleForm]
  have hint :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪α • newtonMatrix β (r.1 x) (x_h.1.1 x), y_h.1.1 x⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪α • newtonMatrix β (r.1 x) (y_h.1.1 x), x_h.1.1 x⟫_ℝ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]
    rw [newtonMatrix_symm β (r.1 x) (x_h.1.1 x) (y_h.1.1 x),
      real_inner_comm (newtonMatrix β (r.1 x) (y_h.1.1 x)) (x_h.1.1 x)]
  linarith only [hint, real_inner_comm y_h.1.1 x_h.2.2.1,
    real_inner_comm (TauCeti.W1p.value y_h.2.1.1) (TauCeti.W1p.value x_h.2.1.1),
    real_inner_comm (TauCeti.W1p.gradient y_h.2.1.1) x_h.2.2.1,
    real_inner_comm y_h.2.2.1 x_h.1.1,
    real_inner_comm y_h.2.2.1 (TauCeti.W1p.gradient x_h.2.1.1)]

/-- Equivalence between the componentwise Newton residual system `\eqref{eq:weakhnewton}` and the
combined variational equation `\eqref{eq:weakh}` (`ROF20211230.tex`, lines 355--361). -/
theorem solvesDiscreteNewtonStep_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x_n dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    SolvesDiscreteNewtonStep Ω mesh α β hβ f x_n dx_n ↔
      ∀ y_h : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
          multiplierFESubspace Ω mesh,
        discreteSaddleForm Ω mesh α β x_n.1 dx_n y_h =
          discreteNewtonRhs Ω mesh α β hβ f x_n y_h := by
  constructor
  · rintro ⟨h1, h2, h3⟩ ⟨q_h, v_h, mu_h⟩
    have e1 := h1 q_h
    have e2 := h2 v_h
    have e3 := h3 mu_h
    dsimp only [discreteSaddleForm, discreteNewtonRhs]
    linarith only [e1, e2, e3]
  · intro h
    have h0_val : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    have h0_grad : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    have h0_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪α • newtonMatrix β (x_n.1.1 x) (dx_n.1.1 x),
          ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x)⟫_ℝ = 0 := by
      have hae : (fun x ↦ ⟪α • newtonMatrix β (x_n.1.1 x) (dx_n.1.1 x),
          ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x)⟫_ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
        exact congrArg (⟪α • newtonMatrix β (x_n.1.1 x) (dx_n.1.1 x), ·⟫_ℝ) hx |>.trans
          (inner_zero_right _)
      simpa using integral_congr_ae hae
    have h0q : (0 : piecewiseConstVecSubspace Ω mesh).1 = 0 := rfl
    have h0u : (0 : lagrangeP1Subspace Ω mesh).1 = 0 := rfl
    have h0m : (0 : multiplierFESubspace Ω mesh).1 = 0 := rfl
    refine ⟨fun q_h ↦ ?_, fun v_h ↦ ?_, fun mu_h ↦ ?_⟩
    · have hq := h (q_h, 0, 0)
      dsimp only [discreteSaddleForm, discreteNewtonRhs, discreteResidualU, discreteResidualLam]
        at hq
      simp only [h0u, h0m, h0_val, h0_grad, inner_zero_right] at hq
      linarith only [hq]
    · have hv := h (0, v_h, 0)
      dsimp only [discreteSaddleForm, discreteNewtonRhs, discreteResidualP, discreteResidualLam]
        at hv
      simp only [h0q, h0_int, inner_zero_right] at hv
      linarith only [hv]
    · have hm := h (0, 0, mu_h)
      dsimp only [discreteSaddleForm, discreteNewtonRhs, discreteResidualP, discreteResidualU]
        at hm
      simp only [h0q, h0u, h0_int, h0_val, h0_grad, inner_zero_right] at hm
      linarith only [hm]

end DiscreteFormulation

end Papers.arxiv_2208_01390
