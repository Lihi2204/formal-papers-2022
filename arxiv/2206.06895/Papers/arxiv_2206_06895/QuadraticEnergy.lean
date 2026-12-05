module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Sarti, Mattia Galeotti, and
   Giovanna Citti, "The cortical V1 transform as a heterogeneous Poisson problem",
   arXiv:2206.06895 (v2), https://arxiv.org/abs/2206.06895. Original paper copyright (c) 2022-2023
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2206_06895.SteepestDescent

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quadratic Hilbert Energy Toolkit and Steepest-Descent Witnesses

This module develops the canonical quadratic Hilbert energy functional
$J_\ell(u) = \frac{1}{2}\|u\|^2 - \ell(u)$ and concrete non-vacuity and sharpness witnesses for
the Hilbert-space steepest-descent theory of Section 4.4 of Sarti, Galeotti, and Citti, *The
cortical V1 transform as a heterogeneous Poisson problem* (`arXiv:2206.06895v2`):

- **Quadratic Hilbert energy (`Papers.arxiv_2206_06895.hilbertQuadFunctional`)**: completion of
  the square, convexity, Fréchet and Riesz derivatives, $1$-Lipschitz gradient regularity,
  boundedness below with explicit infimum $-\frac{1}{2}\|\ell\|^2$, global Palais--Smale property
  on arbitrary finite- or infinite-dimensional real Hilbert spaces, and explicit exponential
  steepest-descent trajectories converging to the unique Riesz minimizer.
- **Infinite-dimensional and sharpness witnesses
  (`Papers.arxiv_2206_06895.exists_infiniteDim_steepestDescent_witness_lp2`,
  `Papers.arxiv_2206_06895.sqrtSubLinear`,
  `Papers.arxiv_2206_06895.not_exists_tendsto_steepestDescentFlow_sqrtSubLinear`)**:
  non-stationary infinite-dimensional witness on $\ell^2(\mathbb{N}; \mathbb{R})$ and the convex
  $C^{1,1}$ bounded-below functional $J(x) = \sqrt{x^2 + 1} - x$ demonstrating that omitting
  `TauCeti.IsPalaisSmale` causes steepest-descent orbits to diverge.

## Main declarations

- `Papers.arxiv_2206_06895.hilbertQuadFunctional`: quadratic energy
  $J_\ell(u) = \frac{1}{2}\|u\|^2 - \ell(u)$ associated to $\ell \in S^*$.
- `Papers.arxiv_2206_06895.convexOn_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.hasFDerivAt_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.rieszGrad_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.lipschitzWith_fderiv_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.bddBelow_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.isMinOn_hilbertQuadFunctional_iff`: variational calculus and $C^{1,1}$
  regularity of `hilbertQuadFunctional`.
- `Papers.arxiv_2206_06895.isPalaisSmale_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.steepestDescentFlow_hilbertQuadFunctional_eq`,
  `Papers.arxiv_2206_06895.tendsto_steepestDescentFlow_hilbertQuadFunctional`: global
  Palais--Smale property, closed-form exponential flow, and convergence to the Riesz minimizer.
- `Papers.arxiv_2206_06895.exists_infiniteDim_steepestDescent_witness_lp2`,
  `Papers.arxiv_2206_06895.sqrtSubLinear`,
  `Papers.arxiv_2206_06895.not_exists_tendsto_steepestDescentFlow_sqrtSubLinear`:
  infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2` and sharpness counterexample when
  `TauCeti.IsPalaisSmale` fails.

## Source correspondence

Read against `M155595.tex` (`arXiv:2206.06895v2`, Section 4.2
`\label{J}` and Section 4.4 `\label{questo}`, lines 490--595):

- Quadratic energy model on Hilbert Sobolev spaces:
  `Papers.arxiv_2206_06895.hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.convexOn_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.hasFDerivAt_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.rieszGrad_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.lipschitzWith_fderiv_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.bddBelow_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.isPalaisSmale_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.steepestDescentFlow_hilbertQuadFunctional_eq`,
  `Papers.arxiv_2206_06895.tendsto_steepestDescentFlow_hilbertQuadFunctional`.
- Infinite-dimensional non-vacuity and sharpness of Palais--Smale in `\label{questo}`:
  `Papers.arxiv_2206_06895.exists_infiniteDim_steepestDescent_witness_lp2`,
  `Papers.arxiv_2206_06895.sqrtSubLinear`,
  `Papers.arxiv_2206_06895.not_isPalaisSmale_sqrtSubLinear`,
  `Papers.arxiv_2206_06895.not_exists_tendsto_steepestDescentFlow_sqrtSubLinear`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_06895

open Filter MeasureTheory Set Topology
open scoped NNReal InnerProductSpace

/-! ### Quadratic Hilbert energy toolkit -/

section HilbertQuadFunctional

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Canonical quadratic Hilbert energy functional $J_\ell(u) = \frac{1}{2}\|u\|^2 - \ell(u)$
associated to a continuous linear functional $\ell \in S^*$ on a real inner product space $S$. -/
def hilbertQuadFunctional (ℓ : StrongDual ℝ S) (u : S) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - ℓ u

/-- Definitional expansion of `hilbertQuadFunctional`. -/
theorem hilbertQuadFunctional_def (ℓ : StrongDual ℝ S) (u : S) :
    hilbertQuadFunctional ℓ u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - ℓ u := rfl

/-- At the origin, `hilbertQuadFunctional ℓ` evaluates to `0`. -/
@[simp]
theorem hilbertQuadFunctional_zero (ℓ : StrongDual ℝ S) :
    hilbertQuadFunctional ℓ 0 = 0 := by
  simp [hilbertQuadFunctional_def]

/-- `hilbertQuadFunctional ℓ` is convex on `Set.univ`. -/
theorem convexOn_hilbertQuadFunctional (ℓ : StrongDual ℝ S) :
    ConvexOn ℝ Set.univ (hilbertQuadFunctional ℓ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [hilbertQuadFunctional_def, map_add, map_smul, smul_eq_mul]
  have hnorm_comb : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul_of_nonneg ha, norm_smul_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hdiff_id : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 =
      a * b * ‖u - v‖ ^ 2 := by
    calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2
        = (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) -
            (a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2) := by
          rw [hab, one_mul, hnorm_comb]
      _ = a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by ring
      _ = a * b * ‖u - v‖ ^ 2 := by rw [norm_sub_sq_real]
  have hnn : 0 ≤ a * b * ‖u - v‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

variable [CompleteSpace S]

/-- **Completion of the square for `hilbertQuadFunctional`.** With
$u_* = (\mathrm{toDual}\, \mathbb{R}\, S)^{-1}(\ell)$, one has
$J_\ell(u) = \frac{1}{2}\|u - u_*\|^2 - \frac{1}{2}\|\ell\|^2$. -/
theorem hilbertQuadFunctional_eq_norm_sub_sq (ℓ : StrongDual ℝ S) (u : S) :
    hilbertQuadFunctional ℓ u =
      (1 / 2 : ℝ) * ‖u - (InnerProductSpace.toDual ℝ S).symm ℓ‖ ^ 2 -
        (1 / 2 : ℝ) * ‖ℓ‖ ^ 2 := by
  let u_star : S := (InnerProductSpace.toDual ℝ S).symm ℓ
  have hℓ : ℓ u = ⟪u, u_star⟫_ℝ := by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := S) (x := u) (y := ℓ)).symm
  have hnorm : ‖u_star‖ = ‖ℓ‖ := (InnerProductSpace.toDual ℝ S).symm.norm_map ℓ
  rw [hilbertQuadFunctional_def, hℓ, ← hnorm, norm_sub_sq_real]
  ring

/-- Fréchet derivative of `hilbertQuadFunctional ℓ` at `u` equals
`InnerProductSpace.toDual ℝ S u - ℓ`. -/
theorem hasFDerivAt_hilbertQuadFunctional (ℓ : StrongDual ℝ S) (u : S) :
    HasFDerivAt (hilbertQuadFunctional ℓ) (InnerProductSpace.toDual ℝ S u - ℓ) u := by
  have hsq : HasFDerivAt (fun x : S ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (InnerProductSpace.toDual ℝ S u) u := by
    have hd := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ)
    rw [two_smul] at hd
    convert hd using 1
    ext h
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, add_apply, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  exact hsq.sub ℓ.hasFDerivAt

/-- `hilbertQuadFunctional ℓ` is everywhere Fréchet differentiable on `S`. -/
theorem differentiable_hilbertQuadFunctional (ℓ : StrongDual ℝ S) :
    Differentiable ℝ (hilbertQuadFunctional ℓ) :=
  fun u ↦ (hasFDerivAt_hilbertQuadFunctional ℓ u).differentiableAt

/-- Explicit formula for `fderiv ℝ (hilbertQuadFunctional ℓ) u`. -/
@[simp, grind =]
theorem fderiv_hilbertQuadFunctional (ℓ : StrongDual ℝ S) (u : S) :
    fderiv ℝ (hilbertQuadFunctional ℓ) u = InnerProductSpace.toDual ℝ S u - ℓ :=
  (hasFDerivAt_hilbertQuadFunctional ℓ u).fderiv

/-- The Riesz gradient of `hilbertQuadFunctional ℓ` is the affine displacement
`u ↦ u - (InnerProductSpace.toDual ℝ S).symm ℓ`. -/
@[simp, grind =]
theorem rieszGrad_hilbertQuadFunctional (ℓ : StrongDual ℝ S) (u : S) :
    rieszGrad (hilbertQuadFunctional ℓ) u = u - (InnerProductSpace.toDual ℝ S).symm ℓ := by
  rw [rieszGrad_def, fderiv_hilbertQuadFunctional, map_sub, LinearIsometryEquiv.symm_apply_apply]

/-- The Fréchet derivative of `hilbertQuadFunctional ℓ` is `1`-Lipschitz on `S`. -/
theorem lipschitzWith_fderiv_hilbertQuadFunctional (ℓ : StrongDual ℝ S) :
    LipschitzWith 1 (fderiv ℝ (hilbertQuadFunctional ℓ)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simp only [fderiv_hilbertQuadFunctional, NNReal.coe_one, one_mul, dist_sub_right]
    exact ((InnerProductSpace.toDual ℝ S).isometry.dist_eq u v).le

/-- `hilbertQuadFunctional ℓ` is bounded below on `S` (by `-(1 / 2) * ‖ℓ‖ ^ 2`). -/
theorem bddBelow_hilbertQuadFunctional (ℓ : StrongDual ℝ S) :
    BddBelow (Set.range (hilbertQuadFunctional ℓ)) :=
  ⟨-(1 / 2 : ℝ) * ‖ℓ‖ ^ 2, forall_mem_range.mpr fun u ↦ by
    rw [hilbertQuadFunctional_eq_norm_sub_sq]
    nlinarith [sq_nonneg ‖u - (InnerProductSpace.toDual ℝ S).symm ℓ‖]⟩

/-- The global infimum of `hilbertQuadFunctional ℓ` equals `-(1 / 2) * ‖ℓ‖ ^ 2`. -/
theorem iInf_hilbertQuadFunctional (ℓ : StrongDual ℝ S) :
    (⨅ u, hilbertQuadFunctional ℓ u) = -(1 / 2 : ℝ) * ‖ℓ‖ ^ 2 := by
  refine le_antisymm ?_ (le_ciInf fun u ↦ ?_)
  · refine (ciInf_le (bddBelow_hilbertQuadFunctional ℓ)
      ((InnerProductSpace.toDual ℝ S).symm ℓ)).trans_eq ?_
    rw [hilbertQuadFunctional_eq_norm_sub_sq, sub_self, norm_zero]
    ring
  · rw [hilbertQuadFunctional_eq_norm_sub_sq]
    nlinarith [sq_nonneg ‖u - (InnerProductSpace.toDual ℝ S).symm ℓ‖]

/-- A vector `u : S` minimizes `hilbertQuadFunctional ℓ` on `Set.univ` if and only if
`u = (InnerProductSpace.toDual ℝ S).symm ℓ`. -/
theorem isMinOn_hilbertQuadFunctional_iff (ℓ : StrongDual ℝ S) {u : S} :
    IsMinOn (hilbertQuadFunctional ℓ) Set.univ u ↔
      u = (InnerProductSpace.toDual ℝ S).symm ℓ := by
  rw [isMinOn_iff_fderiv_eq_zero_of_convexOn (convexOn_hilbertQuadFunctional ℓ)
    (differentiable_hilbertQuadFunctional ℓ), fderiv_hilbertQuadFunctional, sub_eq_zero]
  exact ⟨fun h ↦ by simpa using congrArg (InnerProductSpace.toDual ℝ S).symm h,
    fun h ↦ by simp [h]⟩

/-- **Global Palais--Smale property of `hilbertQuadFunctional`.** On any real Hilbert space `S`
(finite- or infinite-dimensional), `hilbertQuadFunctional ℓ` satisfies `TauCeti.IsPalaisSmale` at
every level `m : ℝ`: any sequence with `‖rieszGrad (hilbertQuadFunctional ℓ) (u n)‖ → 0` converges
directly in norm to `(InnerProductSpace.toDual ℝ S).symm ℓ`. -/
theorem isPalaisSmale_hilbertQuadFunctional (ℓ : StrongDual ℝ S) :
    TauCeti.IsPalaisSmale (hilbertQuadFunctional ℓ) := by
  rw [isPalaisSmale_iff_rieszGrad]
  intro _ u _ hgrad
  simp only [rieszGrad_hilbertQuadFunctional] at hgrad
  exact ⟨(InnerProductSpace.toDual ℝ S).symm ℓ, id, strictMono_id,
    tendsto_iff_norm_sub_tendsto_zero.mpr hgrad⟩

/-- **Explicit closed-form steepest-descent trajectory for `hilbertQuadFunctional ℓ`.** From any
initial datum `u₀ : S`, the steepest-descent flow at time `t : ℝ` is given by
`u_* + Real.exp (-t) • (u₀ - u_*)` where `u_* = (InnerProductSpace.toDual ℝ S).symm ℓ`. -/
theorem steepestDescentFlow_hilbertQuadFunctional_eq (ℓ : StrongDual ℝ S) (u₀ : S) (t : ℝ) :
    steepestDescentFlow (hilbertQuadFunctional ℓ)
      (lipschitzWith_fderiv_hilbertQuadFunctional ℓ) t u₀ =
      (InnerProductSpace.toDual ℝ S).symm ℓ +
        Real.exp (-t) • (u₀ - (InnerProductSpace.toDual ℝ S).symm ℓ) := by
  let u_star : S := (InnerProductSpace.toDual ℝ S).symm ℓ
  let γ : ℝ → S := fun s ↦ u_star + Real.exp (-s) • (u₀ - u_star)
  have hγ_deriv (s : ℝ) :
      HasDerivAt γ (-rieszGrad (hilbertQuadFunctional ℓ) (γ s)) s := by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
      simpa only [mul_neg_one] using (hasDerivAt_neg s).exp
    have hd : HasDerivAt γ ((-Real.exp (-s)) • (u₀ - u_star)) s := by
      simpa only [zero_add] using (hexp.smul_const (u₀ - u_star)).const_add u_star
    have hgrad_eq : -rieszGrad (hilbertQuadFunctional ℓ) (γ s) =
        (-Real.exp (-s)) • (u₀ - u_star) := by
      simp only [rieszGrad_hilbertQuadFunctional, γ, u_star, add_sub_cancel_left, neg_smul]
    rwa [hgrad_eq]
  have hγ0 : γ 0 = u₀ := by simp [γ, u_star]
  have heq := TauCeti.eq_flowOfLipschitz
    (lipschitzWith_neg_rieszGrad (lipschitzWith_fderiv_hilbertQuadFunctional ℓ)) hγ_deriv t
  rw [hγ0, ← steepestDescentFlow_def] at heq
  exact heq.symm

/-- **Convergence of steepest descent for `hilbertQuadFunctional ℓ`.** From every initial datum
`u₀ : S`, `t ↦ steepestDescentFlow (hilbertQuadFunctional ℓ) _ t u₀` converges as `t → ∞` to the
unique Riesz minimizer `(InnerProductSpace.toDual ℝ S).symm ℓ`. -/
theorem tendsto_steepestDescentFlow_hilbertQuadFunctional (ℓ : StrongDual ℝ S) (u₀ : S) :
    Tendsto (fun t ↦ steepestDescentFlow (hilbertQuadFunctional ℓ)
      (lipschitzWith_fderiv_hilbertQuadFunctional ℓ) t u₀)
      atTop (𝓝 ((InnerProductSpace.toDual ℝ S).symm ℓ)) := by
  obtain ⟨u, hlim, hmin, -⟩ := steepestDescentFlow_tendsto_isMinOn
    (convexOn_hilbertQuadFunctional ℓ) (differentiable_hilbertQuadFunctional ℓ)
    (lipschitzWith_fderiv_hilbertQuadFunctional ℓ) (isPalaisSmale_hilbertQuadFunctional ℓ)
    (bddBelow_hilbertQuadFunctional ℓ) u₀
  rwa [(isMinOn_hilbertQuadFunctional_iff ℓ).mp hmin] at hlim

end HilbertQuadFunctional

/-! ### Infinite-dimensional non-vacuity and Palais--Smale sharpness witnesses -/

section Witnesses

private theorem not_finiteDimensional_lp2_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let e : Fin (d + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 (k : ℕ) (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hval : (∑ x : Fin (d + 1), g x • e x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) = 0 := by
      rw [hg]; rfl
    rw [lp.coeFn_sum] at hval
    simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e,
      lp.single_apply] at hval
    rw [Finset.sum_eq_single i] at hval
    · simpa using hval
    · intro b _ hbi
      have hne : (i : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne hbi.symm
      simp [Pi.single_eq_of_ne hne]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, d] at hcard
  omega

/-- **Infinite-dimensional Hilbert-space witness on `lp (fun _ : ℕ ↦ ℝ) 2`.** Exhibits a genuinely
infinite-dimensional real Hilbert space and a non-stationary functional `J` satisfying all
hypotheses of `steepestDescentFlow_tendsto_isMinOn` (`ConvexOn`, `Differentiable`,
`LipschitzWith 1 (fderiv ℝ J)`, `TauCeti.IsPalaisSmale`, and `BddBelow`), with nontrivial flow from
`0` (`fderiv ℝ J 0 ≠ 0`) converging to a nonzero global minimizer `u ≠ 0`. -/
theorem exists_infiniteDim_steepestDescent_witness_lp2 :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (J : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (hlip : LipschitzWith 1 (fderiv ℝ J))
        (u : lp (fun _ : ℕ ↦ ℝ) 2),
        ConvexOn ℝ Set.univ J ∧ Differentiable ℝ J ∧ TauCeti.IsPalaisSmale J ∧
          BddBelow (Set.range J) ∧ fderiv ℝ J 0 ≠ 0 ∧ u ≠ 0 ∧
          Tendsto (fun t ↦ steepestDescentFlow J hlip t 0) atTop (𝓝 u) ∧
          IsMinOn J Set.univ u ∧ fderiv ℝ J u = 0 := by
  refine ⟨not_finiteDimensional_lp2_nat, ?_⟩
  let v₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hval : v₀ 0 = 0 := by rw [h0]; rfl
    simp [v₀] at hval
  let ℓ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) v₀
  let J := hilbertQuadFunctional ℓ
  let hlip := lipschitzWith_fderiv_hilbertQuadFunctional ℓ
  have hdf0 : fderiv ℝ J 0 ≠ 0 := by
    rw [fderiv_hilbertQuadFunctional, map_zero, zero_sub, neg_ne_zero]
    exact (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).map_ne_zero_iff.mpr hv₀_ne
  have hsymm : (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm ℓ = v₀ :=
    (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm_apply_apply v₀
  refine ⟨J, hlip, v₀, convexOn_hilbertQuadFunctional ℓ, differentiable_hilbertQuadFunctional ℓ,
    isPalaisSmale_hilbertQuadFunctional ℓ, bddBelow_hilbertQuadFunctional ℓ, hdf0, hv₀_ne, ?_,
    (isMinOn_hilbertQuadFunctional_iff ℓ).mpr hsymm.symm, ?_⟩
  · simpa only [hsymm] using tendsto_steepestDescentFlow_hilbertQuadFunctional ℓ 0
  · rw [fderiv_hilbertQuadFunctional, sub_eq_zero]

/-- **Sharpness counterexample functional** $J(x) = \sqrt{x^2 + 1} - x$ on $\mathbb{R}$, which is
strictly positive, convex, $C^{1,1}$, and bounded below with infimum $0$, yet fails the
Palais--Smale condition at level $0$ and has divergent steepest-descent orbits. -/
def sqrtSubLinear (x : ℝ) : ℝ := √(x ^ 2 + 1) - x

/-- Definitional expansion of `sqrtSubLinear`. -/
theorem sqrtSubLinear_def (x : ℝ) : sqrtSubLinear x = √(x ^ 2 + 1) - x := rfl

private lemma abs_lt_sqrt_sq_add_one (x : ℝ) : |x| < √(x ^ 2 + 1) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

private lemma one_le_sqrt_sq_add_one (x : ℝ) : 1 ≤ √(x ^ 2 + 1) :=
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(x ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

private lemma sqrtSubLinear_mul_conj (x : ℝ) :
    sqrtSubLinear x * (√(x ^ 2 + 1) + x) = 1 := by
  calc (√(x ^ 2 + 1) - x) * (√(x ^ 2 + 1) + x)
      = √(x ^ 2 + 1) ^ 2 - x ^ 2 := by ring
    _ = (x ^ 2 + 1) - x ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = 1 := by ring

/-- `sqrtSubLinear x` is strictly positive for every `x : ℝ`. -/
theorem sqrtSubLinear_pos (x : ℝ) : 0 < sqrtSubLinear x := by
  have hlt : x < √(x ^ 2 + 1) := (le_abs_self x).trans_lt (abs_lt_sqrt_sq_add_one x)
  linarith [sqrtSubLinear_def x]

/-- `sqrtSubLinear` is bounded below on `ℝ`. -/
theorem bddBelow_sqrtSubLinear : BddBelow (Set.range sqrtSubLinear) :=
  ⟨0, forall_mem_range.mpr fun x ↦ (sqrtSubLinear_pos x).le⟩

private lemma tendsto_sqrtSubLinear_natCast :
    Tendsto (fun n : ℕ ↦ sqrtSubLinear (n : ℝ)) atTop (𝓝 0) := by
  have hupper (n : ℕ) : sqrtSubLinear (n : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by
    have hden_ge : (n : ℝ) + 1 ≤ √((n : ℝ) ^ 2 + 1) + (n : ℝ) := by
      linarith [one_le_sqrt_sq_add_one (n : ℝ)]
    have heq : sqrtSubLinear (n : ℝ) = (√((n : ℝ) ^ 2 + 1) + (n : ℝ))⁻¹ :=
      eq_inv_of_mul_eq_one_left (sqrtSubLinear_mul_conj (n : ℝ))
    rw [heq]
    exact inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hden_ge
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
    (fun n ↦ (sqrtSubLinear_pos (n : ℝ)).le) hupper

/-- The global infimum of `sqrtSubLinear` over `ℝ` is `0`. -/
theorem iInf_sqrtSubLinear : (⨅ x : ℝ, sqrtSubLinear x) = 0 :=
  le_antisymm
    (ge_of_tendsto' tendsto_sqrtSubLinear_natCast fun n ↦ ciInf_le bddBelow_sqrtSubLinear (n : ℝ))
    (le_ciInf fun x ↦ (sqrtSubLinear_pos x).le)

private lemma hasDerivAt_sqrtSubLinear (x : ℝ) :
    HasDerivAt sqrtSubLinear (x / √(x ^ 2 + 1) - 1) x := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
  have hsqrt : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 + 1)) (x / √(x ^ 2 + 1)) x :=
    (hpoly.sqrt (by positivity)).congr_deriv (mul_div_mul_left x _ two_ne_zero)
  exact hsqrt.sub (hasDerivAt_id' x)

/-- `sqrtSubLinear` is everywhere differentiable on `ℝ`. -/
theorem differentiable_sqrtSubLinear : Differentiable ℝ sqrtSubLinear :=
  fun x ↦ (hasDerivAt_sqrtSubLinear x).differentiableAt

private lemma hasDerivAt_deriv_sqrtSubLinear (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y / √(y ^ 2 + 1) - 1) (1 / ((x ^ 2 + 1) * √(x ^ 2 + 1))) x := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
  have hsqrt : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 + 1)) (x / √(x ^ 2 + 1)) x :=
    (hpoly.sqrt (by positivity)).congr_deriv (mul_div_mul_left x _ two_ne_zero)
  have hsqrt_pos : 0 < √(x ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  refine (((hasDerivAt_id' x).div hsqrt hsqrt_pos.ne').sub_const (1 : ℝ)).congr_deriv ?_
  have hsq : √(x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [hsq]
  field_simp [hsqrt_pos.ne']
  linarith [hsq]

/-- `sqrtSubLinear` is convex on `Set.univ`. -/
theorem convexOn_sqrtSubLinear : ConvexOn ℝ Set.univ sqrtSubLinear := by
  have hderiv_eq : deriv sqrtSubLinear = fun x : ℝ ↦ x / √(x ^ 2 + 1) - 1 :=
    funext fun x ↦ (hasDerivAt_sqrtSubLinear x).deriv
  have hmono : Monotone (deriv sqrtSubLinear) := by
    rw [hderiv_eq]
    refine monotone_of_deriv_nonneg
      (fun x ↦ (hasDerivAt_deriv_sqrtSubLinear x).differentiableAt) fun x ↦ ?_
    rw [(hasDerivAt_deriv_sqrtSubLinear x).deriv]
    positivity
  exact (hmono.monotoneOn _).convexOn_of_deriv convex_univ
    differentiable_sqrtSubLinear.continuous.continuousOn
    differentiable_sqrtSubLinear.differentiableOn

/-- The Fréchet derivative of `sqrtSubLinear` is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_fderiv_sqrtSubLinear :
    LipschitzWith 2 (fderiv ℝ sqrtSubLinear) := by
  let g : ℝ → ℝ := fun x ↦ x / √(x ^ 2 + 1) - 1
  have hg_lip : LipschitzWith 1 g := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (hasDerivAt_deriv_sqrtSubLinear x).differentiableAt) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_deriv_sqrtSubLinear x).deriv,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hden : 1 ≤ (x ^ 2 + 1) * √(x ^ 2 + 1) := by
      nlinarith [sq_nonneg x, one_le_sqrt_sq_add_one x]
    exact div_le_one_of_le₀ hden (by positivity)
  have hfderiv_lip : LipschitzWith 1 (fderiv ℝ sqrtSubLinear) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hx : fderiv ℝ sqrtSubLinear x = ContinuousLinearMap.toSpanSingleton ℝ (g x) :=
        (hasDerivAt_sqrtSubLinear x).hasFDerivAt.fderiv
      have hy : fderiv ℝ sqrtSubLinear y = ContinuousLinearMap.toSpanSingleton ℝ (g y) :=
        (hasDerivAt_sqrtSubLinear y).hasFDerivAt.fderiv
      have hsub : ContinuousLinearMap.toSpanSingleton ℝ (g x) -
          ContinuousLinearMap.toSpanSingleton ℝ (g y) =
          ContinuousLinearMap.toSpanSingleton ℝ (g x - g y) := by
        ext; simp [mul_sub]
      rw [hx, hy, dist_eq_norm, hsub, ContinuousLinearMap.norm_toSpanSingleton, ← dist_eq_norm]
      exact hg_lip.dist_le_mul x y
  exact hfderiv_lip.weaken (by norm_num)

private lemma norm_fderiv_sqrtSubLinear (x : ℝ) :
    ‖fderiv ℝ sqrtSubLinear x‖ = sqrtSubLinear x / √(x ^ 2 + 1) := by
  have hx : fderiv ℝ sqrtSubLinear x =
      ContinuousLinearMap.toSpanSingleton ℝ (x / √(x ^ 2 + 1) - 1) :=
    (hasDerivAt_sqrtSubLinear x).hasFDerivAt.fderiv
  have hsqrt_pos : 0 < √(x ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hneg : x / √(x ^ 2 + 1) - 1 = -(sqrtSubLinear x / √(x ^ 2 + 1)) := by
    rw [sqrtSubLinear_def]
    field_simp [hsqrt_pos.ne']
    ring
  rw [hx, ContinuousLinearMap.norm_toSpanSingleton, hneg, Real.norm_eq_abs, abs_neg,
    abs_of_pos (div_pos (sqrtSubLinear_pos x) hsqrt_pos)]

/-- `sqrtSubLinear` fails `TauCeti.IsPalaisSmaleAt` at its infimum level `0` (witnessed by the
divergent sequence `n ↦ (n : ℝ)`). -/
theorem not_isPalaisSmaleAt_sqrtSubLinear_zero :
    ¬ TauCeti.IsPalaisSmaleAt sqrtSubLinear 0 := by
  have hps_seq : TauCeti.IsPalaisSmaleSeqAt sqrtSubLinear 0 (fun n : ℕ ↦ (n : ℝ)) := by
    refine ⟨tendsto_sqrtSubLinear_natCast, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_sqrtSubLinear_natCast (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_fderiv_sqrtSubLinear]
    exact div_le_self (sqrtSubLinear_pos _).le (one_le_sqrt_sq_add_one _)
  intro hps
  obtain ⟨x₀, σ, hσ, hlim⟩ := hps (fun n : ℕ ↦ (n : ℝ)) hps_seq
  have hcont : Tendsto (fun k ↦ sqrtSubLinear (σ k : ℝ)) atTop (𝓝 (sqrtSubLinear x₀)) :=
    (differentiable_sqrtSubLinear.continuous.tendsto x₀).comp hlim
  have hzero : Tendsto (fun k ↦ sqrtSubLinear (σ k : ℝ)) atTop (𝓝 0) :=
    tendsto_sqrtSubLinear_natCast.comp hσ.tendsto_atTop
  exact (sqrtSubLinear_pos x₀).ne' (tendsto_nhds_unique hcont hzero)

/-- `sqrtSubLinear` fails the global Palais--Smale condition `TauCeti.IsPalaisSmale`. -/
theorem not_isPalaisSmale_sqrtSubLinear : ¬ TauCeti.IsPalaisSmale sqrtSubLinear :=
  fun h ↦ not_isPalaisSmaleAt_sqrtSubLinear_zero (h 0)

/-- **Sharpness of the Palais--Smale hypothesis.** Although `sqrtSubLinear` is convex,
differentiable, $C^{1,1}$ (`LipschitzWith 2 (fderiv ℝ sqrtSubLinear)`), and strictly positive
(hence bounded below), its steepest-descent orbit from `0` admits no finite limit as `t → ∞`. -/
theorem not_exists_tendsto_steepestDescentFlow_sqrtSubLinear :
    ConvexOn ℝ Set.univ sqrtSubLinear ∧ Differentiable ℝ sqrtSubLinear ∧
      LipschitzWith 2 (fderiv ℝ sqrtSubLinear) ∧ BddBelow (Set.range sqrtSubLinear) ∧
      ¬ TauCeti.IsPalaisSmale sqrtSubLinear ∧
      ¬ ∃ u : ℝ, Tendsto (fun t ↦
        steepestDescentFlow sqrtSubLinear lipschitzWith_fderiv_sqrtSubLinear t 0)
        atTop (𝓝 u) := by
  refine ⟨convexOn_sqrtSubLinear, differentiable_sqrtSubLinear,
    lipschitzWith_fderiv_sqrtSubLinear, bddBelow_sqrtSubLinear,
    not_isPalaisSmale_sqrtSubLinear, ?_⟩
  rintro ⟨u, hlim⟩
  have hdf0 : fderiv ℝ sqrtSubLinear u = 0 :=
    fderiv_eq_zero_of_tendsto_steepestDescent differentiable_sqrtSubLinear
      lipschitzWith_fderiv_sqrtSubLinear.continuous bddBelow_sqrtSubLinear
      (fun t _ ↦ hasDerivAt_steepestDescentFlow lipschitzWith_fderiv_sqrtSubLinear 0 t) hlim
  have hnorm0 : ‖fderiv ℝ sqrtSubLinear u‖ = 0 := by rw [hdf0, norm_zero]
  rw [norm_fderiv_sqrtSubLinear] at hnorm0
  have hpos : 0 < sqrtSubLinear u / √(u ^ 2 + 1) :=
    div_pos (sqrtSubLinear_pos u) (Real.sqrt_pos.mpr (by positivity))
  linarith

end Witnesses

end Papers.arxiv_2206_06895

end
