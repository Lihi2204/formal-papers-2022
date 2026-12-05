module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohyun Kim, Hansol Park, Woojoo Shim,
   "Higher-order interaction model from geometric measurements", arXiv:2211.13001v1,
   https://arxiv.org/abs/2211.13001. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2211_13001.Basic

import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Emergent Behaviors, Relative-Distance Monotonicity, and Equilibrium Classification

This module formalizes Section 3 and Appendices A, B, and C of Dohyun Kim,
Hansol Park, and Woojoo Shim, "Higher-order interaction model from geometric measurements"
(`arXiv:2211.13001v1`), under standard Lean axioms.

## Main declarations

* **Conservation of center of mass**:
  `sum_gradient_simplexPotential_eq_zero`, `hasDerivAt_centerOfMass_of_isSimplexFlowSolution`, and
  `centerOfMass_eq_of_isSimplexFlowSolution`.
* **Relative-distance dissipation**:
  `hasDerivAt_sub_two_simplexFlow`, `hasDerivAt_dist_sq_two_simplexFlow`,
  `inner_sub_orthProj_eq_zero`, `hasDerivAt_sub_of_isSimplexFlowSolution`,
  `inner_sub_sub_orthProj_eq_norm_sq`, `hasDerivAt_dist_sq_of_isSimplexFlowSolution`, and
  `dist_sq_antitoneOn_of_isSimplexFlowSolution`.
* **Distance to center of mass and ball trapping**:
  `orthProj_sub_avg_orth_sq`, `hasDerivAt_dist_centerOfMass_sq_of_isSimplexFlowSolution`,
  `dist_centerOfMass_sq_antitoneOn_of_isSimplexFlowSolution`, and
  `norm_sub_centerOfMass_le_of_isSimplexFlowSolution`.
* **Asymptotic convergence, equilibrium classification, and hierarchy**:
  `integrableOn_Ioi_norm_deriv_and_tendsto_of_isSimplexFlowSolution`,
  `exists_affineSubspace_of_all_simplexVol_eq_zero`,
  `simplexVol_mul_norm_sub_orthProj_eq_zero_of_gradient_eq_zero`,
  `exists_affineSubspace_of_equilibrium_case_pos`,
  `exists_affineSubspace_of_equilibrium_case_zero`,
  `exists_affineSubspace_of_gradient_simplexPotential_eq_zero`,
  `exists_affineSubspace_of_simplexPotential_eq_zero`,
  `exists_affineSubspace_tendsto_of_isSimplexFlowSolution`, `affineEquilibriumSet`,
  `constant_isSimplexFlowSolution_of_mem_affineEquilibriumSet`,
  `simplexPotential_eq_zero_iff_mem_affineEquilibriumSet`,
  `gradient_simplexPotential_eq_zero_iff_mem_affineEquilibriumSet`,
  `tendsto_simplexPotential_zero_of_isSimplexFlowSolution`, `affineEquilibriumSet_mono`,
  `affineEquilibriumSet_ssubset`, and `affineEquilibriumSet_top`.

## Source correspondence

* Section 3, Proposition 3.1:
  `sum_gradient_simplexPotential_eq_zero`, `hasDerivAt_centerOfMass_of_isSimplexFlowSolution`, and
  `centerOfMass_eq_of_isSimplexFlowSolution`.
* Appendix A and Lemma 3.1: `hasDerivAt_sub_two_simplexFlow`,
  `hasDerivAt_dist_sq_two_simplexFlow`, `inner_sub_orthProj_eq_zero`,
  `hasDerivAt_sub_of_isSimplexFlowSolution`, `inner_sub_sub_orthProj_eq_norm_sq`,
  `hasDerivAt_dist_sq_of_isSimplexFlowSolution`, and `dist_sq_antitoneOn_of_isSimplexFlowSolution`.
* Appendix B and Lemma 3.2: `orthProj_sub_avg_orth_sq`,
  `hasDerivAt_dist_centerOfMass_sq_of_isSimplexFlowSolution`,
  `dist_centerOfMass_sq_antitoneOn_of_isSimplexFlowSolution`, and
  `norm_sub_centerOfMass_le_of_isSimplexFlowSolution`.
* Theorem 3.1 and Appendix C:
  `integrableOn_Ioi_norm_deriv_and_tendsto_of_isSimplexFlowSolution`,
  `exists_affineSubspace_of_all_simplexVol_eq_zero`,
  `simplexVol_mul_norm_sub_orthProj_eq_zero_of_gradient_eq_zero`,
  `exists_affineSubspace_of_equilibrium_case_pos`,
  `exists_affineSubspace_of_equilibrium_case_zero`,
  `exists_affineSubspace_of_gradient_simplexPotential_eq_zero`,
  `exists_affineSubspace_of_simplexPotential_eq_zero`, and
  `exists_affineSubspace_tendsto_of_isSimplexFlowSolution` (with explicit `1 ≤ n`, `n ≤ d + 1`,
  and `0 < κ` hypotheses).
* Remark 3.1: `affineEquilibriumSet`,
  `constant_isSimplexFlowSolution_of_mem_affineEquilibriumSet`,
  `simplexPotential_eq_zero_iff_mem_affineEquilibriumSet`,
  `gradient_simplexPotential_eq_zero_iff_mem_affineEquilibriumSet`,
  `tendsto_simplexPotential_zero_of_isSimplexFlowSolution`, `affineEquilibriumSet_mono`,
  `affineEquilibriumSet_ssubset` (under `m + 1 ≤ N`), and `affineEquilibriumSet_top` (for
  `E (d + 1) = Set.univ` on `Config d N`).

## Formalization notes

Explicit dimension bound `n ≤ d + 1`, positive coupling `0 < κ`, and strict-hierarchy threshold
`m + 1 ≤ N` are included in Theorem 3.1 and Remark 3.1; see
`## Formalization Notes` in `Papers/arxiv_2211_13001/README.md`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set PaperLib
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2211_13001

/-! ### 1. Translation invariance and conservation of center of mass -/

section CenterOfMassConservation

private lemma hasDerivAt_coord_of_isSimplexFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ X s i) (-(∇ (simplexPotential n κ) (X t) i)) t := by
  have hX_deriv := ((isSimplexFlowSolution_iff n κ X).mp hX).2 t ht
  have hp := (PiLp.proj (𝕜 := ℝ) 2
    (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).hasFDerivAt.comp_hasDerivAt t hX_deriv
  simpa only [Function.comp_def, PiLp.proj_apply, PiLp.neg_apply] using hp

/-- The sum of the particlewise gradients of `simplexPotential n κ` vanishes identically by
translation invariance. -/
theorem sum_gradient_simplexPotential_eq_zero (n : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N) :
    ∑ i : Fin N, ∇ (simplexPotential n κ) X i = 0 := by
  let ξ : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, ∇ (simplexPotential n κ) X i
  let cξ : Config d N := WithLp.toLp 2 fun _ : Fin N ↦ ξ
  have hdiff : DifferentiableAt ℝ (simplexPotential n κ) X :=
    (contDiff_simplexPotential n κ 1).differentiable one_ne_zero X
  have hcurve : HasDerivAt (fun s : ℝ ↦ X + s • cξ) cξ (0 : ℝ) := by
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • cξ) ((1 : ℝ) • cξ) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const cξ
    simpa only [one_smul] using hsmul.const_add X
  have h0 : X + (0 : ℝ) • cξ = X := by simp
  have hchain :
      HasDerivAt (fun s : ℝ ↦ simplexPotential n κ (X + s • cξ))
        ⟪∇ (simplexPotential n κ) X, cξ⟫ (0 : ℝ) := by
    have hf := (h0.symm ▸ hdiff.hasGradientAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcurve
    change HasDerivAt (simplexPotential n κ ∘ fun s : ℝ ↦ X + s • cξ)
      ⟪∇ (simplexPotential n κ) X, cξ⟫ (0 : ℝ)
    convert hf using 1
    simp
  have hconst : (fun s : ℝ ↦ simplexPotential n κ (X + s • cξ)) =
      fun _ : ℝ ↦ simplexPotential n κ X := by
    funext s
    have hadd : X + s • cξ = WithLp.toLp 2 (fun i ↦ s • ξ + X i) := by
      ext i j
      simp [cξ, add_comm]
    rw [hadd, simplexPotential_vadd_const]
  have hzero : HasDerivAt (fun s : ℝ ↦ simplexPotential n κ (X + s • cξ)) 0 (0 : ℝ) := by
    rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (simplexPotential n κ X)
  have hinner : ⟪∇ (simplexPotential n κ) X, cξ⟫ = 0 := hchain.unique hzero
  rw [PiLp.inner_apply] at hinner
  have hsum : (∑ i : Fin N, ⟪∇ (simplexPotential n κ) X i, cξ i⟫) = ‖ξ‖ ^ 2 := by
    have hci : ∀ i : Fin N, cξ i = ξ := fun _ ↦ rfl
    simp_rw [hci, ← sum_inner]
    exact real_inner_self_eq_norm_sq ξ
  rw [hsum, sq_eq_zero_iff, norm_eq_zero] at hinner
  exact hinner

private lemma continuous_centerOfMass {d N : ℕ} :
    Continuous (centerOfMass (d := d) (N := N)) := by
  have hfun : (centerOfMass (d := d) (N := N)) =
      fun X : Config d N ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, X i := funext centerOfMass_def
  rw [hfun]
  have hsum_set : ∀ s : Finset (Fin N), Continuous fun X : Config d N ↦ ∑ i ∈ s, X i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simpa [Finset.sum_insert ha] using
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) a).continuous.fun_add ih
  exact (hsum_set Finset.univ).const_smul (N : ℝ)⁻¹

/-- Along any `IsSimplexFlowSolution`, the center of mass has zero time derivative for `t > 0`. -/
theorem hasDerivAt_centerOfMass_of_isSimplexFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ centerOfMass (X s)) 0 t := by
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : Fin N, X s i)
        (∑ i : Fin N, -(∇ (simplexPotential n κ) (X t) i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_coord_of_isSimplexFlowSolution hX i ht
  have hcom := hsum.const_smul (N : ℝ)⁻¹
  have hfun : (fun s ↦ centerOfMass (X s)) =
      fun s ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, X s i := funext fun s ↦ centerOfMass_def (X s)
  rw [hfun]
  convert hcom using 1
  rw [Finset.sum_neg_distrib, sum_gradient_simplexPotential_eq_zero, neg_zero, smul_zero]

/-- Conservation of the center of mass along any `IsSimplexFlowSolution` on `[0, ∞)`. -/
theorem centerOfMass_eq_of_isSimplexFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) {t : ℝ} (ht : 0 ≤ t) :
    centerOfMass (X t) = centerOfMass (X 0) := by
  have hcont : ContinuousOn (fun s ↦ ‖centerOfMass (X s) - centerOfMass (X 0)‖ ^ 2)
      (Set.Ici 0) :=
    ((continuous_centerOfMass.comp_continuousOn ((isSimplexFlowSolution_iff n κ X).mp hX).1).sub
      continuousOn_const).norm.pow 2
  have hanti : AntitoneOn (fun s ↦ ‖centerOfMass (X s) - centerOfMass (X 0)‖ ^ 2)
      (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (f' := fun _ ↦ (0 : ℝ)) (fun s hs ↦ ?_) (fun _ _ ↦ le_rfl)
    rw [interior_Ici] at hs
    have hd := ((hasDerivAt_centerOfMass_of_isSimplexFlowSolution hX hs).sub_const
      (centerOfMass (X 0))).norm_sq
    convert hd.hasDerivWithinAt using 1
    simp
  have hle := hanti self_mem_Ici ht ht
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
  have hzero : ‖centerOfMass (X t) - centerOfMass (X 0)‖ = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖centerOfMass (X t) - centerOfMass (X 0)‖])
      (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end CenterOfMassConservation

/-! ### 2. Pairwise relative-distance dissipation -/

section PairwiseDistanceDecay

private lemma hasGradientAt_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a x : E) :
    HasGradientAt (fun y : E ↦ ‖y - a‖ ^ 2) ((2 : ℝ) • (x - a)) x := by
  have hn := ((hasFDerivAt_id x).sub_const a).norm_sq
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hn.congr_fderiv ?_
  ext v
  simp

private lemma hasGradientAt_sq_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} {g' x : E} (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y : E ↦ (g y) ^ 2) ((2 * g x) • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * g x) (g x) := by
    simpa using hasDerivAt_pow 2 (g x)
  refine (hd.comp_hasFDerivAt x hg).congr_fderiv ?_
  ext v
  simp [mul_assoc]

private lemma hasGradientAt_simplexVol_two_snoc_sq {d : ℕ}
    (a b z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Affine.simplexVol (Fin.snoc ![a, b] y) ^ 2)
      ((1 / 4 : ℝ) •
        (‖a - b‖ ^ 2 • (2 • z - a - b) + (‖z - a‖ ^ 2 - ‖z - b‖ ^ 2) • (a - b))) z := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (1 / 16 : ℝ) * (2 * ‖a - b‖ ^ 2 * (‖y - a‖ ^ 2 + ‖y - b‖ ^ 2) -
      (‖y - a‖ ^ 2 - ‖y - b‖ ^ 2) ^ 2 - ‖a - b‖ ^ 4)
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Affine.simplexVol (Fin.snoc ![a, b] y) ^ 2) = f := by
    funext y
    rw [Affine.simplexVol_two_sq_heron]
    have h0 : (Fin.snoc ![a, b] y : Fin 3 → EuclideanSpace ℝ (Fin d)) 0 = a := by simp
    have h1 : (Fin.snoc ![a, b] y : Fin 3 → EuclideanSpace ℝ (Fin d)) 1 = b := by simp
    have h2 : (Fin.snoc ![a, b] y : Fin 3 → EuclideanSpace ℝ (Fin d)) 2 = y := by simp
    rw [h0, h1, h2, dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev b y, norm_sub_rev a y]
    dsimp [f]
    ring
  have ha := hasGradientAt_norm_sub_sq a z
  have hb := hasGradientAt_norm_sub_sq b z
  have hsum : HasGradientAt (fun y ↦ ‖y - a‖ ^ 2 + ‖y - b‖ ^ 2)
      ((2 : ℝ) • (z - a) + (2 : ℝ) • (z - b)) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact ha.hasFDerivAt.add hb.hasFDerivAt
  have hdiff : HasGradientAt (fun y ↦ ‖y - a‖ ^ 2 - ‖y - b‖ ^ 2)
      ((2 : ℝ) • (z - a) - (2 : ℝ) • (z - b)) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact ha.hasFDerivAt.sub hb.hasFDerivAt
  have hdiff_sq := hasGradientAt_sq_comp hdiff
  have hterm1 : HasGradientAt (fun y ↦ 2 * ‖a - b‖ ^ 2 * (‖y - a‖ ^ 2 + ‖y - b‖ ^ 2))
      ((2 * ‖a - b‖ ^ 2) • ((2 : ℝ) • (z - a) + (2 : ℝ) • (z - b))) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hsum.hasFDerivAt.const_mul (2 * ‖a - b‖ ^ 2)
  have hsub1 : HasGradientAt
      (fun y ↦ 2 * ‖a - b‖ ^ 2 * (‖y - a‖ ^ 2 + ‖y - b‖ ^ 2) -
        (‖y - a‖ ^ 2 - ‖y - b‖ ^ 2) ^ 2 - ‖a - b‖ ^ 4)
      ((2 * ‖a - b‖ ^ 2) • ((2 : ℝ) • (z - a) + (2 : ℝ) • (z - b)) -
        (2 * (‖z - a‖ ^ 2 - ‖z - b‖ ^ 2)) • ((2 : ℝ) • (z - a) - (2 : ℝ) • (z - b))) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hterm1.hasFDerivAt.sub hdiff_sq.hasFDerivAt).sub_const (‖a - b‖ ^ 4)
  have hf : HasGradientAt f
      ((1 / 16 : ℝ) • ((2 * ‖a - b‖ ^ 2) • ((2 : ℝ) • (z - a) + (2 : ℝ) • (z - b)) -
        (2 * (‖z - a‖ ^ 2 - ‖z - b‖ ^ 2)) • ((2 : ℝ) • (z - a) - (2 : ℝ) • (z - b)))) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hsub1.hasFDerivAt.const_mul (1 / 16 : ℝ)
  rw [hfun]
  convert hf using 1
  module

private lemma norm_sub_sq_polarization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y u v : E) :
    ‖x - v‖ ^ 2 - ‖x - u‖ ^ 2 - ‖y - v‖ ^ 2 + ‖y - u‖ ^ 2 = 2 * ⟪x - y, u - v⟫ := by
  rw [norm_sub_sq_real x v, norm_sub_sq_real x u, norm_sub_sq_real y v, norm_sub_sq_real y u,
    inner_sub_left, inner_sub_right, inner_sub_right]
  ring

private lemma gradient_two_simplexPotential_apply (κ : ℝ) {d N : ℕ} (X : Config d N)
    (i : Fin N) :
    ∇ (simplexPotential 2 κ) X i =
      (κ / (8 * (N : ℝ) ^ 2)) •
        ∑ k : Fin N, ∑ ℓ : Fin N,
          (‖X k - X ℓ‖ ^ 2 • (2 • X i - X k - X ℓ) +
            (‖X i - X k‖ ^ 2 - ‖X i - X ℓ‖ ^ 2) • (X k - X ℓ)) := by
  rw [gradient_simplexPotential_apply]
  let e : (Fin 2 → Fin N) ≃ Fin N × Fin N :=
    { toFun := fun j ↦ (j 0, j 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun j ↦ by ext a; fin_cases a <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum :
      (∑ j : Fin 2 → Fin N,
          ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
            Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i)) =
        (1 / 4 : ℝ) • ∑ k : Fin N, ∑ ℓ : Fin N,
          (‖X k - X ℓ‖ ^ 2 • (2 • X i - X k - X ℓ) +
            (‖X i - X k‖ ^ 2 - ‖X i - X ℓ‖ ^ 2) • (X k - X ℓ)) := by
    rw [Fintype.sum_equiv e _ (fun p ↦ (1 / 4 : ℝ) •
      (‖X p.1 - X p.2‖ ^ 2 • (2 • X i - X p.1 - X p.2) +
        (‖X i - X p.1‖ ^ 2 - ‖X i - X p.2‖ ^ 2) • (X p.1 - X p.2))) fun j ↦ by
      have hvec : (fun a : Fin 2 ↦ X (j a)) = ![X (j 0), X (j 1)] := by
        ext a c; fin_cases a <;> rfl
      rw [hvec]
      exact (hasGradientAt_simplexVol_two_snoc_sq (X (j 0)) (X (j 1)) (X i)).gradient]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.smul_sum]
  rw [hsum, smul_smul]
  congr 1
  ring

/-- Difference ODE identity for the `2`-simplex gradient flow. -/
theorem hasDerivAt_sub_two_simplexFlow {κ : ℝ} {d N : ℕ} {X : ℝ → Config d N}
    (hX : IsSimplexFlowSolution 2 κ X) (i j : Fin N) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ X s i - X s j)
      ((κ / (4 * (N : ℝ) ^ 2)) •
        ∑ k : Fin N, ∑ ℓ : Fin N,
          (-(‖X t k - X t ℓ‖ ^ 2) • (X t i - X t j) +
            ⟪X t i - X t j, X t k - X t ℓ⟫ • (X t k - X t ℓ))) t := by
  have hi := hasDerivAt_coord_of_isSimplexFlowSolution hX i ht
  have hj := hasDerivAt_coord_of_isSimplexFlowSolution hX j ht
  convert hi.sub hj using 1
  rw [gradient_two_simplexPotential_apply, gradient_two_simplexPotential_apply]
  simp only [neg_smul, neg_sub_neg, ← smul_sub, ← Finset.sum_sub_distrib]
  have hinner :
      (∑ k : Fin N, ∑ ℓ : Fin N,
          ((‖X t k - X t ℓ‖ ^ 2 • (2 • X t j - X t k - X t ℓ) +
              (‖X t j - X t k‖ ^ 2 - ‖X t j - X t ℓ‖ ^ 2) • (X t k - X t ℓ)) -
            (‖X t k - X t ℓ‖ ^ 2 • (2 • X t i - X t k - X t ℓ) +
              (‖X t i - X t k‖ ^ 2 - ‖X t i - X t ℓ‖ ^ 2) • (X t k - X t ℓ)))) =
        (2 : ℝ) • ∑ k : Fin N, ∑ ℓ : Fin N,
          (-(‖X t k - X t ℓ‖ ^ 2) • (X t i - X t j) +
            ⟪X t i - X t j, X t k - X t ℓ⟫ • (X t k - X t ℓ)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hpol := norm_sub_sq_polarization (X t i) (X t j) (X t k) (X t ℓ)
    have hvec :
        (‖X t k - X t ℓ‖ ^ 2 • (2 • X t j - X t k - X t ℓ) +
            (‖X t j - X t k‖ ^ 2 - ‖X t j - X t ℓ‖ ^ 2) • (X t k - X t ℓ)) -
          (‖X t k - X t ℓ‖ ^ 2 • (2 • X t i - X t k - X t ℓ) +
            (‖X t i - X t k‖ ^ 2 - ‖X t i - X t ℓ‖ ^ 2) • (X t k - X t ℓ)) =
          -(2 * ‖X t k - X t ℓ‖ ^ 2) • (X t i - X t j) +
            (‖X t i - X t ℓ‖ ^ 2 - ‖X t i - X t k‖ ^ 2 - ‖X t j - X t ℓ‖ ^ 2 +
              ‖X t j - X t k‖ ^ 2) • (X t k - X t ℓ) := by
      module
    rw [hvec, hpol]
    module
  rw [hinner, smul_smul]
  simp only [neg_smul]
  congr 1
  ring

/-- Exact time derivative of squared pairwise distance for the `2`-simplex gradient flow. -/
theorem hasDerivAt_dist_sq_two_simplexFlow {κ : ℝ} {d N : ℕ} {X : ℝ → Config d N}
    (hX : IsSimplexFlowSolution 2 κ X) (i j : Fin N) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ ‖X s i - X s j‖ ^ 2)
      ((κ / (2 * (N : ℝ) ^ 2)) *
        ∑ k : Fin N, ∑ ℓ : Fin N,
          (-‖X t k - X t ℓ‖ ^ 2 * ‖X t i - X t j‖ ^ 2 +
            ⟪X t i - X t j, X t k - X t ℓ⟫ ^ 2)) t := by
  have hd := (hasDerivAt_sub_two_simplexFlow hX i j ht).norm_sq
  convert hd using 1
  rw [real_inner_smul_right, inner_sum]
  have hsum :
      (∑ k : Fin N,
          ⟪X t i - X t j,
            ∑ ℓ : Fin N,
              (-(‖X t k - X t ℓ‖ ^ 2) • (X t i - X t j) +
                ⟪X t i - X t j, X t k - X t ℓ⟫ • (X t k - X t ℓ))⟫) =
        ∑ k : Fin N, ∑ ℓ : Fin N,
          (-‖X t k - X t ℓ‖ ^ 2 * ‖X t i - X t j‖ ^ 2 +
            ⟪X t i - X t j, X t k - X t ℓ⟫ ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, sq]
    ring
  rw [hsum]
  ring

/-- Orthogonality of the residual `X i - orthProj ... (X i)` to every vector in the direction
of `affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a))`. -/
theorem inner_sub_orthProj_eq_zero {n : ℕ} (hn : 1 ≤ n) {d N : ℕ} (X : Config d N)
    (i : Fin N) (j : Fin n → Fin N) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a))).direction) :
    ⟪y, X i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
      ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X i) :
      EuclideanSpace ℝ (Fin d))⟫ = 0 := by
  let S := affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a))
  have hS : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩
  have hmem0 : X (j ⟨0, hn⟩) ∈ S := subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩
  have hres :
      X i - (EuclideanGeometry.orthProj S hS (X i) : EuclideanSpace ℝ (Fin d)) =
        S.directionᗮ.starProjection (X i - X (j ⟨0, hn⟩)) :=
    EuclideanGeometry.vsub_orthProj_eq_starProjection S hS hmem0 (X i)
  rw [show X i - (EuclideanGeometry.orthProj S hS (X i) : EuclideanSpace ℝ (Fin d)) =
    S.directionᗮ.starProjection (X i - X (j ⟨0, hn⟩)) from hres]
  exact Submodule.inner_right_of_mem_orthogonal hy
    (Submodule.starProjection_apply_mem S.directionᗮ (X i - X (j ⟨0, hn⟩)))

/-- Difference ODE identity for the general `n`-simplex gradient flow with `1 ≤ n`. -/
theorem hasDerivAt_sub_of_isSimplexFlowSolution {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) (i k : Fin N) {t : ℝ}
    (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ X s i - X s k)
      (-(κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2)) •
        ∑ j : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 •
            ((X t i - X t k) -
              ((EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                EuclideanSpace ℝ (Fin d)) -
              (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                EuclideanSpace ℝ (Fin d))))) t := by
  have hi := hasDerivAt_coord_of_isSimplexFlowSolution hX i ht
  have hk := hasDerivAt_coord_of_isSimplexFlowSolution hX k ht
  convert hi.sub hk using 1
  rw [gradient_simplexPotential_apply_of_one_le hn κ (X t) i,
    gradient_simplexPotential_apply_of_one_le hn κ (X t) k, neg_sub_neg, ← smul_sub, neg_smul,
    ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_neg, ← smul_sub]
  congr 1
  module

/-- Orthogonality identity for pairwise differences and projected residuals. -/
theorem inner_sub_sub_orthProj_eq_norm_sq {n : ℕ} (hn : 1 ≤ n) {d N : ℕ} (X : Config d N)
    (i k : Fin N) (j : Fin n → Fin N) :
    ⟪X i - X k,
      (X i - X k) -
        ((EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
          ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X i) :
          EuclideanSpace ℝ (Fin d)) -
        (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
          ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X k) :
          EuclideanSpace ℝ (Fin d)))⟫ =
      ‖(X i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
          ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X i) :
          EuclideanSpace ℝ (Fin d))) -
        (X k - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
          ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X k) :
          EuclideanSpace ℝ (Fin d)))‖ ^ 2 := by
  let S := affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a))
  let hS : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩
  let pi := EuclideanGeometry.orthProj S hS (X i)
  let pk := EuclideanGeometry.orthProj S hS (X k)
  have hmem : (pi : EuclideanSpace ℝ (Fin d)) - (pk : EuclideanSpace ℝ (Fin d)) ∈ S.direction :=
    AffineSubspace.vsub_mem_direction pi.2 pk.2
  have hi0 := inner_sub_orthProj_eq_zero hn X i j hmem
  have hk0 := inner_sub_orthProj_eq_zero hn X k j hmem
  have hsplit : X i - X k =
      ((X i - (pi : EuclideanSpace ℝ (Fin d))) - (X k - (pk : EuclideanSpace ℝ (Fin d)))) +
        ((pi : EuclideanSpace ℝ (Fin d)) - (pk : EuclideanSpace ℝ (Fin d))) := by
    module
  have hrhs :
      (X i - X k) - ((pi : EuclideanSpace ℝ (Fin d)) - (pk : EuclideanSpace ℝ (Fin d))) =
        (X i - (pi : EuclideanSpace ℝ (Fin d))) - (X k - (pk : EuclideanSpace ℝ (Fin d))) := by
    module
  change ⟪X i - X k,
      (X i - X k) - ((pi : EuclideanSpace ℝ (Fin d)) - (pk : EuclideanSpace ℝ (Fin d)))⟫ =
    ‖(X i - (pi : EuclideanSpace ℝ (Fin d))) - (X k - (pk : EuclideanSpace ℝ (Fin d)))‖ ^ 2
  rw [hrhs]
  nth_rw 1 [hsplit]
  rw [inner_add_left, real_inner_self_eq_norm_sq, inner_sub_right, hi0, hk0, sub_zero, add_zero]

/-- Exact time derivative of squared pairwise distance along any `IsSimplexFlowSolution` for
`1 ≤ n`. -/
theorem hasDerivAt_dist_sq_of_isSimplexFlowSolution {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) (i k : Fin N) {t : ℝ}
    (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ ‖X s i - X s k‖ ^ 2)
      (-(2 * κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2)) *
        ∑ j : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 *
            ‖(X t i - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                EuclideanSpace ℝ (Fin d))) -
              (X t k - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                EuclideanSpace ℝ (Fin d)))‖ ^ 2) t := by
  have hd := (hasDerivAt_sub_of_isSimplexFlowSolution hn hX i k ht).norm_sq
  convert hd using 1
  rw [real_inner_smul_right, inner_sum]
  have hsum :
      (∑ j : Fin n → Fin N,
          ⟪X t i - X t k,
            Affine.simplexVol
                (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^
                2 •
              ((X t i - X t k) -
                ((EuclideanGeometry.orthProj
                  (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                  ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                  EuclideanSpace ℝ (Fin d)) -
                (EuclideanGeometry.orthProj
                  (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                  ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                  EuclideanSpace ℝ (Fin d))))⟫) =
        ∑ j : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 *
            ‖(X t i - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                EuclideanSpace ℝ (Fin d))) -
              (X t k - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                EuclideanSpace ℝ (Fin d)))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, inner_sub_sub_orthProj_eq_norm_sq hn (X t) i k j]
  rw [hsum]
  ring

/-- For `1 ≤ n` and `0 ≤ κ`, every squared pairwise distance `t ↦ ‖X t i - X t j‖ ^ 2` is
non-increasing on `[0, ∞)` along any `IsSimplexFlowSolution`. -/
theorem dist_sq_antitoneOn_of_isSimplexFlowSolution {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ)
    {d N : ℕ} {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) (i j : Fin N) :
    AntitoneOn (fun t ↦ ‖X t i - X t j‖ ^ 2) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun t ↦ ‖X t i - X t j‖ ^ 2) (Set.Ici 0) := by
    have hXcont := ((isSimplexFlowSolution_iff n κ X).mp hX).1
    have hi := (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous.comp_continuousOn hXcont
    have hj := (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j).continuous.comp_continuousOn hXcont
    exact (hi.sub hj).norm.pow 2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (f' := fun t ↦ -(2 * κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2)) *
      ∑ m : Fin n → Fin N,
        Affine.simplexVol
            (fun a : Fin ((n - 1) + 1) ↦ X t (m (finCongr (Nat.sub_add_cancel hn) a))) ^ 2 *
          ‖(X t i - (EuclideanGeometry.orthProj
              (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (m a)))
              ⟨X t (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
              EuclideanSpace ℝ (Fin d))) -
            (X t j - (EuclideanGeometry.orthProj
              (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (m a)))
              ⟨X t (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t j) :
              EuclideanSpace ℝ (Fin d)))‖ ^ 2)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hasDerivAt_dist_sq_of_isSimplexFlowSolution hn hX i j ht).hasDerivWithinAt)
    (fun t _ ↦ by
      have hcoef : 0 ≤ 2 * κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2) := by positivity
      have hsum : 0 ≤ ∑ m : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X t (m (finCongr (Nat.sub_add_cancel hn) a))) ^ 2 *
            ‖(X t i - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (m a)))
                ⟨X t (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                EuclideanSpace ℝ (Fin d))) -
              (X t j - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (m a)))
                ⟨X t (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t j) :
                EuclideanSpace ℝ (Fin d)))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith)

end PairwiseDistanceDecay

/-! ### 3. Distance to center of mass and ball trapping -/

section CenterOfMassBound

/-- Orthogonality identity for the displacement `X i - centerOfMass X` against the centered
orthogonal-projection residual. -/
theorem orthProj_sub_avg_orth_sq {n : ℕ} (hn : 1 ≤ n) {d N : ℕ} (X : Config d N)
    (i : Fin N) (j : Fin n → Fin N) :
    ⟪X i - centerOfMass X,
      (X i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
        ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X i) :
        EuclideanSpace ℝ (Fin d))) -
      (N : ℝ)⁻¹ • ∑ k : Fin N,
        (X k - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
          ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X k) :
          EuclideanSpace ℝ (Fin d)))⟫ =
      ‖(X i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
          ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X i) :
          EuclideanSpace ℝ (Fin d))) -
        (N : ℝ)⁻¹ • ∑ k : Fin N,
          (X k - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
            ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X k) :
            EuclideanSpace ℝ (Fin d)))‖ ^ 2 := by
  let S := affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a))
  let hS : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩
  let H : Fin N → EuclideanSpace ℝ (Fin d) := fun m ↦
    (EuclideanGeometry.orthProj S hS (X m) : EuclideanSpace ℝ (Fin d))
  let Hbar : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ k : Fin N, H k
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hHi_eq : H i = (N : ℝ)⁻¹ • ∑ _k : Fin N, H i := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hN, one_smul]
  have hHdiff_mem : H i - Hbar ∈ S.direction := by
    have hrewrite : H i - Hbar = (N : ℝ)⁻¹ • ∑ k : Fin N, (H i - H k) := by
      nth_rw 1 [hHi_eq]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    rw [hrewrite]
    refine Submodule.smul_mem S.direction (N : ℝ)⁻¹ (Submodule.sum_mem S.direction fun k _ ↦ ?_)
    exact AffineSubspace.vsub_mem_direction
      (EuclideanGeometry.orthProj S hS (X i)).2 (EuclideanGeometry.orthProj S hS (X k)).2
  have horth_res : ∀ m : Fin N, ⟪H i - Hbar, X m - H m⟫ = 0 := fun m ↦
    inner_sub_orthProj_eq_zero hn X m j hHdiff_mem
  have horth_avg : ⟪H i - Hbar, (N : ℝ)⁻¹ • ∑ k : Fin N, (X k - H k)⟫ = 0 := by
    rw [real_inner_smul_right, inner_sum]
    simp_rw [horth_res, Finset.sum_const_zero, mul_zero]
  have horth_full :
      ⟪H i - Hbar, (X i - H i) - (N : ℝ)⁻¹ • ∑ k : Fin N, (X k - H k)⟫ = 0 := by
    rw [inner_sub_right, horth_res i, horth_avg, sub_zero]
  have hsplit : X i - centerOfMass X =
      ((X i - H i) - (N : ℝ)⁻¹ • ∑ k : Fin N, (X k - H k)) + (H i - Hbar) := by
    rw [centerOfMass_def]
    simp only [Finset.sum_sub_distrib, smul_sub]
    dsimp [Hbar]
    module
  change ⟪X i - centerOfMass X, (X i - H i) - (N : ℝ)⁻¹ • ∑ k : Fin N, (X k - H k)⟫ =
    ‖(X i - H i) - (N : ℝ)⁻¹ • ∑ k : Fin N, (X k - H k)‖ ^ 2
  nth_rw 1 [hsplit]
  rw [inner_add_left, real_inner_self_eq_norm_sq, horth_full, add_zero]

/-- Exact time derivative of squared distance to the initial center of mass along any
`IsSimplexFlowSolution` for `1 ≤ n`. -/
theorem hasDerivAt_dist_centerOfMass_sq_of_isSimplexFlowSolution {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} {d N : ℕ} {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X)
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ ‖X s i - centerOfMass (X 0)‖ ^ 2)
      (-(2 * κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2)) *
        ∑ j : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 *
            ‖(X t i - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                EuclideanSpace ℝ (Fin d))) -
              (N : ℝ)⁻¹ • ∑ k : Fin N,
                (X t k - (EuclideanGeometry.orthProj
                  (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                  ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                  EuclideanSpace ℝ (Fin d)))‖ ^ 2) t := by
  have hi := (hasDerivAt_coord_of_isSimplexFlowSolution hX i ht).sub_const (centerOfMass (X 0))
  have hderiv_rewrite :
      -(∇ (simplexPotential n κ) (X t) i) =
        -(κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2)) •
          ∑ j : Fin n → Fin N,
            Affine.simplexVol
                (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^
                2 •
              ((X t i - (EuclideanGeometry.orthProj
                  (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                  ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                  EuclideanSpace ℝ (Fin d))) -
                (N : ℝ)⁻¹ • ∑ k : Fin N,
                  (X t k - (EuclideanGeometry.orthProj
                    (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                    ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                    EuclideanSpace ℝ (Fin d)))) := by
    have hsum0 : (N : ℝ)⁻¹ • ∑ k : Fin N, ∇ (simplexPotential n κ) (X t) k = 0 := by
      rw [sum_gradient_simplexPotential_eq_zero, smul_zero]
    have hgrad_diff :
        -(∇ (simplexPotential n κ) (X t) i) =
          -(∇ (simplexPotential n κ) (X t) i -
            (N : ℝ)⁻¹ • ∑ k : Fin N, ∇ (simplexPotential n κ) (X t) k) := by
      rw [hsum0, sub_zero]
    rw [hgrad_diff, gradient_simplexPotential_apply_of_one_le hn κ (X t) i]
    simp_rw [gradient_simplexPotential_apply_of_one_le hn κ (X t)]
    rw [← Finset.smul_sum, smul_comm (N : ℝ)⁻¹ (κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2)), ← smul_sub,
      ← neg_smul]
    congr 1
    conv_lhs =>
      arg 2
      arg 2
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      rw [Finset.smul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.smul_sum, smul_comm, ← smul_sub]
  rw [hderiv_rewrite] at hi
  have hnorm_sq := hi.norm_sq
  convert hnorm_sq using 1
  have hcom : centerOfMass (X 0) = centerOfMass (X t) :=
    (centerOfMass_eq_of_isSimplexFlowSolution hX ht.le).symm
  rw [hcom, real_inner_smul_right, inner_sum]
  have hsum :
      (∑ j : Fin n → Fin N,
          ⟪X t i - centerOfMass (X t),
            Affine.simplexVol
                (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^
                2 •
              ((X t i - (EuclideanGeometry.orthProj
                  (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                  ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                  EuclideanSpace ℝ (Fin d))) -
                (N : ℝ)⁻¹ • ∑ k : Fin N,
                  (X t k - (EuclideanGeometry.orthProj
                    (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                    ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                    EuclideanSpace ℝ (Fin d))))⟫) =
        ∑ j : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 *
            ‖(X t i - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                EuclideanSpace ℝ (Fin d))) -
              (N : ℝ)⁻¹ • ∑ k : Fin N,
                (X t k - (EuclideanGeometry.orthProj
                  (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                  ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                  EuclideanSpace ℝ (Fin d)))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, orthProj_sub_avg_orth_sq hn (X t) i j]
  rw [hsum]
  ring

/-- For `1 ≤ n` and `0 ≤ κ`, the squared distance from each particle to the initial center of
mass is non-increasing on `[0, ∞)` along any `IsSimplexFlowSolution`. -/
theorem dist_centerOfMass_sq_antitoneOn_of_isSimplexFlowSolution {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ} {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X)
    (i : Fin N) :
    AntitoneOn (fun t ↦ ‖X t i - centerOfMass (X 0)‖ ^ 2) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun t ↦ ‖X t i - centerOfMass (X 0)‖ ^ 2) (Set.Ici 0) := by
    have hXcont := ((isSimplexFlowSolution_iff n κ X).mp hX).1
    have hi := (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous.comp_continuousOn hXcont
    exact (hi.sub continuousOn_const).norm.pow 2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (f' := fun t ↦ -(2 * κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2)) *
      ∑ j : Fin n → Fin N,
        Affine.simplexVol
            (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^ 2 *
          ‖(X t i - (EuclideanGeometry.orthProj
              (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
              ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
              EuclideanSpace ℝ (Fin d))) -
            (N : ℝ)⁻¹ • ∑ k : Fin N,
              (X t k - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                EuclideanSpace ℝ (Fin d)))‖ ^ 2)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hasDerivAt_dist_centerOfMass_sq_of_isSimplexFlowSolution hn hX i ht).hasDerivWithinAt)
    (fun t _ ↦ by
      have hcoef : 0 ≤ 2 * κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2) := by positivity
      have hsum : 0 ≤ ∑ j : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X t (j (finCongr (Nat.sub_add_cancel hn) a))) ^ 2 *
            ‖(X t i - (EuclideanGeometry.orthProj
                (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t i) :
                EuclideanSpace ℝ (Fin d))) -
              (N : ℝ)⁻¹ • ∑ k : Fin N,
                (X t k - (EuclideanGeometry.orthProj
                  (affineSpan ℝ (Set.range fun a : Fin n ↦ X t (j a)))
                  ⟨X t (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X t k) :
                  EuclideanSpace ℝ (Fin d)))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith)

/-- Ball-trapping bound: every particle stays within the closed ball centered at
`centerOfMass (X 0)` of radius `max_k ‖X 0 k - centerOfMass (X 0)‖`. -/
theorem norm_sub_centerOfMass_le_of_isSimplexFlowSolution {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ} {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ‖X t i - centerOfMass (X 0)‖ ≤
      Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun k : Fin N ↦ ‖X 0 k - centerOfMass (X 0)‖) := by
  have hsq := dist_centerOfMass_sq_antitoneOn_of_isSimplexFlowSolution hn hκ hX i
    self_mem_Ici (Set.mem_Ici.mpr ht) ht
  have hle : ‖X t i - centerOfMass (X 0)‖ ≤ ‖X 0 i - centerOfMass (X 0)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact hle.trans (Finset.le_sup' (fun k : Fin N ↦ ‖X 0 k - centerOfMass (X 0)‖)
    (Finset.mem_univ i))

end CenterOfMassBound

/-! ### 4. Asymptotic convergence, equilibrium classification, and hierarchy -/

section AffineEquilibriumCollapse

private lemma continuous_gradient_simplexPotential (n : ℕ) (κ : ℝ) {d N : ℕ} :
    Continuous (∇ (simplexPotential n κ (d := d) (N := N))) := by
  have hpot_c2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (simplexPotential n κ (d := d) (N := N)) :=
    contDiff_simplexPotential n κ 2
  have hfderiv_cont : Continuous (fderiv ℝ (simplexPotential n κ (d := d) (N := N))) :=
    (contDiff_succ_iff_fderiv.mp hpot_c2).2.2.continuous
  have hfun : ∇ (simplexPotential n κ (d := d) (N := N)) =
      (InnerProductSpace.toDual ℝ (Config d N)).symm ∘
        fderiv ℝ (simplexPotential n κ (d := d) (N := N)) := rfl
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (Config d N)).symm.continuous.comp hfderiv_cont

/-- Finite arc-length convergence of any `IsSimplexFlowSolution` (`0 ≤ κ`) to an equilibrium
`X_inf` with `∇ (simplexPotential n κ) X_inf = 0`, via the semialgebraic Łojasiewicz gradient
inequality. -/
theorem integrableOn_Ioi_norm_deriv_and_tendsto_of_isSimplexFlowSolution (n : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ} {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) :
    IntegrableOn (fun t ↦ ‖deriv X t‖) (Set.Ioi 0) ∧
      ∃ X_inf : Config d N,
        ∇ (simplexPotential n κ) X_inf = 0 ∧ Tendsto X atTop (𝓝 X_inf) := by
  let e := configEquivEuclidean d N
  let P := simplexPotentialPoly n κ d N
  have hpoly : (fun x : Config d N ↦ MvPolynomial.eval (WithLp.ofLp (e x)) P) =
      simplexPotential n κ :=
    funext fun x ↦ (simplexPotential_eq_eval_poly n κ x).symm
  have hu : ∀ t ≥ (1 : ℝ),
      HasDerivAt X (-∇ (fun x : Config d N ↦ MvPolynomial.eval (WithLp.ofLp (e x)) P) (X t))
        t := by
    intro t ht
    rw [hpoly]
    exact ((isSimplexFlowSolution_iff n κ X).mp hX).2 t (Set.mem_Ioi.mpr (by linarith))
  have hbdd : ∃ R : ℝ, ∀ t ≥ (1 : ℝ), ‖X t‖ ≤ R := by
    refine ⟨‖X 0‖, fun t ht ↦ ?_⟩
    exact norm_antitoneOn_of_isSimplexFlowSolution hκ hX self_mem_Ici
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
  obtain ⟨hint1, X_inf, hgrad_poly, htend⟩ :=
    EuclideanSpace.integrableOn_Ioi_norm_deriv_and_tendsto_of_mvPolynomial_isometry_gradientFlow
      e P hu hbdd
  rw [hpoly] at hgrad_poly
  have hgrad_cont : Continuous (∇ (simplexPotential n κ (d := d) (N := N))) :=
    continuous_gradient_simplexPotential n κ
  have hg_cont : ContinuousOn (fun t ↦ ‖-∇ (simplexPotential n κ) (X t)‖) (Set.Icc 0 1) :=
    hgrad_cont.neg.norm.comp_continuousOn
      (((isSimplexFlowSolution_iff n κ X).mp hX).1.mono Icc_subset_Ici_self)
  have hint01 : IntegrableOn (fun t ↦ ‖deriv X t‖) (Set.Ioc 0 1) := by
    refine (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc
    rw [(((isSimplexFlowSolution_iff n κ X).mp hX).2 t ht.1).deriv]
  have hint0 : IntegrableOn (fun t ↦ ‖deriv X t‖) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint01.union hint1
  exact ⟨hint0, X_inf, hgrad_poly, htend⟩

private lemma exists_submodule_le_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Q : Submodule ℝ E) {m : ℕ}
    (hQm : Module.finrank ℝ Q ≤ m) (hmE : m ≤ Module.finrank ℝ E) :
    ∃ W : Submodule ℝ E, Q ≤ W ∧ Module.finrank ℝ W = m := by
  have hind : ∀ k : ℕ, ∀ Q' : Submodule ℝ E,
      Module.finrank ℝ Q' + k = m → m ≤ Module.finrank ℝ E →
        ∃ W : Submodule ℝ E, Q' ≤ W ∧ Module.finrank ℝ W = m := by
    intro k
    induction k with
    | zero =>
      intro Q' hQ' _
      exact ⟨Q', le_rfl, by omega⟩
    | succ k ih =>
      intro Q' hQ' hmE'
      have hQ_lt : Module.finrank ℝ Q' < Module.finrank ℝ E := by omega
      have hQ_ne_top : Q' ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top] at hQ_lt
        exact lt_irrefl _ hQ_lt
      have hv_exists : ∃ v : E, v ∉ Q' := by
        by_contra hnot
        push Not at hnot
        exact hQ_ne_top (Submodule.eq_top_iff'.mpr hnot)
      obtain ⟨v, hv⟩ := hv_exists
      have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Q'.zero_mem)
      let R : Submodule ℝ E := Submodule.span ℝ {v}
      have hdisj : Q' ⊓ R = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd (by simpa [hc] using Q'.smul_mem c⁻¹ hx.1) hv
      have hR_rank : Module.finrank ℝ R = 1 := finrank_span_singleton hv0
      have hsup_rank : Module.finrank ℝ ↥(Q' ⊔ R) = Module.finrank ℝ Q' + 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Q' R
        rw [hdisj, finrank_bot, add_zero, hR_rank] at h
        exact h
      obtain ⟨W, hW_le, hW_rank⟩ := ih (Q' ⊔ R) (by omega) hmE'
      exact ⟨W, le_sup_left.trans hW_le, hW_rank⟩
  exact hind (m - Module.finrank ℝ Q) Q (Nat.add_sub_of_le hQm) hmE

private lemma affineSubspace_mk'_mem_affineSubspaces {d m : ℕ} (p₀ : EuclideanSpace ℝ (Fin d))
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hW : Module.finrank ℝ W = m) :
    AffineSubspace.mk' p₀ W ∈ affineSubspaces d m := by
  rw [mem_affineSubspaces_iff, AffineSubspace.direction_mk']
  exact ⟨⟨p₀, AffineSubspace.self_mem_mk' p₀ W⟩, hW⟩

/-- Geometric vanishing lemma: if `1 ≤ n`, `n ≤ d + 1`, and every `(n + 1)`-tuple of particles in
`Y : Config d N` has zero `n`-simplex volume, then all particles of `Y` lie in a common
`(n - 1)`-dimensional affine subspace of `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_affineSubspace_of_all_simplexVol_eq_zero {n d N : ℕ} (hn : 1 ≤ n)
    (hnd : n ≤ d + 1) (Y : Config d N)
    (hvol : ∀ j : Fin (n + 1) → Fin N, Affine.simplexVol (fun k ↦ Y (j k)) = 0) :
    ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, Y i ∈ P := by
  by_cases hN : N = 0
  · subst hN
    have hle : n - 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; omega
    obtain ⟨W, _, hW⟩ := exists_submodule_le_finrank (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (by simp) hle
    exact ⟨AffineSubspace.mk' 0 W, affineSubspace_mk'_mem_affineSubspaces 0 hW, fun i ↦ Fin.elim0 i⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let i₀ : Fin N := ⟨0, hNpos⟩
    let S : Set (EuclideanSpace ℝ (Fin d)) := Set.range (fun i : Fin N ↦ Y i - Y i₀)
    let Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ S
    have hQ_rank : Module.finrank ℝ Q ≤ n - 1 := by
      by_contra hnot
      have hn_le : n ≤ Module.finrank ℝ Q := by omega
      obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent ℝ S
      have hQ_eq : Q = Submodule.span ℝ B := hspan.symm
      have hB_fin : B.Finite := (Set.finite_range _).subset hBS
      let : Fintype B := hB_fin.fintype
      have hrank_B : Module.finrank ℝ Q = Fintype.card B := by
        rw [hQ_eq]
        conv_lhs => rw [← Subtype.range_coe (s := B)]
        rw [finrank_span_eq_card hli]
      rw [hrank_B] at hn_le
      let eB := Fintype.equivFin B
      let emb : Fin n → B := fun a ↦ eB.symm ⟨a.1, lt_of_lt_of_le a.2 hn_le⟩
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have h1 : (⟨a.1, lt_of_lt_of_le a.2 hn_le⟩ : Fin (Fintype.card B)) =
            ⟨b.1, lt_of_lt_of_le b.2 hn_le⟩ := eB.symm.injective hab
        exact Fin.ext (Fin.mk.inj h1)
      have hidx : ∀ a : Fin n, ∃ i : Fin N, Y i - Y i₀ = (emb a : EuclideanSpace ℝ (Fin d)) :=
        fun a ↦ hBS (emb a).2
      choose idx hidx_eq using hidx
      let j : Fin (n + 1) → Fin N := Fin.cases i₀ idx
      have hli_vsub :
          LinearIndependent ℝ (fun k : {k : Fin (n + 1) // k ≠ 0} ↦ Y (j k.1) -ᵥ Y (j 0)) := by
        let eFin : {k : Fin (n + 1) // k ≠ 0} ≃ Fin n :=
          { toFun := fun k ↦ k.1.pred k.2
            invFun := fun a ↦ ⟨a.succ, Fin.succ_ne_zero a⟩
            left_inv := fun k ↦ Subtype.ext (Fin.succ_pred k.1 k.2)
            right_inv := fun a ↦ Fin.pred_succ a }
        have hcomp :
            (fun k : {k : Fin (n + 1) // k ≠ 0} ↦ Y (j k.1) -ᵥ Y (j 0)) =
              ((Subtype.val : B → EuclideanSpace ℝ (Fin d)) ∘ emb) ∘ eFin := by
          ext k c
          obtain ⟨a, ha⟩ := Fin.eq_succ_of_ne_zero k.2
          dsimp [Function.comp_def, eFin, j]
          simp only [ha, Fin.pred_succ, Fin.cases_succ]
          rw [← PiLp.sub_apply, hidx_eq]
        rw [hcomp]
        exact (hli.comp emb hemb_inj).comp eFin eFin.injective
      have haff : AffineIndependent ℝ (fun k : Fin (n + 1) ↦ Y (j k)) :=
        (affineIndependent_iff_linearIndependent_vsub ℝ (fun k ↦ Y (j k)) 0).mpr hli_vsub
      have hpos : 0 < Affine.simplexVol (fun k ↦ Y (j k)) :=
        (Affine.simplexVol_pos_iff _).mpr haff
      linarith [hvol j]
    have hmE : n - 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; omega
    obtain ⟨W, hQW, hW_rank⟩ := exists_submodule_le_finrank Q (hQ_rank.trans (by omega)) hmE
    refine ⟨AffineSubspace.mk' (Y i₀) W, affineSubspace_mk'_mem_affineSubspaces (Y i₀) hW_rank,
      fun i ↦ ?_⟩
    rw [AffineSubspace.mem_mk']
    exact hQW (Submodule.subset_span ⟨i, rfl⟩)

/-- Equilibrium orthogonality identity: if `∇ (simplexPotential n κ) Y = 0` with `1 ≤ n` and
`0 < κ`, every summand `Vol_{n-1}^2 * ‖(Y i - H^i) - (Y k - H^k)‖^2` vanishes. -/
theorem simplexVol_mul_norm_sub_orthProj_eq_zero_of_gradient_eq_zero {n d N : ℕ}
    (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) {Y : Config d N}
    (hgrad : ∇ (simplexPotential n κ) Y = 0) (i k : Fin N) (j : Fin n → Fin N) :
    Affine.simplexVol
        (fun a : Fin ((n - 1) + 1) ↦ Y (j (finCongr (Nat.sub_add_cancel hn) a))) ^ 2 *
      ‖(Y i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (j a)))
          ⟨Y (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y i) :
          EuclideanSpace ℝ (Fin d))) -
        (Y k - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (j a)))
          ⟨Y (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y k) :
          EuclideanSpace ℝ (Fin d)))‖ ^ 2 = 0 := by
  have hgrad_i : ∇ (simplexPotential n κ) Y i = 0 := by rw [hgrad]; rfl
  have hgrad_k : ∇ (simplexPotential n κ) Y k = 0 := by rw [hgrad]; rfl
  have hinner0 : ⟪Y i - Y k, ∇ (simplexPotential n κ) Y i - ∇ (simplexPotential n κ) Y k⟫ = 0 := by
    rw [hgrad_i, hgrad_k, sub_zero, inner_zero_right]
  rw [gradient_simplexPotential_apply_of_one_le hn κ Y i,
    gradient_simplexPotential_apply_of_one_le hn κ Y k, ← smul_sub, ← Finset.sum_sub_distrib,
    real_inner_smul_right, inner_sum] at hinner0
  have hsum_eq :
      (∑ m : Fin n → Fin N,
          ⟪Y i - Y k,
            Affine.simplexVol
                (fun a : Fin ((n - 1) + 1) ↦ Y (m (finCongr (Nat.sub_add_cancel hn) a))) ^
                2 •
              (Y i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (m a)))
                ⟨Y (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y i) :
                EuclideanSpace ℝ (Fin d))) -
              Affine.simplexVol
                (fun a : Fin ((n - 1) + 1) ↦ Y (m (finCongr (Nat.sub_add_cancel hn) a))) ^
                2 •
              (Y k - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (m a)))
                ⟨Y (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y k) :
                EuclideanSpace ℝ (Fin d)))⟫) =
        ∑ m : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ Y (m (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 *
            ‖(Y i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (m a)))
                ⟨Y (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y i) :
                EuclideanSpace ℝ (Fin d))) -
              (Y k - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (m a)))
                ⟨Y (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y k) :
                EuclideanSpace ℝ (Fin d)))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← smul_sub, real_inner_smul_right, ← inner_sub_sub_orthProj_eq_norm_sq hn Y i k m]
    congr 2
    module
  rw [hsum_eq] at hinner0
  have hNpos : 0 < N := Fin.pos i
  have hcoef_pos : 0 < κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2) := by positivity
  have hsum0 :
      (∑ m : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ Y (m (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 *
            ‖(Y i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (m a)))
                ⟨Y (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y i) :
                EuclideanSpace ℝ (Fin d))) -
              (Y k - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (m a)))
                ⟨Y (m ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y k) :
                EuclideanSpace ℝ (Fin d)))‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hinner0).resolve_left hcoef_pos.ne'
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum0 j (Finset.mem_univ j)

/-- Non-degenerate equilibrium case: if some `(n - 1)`-simplex of `Y` has nonzero volume and all
equilibrium projection-residual products vanish, then all particles of `Y` lie in the
`(n - 1)`-dimensional affine subspace spanned by that simplex. -/
theorem exists_affineSubspace_of_equilibrium_case_pos {n d N : ℕ} (hn : 1 ≤ n)
    {Y : Config d N}
    (heq : ∀ i k : Fin N, ∀ j : Fin n → Fin N,
      Affine.simplexVol
          (fun a : Fin ((n - 1) + 1) ↦ Y (j (finCongr (Nat.sub_add_cancel hn) a))) ^ 2 *
        ‖(Y i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (j a)))
            ⟨Y (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y i) :
            EuclideanSpace ℝ (Fin d))) -
          (Y k - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ Y (j a)))
            ⟨Y (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (Y k) :
            EuclideanSpace ℝ (Fin d)))‖ ^ 2 = 0)
    (hpos : ∃ j : Fin n → Fin N,
      Affine.simplexVol
        (fun a : Fin ((n - 1) + 1) ↦ Y (j (finCongr (Nat.sub_add_cancel hn) a))) ≠ 0) :
    ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, Y i ∈ P := by
  obtain ⟨j, hj⟩ := hpos
  let S := affineSpan ℝ (Set.range fun a : Fin n ↦ Y (j a))
  let hS : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨Y (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩
  have hind_sub :
      AffineIndependent ℝ
        (fun a : Fin ((n - 1) + 1) ↦ Y (j (finCongr (Nat.sub_add_cancel hn) a))) := by
    by_contra hnot
    exact hj ((Affine.simplexVol_eq_zero_iff _).mpr hnot)
  have hind : AffineIndependent ℝ (fun a : Fin n ↦ Y (j a)) := by
    let e := (finCongr (Nat.sub_add_cancel hn)).symm
    have hcomp : (fun a : Fin n ↦ Y (j a)) =
        (fun a : Fin ((n - 1) + 1) ↦ Y (j (finCongr (Nat.sub_add_cancel hn) a))) ∘ e := by
      ext a
      simp [e]
    rw [hcomp]
    exact (affineIndependent_equiv e).mpr hind_sub
  have hrank : Module.finrank ℝ S.direction = n - 1 := by
    dsimp [S]
    rw [direction_affineSpan]
    exact hind.finrank_vectorSpan (by rw [Fintype.card_fin, Nat.sub_add_cancel hn])
  refine ⟨S, (mem_affineSubspaces_iff).mpr ⟨hS, hrank⟩, fun i ↦ ?_⟩
  have hprod := heq i (j ⟨0, hn⟩) j
  have hsq_ne :
      Affine.simplexVol
        (fun a : Fin ((n - 1) + 1) ↦ Y (j (finCongr (Nat.sub_add_cancel hn) a))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hj
  have hnorm_sq0 := (mul_eq_zero.mp hprod).resolve_left hsq_ne
  have hproj_k :
      (EuclideanGeometry.orthProj S hS (Y (j ⟨0, hn⟩)) : EuclideanSpace ℝ (Fin d)) =
        Y (j ⟨0, hn⟩) :=
    (EuclideanGeometry.orthProj_eq_self_iff S hS).mpr
      (subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩)
  rw [hproj_k, sub_self, sub_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm_sq0
  rw [hnorm_sq0]
  exact (EuclideanGeometry.orthProj S hS (Y i)).2

/-- Degenerate equilibrium case: if every `(n - 1)`-simplex of `Y` has zero volume and
`n ≤ d + 1`, then all particles of `Y` lie in an `(n - 1)`-dimensional affine subspace (extending
the span of differences when its dimension is `< n - 1`). -/
theorem exists_affineSubspace_of_equilibrium_case_zero {n d N : ℕ} (hn : 1 ≤ n)
    (hnd : n ≤ d + 1) (Y : Config d N)
    (hzero : ∀ j : Fin n → Fin N,
      Affine.simplexVol
        (fun a : Fin ((n - 1) + 1) ↦ Y (j (finCongr (Nat.sub_add_cancel hn) a))) = 0) :
    ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, Y i ∈ P := by
  by_cases hN : N = 0
  · subst hN
    have hmE : n - 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; omega
    obtain ⟨W, _, hW⟩ := exists_submodule_le_finrank (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (by simp) hmE
    exact ⟨AffineSubspace.mk' 0 W, affineSubspace_mk'_mem_affineSubspaces 0 hW, fun i ↦ Fin.elim0 i⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exfalso
      have h1 := hzero (fun _ ↦ ⟨0, hNpos⟩)
      rw [Affine.simplexVol_zero] at h1
      exact one_ne_zero h1
    · have hvol' : ∀ j : Fin ((n - 1) + 1) → Fin N, Affine.simplexVol (fun k ↦ Y (j k)) = 0 := by
        intro j
        let j' : Fin n → Fin N := fun a ↦ j (finCongr (Nat.sub_add_cancel hn).symm a)
        have hj := hzero j'
        convert hj using 2
        ext a c
        simp [j']
      obtain ⟨P₀, hP₀_mem, hP₀_all⟩ :=
        exists_affineSubspace_of_all_simplexVol_eq_zero (by omega) (by omega) Y hvol'
      rcases (mem_affineSubspaces_iff).mp hP₀_mem with ⟨⟨p₀, hp₀⟩, hP₀_rank⟩
      have hmE : n - 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
        rw [finrank_euclideanSpace_fin]; omega
      obtain ⟨W, hPW, hW_rank⟩ :=
        exists_submodule_le_finrank P₀.direction (by rw [hP₀_rank]; omega) hmE
      refine ⟨AffineSubspace.mk' p₀ W, affineSubspace_mk'_mem_affineSubspaces p₀ hW_rank,
        fun i ↦ ?_⟩
      rw [AffineSubspace.mem_mk']
      exact hPW (AffineSubspace.vsub_mem_direction (hP₀_all i) hp₀)

/-- Every critical point of `simplexPotential n κ` (`1 ≤ n`, `n ≤ d + 1`, `0 < κ`) lies in an
`(n - 1)`-dimensional affine subspace. -/
theorem exists_affineSubspace_of_gradient_simplexPotential_eq_zero {n d N : ℕ} (hn : 1 ≤ n)
    (hnd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ) {Y : Config d N}
    (hgrad : ∇ (simplexPotential n κ) Y = 0) :
    ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, Y i ∈ P := by
  by_cases hpos : ∃ j : Fin n → Fin N,
      Affine.simplexVol
        (fun a : Fin ((n - 1) + 1) ↦ Y (j (finCongr (Nat.sub_add_cancel hn) a))) ≠ 0
  · exact exists_affineSubspace_of_equilibrium_case_pos hn
      (simplexVol_mul_norm_sub_orthProj_eq_zero_of_gradient_eq_zero hn hκ hgrad) hpos
  · push Not at hpos
    exact exists_affineSubspace_of_equilibrium_case_zero hn hnd Y hpos

/-- Any configuration with zero `n`-simplex potential (`1 ≤ n`, `n ≤ d + 1`, `0 < κ`) lies in an
`(n - 1)`-dimensional affine subspace. -/
theorem exists_affineSubspace_of_simplexPotential_eq_zero {n d N : ℕ} (hn : 1 ≤ n)
    (hnd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ) {Y : Config d N}
    (hpot : simplexPotential n κ Y = 0) :
    ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, Y i ∈ P := by
  by_cases hN : N = 0
  · subst hN
    have hmE : n - 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; omega
    obtain ⟨W, _, hW⟩ := exists_submodule_le_finrank (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (by simp) hmE
    exact ⟨AffineSubspace.mk' 0 W, affineSubspace_mk'_mem_affineSubspaces 0 hW, fun i ↦ Fin.elim0 i⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hcoef_pos : 0 < κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n) := by positivity
    rw [simplexPotential_def, mul_eq_zero] at hpot
    have hsum0 : ∑ j : Fin (n + 1) → Fin N, Affine.simplexVol (fun k ↦ Y (j k)) ^ 2 = 0 :=
      hpot.resolve_left hcoef_pos.ne'
    have hvol : ∀ j : Fin (n + 1) → Fin N, Affine.simplexVol (fun k ↦ Y (j k)) = 0 := by
      intro j
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j
        (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hterm
    exact exists_affineSubspace_of_all_simplexVol_eq_zero hn hnd Y hvol

/-- Under `1 ≤ n`, `n ≤ d + 1`, and `0 < κ`, every solution of the `n`-simplex gradient flow
converges as `t → ∞` to a configuration lying on an `(n - 1)`-dimensional affine subspace of
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_affineSubspace_tendsto_of_isSimplexFlowSolution {n d N : ℕ} (hn : 1 ≤ n)
    (hnd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ) {X : ℝ → Config d N}
    (hX : IsSimplexFlowSolution n κ X) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, X_inf i ∈ P := by
  obtain ⟨_, X_inf, hgrad, htend⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_isSimplexFlowSolution n hκ.le hX
  exact ⟨X_inf, htend,
    exists_affineSubspace_of_gradient_simplexPotential_eq_zero hn hnd hκ hgrad⟩

/-- The affine equilibrium set `E_n` of configurations in `Config d N` whose particles all lie on
some `(n - 1)`-dimensional affine subspace of `EuclideanSpace ℝ (Fin d)`. -/
def affineEquilibriumSet (d N n : ℕ) : Set (Config d N) :=
  {X : Config d N | ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, X i ∈ P}

/-- Definitional unfolding of `affineEquilibriumSet`. -/
theorem affineEquilibriumSet_def (d N n : ℕ) :
    affineEquilibriumSet d N n =
      {X : Config d N | ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, X i ∈ P} :=
  rfl

/-- Membership characterization for `affineEquilibriumSet`. -/
@[simp, grind =]
theorem mem_affineEquilibriumSet_iff {d N n : ℕ} {X : Config d N} :
    X ∈ affineEquilibriumSet d N n ↔
      ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, X i ∈ P :=
  Iff.rfl

private lemma gradient_simplexPotential_eq_zero_of_mem_affineEquilibriumSet {n d N : ℕ}
    (hn : 1 ≤ n) (κ : ℝ) {X : Config d N} (hX : X ∈ affineEquilibriumSet d N n) :
    ∇ (simplexPotential n κ) X = 0 := by
  obtain ⟨P, hP_mem, hP_all⟩ := (mem_affineEquilibriumSet_iff).mp hX
  obtain ⟨_, hP_rank⟩ := (mem_affineSubspaces_iff).mp hP_mem
  refine PiLp.ext fun i ↦ ?_
  rw [PiLp.zero_apply, gradient_simplexPotential_apply_of_one_le hn κ X i]
  suffices hsum :
      (∑ j : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X (j (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 •
            (X i - (EuclideanGeometry.orthProj (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
              ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X i) :
              EuclideanSpace ℝ (Fin d)))) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hind : AffineIndependent ℝ (fun a : Fin n ↦ X (j a))
  · let S := affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a))
    let hS : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩
    have hS_le : S ≤ P := affineSpan_le.mpr (Set.range_subset_iff.mpr fun a ↦ hP_all (j a))
    have hdir_le : S.direction ≤ P.direction := AffineSubspace.direction_le hS_le
    have hS_rank : Module.finrank ℝ S.direction = n - 1 := by
      dsimp [S]
      rw [direction_affineSpan]
      exact hind.finrank_vectorSpan (by rw [Fintype.card_fin, Nat.sub_add_cancel hn])
    have hdir_eq : S.direction = P.direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hS_rank, hP_rank])
    have hi_mem : X i ∈ S := by
      have hv : X i -ᵥ X (j ⟨0, hn⟩) ∈ S.direction := by
        rw [hdir_eq]
        exact AffineSubspace.vsub_mem_direction (hP_all i) (hP_all (j ⟨0, hn⟩))
      have hmem0 : X (j ⟨0, hn⟩) ∈ S := subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩
      simpa only [vsub_vadd] using (AffineSubspace.vadd_mem_iff_mem_direction _ hmem0).mpr hv
    have hproj : (EuclideanGeometry.orthProj S hS (X i) : EuclideanSpace ℝ (Fin d)) = X i :=
      (EuclideanGeometry.orthProj_eq_self_iff S hS).mpr hi_mem
    change _ • (X i - (EuclideanGeometry.orthProj S hS (X i) : EuclideanSpace ℝ (Fin d))) = 0
    rw [hproj, sub_self, smul_zero]
  · have hnot : ¬ AffineIndependent ℝ
        (fun a : Fin ((n - 1) + 1) ↦ X (j (finCongr (Nat.sub_add_cancel hn) a))) := by
      intro h
      let e := (finCongr (Nat.sub_add_cancel hn)).symm
      have hcomp : (fun a : Fin n ↦ X (j a)) =
          (fun a : Fin ((n - 1) + 1) ↦ X (j (finCongr (Nat.sub_add_cancel hn) a))) ∘ e := by
        ext a; simp [e]
      exact hind (hcomp ▸ (affineIndependent_equiv e).mpr h)
    rw [Affine.simplexVol_of_not_affineIndependent hnot]
    simp

/-- Every configuration in `affineEquilibriumSet d N n` (`1 ≤ n`) is a constant equilibrium
solution of the `n`-simplex gradient flow. -/
theorem constant_isSimplexFlowSolution_of_mem_affineEquilibriumSet {n d N : ℕ} (hn : 1 ≤ n)
    (κ : ℝ) {X₀ : Config d N} (hX₀ : X₀ ∈ affineEquilibriumSet d N n) :
    IsSimplexFlowSolution n κ (fun _ : ℝ ↦ X₀) := by
  rw [isSimplexFlowSolution_iff]
  refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
  rw [gradient_simplexPotential_eq_zero_of_mem_affineEquilibriumSet hn κ hX₀, neg_zero]
  exact hasDerivAt_const t X₀

/-- For `1 ≤ n`, `n ≤ d + 1`, `0 < κ`, and `0 < N`, `simplexPotential n κ X = 0` if and only if
`X ∈ affineEquilibriumSet d N n`. -/
theorem simplexPotential_eq_zero_iff_mem_affineEquilibriumSet {n d N : ℕ} (hn : 1 ≤ n)
    (hnd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ) (hN : 0 < N) (X : Config d N) :
    simplexPotential n κ X = 0 ↔ X ∈ affineEquilibriumSet d N n := by
  constructor
  · intro hpot
    have hcoef_pos : 0 < κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n) := by positivity
    rw [simplexPotential_def, mul_eq_zero] at hpot
    have hsum0 : ∑ j : Fin (n + 1) → Fin N, Affine.simplexVol (fun k ↦ X (j k)) ^ 2 = 0 :=
      hpot.resolve_left hcoef_pos.ne'
    have hvol : ∀ j : Fin (n + 1) → Fin N, Affine.simplexVol (fun k ↦ X (j k)) = 0 := by
      intro j
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j
        (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hterm
    exact (mem_affineEquilibriumSet_iff).mpr
      (exists_affineSubspace_of_all_simplexVol_eq_zero hn hnd X hvol)
  · intro hmem
    obtain ⟨P, hP_mem, hP_all⟩ := (mem_affineEquilibriumSet_iff).mp hmem
    obtain ⟨_, hP_rank⟩ := (mem_affineSubspaces_iff).mp hP_mem
    rw [simplexPotential_def]
    suffices hsum : ∑ j : Fin (n + 1) → Fin N, Affine.simplexVol (fun k ↦ X (j k)) ^ 2 = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdep : ¬ AffineIndependent ℝ (fun k : Fin (n + 1) ↦ X (j k)) := by
      intro hind
      have hle : vectorSpan ℝ (Set.range fun k : Fin (n + 1) ↦ X (j k)) ≤ P.direction := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self 0), Submodule.span_le]
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact AffineSubspace.vsub_mem_direction (hP_all (j k)) (hP_all (j 0))
      have hrank : Module.finrank ℝ (vectorSpan ℝ (Set.range fun k : Fin (n + 1) ↦ X (j k))) =
          n :=
        hind.finrank_vectorSpan (Fintype.card_fin (n + 1))
      have hle_rank := Submodule.finrank_mono hle
      rw [hrank, hP_rank] at hle_rank
      omega
    rw [Affine.simplexVol_of_not_affineIndependent hdep]
    ring

/-- For `1 ≤ n`, `n ≤ d + 1`, and `0 < κ`, the critical points of `simplexPotential n κ`
coincide with `affineEquilibriumSet d N n`. -/
theorem gradient_simplexPotential_eq_zero_iff_mem_affineEquilibriumSet {n d N : ℕ} (hn : 1 ≤ n)
    (hnd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ) (X : Config d N) :
    ∇ (simplexPotential n κ) X = 0 ↔ X ∈ affineEquilibriumSet d N n :=
  ⟨fun hgrad ↦ (mem_affineEquilibriumSet_iff).mpr
      (exists_affineSubspace_of_gradient_simplexPotential_eq_zero hn hnd hκ hgrad),
    gradient_simplexPotential_eq_zero_of_mem_affineEquilibriumSet hn κ⟩

/-- Along any `IsSimplexFlowSolution` with `1 ≤ n` and `0 ≤ κ`, the potential
`simplexPotential n κ (X t)` converges to `0` as `t → ∞`. -/
theorem tendsto_simplexPotential_zero_of_isSimplexFlowSolution {n d N : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ) {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) :
    Tendsto (fun t ↦ simplexPotential n κ (X t)) atTop (𝓝 0) := by
  obtain ⟨_, X_inf, hgrad, htend⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_isSimplexFlowSolution n hκ hX
  have heuler := inner_gradient_simplexPotential_self n κ X_inf
  rw [hgrad, inner_zero_right] at heuler
  have hn_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hpot0 : simplexPotential n κ X_inf = 0 :=
    (mul_eq_zero.mp heuler.symm).resolve_left hn_ne
  rw [← hpot0]
  exact ((contDiff_simplexPotential n κ 1).continuous.tendsto X_inf).comp htend

/-- Monotonicity of the equilibrium hierarchy: if `1 ≤ m ≤ n ≤ d + 1`, then
`affineEquilibriumSet d N m ⊆ affineEquilibriumSet d N n`. -/
theorem affineEquilibriumSet_mono {d N m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnd : n ≤ d + 1) :
    affineEquilibriumSet d N m ⊆ affineEquilibriumSet d N n := by
  intro X hX
  obtain ⟨P, hP_mem, hP_all⟩ := (mem_affineEquilibriumSet_iff).mp hX
  obtain ⟨⟨p₀, hp₀⟩, hP_rank⟩ := (mem_affineSubspaces_iff).mp hP_mem
  have hmE : n - 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨W, hPW, hW_rank⟩ :=
    exists_submodule_le_finrank P.direction (by rw [hP_rank]; omega) hmE
  refine (mem_affineEquilibriumSet_iff).mpr
    ⟨AffineSubspace.mk' p₀ W, affineSubspace_mk'_mem_affineSubspaces p₀ hW_rank, fun i ↦ ?_⟩
  rw [AffineSubspace.mem_mk']
  exact hPW (AffineSubspace.vsub_mem_direction (hP_all i) hp₀)

/-- Strict inclusion in the equilibrium hierarchy: if `1 ≤ m < n ≤ d + 1` and `m + 1 ≤ N`, then
`affineEquilibriumSet d N m ⊂ affineEquilibriumSet d N n`. -/
theorem affineEquilibriumSet_ssubset {d N m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hnd : n ≤ d + 1) (hmN : m + 1 ≤ N) :
    affineEquilibriumSet d N m ⊂ affineEquilibriumSet d N n := by
  refine ssubset_iff_subset_ne.mpr ⟨affineEquilibriumSet_mono hm hmn.le hnd, fun heq ↦ ?_⟩
  let X : Config d N := WithLp.toLp 2 fun i : Fin N ↦
    if h : 1 ≤ i.1 ∧ i.1 ≤ m then
      EuclideanSpace.single ⟨i.1 - 1, by omega⟩ (1 : ℝ)
    else 0
  have hX_apply : ∀ i : Fin N,
      X i = if h : 1 ≤ i.1 ∧ i.1 ≤ m then
        EuclideanSpace.single ⟨i.1 - 1, by omega⟩ (1 : ℝ)
      else 0 := fun _ ↦ rfl
  have hX_in_n : X ∈ affineEquilibriumSet d N n := by
    let e : Fin m → EuclideanSpace ℝ (Fin d) := fun a ↦
      EuclideanSpace.single ⟨a.1, by omega⟩ (1 : ℝ)
    let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range e)
    have hW₀_rank : Module.finrank ℝ W₀ ≤ n - 1 := by
      have hcard : Module.finrank ℝ W₀ ≤ Fintype.card (Fin m) := by
        refine (finrank_span_le_card _).trans ?_
        rw [Set.toFinset_range]
        exact Finset.card_image_le
      rw [Fintype.card_fin] at hcard
      omega
    have hmE : n - 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; omega
    obtain ⟨W, hW₀W, hW_rank⟩ := exists_submodule_le_finrank W₀ hW₀_rank hmE
    refine (mem_affineEquilibriumSet_iff).mpr
      ⟨AffineSubspace.mk' 0 W, affineSubspace_mk'_mem_affineSubspaces 0 hW_rank, fun i ↦ ?_⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, hX_apply]
    refine hW₀W ?_
    by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ m
    · rw [dite_eq_left hi]
      exact Submodule.subset_span ⟨⟨i.1 - 1, by omega⟩, rfl⟩
    · rw [dite_eq_right hi]
      exact W₀.zero_mem
  have hX_in_m : X ∈ affineEquilibriumSet d N m := heq ▸ hX_in_n
  obtain ⟨P, hP_mem, hP_all⟩ := (mem_affineEquilibriumSet_iff).mp hX_in_m
  obtain ⟨_, hP_rank⟩ := (mem_affineSubspaces_iff).mp hP_mem
  let e : Fin m → EuclideanSpace ℝ (Fin d) := fun a ↦
    EuclideanSpace.single ⟨a.1, by omega⟩ (1 : ℝ)
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, e a⟫) hc
    rw [sum_inner, inner_zero_left] at hinner
    simp_rw [real_inner_smul_left, e, EuclideanSpace.inner_single_right] at hinner
    rw [Finset.sum_eq_single a] at hinner
    · simpa using hinner
    · intro b _ hb
      have hne : (⟨b.1, by omega⟩ : Fin d) ≠ ⟨a.1, by omega⟩ :=
        fun h ↦ hb (Fin.ext (Fin.mk.inj h))
      simp [hne]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have he_mem : ∀ a : Fin m, e a ∈ P.direction := by
    intro a
    let ia : Fin N := ⟨a.1 + 1, by omega⟩
    let i0 : Fin N := ⟨0, by omega⟩
    have hXia : X ia = e a := by
      rw [hX_apply, dite_eq_left (⟨by dsimp [ia]; omega, by dsimp [ia]; omega⟩ :
        1 ≤ ia.1 ∧ ia.1 ≤ m)]
      rfl
    have hXi0 : X i0 = 0 := by
      rw [hX_apply, dite_eq_right (by dsimp [i0]; omega)]
    have hv := AffineSubspace.vsub_mem_direction (hP_all ia) (hP_all i0)
    rw [vsub_eq_sub, hXia, hXi0, sub_zero] at hv
    exact hv
  have hle_span : Submodule.span ℝ (Set.range e) ≤ P.direction :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr he_mem)
  have hspan_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = m := by
    rw [finrank_span_eq_card he_li, Fintype.card_fin]
  have hm_le := Submodule.finrank_mono hle_span
  rw [hspan_rank, hP_rank] at hm_le
  omega

/-- Top equilibrium set: `affineEquilibriumSet d N (d + 1) = Set.univ`. -/
theorem affineEquilibriumSet_top (d N : ℕ) :
    affineEquilibriumSet d N (d + 1) = Set.univ := by
  ext X
  simp only [mem_affineEquilibriumSet_iff, Set.mem_univ, iff_true]
  refine ⟨⊤, (mem_affineSubspaces_iff).mpr ⟨⟨0, trivial⟩, ?_⟩, fun _ ↦ trivial⟩
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin, Nat.add_sub_cancel]

end AffineEquilibriumCollapse

end Papers.arxiv_2211_13001
