module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Gaspard Jankowiak, Peter
   Szmolyan, Marie-Therese Wolfram, "Canards in a bottleneck", arXiv:2211.16652,
   https://arxiv.org/abs/2211.16652v1, DOI: https://doi.org/10.1016/j.physd.2023.133768. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16652.SlowFastModel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reduced Flow, Desingularised System, Folded Saddle, and Canard Geometry

Formalizes the reduced problem on the critical manifold `\mathcal{C}_0`, the desingularised
reduced system, the conserved quantity `H(\xi, \rho) = k(\xi) \rho(1 - \rho)`, all 11 properties
of `Lemma 1`, the invariant trap region `\mathcal{N}`
(`Remark 3`), and the supergaussian bottleneck profile from Section 3 of
Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram,
*Canards in a bottleneck* (`arXiv:2211.16652v1`).

## Main declarations

- **Reduced and desingularised vector fields & Hamiltonian**: `reducedVectorField`,
  `desingReducedVectorField`, `smul_reducedVectorField_eq_desing`, `reducedHamiltonian`,
  `hasDerivAt_reducedHamiltonian_desing`, `hasDerivWithinAt_reducedHamiltonian_reduced`.
- **Lemma 1 properties**:
  - (1) `desingReducedVectorField_reflect`, `isReducedODESol_reflect`
  - (2) `reducedVectorField_fst`
  - (3) `reducedVectorField_zero_one_invariant`, `desingReducedVectorField_zero_one_invariant`
  - (4) `reducedflow_rho_deriv_pos_of_pos_of_gt_half`,
    `reducedflow_rho_deriv_neg_of_pos_of_lt_half`,
    `reducedflow_rho_deriv_neg_of_neg_of_gt_half`, `reducedflow_rho_deriv_pos_of_neg_of_lt_half`,
    `reducedflow_rho_deriv_eq_zero_of_logDeriv_eq_zero`
  - (5) `desingReducedVectorField_foldLine`, `reducedflow_fold_finite_time_and_blowup`,
    `reducedflow_fold_no_forward_of_pos`, `reducedflow_fold_no_backward_of_neg`,
    `reducedflow_fold_forward_of_neg`, `reducedflow_fold_backward_of_pos`,
    `lemma1_item5_approach_counterexample`
  - (6) `desingJacobianAtFold`, `hasFDerivAt_desingReducedVectorField_fold`,
    `det_desingJacobianAtFold_neg`
  - (7)–(8) see `CanardOrbits.lean` (`canardOrbit`, `fauxCanardOrbit`, `canardOrbit_contDiffOn`,
    `canardOrbit_reduced_ode`, `canardOrbit_endpoints`, `fauxCanardOrbit_endpoints`)
  - (9)–(10) `reducedflow_outer_continuation`, `reducedflow_inner_blocked_left`,
    `reducedflow_inner_blocked_right`
  - (11) `reducedflow_extra_isolated_zero`, `reducedflow_extra_interval_zeros`
- **Invariant trap region `\mathcal{N}` (`Remark 3`) & supergaussian profile**:
  `canardTrapRegion`, `mem_canardTrapRegion_iff_hamiltonian`,
  `extra_fold_zero_mem_canardTrapRegion`, `not_mem_canardTrapRegion_at_xStar`,
  `supergaussianBottleneck`, `supergaussianBottleneck_properties`.

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`):
  - Section 2 (`\eqref{eq:k_redpb_xrho}`, `\eqref{eq:red-desing}`, `\eqref{Eq:H}`):
    `reducedVectorField`, `desingReducedVectorField`, `reducedHamiltonian`.
  - Section 2 (`\label{lem:reducedflow}`, items 1–11; `\eqref{eq:canorb}`, `\eqref{eq:Scflow}`):
    `IsReducedODESol`, `canardOrbit`, `fauxCanardOrbit`, `desingJacobianAtFold`, and
    the `reducedflow_*` theorems.
  - Section 2 & Section 3: `canardTrapRegion`,
    `supergaussianBottleneck`, `supergaussianBottleneck_properties`.

## Formalization notes

- In `arXiv:2211.16652v1`, Section 2 `\label{lem:reducedflow}`:
  - item 4 (`main.tex:507–508`) reverses the monotonicity signs for `g(\xi) > 0` vs `g(\xi) < 0`
    (`reducedflow_rho_deriv_*` and counterexample `lemma1_item4_sign_counterexample`);
    correspondingly item 5 (`main.tex:510–511`) swaps forward (`g < 0`) and backward (`g > 0`)
    finite-time `\xi`-approach to `\rho = 1/2` (`reducedflow_fold_forward_of_neg`,
    `reducedflow_fold_backward_of_pos`, `reducedflow_fold_no_forward_of_pos`,
    `reducedflow_fold_no_backward_of_neg`, and `lemma1_item5_approach_counterexample`);
  - item 8 (`main.tex:517–518`) transposes the interval annotations for `\rho_c^1` and
    `1 - \rho_c^1` (`CanardOrbits.lean`: `canardOrbit_endpoints`, `fauxCanardOrbit_endpoints`,
    and `lemma1_item8_exit_interval_counterexample`);
  - item 10 (`main.tex:522`) prints the narrower interval `(1 - \rho_c^1, \rho_c^0) \subsetneq
    (1 - \rho_c^1, \rho_c^1)` (`reducedflow_inner_blocked_right` generalizes this to the full
    symmetric interval `(1 - \rho_c^1, \rho_c^1)`);
  - proof line `main.tex:562` prints `\det A = -\frac{g(\xi^\ast)}{2} < 0` instead of
    `\det A = -\frac{g'(\xi^\ast)}{2} < 0` (`det_desingJacobianAtFold_neg` and counterexample
    `lemma1_detA_formula_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16652

open Filter Metric Real Set
open scoped Matrix Topology

/-! ## 1. Reduced and Desingularised Vector Fields and Conserved Hamiltonian -/

/-- Planar reduced vector field `(1, -g(\xi)\rho(1 - \rho)/(1 - 2\rho))` on `\mathcal{C}_0`. -/
noncomputable def reducedVectorField (k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1, -bottleneckLogDeriv k p.1 * (p.2 * (1 - p.2)) / (1 - 2 * p.2))

theorem reducedVectorField_def (k : ℝ → ℝ) (p : ℝ × ℝ) :
    reducedVectorField k p =
      (1, -bottleneckLogDeriv k p.1 * (p.2 * (1 - p.2)) / (1 - 2 * p.2)) := rfl

@[simp, grind =] theorem reducedVectorField_fst (k : ℝ → ℝ) (p : ℝ × ℝ) :
    (reducedVectorField k p).1 = 1 := rfl
@[simp, grind =] theorem reducedVectorField_snd (k : ℝ → ℝ) (p : ℝ × ℝ) :
    (reducedVectorField k p).2 =
      -bottleneckLogDeriv k p.1 * (p.2 * (1 - p.2)) / (1 - 2 * p.2) := rfl

/-- Desingularised reduced vector field `(1 - 2\rho, -g(\xi)\rho(1 - \rho))` in `(\xi, \rho)`. -/
noncomputable def desingReducedVectorField (k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - 2 * p.2, -bottleneckLogDeriv k p.1 * (p.2 * (1 - p.2)))

theorem desingReducedVectorField_def (k : ℝ → ℝ) (p : ℝ × ℝ) :
    desingReducedVectorField k p =
      (1 - 2 * p.2, -bottleneckLogDeriv k p.1 * (p.2 * (1 - p.2))) := rfl

@[simp, grind =] theorem desingReducedVectorField_fst (k : ℝ → ℝ) (p : ℝ × ℝ) :
    (desingReducedVectorField k p).1 = 1 - 2 * p.2 := rfl
@[simp, grind =] theorem desingReducedVectorField_snd (k : ℝ → ℝ) (p : ℝ × ℝ) :
    (desingReducedVectorField k p).2 = -bottleneckLogDeriv k p.1 * (p.2 * (1 - p.2)) := rfl

/-- Rescaling relation `(1 - 2\rho) \cdot V_{\mathrm{red}} = V_{\mathrm{desing}}` away from
`\rho = 1/2`. -/
theorem smul_reducedVectorField_eq_desing (k : ℝ → ℝ) {p : ℝ × ℝ} (hp : p.2 ≠ 1 / 2) :
    (1 - 2 * p.2) • reducedVectorField k p = desingReducedVectorField k p := by
  have hne : 1 - 2 * p.2 ≠ 0 := by intro h; apply hp; linarith
  ext <;> simp [reducedVectorField_def, desingReducedVectorField_def, mul_div_cancel₀ _ hne]

/-- Conserved Hamiltonian `H(\xi, \rho) = k(\xi) \rho(1 - \rho)` of the reduced and
desingularised reduced systems. -/
noncomputable def reducedHamiltonian (k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  k p.1 * (p.2 * (1 - p.2))

theorem reducedHamiltonian_def (k : ℝ → ℝ) (p : ℝ × ℝ) :
    reducedHamiltonian k p = k p.1 * (p.2 * (1 - p.2)) := rfl

@[simp, grind =] theorem reducedHamiltonian_apply (k : ℝ → ℝ) (ξ ρ : ℝ) :
    reducedHamiltonian k (ξ, ρ) = k ξ * (ρ * (1 - ρ)) := rfl

/-- Reflection symmetry `H(\xi, 1 - \rho) = H(\xi, \rho)`. -/
@[grind =] theorem reducedHamiltonian_reflect (k : ℝ → ℝ) (ξ ρ : ℝ) :
    reducedHamiltonian k (ξ, 1 - ρ) = reducedHamiltonian k (ξ, ρ) := by
  simp only [reducedHamiltonian_apply]; ring

/-- Positivity of `H(\xi, \rho)` on `k(\xi) > 0` and `\rho \in (0, 1)`. -/
theorem reducedHamiltonian_pos {k : ℝ → ℝ} {ξ ρ : ℝ} (hk : 0 < k ξ) (hρ : ρ ∈ Ioo 0 1) :
    0 < reducedHamiltonian k (ξ, ρ) := by
  rw [reducedHamiltonian_apply]
  exact mul_pos hk (mul_pos hρ.1 (sub_pos.mpr hρ.2))

/-- Upper bound `H(\xi, \rho) \le k(\xi) / 4` whenever `0 \le k(\xi)`. -/
theorem reducedHamiltonian_le_quarter {k : ℝ → ℝ} {ξ : ℝ} (hk : 0 ≤ k ξ) (ρ : ℝ) :
    reducedHamiltonian k (ξ, ρ) ≤ k ξ / 4 := by
  rw [reducedHamiltonian_apply]
  have hq : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
  nlinarith

/-- Conservation of `H` along any trajectory of `desingReducedVectorField` in `(0, 1)`. -/
theorem hasDerivAt_reducedHamiltonian_desing {k : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hk_diff : DifferentiableAt ℝ k (γ t).1) (hk_ne : k (γ t).1 ≠ 0)
    (hξ : (γ t).1 ∈ Ioo 0 1)
    (hγ : HasDerivAt γ (desingReducedVectorField k (γ t)) t) :
    HasDerivAt (fun s ↦ reducedHamiltonian k (γ s)) 0 t := by
  have hξ_d : HasDerivAt (fun s ↦ (γ s).1) (1 - 2 * (γ t).2) t :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t hγ).congr_deriv rfl
  have hρ_d : HasDerivAt (fun s ↦ (γ s).2)
      (-bottleneckLogDeriv k (γ t).1 * ((γ t).2 * (1 - (γ t).2))) t :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t hγ).congr_deriv rfl
  have hk_comp : HasDerivAt (fun s ↦ k (γ s).1) (deriv k (γ t).1 * (1 - 2 * (γ t).2)) t :=
    hk_diff.hasDerivAt.comp t hξ_d
  have hq_comp : HasDerivAt (fun s ↦ (γ s).2 * (1 - (γ s).2))
      ((1 - 2 * (γ t).2) * (-bottleneckLogDeriv k (γ t).1 * ((γ t).2 * (1 - (γ t).2)))) t := by
    have h1 := hρ_d.mul ((hasDerivAt_const t (1 : ℝ)).sub hρ_d)
    refine h1.congr_deriv ?_; dsimp; ring
  have hprod := hk_comp.mul hq_comp
  refine hprod.congr_deriv ?_
  rw [bottleneckLogDeriv_eq_deriv_div hξ]
  field_simp [hk_ne]
  ring

/-- Predicate stating that `\rho : \mathbb{R} \to \mathbb{R}` solves the reduced ODE
`(1 - 2\rho(x)) \rho'(x) = -g(x) \rho(x)(1 - \rho(x))` on `[a, b] \subseteq [0, 1]`. -/
def IsReducedODESol (k : ℝ → ℝ) (a b : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ρ (Icc a b) ∧
    ∀ x ∈ Icc a b,
      (1 - 2 * ρ x) * derivWithin ρ (Icc a b) x = -bottleneckLogDeriv k x * (ρ x * (1 - ρ x))

theorem isReducedODESol_def (k : ℝ → ℝ) (a b : ℝ) (ρ : ℝ → ℝ) :
    IsReducedODESol k a b ρ =
      (ContDiffOn ℝ 1 ρ (Icc a b) ∧
        ∀ x ∈ Icc a b,
          (1 - 2 * ρ x) * derivWithin ρ (Icc a b) x =
            -bottleneckLogDeriv k x * (ρ x * (1 - ρ x))) := rfl

@[simp, grind =] theorem isReducedODESol_iff {k : ℝ → ℝ} {a b : ℝ} {ρ : ℝ → ℝ} :
    IsReducedODESol k a b ρ ↔
      ContDiffOn ℝ 1 ρ (Icc a b) ∧
        ∀ x ∈ Icc a b,
          (1 - 2 * ρ x) * derivWithin ρ (Icc a b) x =
            -bottleneckLogDeriv k x * (ρ x * (1 - ρ x)) := Iff.rfl

/-- Conservation of `H(x, \rho(x)) = k(x)\rho(x)(1 - \rho(x))` along any `IsReducedODESol`
on a nondegenerate interval `a < b`. -/
theorem hasDerivWithinAt_reducedHamiltonian_reduced {k : ℝ → ℝ} {a b : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (hk : ContDiffOn ℝ 1 k (Icc 0 1))
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hρ : IsReducedODESol k a b ρ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun t ↦ reducedHamiltonian k (t, ρ t)) 0 (Icc a b) x := by
  have hk_ab : ContDiffOn ℝ 1 k (Icc a b) := hk.mono hsub
  have hk_d : HasDerivWithinAt k (derivWithin k (Icc a b) x) (Icc a b) x :=
    (hk_ab.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hρ_d : HasDerivWithinAt ρ (derivWithin ρ (Icc a b) x) (Icc a b) x :=
    (hρ.1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hq_d : HasDerivWithinAt (fun t ↦ ρ t * (1 - ρ t))
      ((1 - 2 * ρ x) * derivWithin ρ (Icc a b) x) (Icc a b) x := by
    have h1 := hρ_d.mul ((hasDerivWithinAt_const x (Icc a b) (1 : ℝ)).sub hρ_d)
    refine h1.congr_deriv ?_; dsimp; ring
  have hprod := hk_d.mul hq_d
  refine hprod.congr_deriv ?_
  have hkx_ne : k x ≠ 0 := (hk_pos x (hsub hx)).ne'
  have hk_d0 : HasDerivWithinAt k (derivWithin k (Icc 0 1) x) (Icc 0 1) x :=
    (hk.differentiableOn one_ne_zero x (hsub hx)).hasDerivWithinAt
  have hd_eq : derivWithin k (Icc a b) x = derivWithin k (Icc 0 1) x :=
    (hk_d0.mono hsub).derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt hx)
  rw [hρ.2 x hx, bottleneckLogDeriv_def, hd_eq]
  field_simp [hkx_ne]
  ring

/-- Constancy of the Hamiltonian `H(x, \rho(x)) = k(x)\rho(x)(1 - \rho(x))` along any
`IsReducedODESol k a b \rho` on `[a, b] \subseteq [0, 1]` (`a < b`). -/
theorem reducedHamiltonian_const_on {k : ℝ → ℝ} {a b : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (hk : ContDiffOn ℝ 1 k (Icc 0 1))
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hρ : IsReducedODESol k a b ρ) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      reducedHamiltonian k (x, ρ x) = reducedHamiltonian k (y, ρ y) := by
  have hH_cd : ContDiffOn ℝ 1 (fun t ↦ reducedHamiltonian k (t, ρ t)) (Icc a b) :=
    (hk.mono hsub).mul (hρ.1.mul (contDiffOn_const.sub hρ.1))
  intro x hx y hy
  refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (hH_cd.differentiableOn one_ne_zero) (fun z hz ↦ ?_) hx hy
  ext
  simpa [derivWithin] using
    (hasDerivWithinAt_reducedHamiltonian_reduced hab hsub hk hk_pos hρ hz).derivWithin
      ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt hz)

/-- General conservation-to-ODE bridge: on any nondegenerate interval `[a, b] \subseteq [0, 1]`
(`a < b`), any `C^1([a, b])` curve `\rho` with constant Hamiltonian `k(x)\rho(x)(1 - \rho(x)) = J_0`
solves `IsReducedODESol k a b \rho`. -/
theorem isReducedODESol_of_const_hamiltonian {k : ℝ → ℝ} {a b J₀ : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (hk : ContDiffOn ℝ 1 k (Icc 0 1))
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hρ_cd : ContDiffOn ℝ 1 ρ (Icc a b))
    (hconst : ∀ x ∈ Icc a b, k x * (ρ x * (1 - ρ x)) = J₀) :
    IsReducedODESol k a b ρ := by
  refine ⟨hρ_cd, fun x hx ↦ ?_⟩
  have hu : UniqueDiffWithinAt ℝ (Icc a b) x := (uniqueDiffOn_Icc hab).uniqueDiffWithinAt hx
  have hk_ab : ContDiffOn ℝ 1 k (Icc a b) := hk.mono hsub
  have hk_d : HasDerivWithinAt k (derivWithin k (Icc a b) x) (Icc a b) x :=
    (hk_ab.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hρ_d : HasDerivWithinAt ρ (derivWithin ρ (Icc a b) x) (Icc a b) x :=
    (hρ_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hq_d : HasDerivWithinAt (fun t ↦ ρ t * (1 - ρ t))
      ((1 - 2 * ρ x) * derivWithin ρ (Icc a b) x) (Icc a b) x := by
    have h1 := hρ_d.mul ((hasDerivWithinAt_const x (Icc a b) (1 : ℝ)).sub hρ_d)
    refine h1.congr_deriv ?_; dsimp; ring
  have hprod : HasDerivWithinAt (fun t ↦ k t * (ρ t * (1 - ρ t)))
      (derivWithin k (Icc a b) x * (ρ x * (1 - ρ x)) +
        k x * ((1 - 2 * ρ x) * derivWithin ρ (Icc a b) x)) (Icc a b) x :=
    hk_d.mul hq_d
  have h0 : derivWithin (fun t ↦ k t * (ρ t * (1 - ρ t))) (Icc a b) x = 0 := by
    rw [derivWithin_congr (fun t ht ↦ hconst t ht) (hconst x hx)]
    exact (hasDerivWithinAt_const x (Icc a b) J₀).derivWithin hu
  rw [hprod.derivWithin hu] at h0
  have hk_d0 : HasDerivWithinAt k (derivWithin k (Icc 0 1) x) (Icc 0 1) x :=
    (hk.differentiableOn one_ne_zero x (hsub hx)).hasDerivWithinAt
  have hd_eq : derivWithin k (Icc a b) x = derivWithin k (Icc 0 1) x :=
    (hk_d0.mono hsub).derivWithin hu
  have hkx_ne : k x ≠ 0 := (hk_pos x (hsub hx)).ne'
  rw [hd_eq] at h0
  rw [bottleneckLogDeriv_def]
  field_simp [hkx_ne] at h0 ⊢
  linarith

/-! ## 2. Lemma 1: Properties of the Reduced Flow -/

/-- **Lemma 1 (1)**: Reflection equivariance of `desingReducedVectorField` under
`(\xi, \rho) \mapsto (\xi, 1 - \rho)` with time reversal. -/
theorem desingReducedVectorField_reflect (k : ℝ → ℝ) (ξ ρ : ℝ) :
    desingReducedVectorField k (ξ, 1 - ρ) =
      (-(desingReducedVectorField k (ξ, ρ)).1, (desingReducedVectorField k (ξ, ρ)).2) := by
  ext
  · dsimp [desingReducedVectorField]; ring
  · dsimp [desingReducedVectorField]; ring

/-- **Lemma 1 (1)**: Reflection invariance of `IsReducedODESol` under `\rho \mapsto 1 - \rho`
on any nondegenerate interval `a < b`. -/
theorem isReducedODESol_reflect {k : ℝ → ℝ} {a b : ℝ} (hab : a < b) {ρ : ℝ → ℝ} :
    IsReducedODESol k a b (fun x ↦ 1 - ρ x) ↔ IsReducedODESol k a b ρ := by
  have hstep : ∀ u : ℝ → ℝ, IsReducedODESol k a b u → IsReducedODESol k a b (fun x ↦ 1 - u x) := by
    intro u hu
    refine ⟨contDiffOn_const.sub hu.1, fun x hx ↦ ?_⟩
    have hd : HasDerivWithinAt (fun t ↦ 1 - u t) (-derivWithin u (Icc a b) x) (Icc a b) x :=
      ((hasDerivWithinAt_const x (Icc a b) (1 : ℝ)).sub
        (hu.1.differentiableOn one_ne_zero x hx).hasDerivWithinAt).congr_deriv (by ring)
    have hdu : derivWithin (fun t ↦ 1 - u t) (Icc a b) x = -derivWithin u (Icc a b) x :=
      hd.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt hx)
    rw [hdu]
    have heq := hu.2 x hx
    calc (1 - 2 * (1 - u x)) * -derivWithin u (Icc a b) x
      _ = (1 - 2 * u x) * derivWithin u (Icc a b) x := by ring
      _ = -bottleneckLogDeriv k x * (u x * (1 - u x)) := heq
      _ = -bottleneckLogDeriv k x * ((1 - u x) * (1 - (1 - u x))) := by ring
  refine ⟨fun h ↦ ?_, hstep ρ⟩
  simpa only [sub_sub_cancel] using hstep (fun x ↦ 1 - ρ x) h

/-- **Lemma 1 (3)**: Invariance of `\rho = 0` and `\rho = 1` under the reduced and
desingularised vector fields. -/
theorem desingReducedVectorField_zero_one_invariant (k : ℝ → ℝ) (ξ : ℝ) :
    (desingReducedVectorField k (ξ, 0)).2 = 0 ∧ (desingReducedVectorField k (ξ, 1)).2 = 0 := by
  simp [desingReducedVectorField_def]

theorem reducedVectorField_zero_one_invariant (k : ℝ → ℝ) (ξ : ℝ) :
    (reducedVectorField k (ξ, 0)).2 = 0 ∧ (reducedVectorField k (ξ, 1)).2 = 0 := by
  simp [reducedVectorField_def]

/-- **Lemma 1 (4a)**: Where `g(x) > 0`, `\rho'(x) > 0` on the upper branch `1/2 < \rho < 1`. -/
theorem reducedflow_rho_deriv_pos_of_pos_of_gt_half {k : ℝ → ℝ} {a b x : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsReducedODESol k a b ρ) (hx : x ∈ Icc a b)
    (hg : 0 < bottleneckLogDeriv k x) (hρ_mem : ρ x ∈ Ioo (1 / 2) 1) :
    0 < derivWithin ρ (Icc a b) x := by
  have heq := hρ.2 x hx
  have h1 : 1 - 2 * ρ x < 0 := by linarith [hρ_mem.1]
  have h2 : -bottleneckLogDeriv k x * (ρ x * (1 - ρ x)) < 0 := by
    have hq : 0 < ρ x * (1 - ρ x) := mul_pos (by linarith [hρ_mem.1]) (sub_pos.mpr hρ_mem.2)
    nlinarith
  exact pos_of_mul_neg_right (heq ▸ h2) h1.le

/-- **Lemma 1 (4b)**: Where `g(x) > 0`, `\rho'(x) < 0` on the lower branch `0 < \rho < 1/2`. -/
theorem reducedflow_rho_deriv_neg_of_pos_of_lt_half {k : ℝ → ℝ} {a b x : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsReducedODESol k a b ρ) (hx : x ∈ Icc a b)
    (hg : 0 < bottleneckLogDeriv k x) (hρ_mem : ρ x ∈ Ioo 0 (1 / 2)) :
    derivWithin ρ (Icc a b) x < 0 := by
  have heq := hρ.2 x hx
  have h1 : 0 < 1 - 2 * ρ x := by linarith [hρ_mem.2]
  have h2 : -bottleneckLogDeriv k x * (ρ x * (1 - ρ x)) < 0 := by
    have hq : 0 < ρ x * (1 - ρ x) := mul_pos hρ_mem.1 (by linarith [hρ_mem.2])
    nlinarith
  exact neg_of_mul_neg_right (heq ▸ h2) h1.le

/-- **Lemma 1 (4c)**: Where `g(x) < 0`, `\rho'(x) < 0` on `1/2 < \rho < 1`. -/
theorem reducedflow_rho_deriv_neg_of_neg_of_gt_half {k : ℝ → ℝ} {a b x : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsReducedODESol k a b ρ) (hx : x ∈ Icc a b)
    (hg : bottleneckLogDeriv k x < 0) (hρ_mem : ρ x ∈ Ioo (1 / 2) 1) :
    derivWithin ρ (Icc a b) x < 0 := by
  have heq := hρ.2 x hx
  have h1 : 1 - 2 * ρ x < 0 := by linarith [hρ_mem.1]
  have h2 : 0 < -bottleneckLogDeriv k x * (ρ x * (1 - ρ x)) := by
    have hq : 0 < ρ x * (1 - ρ x) := mul_pos (by linarith [hρ_mem.1]) (sub_pos.mpr hρ_mem.2)
    nlinarith
  exact neg_of_mul_pos_right (heq ▸ h2) h1.le

/-- **Lemma 1 (4d)**: Where `g(x) < 0`, `\rho'(x) > 0` on `0 < \rho < 1/2`. -/
theorem reducedflow_rho_deriv_pos_of_neg_of_lt_half {k : ℝ → ℝ} {a b x : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsReducedODESol k a b ρ) (hx : x ∈ Icc a b)
    (hg : bottleneckLogDeriv k x < 0) (hρ_mem : ρ x ∈ Ioo 0 (1 / 2)) :
    0 < derivWithin ρ (Icc a b) x := by
  have heq := hρ.2 x hx
  have h1 : 0 < 1 - 2 * ρ x := by linarith [hρ_mem.2]
  have h2 : 0 < -bottleneckLogDeriv k x * (ρ x * (1 - ρ x)) := by
    have hq : 0 < ρ x * (1 - ρ x) := mul_pos hρ_mem.1 (by linarith [hρ_mem.2])
    nlinarith
  exact pos_of_mul_pos_right (heq ▸ h2) h1.le

/-- **Lemma 1 (4e)**: Where `g(x) = 0` and `\rho(x) \ne 1/2`, `\rho'(x) = 0`. -/
theorem reducedflow_rho_deriv_eq_zero_of_logDeriv_eq_zero {k : ℝ → ℝ} {a b x : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsReducedODESol k a b ρ) (hx : x ∈ Icc a b)
    (hg : bottleneckLogDeriv k x = 0) (hρ_ne : ρ x ≠ 1 / 2) :
    derivWithin ρ (Icc a b) x = 0 := by
  have heq := hρ.2 x hx
  rw [hg, neg_zero, zero_mul] at heq
  rcases mul_eq_zero.mp heq with h1 | h2
  · exfalso; apply hρ_ne; linarith
  · exact h2

/-- **Lemma 1 (5)**: On the fold line `\rho = 1/2`, `desingReducedVectorField` equals
`(0, -g(\xi)/4)`, and if `g(\xi_0) \ne 0` any desingularised trajectory crossing `(\xi_0, 1/2)`
at `s = 0` reaches `\rho = 1/2` in finite parameter time while `(reducedVectorField k (\xi_0,
\rho)).2`
blows up as `\rho \to 1/2`. -/
theorem desingReducedVectorField_foldLine (k : ℝ → ℝ) (ξ : ℝ) :
    desingReducedVectorField k (ξ, 1 / 2) = (0, -bottleneckLogDeriv k ξ / 4) := by
  ext
  · simp [desingReducedVectorField_def]
  · simp [desingReducedVectorField_def]; ring

theorem reducedflow_fold_finite_time_and_blowup {k : ℝ → ℝ} {ξ₀ : ℝ}
    (hg : bottleneckLogDeriv k ξ₀ ≠ 0) :
    (desingReducedVectorField k (ξ₀, 1 / 2)).1 = 0 ∧
      (desingReducedVectorField k (ξ₀, 1 / 2)).2 ≠ 0 ∧
      Tendsto (fun ρ : ℝ ↦ |(reducedVectorField k (ξ₀, ρ)).2|) (𝓝[≠] (1 / 2)) atTop := by
  refine ⟨by simp [desingReducedVectorField_def], ?_, ?_⟩
  · simp only [desingReducedVectorField_snd]; intro h; apply hg; linarith
  · have hfn : (fun ρ : ℝ ↦ |(reducedVectorField k (ξ₀, ρ)).2|) =
        fun ρ ↦ (|bottleneckLogDeriv k ξ₀| * |ρ * (1 - ρ)|) * |1 - 2 * ρ|⁻¹ := by
      ext ρ
      simp only [reducedVectorField_snd, abs_mul, abs_neg, abs_inv, div_eq_mul_inv]
    rw [hfn]
    have hnum_tend : Tendsto (fun ρ : ℝ ↦ |bottleneckLogDeriv k ξ₀| * |ρ * (1 - ρ)|)
        (𝓝[≠] (1 / 2)) (𝓝 (|bottleneckLogDeriv k ξ₀| / 4)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : Continuous (fun ρ : ℝ ↦ |bottleneckLogDeriv k ξ₀| * |ρ * (1 - ρ)|) := by fun_prop
      convert hc.tendsto (1 / 2) using 2
      have hq : |(1 / 2 : ℝ) * (1 - 1 / 2)| = 1 / 4 := by norm_num
      rw [hq]; ring
    have hnum_pos : 0 < |bottleneckLogDeriv k ξ₀| / 4 := div_pos (abs_pos.mpr hg) (by norm_num)
    have hden_tend : Tendsto (fun ρ : ℝ ↦ |1 - 2 * ρ|) (𝓝[≠] (1 / 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        have hc : Continuous (fun ρ : ℝ ↦ |1 - 2 * ρ|) := by fun_prop
        simpa using hc.tendsto (1 / 2)
      · filter_upwards [self_mem_nhdsWithin] with ρ hρ
        simp only [mem_compl_iff, mem_singleton_iff] at hρ
        rw [mem_Ioi, abs_pos]
        intro h; apply hρ; linarith
    exact Tendsto.pos_mul_atTop hnum_pos hnum_tend (tendsto_inv_nhdsGT_zero.comp hden_tend)

/-- **Lemma 1 (5, forward impossibility for `g > 0`)**: When `g(\xi_0) > 0` (`\xi_0 \in (0, 1)`),
no reduced solution on `[a, \xi_0]` (`0 \le a < \xi_0`) can reach `\rho(\xi_0) = 1/2` in forward
flow. -/
theorem reducedflow_fold_no_forward_of_pos {k : ℝ → ℝ} {a ξ₀ : ℝ} {ρ : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hξ₀ : ξ₀ ∈ Ioo 0 1) (hg : 0 < bottleneckLogDeriv k ξ₀)
    (ha₀ : 0 ≤ a) (haξ : a < ξ₀) (hρ : IsReducedODESol k a ξ₀ ρ) :
    ρ ξ₀ ≠ 1 / 2 := by
  intro hhalf
  have hsub : Icc a ξ₀ ⊆ Icc 0 1 := Icc_subset_Icc ha₀ hξ₀.2.le
  have hH_const := reducedHamiltonian_const_on haξ hsub hk hk_pos hρ
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 ξ₀ := isOpen_Ioo.mem_nhds hξ₀
  have hk_d : HasDerivAt k (deriv k ξ₀) ξ₀ :=
    ((hk.mono Ioo_subset_Icc_self).differentiableOn one_ne_zero ξ₀ hξ₀).differentiableAt
      hnhds |>.hasDerivAt
  have hdk_pos : 0 < deriv k ξ₀ := by
    rw [bottleneckLogDeriv_eq_deriv_div hξ₀] at hg
    exact (div_pos_iff_of_pos_right (hk_pos ξ₀ (Ioo_subset_Icc_self hξ₀))).mp hg
  have hsl_tend : Tendsto (slope k ξ₀) (𝓝[<] ξ₀) (𝓝 (deriv k ξ₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hk_d).mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)
  obtain ⟨x, hx_Ioo, hsl⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT haξ) (hsl_tend.eventually (Ioi_mem_nhds hdk_pos))).exists
  have hx_lt_k : k x < k ξ₀ := by
    rw [slope_def_field] at hsl
    have hmul := mul_neg_of_pos_of_neg hsl (sub_neg.mpr hx_Ioo.2)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx_Ioo.2.ne)] at hmul
    linarith
  have hx_Icc : x ∈ Icc a ξ₀ := Ioo_subset_Icc_self hx_Ioo
  have heq := hH_const x hx_Icc ξ₀ (right_mem_Icc.mpr haξ.le)
  rw [reducedHamiltonian_apply, reducedHamiltonian_apply, hhalf] at heq
  have hq_le : ρ x * (1 - ρ x) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ x - 1 / 2)]
  have hle_k : k x * (ρ x * (1 - ρ x)) ≤ k x / 4 := by
    nlinarith [(hk_pos x (hsub hx_Icc)).le]
  linarith

/-- **Lemma 1 (5, backward impossibility for `g < 0`)**: When `g(\xi_0) < 0` (`\xi_0 \in (0, 1)`),
no reduced solution on `[\xi_0, b]` (`\xi_0 < b \le 1`) can reach `\rho(\xi_0) = 1/2` in backward
flow. -/
theorem reducedflow_fold_no_backward_of_neg {k : ℝ → ℝ} {ξ₀ b : ℝ} {ρ : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hξ₀ : ξ₀ ∈ Ioo 0 1) (hg : bottleneckLogDeriv k ξ₀ < 0)
    (hξb : ξ₀ < b) (hb₁ : b ≤ 1) (hρ : IsReducedODESol k ξ₀ b ρ) :
    ρ ξ₀ ≠ 1 / 2 := by
  intro hhalf
  have hsub : Icc ξ₀ b ⊆ Icc 0 1 := Icc_subset_Icc hξ₀.1.le hb₁
  have hH_const := reducedHamiltonian_const_on hξb hsub hk hk_pos hρ
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 ξ₀ := isOpen_Ioo.mem_nhds hξ₀
  have hk_d : HasDerivAt k (deriv k ξ₀) ξ₀ :=
    ((hk.mono Ioo_subset_Icc_self).differentiableOn one_ne_zero ξ₀ hξ₀).differentiableAt
      hnhds |>.hasDerivAt
  have hdk_neg : deriv k ξ₀ < 0 := by
    rw [bottleneckLogDeriv_eq_deriv_div hξ₀] at hg
    exact (div_neg_iff.mp hg).elim
      (fun h ↦ absurd h.2 (not_lt.mpr (hk_pos ξ₀ (Ioo_subset_Icc_self hξ₀)).le)) (fun h ↦ h.1)
  have hsl_tend : Tendsto (slope k ξ₀) (𝓝[>] ξ₀) (𝓝 (deriv k ξ₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hk_d).mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)
  obtain ⟨x, hx_Ioo, hsl⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hξb) (hsl_tend.eventually (Iio_mem_nhds hdk_neg))).exists
  have hx_lt_k : k x < k ξ₀ := by
    rw [slope_def_field] at hsl
    have hmul := mul_neg_of_neg_of_pos hsl (sub_pos.mpr hx_Ioo.1)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx_Ioo.1.ne')] at hmul
    linarith
  have hx_Icc : x ∈ Icc ξ₀ b := Ioo_subset_Icc_self hx_Ioo
  have heq := hH_const x hx_Icc ξ₀ (left_mem_Icc.mpr hξb.le)
  rw [reducedHamiltonian_apply, reducedHamiltonian_apply, hhalf] at heq
  have hq_le : ρ x * (1 - ρ x) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ x - 1 / 2)]
  have hle_k : k x * (ρ x * (1 - ρ x)) ≤ k x / 4 := by
    nlinarith [(hk_pos x (hsub hx_Icc)).le]
  linarith

/-- **Lemma 1 (5, forward finite-time reachability and blowup for `g < 0`)**: If `g(\xi_0) < 0`
at `\xi_0 \in (0, 1)`, there exists `a \in [0, \xi_0)` such that the two fold-hitting Hamiltonian
branches `\rho_\pm(x) = \frac{1}{2}(1 \pm \sqrt{1 - k(\xi_0)/k(x)})` are continuous on `[a, \xi_0]`,
hit `\rho_\pm(\xi_0) = 1/2`, solve `IsReducedODESol k a b` on every `[a, b] \subset [a, \xi_0)`, and
have `|\rho_\pm'(x)| \to \infty` as `x \uparrow \xi_0`. -/
theorem reducedflow_fold_forward_of_neg {k : ℝ → ℝ} {ξ₀ : ℝ}
    (hk : ContDiffOn ℝ 1 k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hξ₀ : ξ₀ ∈ Ioo 0 1) (hg : bottleneckLogDeriv k ξ₀ < 0) :
    ∃ a ∈ Ico 0 ξ₀,
      let ρPlus := fun x ↦ upperCritRoot (k ξ₀ / (4 * k x))
      let ρMinus := fun x ↦ lowerCritRoot (k ξ₀ / (4 * k x))
      ContinuousOn ρPlus (Icc a ξ₀) ∧ ContinuousOn ρMinus (Icc a ξ₀) ∧
        ρPlus ξ₀ = 1 / 2 ∧ ρMinus ξ₀ = 1 / 2 ∧
        (∀ b ∈ Ioo a ξ₀, IsReducedODESol k a b ρPlus ∧ IsReducedODESol k a b ρMinus) ∧
        (∀ x ∈ Ico a ξ₀,
          ρPlus x ∈ Ioo (1 / 2) 1 ∧ ρMinus x ∈ Ioo 0 (1 / 2) ∧
          k x * (ρPlus x * (1 - ρPlus x)) = k ξ₀ / 4 ∧
          k x * (ρMinus x * (1 - ρMinus x)) = k ξ₀ / 4) ∧
        Tendsto (fun x : ℝ ↦ |deriv ρPlus x|) (𝓝[<] ξ₀) atTop ∧
        Tendsto (fun x : ℝ ↦ |deriv ρMinus x|) (𝓝[<] ξ₀) atTop := by
  have hkξ₀ : 0 < k ξ₀ := hk_pos ξ₀ (Ioo_subset_Icc_self hξ₀)
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 ξ₀ := isOpen_Ioo.mem_nhds hξ₀
  have hk_Ioo : ContDiffOn ℝ 1 k (Ioo 0 1) := hk.mono Ioo_subset_Icc_self
  have hk_d : HasDerivAt k (deriv k ξ₀) ξ₀ :=
    (hk_Ioo.differentiableOn one_ne_zero ξ₀ hξ₀).differentiableAt hnhds |>.hasDerivAt
  have hdk_neg : deriv k ξ₀ < 0 := by
    rw [bottleneckLogDeriv_eq_deriv_div hξ₀] at hg
    exact (div_neg_iff.mp hg).elim (fun h ↦ absurd h.2 (not_lt.mpr hkξ₀.le)) (fun h ↦ h.1)
  have hsl_tend : Tendsto (slope k ξ₀) (𝓝[<] ξ₀) (𝓝 (deriv k ξ₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hk_d).mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)
  have h_ev : ∀ᶠ x in 𝓝[<] ξ₀, x ∈ Ioo 0 ξ₀ ∧ slope k ξ₀ x < 0 :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hξ₀.1) (hsl_tend.eventually (Iio_mem_nhds hdk_neg))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h_ev
  set a : ℝ := ξ₀ - min (δ / 2) (ξ₀ / 2)
  have ha_pos : 0 < a := by
    dsimp [a]; have := min_le_right (δ / 2) (ξ₀ / 2); linarith [hξ₀.1]
  have haξ : a < ξ₀ := by
    dsimp [a]; linarith [lt_min (half_pos hδ_pos) (half_pos hξ₀.1)]
  have hgt_k : ∀ x ∈ Ico a ξ₀, k ξ₀ < k x := fun x hx ↦ by
    have hdist : dist x ξ₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      have hmin : min (δ / 2) (ξ₀ / 2) ≤ δ / 2 := min_le_left _ _
      dsimp [a] at hx; linarith [hx.1]
    have hsl := (hδ ⟨Metric.mem_ball.mpr hdist, hx.2⟩).2
    rw [slope_def_field] at hsl
    have hmul := mul_pos_of_neg_of_neg hsl (sub_neg.mpr hx.2)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx.2.ne)] at hmul
    linarith
  have hsub_aξ : Icc a ξ₀ ⊆ Icc 0 1 := Icc_subset_Icc ha_pos.le hξ₀.2.le
  have hcont_inner : ContinuousOn (fun x ↦ 1 - 4 * (k ξ₀ / (4 * k x))) (Icc a ξ₀) :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.mul (hk.continuousOn.mono hsub_aξ))
      fun x hx ↦ mul_ne_zero (by norm_num) (hk_pos x (hsub_aξ hx)).ne'))
  have hcont_sqrt : ContinuousOn (fun x ↦ Real.sqrt (1 - 4 * (k ξ₀ / (4 * k x)))) (Icc a ξ₀) :=
    Real.continuous_sqrt.comp_continuousOn hcont_inner
  have hcont_plus : ContinuousOn (fun x ↦ upperCritRoot (k ξ₀ / (4 * k x))) (Icc a ξ₀) :=
    ((continuousOn_const.add hcont_sqrt).div_const 2).congr fun _ _ ↦ rfl
  have hcont_minus : ContinuousOn (fun x ↦ lowerCritRoot (k ξ₀ / (4 * k x))) (Icc a ξ₀) :=
    ((continuousOn_const.sub hcont_sqrt).div_const 2).congr fun _ _ ↦ rfl
  have hat_ξ₀ : 1 - 4 * (k ξ₀ / (4 * k ξ₀)) = 0 := by field_simp [hkξ₀.ne']; ring
  have hplus_ξ₀ : upperCritRoot (k ξ₀ / (4 * k ξ₀)) = 1 / 2 := by
    rw [upperCritRoot_def, hat_ξ₀, Real.sqrt_zero]; ring
  have hminus_ξ₀ : lowerCritRoot (k ξ₀ / (4 * k ξ₀)) = 1 / 2 := by
    rw [lowerCritRoot_def, hat_ξ₀, Real.sqrt_zero]; ring
  have hpts : ∀ x ∈ Ico a ξ₀,
      upperCritRoot (k ξ₀ / (4 * k x)) ∈ Ioo (1 / 2) 1 ∧
      lowerCritRoot (k ξ₀ / (4 * k x)) ∈ Ioo 0 (1 / 2) ∧
      k x * (upperCritRoot (k ξ₀ / (4 * k x)) * (1 - upperCritRoot (k ξ₀ / (4 * k x)))) =
        k ξ₀ / 4 ∧
      k x * (lowerCritRoot (k ξ₀ / (4 * k x)) * (1 - lowerCritRoot (k ξ₀ / (4 * k x)))) =
        k ξ₀ / 4 := fun x hx ↦ by
    have hkx : 0 < k x := hk_pos x (hsub_aξ (Ico_subset_Icc_self hx))
    have hlt := hgt_k x hx
    have hrad_pos : 0 < 1 - 4 * (k ξ₀ / (4 * k x)) := by
      rw [show 1 - 4 * (k ξ₀ / (4 * k x)) = 1 - k ξ₀ / k x by field_simp [hkx.ne']]
      exact sub_pos.mpr ((div_lt_one hkx).mpr hlt)
    have hrad_lt : 1 - 4 * (k ξ₀ / (4 * k x)) < 1 := by
      rw [show 1 - 4 * (k ξ₀ / (4 * k x)) = 1 - k ξ₀ / k x by field_simp [hkx.ne']]
      linarith [div_pos hkξ₀ hkx]
    have hrt_pos : 0 < Real.sqrt (1 - 4 * (k ξ₀ / (4 * k x))) := Real.sqrt_pos.mpr hrad_pos
    have hrt_lt : Real.sqrt (1 - 4 * (k ξ₀ / (4 * k x))) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact hrad_lt)
    have hq_le : k ξ₀ / (4 * k x) ≤ 1 / 4 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [upperCritRoot_def]; exact ⟨by linarith, by linarith⟩
    · rw [lowerCritRoot_def]; exact ⟨by linarith, by linarith⟩
    · rw [upperCritRoot_mul_one_sub hq_le]; field_simp [hkx.ne']
    · rw [lowerCritRoot_mul_one_sub hq_le]; field_simp [hkx.ne']
  have hode : ∀ b ∈ Ioo a ξ₀,
      IsReducedODESol k a b (fun x ↦ upperCritRoot (k ξ₀ / (4 * k x))) ∧
      IsReducedODESol k a b (fun x ↦ lowerCritRoot (k ξ₀ / (4 * k x))) := fun b hb ↦ by
    have hsub_ab : Icc a b ⊆ Ico a ξ₀ := fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hb.2⟩
    have hsub_01 : Icc a b ⊆ Icc 0 1 := fun _ hx ↦ hsub_aξ (Ico_subset_Icc_self (hsub_ab hx))
    have hpos_rad : ∀ x ∈ Icc a b, 0 < 1 - 4 * (k ξ₀ / (4 * k x)) := fun x hx ↦ by
      have hkx := hk_pos x (hsub_01 hx)
      rw [show 1 - 4 * (k ξ₀ / (4 * k x)) = 1 - k ξ₀ / k x by field_simp [hkx.ne']]
      exact sub_pos.mpr ((div_lt_one hkx).mpr (hgt_k x (hsub_ab hx)))
    have hcd_inner : ContDiffOn ℝ 1 (fun x ↦ 1 - 4 * (k ξ₀ / (4 * k x))) (Icc a b) :=
      contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_const.div
        (contDiffOn_const.mul (hk.mono hsub_01))
        fun x hx ↦ mul_ne_zero (by norm_num) (hk_pos x (hsub_01 hx)).ne'))
    have hcd_sqrt : ContDiffOn ℝ 1 (fun x ↦ Real.sqrt (1 - 4 * (k ξ₀ / (4 * k x)))) (Icc a b) :=
      hcd_inner.sqrt fun x hx ↦ (hpos_rad x hx).ne'
    have hcd_plus : ContDiffOn ℝ 1 (fun x ↦ upperCritRoot (k ξ₀ / (4 * k x))) (Icc a b) :=
      ((contDiffOn_const.add hcd_sqrt).div_const 2).congr fun _ _ ↦ rfl
    have hcd_minus : ContDiffOn ℝ 1 (fun x ↦ lowerCritRoot (k ξ₀ / (4 * k x))) (Icc a b) :=
      ((contDiffOn_const.sub hcd_sqrt).div_const 2).congr fun _ _ ↦ rfl
    exact ⟨isReducedODESol_of_const_hamiltonian (J₀ := k ξ₀ / 4) hb.1 hsub_01 hk hk_pos hcd_plus
        fun x hx ↦ (hpts x (hsub_ab hx)).2.2.1,
      isReducedODESol_of_const_hamiltonian (J₀ := k ξ₀ / 4) hb.1 hsub_01 hk hk_pos hcd_minus
        fun x hx ↦ (hpts x (hsub_ab hx)).2.2.2⟩
  have hdk_cont : ContinuousAt (deriv k) ξ₀ := by
    have hc := ((contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) isOpen_Ioo.uniqueDiffOn).mp
      hk_Ioo).2.2.continuousOn ξ₀ hξ₀
    have heq : deriv k =ᶠ[𝓝 ξ₀] derivWithin k (Ioo 0 1) := by
      filter_upwards [hnhds] with x hx using (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)).symm
    exact (hc.continuousAt hnhds).congr_of_eventuallyEq heq
  have hnum_tend : Tendsto (fun x : ℝ ↦ |k ξ₀ * deriv k x| / (4 * k x ^ 2))
      (𝓝[<] ξ₀) (𝓝 (|k ξ₀ * deriv k ξ₀| / (4 * k ξ₀ ^ 2))) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ |k ξ₀ * deriv k x| / (4 * k x ^ 2)) ξ₀ := by
      refine ContinuousAt.div ?_ (ContinuousAt.mul continuousAt_const (hk_d.continuousAt.pow 2))
        (by positivity)
      exact continuous_abs.continuousAt.comp (continuousAt_const.mul hdk_cont)
    exact hcont.continuousWithinAt.tendsto
  have hnum_pos : 0 < |k ξ₀ * deriv k ξ₀| / (4 * k ξ₀ ^ 2) := by
    have hnz : k ξ₀ * deriv k ξ₀ ≠ 0 := mul_ne_zero hkξ₀.ne' hdk_neg.ne
    exact div_pos (abs_pos.mpr hnz) (by positivity)
  have hden_tend : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - k ξ₀ / k x)) (𝓝[<] ξ₀) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : ℝ ↦ Real.sqrt (1 - k ξ₀ / k x)) ξ₀ :=
        Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub (continuousAt_const.div hk_d.continuousAt hkξ₀.ne'))
      simpa [div_self hkξ₀.ne'] using hcont.continuousWithinAt.tendsto
    · filter_upwards [Ioo_mem_nhdsLT haξ] with x hx
      have hkx := hk_pos x ⟨ha_pos.le.trans hx.1.le, hx.2.le.trans hξ₀.2.le⟩
      exact Real.sqrt_pos.mpr
        (sub_pos.mpr ((div_lt_one hkx).mpr (hgt_k x (Ioo_subset_Ico_self hx))))
  have hblow_core :=
    Tendsto.pos_mul_atTop hnum_pos hnum_tend (tendsto_inv_nhdsGT_zero.comp hden_tend)
  have hderiv_abs_eq : ∀ x ∈ Ioo a ξ₀,
      |deriv (fun t ↦ upperCritRoot (k ξ₀ / (4 * k t))) x| =
        (|k ξ₀ * deriv k x| / (4 * k x ^ 2)) * (Real.sqrt (1 - k ξ₀ / k x))⁻¹ ∧
      |deriv (fun t ↦ lowerCritRoot (k ξ₀ / (4 * k t))) x| =
        (|k ξ₀ * deriv k x| / (4 * k x ^ 2)) * (Real.sqrt (1 - k ξ₀ / k x))⁻¹ := fun x hx ↦ by
    have hx_Ioo : x ∈ Ioo 0 1 := ⟨ha_pos.trans hx.1, hx.2.trans hξ₀.2⟩
    have hkx : 0 < k x := hk_pos x (Ioo_subset_Icc_self hx_Ioo)
    have hrad_pos : 0 < 1 - k ξ₀ / k x :=
      sub_pos.mpr ((div_lt_one hkx).mpr (hgt_k x (Ioo_subset_Ico_self hx)))
    have hkx_d : HasDerivAt k (deriv k x) x :=
      (hk_Ioo.differentiableOn one_ne_zero x hx_Ioo).differentiableAt
        (isOpen_Ioo.mem_nhds hx_Ioo) |>.hasDerivAt
    have hinner_d : HasDerivAt (fun t ↦ 1 - 4 * (k ξ₀ / (4 * k t)))
        (k ξ₀ * deriv k x / k x ^ 2) x := by
      have hdiv := (hasDerivAt_const x (k ξ₀)).div hkx_d hkx.ne'
      have h1 := (hasDerivAt_const x (1 : ℝ)).sub hdiv
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp; ring)).congr_deriv ?_
      field_simp [hkx.ne']; ring
    have hsqrt_d : HasDerivAt (fun t ↦ Real.sqrt (1 - 4 * (k ξ₀ / (4 * k t))))
        (k ξ₀ * deriv k x / (2 * k x ^ 2 * Real.sqrt (1 - k ξ₀ / k x))) x := by
      have hs := hinner_d.sqrt (by
        rw [show 1 - 4 * (k ξ₀ / (4 * k x)) = 1 - k ξ₀ / k x by field_simp [hkx.ne']]
        exact hrad_pos.ne')
      refine hs.congr_deriv ?_
      have hrt : Real.sqrt (1 - 4 * (k ξ₀ / (4 * k x))) = Real.sqrt (1 - k ξ₀ / k x) := by
        rw [show 1 - 4 * (k ξ₀ / (4 * k x)) = 1 - k ξ₀ / k x by field_simp [hkx.ne']]
      rw [hrt]; field_simp [hkx.ne', (Real.sqrt_pos.mpr hrad_pos).ne']
    have hup_d : HasDerivAt (fun t ↦ upperCritRoot (k ξ₀ / (4 * k t)))
        (k ξ₀ * deriv k x / (4 * k x ^ 2 * Real.sqrt (1 - k ξ₀ / k x))) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).add hsqrt_d).div_const 2
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp [upperCritRoot_def])).congr_deriv ?_
      ring
    have hlo_d : HasDerivAt (fun t ↦ lowerCritRoot (k ξ₀ / (4 * k t)))
        (-k ξ₀ * deriv k x / (4 * k x ^ 2 * Real.sqrt (1 - k ξ₀ / k x))) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub hsqrt_d).div_const 2
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp [lowerCritRoot_def])).congr_deriv ?_
      ring
    rw [hup_d.deriv, hlo_d.deriv]
    have hrt_pos : 0 < Real.sqrt (1 - k ξ₀ / k x) := Real.sqrt_pos.mpr hrad_pos
    have h4_pos : 0 < 4 * k x ^ 2 := by positivity
    constructor
    · rw [abs_div, abs_mul, abs_mul, abs_of_pos h4_pos, abs_of_pos hrt_pos]; ring
    · rw [show -k ξ₀ * deriv k x = -(k ξ₀ * deriv k x) by ring, abs_div, abs_neg, abs_mul,
        abs_mul, abs_of_pos h4_pos, abs_of_pos hrt_pos]; ring
  refine ⟨a, ⟨ha_pos.le, haξ⟩, hcont_plus, hcont_minus, hplus_ξ₀, hminus_ξ₀, hode, hpts, ?_, ?_⟩
  · refine hblow_core.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT haξ] with x hx using (hderiv_abs_eq x hx).1.symm
  · refine hblow_core.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT haξ] with x hx using (hderiv_abs_eq x hx).2.symm

/-- **Lemma 1 (5, backward finite-time reachability and blowup for `g > 0`)**: If `g(\xi_0) > 0`
at `\xi_0 \in (0, 1)`, there exists `b \in (\xi_0, 1]` such that `\rho_\pm(x)` are continuous on
`[\xi_0, b]`, hit `\rho_\pm(\xi_0) = 1/2`, solve `IsReducedODESol k a b` on every `[a, b] \subset
(\xi_0, b]`, and have `|\rho_\pm'(x)| \to \infty` as `x \downarrow \xi_0`. -/
theorem reducedflow_fold_backward_of_pos {k : ℝ → ℝ} {ξ₀ : ℝ}
    (hk : ContDiffOn ℝ 1 k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hξ₀ : ξ₀ ∈ Ioo 0 1) (hg : 0 < bottleneckLogDeriv k ξ₀) :
    ∃ b ∈ Ioc ξ₀ 1,
      let ρPlus := fun x ↦ upperCritRoot (k ξ₀ / (4 * k x))
      let ρMinus := fun x ↦ lowerCritRoot (k ξ₀ / (4 * k x))
      ContinuousOn ρPlus (Icc ξ₀ b) ∧ ContinuousOn ρMinus (Icc ξ₀ b) ∧
        ρPlus ξ₀ = 1 / 2 ∧ ρMinus ξ₀ = 1 / 2 ∧
        (∀ a ∈ Ioo ξ₀ b, IsReducedODESol k a b ρPlus ∧ IsReducedODESol k a b ρMinus) ∧
        (∀ x ∈ Ioc ξ₀ b,
          ρPlus x ∈ Ioo (1 / 2) 1 ∧ ρMinus x ∈ Ioo 0 (1 / 2) ∧
          k x * (ρPlus x * (1 - ρPlus x)) = k ξ₀ / 4 ∧
          k x * (ρMinus x * (1 - ρMinus x)) = k ξ₀ / 4) ∧
        Tendsto (fun x : ℝ ↦ |deriv ρPlus x|) (𝓝[>] ξ₀) atTop ∧
        Tendsto (fun x : ℝ ↦ |deriv ρMinus x|) (𝓝[>] ξ₀) atTop := by
  let kRef : ℝ → ℝ := fun y ↦ k (1 - y)
  have hkRef : ContDiffOn ℝ 1 kRef (Icc 0 1) :=
    hk.comp (contDiff_const.sub contDiff_id).contDiffOn
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hkRef_pos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < kRef y := fun y hy ↦
    hk_pos (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hξ₀' : 1 - ξ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hξ₀.2], by linarith [hξ₀.1]⟩
  have hk_d : HasDerivAt k (deriv k ξ₀) ξ₀ :=
    ((hk.mono Ioo_subset_Icc_self).differentiableOn one_ne_zero ξ₀ hξ₀).differentiableAt
      (isOpen_Ioo.mem_nhds hξ₀) |>.hasDerivAt
  have hkRef_d : HasDerivAt kRef (-deriv k ξ₀) (1 - ξ₀) := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) (1 - ξ₀) :=
      ((hasDerivAt_const (1 - ξ₀) (1 : ℝ)).sub (hasDerivAt_id (1 - ξ₀))).congr_deriv (by ring)
    have hk_d' : HasDerivAt k (deriv k ξ₀) (1 - (1 - ξ₀)) := by
      simpa [sub_sub_cancel] using hk_d
    exact (hk_d'.comp (1 - ξ₀) hlin).congr_deriv (by ring)
  have hg' : bottleneckLogDeriv kRef (1 - ξ₀) < 0 := by
    rw [bottleneckLogDeriv_eq_deriv_div hξ₀', hkRef_d.deriv]
    rw [bottleneckLogDeriv_eq_deriv_div hξ₀] at hg
    dsimp [kRef]; rw [sub_sub_cancel, neg_div]
    linarith
  obtain ⟨a', ha', hcont_p', hcont_m', hp_eq', hm_eq', hode', hpts', hblow_p', hblow_m'⟩ :=
    reducedflow_fold_forward_of_neg hkRef hkRef_pos hξ₀' hg'
  set b : ℝ := 1 - a'
  have hξb : ξ₀ < b := by dsimp [b]; linarith [ha'.2]
  have hb1 : b ≤ 1 := by dsimp [b]; linarith [ha'.1]
  have hp_id : (fun x ↦ upperCritRoot (k ξ₀ / (4 * k x))) =
      fun x ↦ upperCritRoot (kRef (1 - ξ₀) / (4 * kRef (1 - x))) := by
    ext x; dsimp [kRef]; rw [sub_sub_cancel, sub_sub_cancel]
  have hm_id : (fun x ↦ lowerCritRoot (k ξ₀ / (4 * k x))) =
      fun x ↦ lowerCritRoot (kRef (1 - ξ₀) / (4 * kRef (1 - x))) := by
    ext x; dsimp [kRef]; rw [sub_sub_cancel, sub_sub_cancel]
  have hmap : MapsTo (fun x : ℝ ↦ 1 - x) (Icc ξ₀ b) (Icc a' (1 - ξ₀)) := fun x hx ↦
    ⟨by dsimp [b] at hx; linarith [hx.2], by linarith [hx.1]⟩
  have hsub_ξb : Icc ξ₀ b ⊆ Icc 0 1 := Icc_subset_Icc hξ₀.1.le hb1
  refine ⟨b, ⟨hξb, hb1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp_id]; exact hcont_p'.comp (continuous_const.sub continuous_id).continuousOn hmap
  · rw [hm_id]; exact hcont_m'.comp (continuous_const.sub continuous_id).continuousOn hmap
  · rw [hp_id]; exact hp_eq'
  · rw [hm_id]; exact hm_eq'
  · intro a ha
    have ha'_mem : 1 - a ∈ Ioo a' (1 - ξ₀) :=
      ⟨by dsimp [b] at ha; linarith [ha.2], by linarith [ha.1]⟩
    obtain ⟨hode_p', hode_m'⟩ := hode' (1 - a) ha'_mem
    have hsub_ab : Icc a b ⊆ Icc 0 1 := fun _ hx ↦ hsub_ξb ⟨ha.1.le.trans hx.1, hx.2⟩
    have hmap_ab : MapsTo (fun x : ℝ ↦ 1 - x) (Icc a b) (Icc a' (1 - a)) := fun x hx ↦
      ⟨by dsimp [b] at hx; linarith [hx.2], by linarith [hx.1]⟩
    have hcd_p : ContDiffOn ℝ 1 (fun x ↦ upperCritRoot (k ξ₀ / (4 * k x))) (Icc a b) := by
      rw [hp_id]
      exact hode_p'.1.comp (contDiff_const.sub contDiff_id).contDiffOn hmap_ab
    have hcd_m : ContDiffOn ℝ 1 (fun x ↦ lowerCritRoot (k ξ₀ / (4 * k x))) (Icc a b) := by
      rw [hm_id]
      exact hode_m'.1.comp (contDiff_const.sub contDiff_id).contDiffOn hmap_ab
    exact ⟨isReducedODESol_of_const_hamiltonian (J₀ := k ξ₀ / 4) ha.2 hsub_ab hk hk_pos hcd_p
        fun x hx ↦ by
          have hx_y : 1 - x ∈ Ico a' (1 - ξ₀) :=
            ⟨by dsimp [b] at hx; linarith [hx.2], by linarith [ha.1.trans_le hx.1]⟩
          have hy := (hpts' (1 - x) hx_y).2.2.1
          dsimp [kRef] at hy; rwa [sub_sub_cancel, sub_sub_cancel] at hy,
      isReducedODESol_of_const_hamiltonian (J₀ := k ξ₀ / 4) ha.2 hsub_ab hk hk_pos hcd_m
        fun x hx ↦ by
          have hx_y : 1 - x ∈ Ico a' (1 - ξ₀) :=
            ⟨by dsimp [b] at hx; linarith [hx.2], by linarith [ha.1.trans_le hx.1]⟩
          have hy := (hpts' (1 - x) hx_y).2.2.2
          dsimp [kRef] at hy; rwa [sub_sub_cancel, sub_sub_cancel] at hy⟩
  · intro x hx
    have hy := hpts' (1 - x) ⟨by dsimp [b] at hx; linarith [hx.2], by linarith [hx.1]⟩
    dsimp [kRef] at hy; rwa [sub_sub_cancel, sub_sub_cancel] at hy
  · have hlin_tend : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] ξ₀) (𝓝[<] (1 - ξ₀)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_lt_sub_left hx 1⟩
    refine (hblow_p'.comp hlin_tend).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hξb] with x hx
    set c' : ℝ := 1 - (x + ξ₀) / 2
    have hc'_mem : c' ∈ Ioo a' (1 - ξ₀) :=
      ⟨by dsimp [c', b] at *; linarith [hx.1, hx.2], by dsimp [c']; linarith [hx.1]⟩
    have hy_mem : 1 - x ∈ Ioo a' c' :=
      ⟨by dsimp [b] at hx; linarith [hx.2], by dsimp [c']; linarith [hx.1]⟩
    have hdiff_y : DifferentiableAt ℝ
        (fun y ↦ upperCritRoot (kRef (1 - ξ₀) / (4 * kRef y))) (1 - x) :=
      ((hode' c' hc'_mem).1.1.differentiableOn one_ne_zero (1 - x)
        (Ioo_subset_Icc_self hy_mem)).differentiableAt (Icc_mem_nhds hy_mem.1 hy_mem.2)
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hc := hdiff_y.hasDerivAt.comp x hlin
    have hfn : (fun x : ℝ ↦ upperCritRoot (k ξ₀ / (4 * k x))) =
        (fun y ↦ upperCritRoot (kRef (1 - ξ₀) / (4 * kRef y))) ∘ (fun t : ℝ ↦ 1 - t) := by
      rw [hp_id]; rfl
    rw [hfn, hc.deriv, mul_neg_one, abs_neg]
    rfl
  · have hlin_tend : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] ξ₀) (𝓝[<] (1 - ξ₀)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_lt_sub_left hx 1⟩
    refine (hblow_m'.comp hlin_tend).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hξb] with x hx
    set c' : ℝ := 1 - (x + ξ₀) / 2
    have hc'_mem : c' ∈ Ioo a' (1 - ξ₀) :=
      ⟨by dsimp [c', b] at *; linarith [hx.1, hx.2], by dsimp [c']; linarith [hx.1]⟩
    have hy_mem : 1 - x ∈ Ioo a' c' :=
      ⟨by dsimp [b] at hx; linarith [hx.2], by dsimp [c']; linarith [hx.1]⟩
    have hdiff_y : DifferentiableAt ℝ
        (fun y ↦ lowerCritRoot (kRef (1 - ξ₀) / (4 * kRef y))) (1 - x) :=
      ((hode' c' hc'_mem).2.1.differentiableOn one_ne_zero (1 - x)
        (Ioo_subset_Icc_self hy_mem)).differentiableAt (Icc_mem_nhds hy_mem.1 hy_mem.2)
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hc := hdiff_y.hasDerivAt.comp x hlin
    have hfn : (fun x : ℝ ↦ lowerCritRoot (k ξ₀ / (4 * k x))) =
        (fun y ↦ lowerCritRoot (kRef (1 - ξ₀) / (4 * kRef y))) ∘ (fun t : ℝ ↦ 1 - t) := by
      rw [hm_id]; rfl
    rw [hfn, hc.deriv, mul_neg_one, abs_neg]
    rfl

/-- **Counterexample to the swapped approach directions in `Lemma 1` item 5 (`main.tex:510–511`)**:
on `k = unitEndBottleneck (3/4)`, at `\xi_0 = 3/4` we have `g(3/4) > 0` yet NO reduced solution on
`[a, 3/4]` reaches `\rho(3/4) = 1/2` in forward flow, while at `\xi_0 = 1/4` we have `g(1/4) < 0`
yet NO reduced solution on `[1/4, b]` reaches `\rho(1/4) = 1/2` in backward flow. -/
theorem lemma1_item5_approach_counterexample :
    let k := unitEndBottleneck (3 / 4)
    IsBottleneck k (1 / 2) ∧
      0 < bottleneckLogDeriv k (3 / 4) ∧
      (∀ a ∈ Ico (0 : ℝ) (3 / 4), ∀ ρ : ℝ → ℝ, IsReducedODESol k a (3 / 4) ρ → ρ (3 / 4) ≠ 1 / 2) ∧
      bottleneckLogDeriv k (1 / 4) < 0 ∧
      (∀ b ∈ Ioc (1 / 4 : ℝ) 1, ∀ ρ : ℝ → ℝ,
        IsReducedODESol k (1 / 4) b ρ → ρ (1 / 4) ≠ 1 / 2) := by
  have hk := isBottleneck_unitEndBottleneck (wM := 3 / 4) (by norm_num) (by norm_num)
  have hk1 : ContDiffOn ℝ 1 (unitEndBottleneck (3 / 4)) (Icc 0 1) :=
    hk.contDiffOn.of_le (by norm_num)
  have hfn : unitEndBottleneck (3 / 4) =
      fun y ↦ 3 / 4 + (4 * (1 - 3 / 4)) * ((y - 1 / 2) * (y - 1 / 2)) := by
    ext y; rw [unitEndBottleneck_def]; ring
  have hd_at : ∀ x : ℝ, HasDerivAt (unitEndBottleneck (3 / 4)) (2 * (x - 1 / 2)) x := fun x ↦ by
    rw [hfn]
    have hlin : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    exact (((hlin.mul hlin).const_mul (4 * (1 - 3 / 4))).const_add (3 / 4)).congr_deriv (by ring)
  have h34_Ioo : (3 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h14_Ioo : (1 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hk34 : unitEndBottleneck (3 / 4) (3 / 4) = 13 / 16 := by
    rw [unitEndBottleneck_def]; norm_num
  have hk14 : unitEndBottleneck (3 / 4) (1 / 4) = 13 / 16 := by
    rw [unitEndBottleneck_def]; norm_num
  have hg34 : 0 < bottleneckLogDeriv (unitEndBottleneck (3 / 4)) (3 / 4) := by
    rw [bottleneckLogDeriv_eq_deriv_div h34_Ioo, (hd_at (3 / 4)).deriv, hk34]; norm_num
  have hg14 : bottleneckLogDeriv (unitEndBottleneck (3 / 4)) (1 / 4) < 0 := by
    rw [bottleneckLogDeriv_eq_deriv_div h14_Ioo, (hd_at (1 / 4)).deriv, hk14]; norm_num
  refine ⟨hk, hg34, ?_, hg14, ?_⟩
  · intro a ha ρ hρ
    exact reducedflow_fold_no_forward_of_pos hk1 (fun x hx ↦ hk.pos hx) h34_Ioo hg34 ha.1 ha.2 hρ
  · intro b hb ρ hρ
    exact reducedflow_fold_no_backward_of_neg hk1 (fun x hx ↦ hk.pos hx) h14_Ioo hg14 hb.1 hb.2 hρ

/-- **Lemma 1 (6)**: Jacobian matrix of `desingReducedVectorField` at the folded saddle
`p^\ast = (x^\ast, 1/2)`. -/
noncomputable def desingJacobianAtFold (k : ℝ → ℝ) (xStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -2)
    else (if j = 0 then -deriv (bottleneckLogDeriv k) xStar / 4 else 0)

/-- Continuous linear map `(v₁, v₂) \mapsto (-2 v₂, -(g'(x^\ast)/4) v₁)` corresponding to
`desingJacobianAtFold`. -/
noncomputable def desingJacobianLin (k : ℝ → ℝ) (xStar : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-deriv (bottleneckLogDeriv k) xStar / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Fréchet derivative of `desingReducedVectorField k` at `(x^\ast, 1/2)` under `IsBottleneck`. -/
theorem hasFDerivAt_desingReducedVectorField_fold {k : ℝ → ℝ} {xStar : ℝ}
    (hk : IsBottleneck k xStar) :
    HasFDerivAt (desingReducedVectorField k) (desingJacobianLin k xStar) (xStar, 1 / 2) := by
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 xStar := isOpen_Ioo.mem_nhds hk.mem_Ioo
  have hk_succ := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ)) isOpen_Ioo).mp
    (hk.contDiffOn.mono Ioo_subset_Icc_self)
  have hk_diff : DifferentiableAt ℝ k xStar :=
    (hk_succ.1 xStar hk.mem_Ioo).differentiableAt hnhds
  have hdk_within : HasDerivWithinAt (deriv k) (deriv (deriv k) xStar) (Ioo 0 1) xStar := by
    have h1 := (hk_succ.2.2.differentiableOn one_ne_zero xStar hk.mem_Ioo).hasDerivWithinAt
    rwa [derivWithin_of_mem_nhds hnhds] at h1
  have hdk_deriv : HasDerivAt (deriv k) (deriv (deriv k) xStar) xStar :=
    hdk_within.hasDerivAt hnhds
  have hg_ev : bottleneckLogDeriv k =ᶠ[𝓝 xStar] (fun x ↦ deriv k x * (k x)⁻¹) := by
    filter_upwards [hnhds] with x hx
    rw [bottleneckLogDeriv_eq_deriv_div hx, div_eq_mul_inv]
  have hg_deriv : HasDerivAt (bottleneckLogDeriv k) (deriv (bottleneckLogDeriv k) xStar) xStar := by
    have hdiv := (hdk_deriv.mul
      (HasDerivAt.inv hk_diff.hasDerivAt (hk.pos hk.mem_Icc).ne')).congr_of_eventuallyEq hg_ev
    rwa [hdiv.deriv]
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (xStar, 1 / 2) :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (xStar, (1 / 2 : ℝ)))
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (xStar, 1 / 2) :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (xStar, (1 / 2 : ℝ)))
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - 2 * p.2)
      ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (xStar, 1 / 2) := by
    have h1' := (hasFDerivAt_const (1 : ℝ) (xStar, (1 / 2 : ℝ))).sub (hsnd.const_mul (2 : ℝ))
    refine h1'.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp
  have hg_comp : HasFDerivAt (fun p : ℝ × ℝ ↦ bottleneckLogDeriv k p.1)
      (deriv (bottleneckLogDeriv k) xStar • ContinuousLinearMap.fst ℝ ℝ ℝ) (xStar, 1 / 2) := by
    have hc := hg_deriv.comp_hasFDerivAt (xStar, (1 / 2 : ℝ)) hfst
    refine hc.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul]
  have hq_comp : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * (1 - p.2))
      ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (xStar, 1 / 2) := by
    have hq0 := hsnd.mul ((hasFDerivAt_const (1 : ℝ) (xStar, (1 / 2 : ℝ))).sub hsnd)
    refine hq0.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp; ring
  have h2_raw := (hg_comp.neg.mul hq_comp)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ -bottleneckLogDeriv k p.1 * (p.2 * (1 - p.2)))
      ((-deriv (bottleneckLogDeriv k) xStar / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (xStar, 1 / 2) := by
    refine h2_raw.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [hk.bottleneckLogDeriv_eq_zero]; ring
  exact h1.prodMk h2

/-- **Lemma 1 (6)**: Determinant of the folded-saddle Jacobian is `-g'(x^\ast)/2 < 0` and its
trace is `0`. -/
theorem det_desingJacobianAtFold_neg {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    (desingJacobianAtFold k xStar).det = -deriv (bottleneckLogDeriv k) xStar / 2 ∧
      (desingJacobianAtFold k xStar).det < 0 ∧
      (desingJacobianAtFold k xStar).trace = 0 := by
  have hdet : (desingJacobianAtFold k xStar).det = -deriv (bottleneckLogDeriv k) xStar / 2 := by
    simp [Matrix.det_fin_two, desingJacobianAtFold]; ring
  have htr : (desingJacobianAtFold k xStar).trace = 0 := by
    simp [Matrix.trace, desingJacobianAtFold]
  exact ⟨hdet, by linarith [hk.deriv_bottleneckLogDeriv_pos], htr⟩

/-- Counterexample to the proof-line typo `\det A = -g(\xi^\ast)/2` (`main.tex:562`): under
`IsBottleneck`, `-g(x^\ast)/2 = 0` whereas `(desingJacobianAtFold k xStar).det < 0`. -/
theorem lemma1_detA_formula_counterexample {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    (desingJacobianAtFold k xStar).det ≠ -bottleneckLogDeriv k xStar / 2 := by
  have hdet := (det_desingJacobianAtFold_neg hk).2.1
  rw [hk.bottleneckLogDeriv_eq_zero]
  linarith

/-! ## 3. Lemma 1 (9)–(11) and Invariant Trap Region `\mathcal{N}` (`Remark 3`) -/

/-- **Lemma 1 (9)**: Any initial density `\rho_0 \in [0, \rho_c^0)`
has subcritical conserved flux `J_0 = k(0)\rho_0(1 - \rho_0) < k(x^\ast)/4`, generating a smooth
reduced solution across all of `[0, 1]` whose exit value at `\xi = 1` lies in
`[0, 1 - \rho_c^1)`. -/
theorem reducedflow_outer_continuation {k : ℝ → ℝ} {xStar ρ₀ : ℝ}
    (hk : IsBottleneck k xStar) (hρ₀ : ρ₀ ∈ Ico 0 (canardEntryRho k xStar)) :
    let J₀ := k 0 * (ρ₀ * (1 - ρ₀))
    J₀ < k xStar / 4 ∧
      IsReducedODESol k 0 1 (fun x ↦ lowerCritRoot (J₀ / k x)) ∧
      lowerCritRoot (J₀ / k 0) = ρ₀ ∧
      lowerCritRoot (J₀ / k 1) ∈ Ico 0 (1 - canardExitRho k xStar) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hk0_pos : 0 < k 0 := hk.pos h0
  have hk1_pos : 0 < k 1 := hk.pos h1
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  set J₀ : ℝ := k 0 * (ρ₀ * (1 - ρ₀))
  have hJ₀_nn : 0 ≤ J₀ := mul_nonneg hk0_pos.le (mul_nonneg hρ₀.1 (by linarith [hρ₀.2]))
  have hJ₀_lt : J₀ < k xStar / 4 := by
    have hq_lt : ρ₀ * (1 - ρ₀) < canardEntryRho k xStar * (1 - canardEntryRho k xStar) := by
      have hfac : canardEntryRho k xStar * (1 - canardEntryRho k xStar) - ρ₀ * (1 - ρ₀) =
          (canardEntryRho k xStar - ρ₀) * (1 - (canardEntryRho k xStar + ρ₀)) := by ring
      have hpos : 0 < (canardEntryRho k xStar - ρ₀) * (1 - (canardEntryRho k xStar + ρ₀)) :=
        mul_pos (by linarith [hρ₀.2]) (by linarith [hρ₀.2, hrc0_lt])
      linarith
    have hrc0_flux := canardEntryRho_mul_one_sub hk
    calc J₀ = k 0 * (ρ₀ * (1 - ρ₀)) := rfl
      _ < k 0 * (canardEntryRho k xStar * (1 - canardEntryRho k xStar)) :=
          mul_lt_mul_of_pos_left hq_lt hk0_pos
      _ = k 0 * (k xStar / (4 * k 0)) := by rw [hrc0_flux]
      _ = k xStar / 4 := by field_simp [hk0_pos.ne']
  have hrad_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 - 4 * (J₀ / k x) := fun x hx ↦ by
    have hkx : 0 < k x := hk.pos hx
    have hle : k xStar ≤ k x := hk.le hx
    rw [sub_pos]
    calc 4 * (J₀ / k x) = (4 * J₀) / k x := by ring
      _ < 1 := (div_lt_one hkx).mpr (by linarith)
  have hk_cd1 : ContDiffOn ℝ 1 k (Icc 0 1) := hk.contDiffOn.of_le (by norm_num)
  have hinner : ContDiffOn ℝ 1 (fun x ↦ 1 - 4 * (J₀ / k x)) (Icc 0 1) :=
    contDiffOn_const.sub (contDiffOn_const.mul
      (contDiffOn_const.div hk_cd1 fun x hx ↦ (hk.pos hx).ne'))
  have hsqrt_cd : ContDiffOn ℝ 1 (fun x ↦ Real.sqrt (1 - 4 * (J₀ / k x))) (Icc 0 1) :=
    hinner.sqrt fun x hx ↦ (hrad_pos x hx).ne'
  have hsol_cd : ContDiffOn ℝ 1 (fun x ↦ lowerCritRoot (J₀ / k x)) (Icc 0 1) :=
    ((contDiffOn_const.sub hsqrt_cd).div_const 2).congr fun _ _ ↦ rfl
  have hode : IsReducedODESol k 0 1 (fun x ↦ lowerCritRoot (J₀ / k x)) := by
    refine isReducedODESol_of_const_hamiltonian (J₀ := J₀) zero_lt_one Subset.rfl hk_cd1
      (fun x hx ↦ hk.pos hx) hsol_cd (fun x hx ↦ ?_)
    have hle4 : J₀ / k x ≤ 1 / 4 := by linarith [hrad_pos x hx]
    rw [lowerCritRoot_mul_one_sub hle4, mul_div_cancel₀ _ (hk.pos hx).ne']
  have hat0 : lowerCritRoot (J₀ / k 0) = ρ₀ := by
    have hq : ρ₀ * (1 - ρ₀) = J₀ / k 0 := by
      dsimp [J₀]; field_simp [hk0_pos.ne']
    rcases (quad_eq_iff_critRoot (by linarith [hrad_pos 0 h0])).mp hq with hlo | hhi
    · exact hlo.symm
    · exfalso; linarith [half_le_upperCritRoot (J₀ / k 0), hρ₀.2, hrc0_lt]
  have hat1_nn : 0 ≤ lowerCritRoot (J₀ / k 1) := by
    have h1_le : 1 - 4 * (J₀ / k 1) ≤ 1 := by
      have : 0 ≤ J₀ / k 1 := div_nonneg hJ₀_nn hk1_pos.le
      linarith
    have hrt : Real.sqrt (1 - 4 * (J₀ / k 1)) ≤ 1 :=
      (Real.sqrt_le_sqrt h1_le).trans_eq Real.sqrt_one
    rw [lowerCritRoot_def]; linarith
  have hat1_lt : lowerCritRoot (J₀ / k 1) < 1 - canardExitRho k xStar := by
    have h1_gt : 1 - k xStar / k 1 < 1 - 4 * (J₀ / k 1) := by
      have hdiv : 4 * J₀ / k 1 < k xStar / k 1 :=
        div_lt_div_of_pos_right (by linarith) hk1_pos
      linarith [show 4 * (J₀ / k 1) = 4 * J₀ / k 1 by ring]
    have hrt : Real.sqrt (1 - k xStar / k 1) < Real.sqrt (1 - 4 * (J₀ / k 1)) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr ((div_le_one hk1_pos).mpr (hk.le h1))) h1_gt
    rw [canardExitRho_def, one_sub_canardUpperBranch,
      canardLowerBranch_def, lowerCritRoot_def]
    linarith
  exact ⟨hJ₀_lt, hode, hat0, ⟨hat1_nn, hat1_lt⟩⟩

/-- **Lemma 1 (9, upper branch)**: Any initial density `\rho_0 \in (1 - \rho_c^0, 1]` generates
a smooth reduced solution across `[0, 1]` with exit value in `(\rho_c^1, 1]`. -/
theorem reducedflow_outer_continuation_upper {k : ℝ → ℝ} {xStar ρ₀ : ℝ}
    (hk : IsBottleneck k xStar) (hρ₀ : ρ₀ ∈ Ioc (1 - canardEntryRho k xStar) 1) :
    let J₀ := k 0 * (ρ₀ * (1 - ρ₀))
    J₀ < k xStar / 4 ∧
      IsReducedODESol k 0 1 (fun x ↦ upperCritRoot (J₀ / k x)) ∧
      upperCritRoot (J₀ / k 0) = ρ₀ ∧
      upperCritRoot (J₀ / k 1) ∈ Ioc (canardExitRho k xStar) 1 := by
  have h0' : 1 - ρ₀ ∈ Ico 0 (canardEntryRho k xStar) :=
    ⟨sub_nonneg.mpr hρ₀.2, by linarith [hρ₀.1]⟩
  obtain ⟨hJ, hode, h0, h1⟩ := reducedflow_outer_continuation hk h0'
  have hJ_eq : k 0 * ((1 - ρ₀) * (1 - (1 - ρ₀))) = k 0 * (ρ₀ * (1 - ρ₀)) := by ring
  have hfun : (fun x ↦ upperCritRoot (k 0 * (ρ₀ * (1 - ρ₀)) / k x)) =
      fun x ↦ 1 - lowerCritRoot (k 0 * ((1 - ρ₀) * (1 - (1 - ρ₀))) / k x) := by
    ext x; rw [hJ_eq, one_sub_lowerCritRoot]
  refine ⟨hJ_eq ▸ hJ, ?_, ?_, ?_⟩
  · rw [hfun]; exact (isReducedODESol_reflect zero_lt_one).mpr hode
  · rw [← hJ_eq, ← one_sub_lowerCritRoot, h0]; ring
  · rw [← hJ_eq, ← one_sub_lowerCritRoot]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

/-- **Counterexample to the reversed monotonicity signs in `Lemma 1` item 4 (`main.tex:507–508`)**:
on `k = unitEndBottleneck (3/4)` at `\xi = 3/4` (where `g(3/4) > 0`), there exist smooth reduced
solutions `\rho_{\mathrm{hi}}, \rho_{\mathrm{lo}}` on `[0, 1]` with
`\rho_{\mathrm{hi}}(3/4) \in (1/2, 1)` strictly increasing (`derivWithin > 0`) and
`\rho_{\mathrm{lo}}(3/4) \in (0, 1/2)` strictly decreasing (`derivWithin < 0`). -/
theorem lemma1_item4_sign_counterexample :
    let k := unitEndBottleneck (3 / 4)
    IsBottleneck k (1 / 2) ∧
      0 < bottleneckLogDeriv k (3 / 4) ∧
      ∃ ρHi ρLo : ℝ → ℝ,
        IsReducedODESol k 0 1 ρHi ∧ ρHi (3 / 4) ∈ Ioo (1 / 2) 1 ∧
          0 < derivWithin ρHi (Icc 0 1) (3 / 4) ∧
        IsReducedODESol k 0 1 ρLo ∧ ρLo (3 / 4) ∈ Ioo 0 (1 / 2) ∧
          derivWithin ρLo (Icc 0 1) (3 / 4) < 0 := by
  have hk := isBottleneck_unitEndBottleneck (wM := 3 / 4) (by norm_num) (by norm_num)
  have h34_Ioo : (3 / 4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have h34_Icc : (3 / 4 : ℝ) ∈ Icc 0 1 := Ioo_subset_Icc_self h34_Ioo
  have hk34 : unitEndBottleneck (3 / 4) (3 / 4) = 13 / 16 := by
    rw [unitEndBottleneck_def]; norm_num
  have hd34 : deriv (unitEndBottleneck (3 / 4)) (3 / 4) = 1 / 2 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 (3 / 4) :=
      (hasDerivAt_id (3 / 4)).sub_const (1 / 2)
    have hfn : unitEndBottleneck (3 / 4) =
        fun y ↦ 3 / 4 + (4 * (1 - 3 / 4)) * ((y - 1 / 2) * (y - 1 / 2)) := by
      ext y; rw [unitEndBottleneck_def]; ring
    have hd : HasDerivAt (unitEndBottleneck (3 / 4)) (1 / 2) (3 / 4) := by
      rw [hfn]
      exact (((hlin.mul hlin).const_mul (4 * (1 - 3 / 4))).const_add (3 / 4)).congr_deriv
        (by norm_num)
    exact hd.deriv
  have hg34_pos : 0 < bottleneckLogDeriv (unitEndBottleneck (3 / 4)) (3 / 4) := by
    rw [bottleneckLogDeriv_eq_deriv_div h34_Ioo, hd34, hk34]; norm_num
  have hrc0 : canardEntryRho (unitEndBottleneck (3 / 4)) (1 / 2) = 1 / 4 := by
    rw [canardEntryRho_def, canardLowerBranch_def, unitEndBottleneck_half, unitEndBottleneck_zero]
    have hsq : Real.sqrt (1 - 3 / 4 / 1) = 1 / 2 := by
      rw [show (1 - 3 / 4 / 1 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have h18 : (1 / 8 : ℝ) ∈ Ico 0 (canardEntryRho (unitEndBottleneck (3 / 4)) (1 / 2)) := by
    rw [hrc0]; constructor <;> norm_num
  obtain ⟨_, hode_lo, _, _⟩ := reducedflow_outer_continuation hk h18
  set J₀ : ℝ := unitEndBottleneck (3 / 4) 0 * ((1 / 8 : ℝ) * (1 - 1 / 8))
  set ρLo : ℝ → ℝ := fun x ↦ lowerCritRoot (J₀ / unitEndBottleneck (3 / 4) x)
  set ρHi : ℝ → ℝ := fun x ↦ 1 - ρLo x
  have hode_hi : IsReducedODESol (unitEndBottleneck (3 / 4)) 0 1 ρHi :=
    (isReducedODESol_reflect zero_lt_one).mpr hode_lo
  have hq34 : J₀ / unitEndBottleneck (3 / 4) (3 / 4) = 7 / 52 := by
    dsimp [J₀]; rw [unitEndBottleneck_zero, hk34]; norm_num
  have hlo34_Ioo : ρLo (3 / 4) ∈ Ioo 0 (1 / 2) := by
    dsimp [ρLo]; rw [hq34, lowerCritRoot_def]
    have hrt_pos : 0 < Real.sqrt (1 - 4 * (7 / 52)) := Real.sqrt_pos.mpr (by norm_num)
    have hrt_lt : Real.sqrt (1 - 4 * (7 / 52)) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hhi34_Ioo : ρHi (3 / 4) ∈ Ioo (1 / 2) 1 := by
    dsimp [ρHi]; exact ⟨by linarith [hlo34_Ioo.2], by linarith [hlo34_Ioo.1]⟩
  exact ⟨hk, hg34_pos, ρHi, ρLo, hode_hi, hhi34_Ioo,
    reducedflow_rho_deriv_pos_of_pos_of_gt_half hode_hi h34_Icc hg34_pos hhi34_Ioo,
    hode_lo, hlo34_Ioo,
    reducedflow_rho_deriv_neg_of_pos_of_lt_half hode_lo h34_Icc hg34_pos hlo34_Ioo⟩

/-- **Lemma 1 (10a)**: Orbits starting at `\xi = 0` with `\rho_0 \in (\rho_c^0, 1 - \rho_c^0)` have
`H(0, \rho_0) > k(x^\ast)/4 \ge H(x^\ast, \rho)` for all `\rho`, so no Hamiltonian-conserving
reduced trajectory can cross `\xi = x^\ast` or reach `\xi = 1`. -/
theorem reducedflow_inner_blocked_left {k : ℝ → ℝ} {xStar ρ₀ : ℝ}
    (hk : IsBottleneck k xStar)
    (hρ₀ : ρ₀ ∈ Ioo (canardEntryRho k xStar) (1 - canardEntryRho k xStar)) :
    k xStar / 4 < reducedHamiltonian k (0, ρ₀) ∧
      ∀ ρ : ℝ, reducedHamiltonian k (xStar, ρ) < reducedHamiltonian k (0, ρ₀) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hk0_pos : 0 < k 0 := hk.pos h0
  have hq : canardEntryRho k xStar * (1 - canardEntryRho k xStar) < ρ₀ * (1 - ρ₀) := by
    have hfac : ρ₀ * (1 - ρ₀) - canardEntryRho k xStar * (1 - canardEntryRho k xStar) =
        (ρ₀ - canardEntryRho k xStar) * ((1 - canardEntryRho k xStar) - ρ₀) := by ring
    have hpos : 0 < (ρ₀ - canardEntryRho k xStar) * ((1 - canardEntryRho k xStar) - ρ₀) :=
      mul_pos (sub_pos.mpr hρ₀.1) (sub_pos.mpr hρ₀.2)
    linarith
  have hgt : k xStar / 4 < reducedHamiltonian k (0, ρ₀) := by
    rw [reducedHamiltonian_apply]
    calc k xStar / 4 = k 0 * (k xStar / (4 * k 0)) := by field_simp [hk0_pos.ne']
      _ = k 0 * (canardEntryRho k xStar * (1 - canardEntryRho k xStar)) := by
          rw [canardEntryRho_mul_one_sub hk]
      _ < k 0 * (ρ₀ * (1 - ρ₀)) := mul_lt_mul_of_pos_left hq hk0_pos
  exact ⟨hgt, fun ρ ↦ (reducedHamiltonian_le_quarter (hk.pos hk.mem_Icc).le ρ).trans_lt hgt⟩

/-- **Lemma 1 (10b)**: Orbits reaching `\xi = 1` with `\rho_1 \in (1 - \rho_c^1, \rho_c^1)` have
`H(1, \rho_1) > k(x^\ast)/4 \ge H(x^\ast, \rho)`, so they cannot cross `\xi = x^\ast` backward. -/
theorem reducedflow_inner_blocked_right {k : ℝ → ℝ} {xStar ρ₁ : ℝ}
    (hk : IsBottleneck k xStar)
    (hρ₁ : ρ₁ ∈ Ioo (1 - canardExitRho k xStar) (canardExitRho k xStar)) :
    k xStar / 4 < reducedHamiltonian k (1, ρ₁) ∧
      ∀ ρ : ℝ, reducedHamiltonian k (xStar, ρ) < reducedHamiltonian k (1, ρ₁) := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hk1_pos : 0 < k 1 := hk.pos h1
  have hq : canardExitRho k xStar * (1 - canardExitRho k xStar) < ρ₁ * (1 - ρ₁) := by
    have hfac : ρ₁ * (1 - ρ₁) - canardExitRho k xStar * (1 - canardExitRho k xStar) =
        (ρ₁ - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - ρ₁) := by ring
    have hpos : 0 < (ρ₁ - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - ρ₁) :=
      mul_pos (sub_pos.mpr hρ₁.1) (sub_pos.mpr hρ₁.2)
    linarith
  have hgt : k xStar / 4 < reducedHamiltonian k (1, ρ₁) := by
    rw [reducedHamiltonian_apply]
    calc k xStar / 4 = k 1 * (k xStar / (4 * k 1)) := by field_simp [hk1_pos.ne']
      _ = k 1 * (canardExitRho k xStar * (1 - canardExitRho k xStar)) := by
          rw [canardExitRho_mul_one_sub hk]
      _ < k 1 * (ρ₁ * (1 - ρ₁)) := mul_lt_mul_of_pos_left hq hk1_pos
  exact ⟨hgt, fun ρ ↦ (reducedHamiltonian_le_quarter (hk.pos hk.mem_Icc).le ρ).trans_lt hgt⟩

/-- **Lemma 1 (10)**: No global `IsReducedODESol k 0 1 ρ` can start in `(\rho_c^0, 1 - \rho_c^0)`
at `\xi = 0` or end in `(1 - \rho_c^1, \rho_c^1)` at `\xi = 1` (nor cross `\xi = x^\ast`). -/
theorem not_isReducedODESol_inner_blocked {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar)
    {ρ : ℝ → ℝ} (hρ : IsReducedODESol k 0 1 ρ) :
    ρ 0 ∉ Ioo (canardEntryRho k xStar) (1 - canardEntryRho k xStar) ∧
      ρ 1 ∉ Ioo (1 - canardExitRho k xStar) (canardExitRho k xStar) := by
  have hH_const := reducedHamiltonian_const_on zero_lt_one Subset.rfl
    (hk.contDiffOn.of_le (by norm_num)) (fun t ht ↦ hk.pos ht) hρ
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hlt := (reducedflow_inner_blocked_left hk h0).2 (ρ xStar)
    have heq := hH_const xStar hk.mem_Icc 0 (left_mem_Icc.mpr zero_le_one)
    linarith
  · have hlt := (reducedflow_inner_blocked_right hk h1).2 (ρ xStar)
    have heq := hH_const xStar hk.mem_Icc 1 (right_mem_Icc.mpr zero_le_one)
    linarith

/-- **Lemma 1 (11a)**: Any zero `\xi_0` of `g` corresponds to an equilibrium `(\xi_0, 1/2)` of
`desingReducedVectorField k` whose Jacobian determinant is `-g'(\xi_0)/2` (folded saddle for
`g'(\xi_0) > 0`, folded center for `g'(\xi_0) < 0`). -/
theorem reducedflow_extra_isolated_zero {k : ℝ → ℝ} {ξ₀ : ℝ}
    (hg : bottleneckLogDeriv k ξ₀ = 0) :
    desingReducedVectorField k (ξ₀, 1 / 2) = (0, 0) ∧
      (desingJacobianAtFold k ξ₀).det = -deriv (bottleneckLogDeriv k) ξ₀ / 2 ∧
      (0 < deriv (bottleneckLogDeriv k) ξ₀ → (desingJacobianAtFold k ξ₀).det < 0) ∧
      (deriv (bottleneckLogDeriv k) ξ₀ < 0 → 0 < (desingJacobianAtFold k ξ₀).det) := by
  have heq : desingReducedVectorField k (ξ₀, 1 / 2) = (0, 0) := by
    rw [desingReducedVectorField_foldLine, hg]; norm_num
  have hdet : (desingJacobianAtFold k ξ₀).det = -deriv (bottleneckLogDeriv k) ξ₀ / 2 := by
    simp [Matrix.det_fin_two, desingJacobianAtFold]; ring
  exact ⟨heq, hdet, fun hpos ↦ by linarith, fun hneg ↦ by linarith⟩

/-- **Lemma 1 (11b)**: If `g` vanishes identically on `[\xi_1, \xi_2] \subseteq [0, 1]`, then
`[\xi_1, \xi_2] \times \{1/2\}` is a line of equilibria of `desingReducedVectorField k` and
every constant `\rho` solves `IsReducedODESol k \xi_1 \xi_2 (fun _ ↦ \rho)`. -/
theorem reducedflow_extra_interval_zeros {k : ℝ → ℝ} {ξ₁ ξ₂ : ℝ} (hab : ξ₁ < ξ₂)
    (hg : ∀ ξ ∈ Icc ξ₁ ξ₂, bottleneckLogDeriv k ξ = 0) (ρ : ℝ) :
    (∀ ξ ∈ Icc ξ₁ ξ₂, desingReducedVectorField k (ξ, 1 / 2) = (0, 0)) ∧
      IsReducedODESol k ξ₁ ξ₂ (fun _ ↦ ρ) := by
  refine ⟨fun ξ hξ ↦ ?_, contDiffOn_const, fun x hx ↦ ?_⟩
  · rw [desingReducedVectorField_foldLine, hg ξ hξ]; norm_num
  · rw [hg x hx, neg_zero, zero_mul]
    have hd : derivWithin (fun _ : ℝ ↦ ρ) (Icc ξ₁ ξ₂) x = 0 :=
      (hasDerivWithinAt_const x (Icc ξ₁ ξ₂) ρ).derivWithin
        ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt hx)
    rw [hd, mul_zero]

/-- **Remark 3**: Open trap region `\mathcal{N}` in `(0, 1) \times \mathbb{R}`
bounded between `\rho_c^-(\xi)` and `\rho_c^+(\xi)`. -/
def canardTrapRegion (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 ∈ Ioo 0 1 ∧ canardLowerBranch k xStar p.1 < p.2 ∧ p.2 < canardUpperBranch k xStar p.1 }

theorem canardTrapRegion_def (k : ℝ → ℝ) (xStar : ℝ) :
    canardTrapRegion k xStar =
      { p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧
        canardLowerBranch k xStar p.1 < p.2 ∧ p.2 < canardUpperBranch k xStar p.1 } := rfl

@[simp, grind =] theorem mem_canardTrapRegion_iff {k : ℝ → ℝ} {xStar : ℝ} {p : ℝ × ℝ} :
    p ∈ canardTrapRegion k xStar ↔
      p.1 ∈ Ioo 0 1 ∧ canardLowerBranch k xStar p.1 < p.2 ∧
        p.2 < canardUpperBranch k xStar p.1 := Iff.rfl

/-- Hamiltonian characterization of `\mathcal{N}`: for `\xi \in (0, 1)`, `(\xi, \rho) \in
\mathcal{N}`
iff `H(\xi, \rho) > k(x^\ast)/4`. -/
theorem mem_canardTrapRegion_iff_hamiltonian {k : ℝ → ℝ} {xStar : ℝ}
    (hk : IsBottleneck k xStar) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo 0 1) :
    p ∈ canardTrapRegion k xStar ↔ k xStar / 4 < reducedHamiltonian k p := by
  have hk_pos : 0 < k p.1 := hk.pos (Ioo_subset_Icc_self hp)
  have hk_le : k xStar ≤ k p.1 := hk.le (Ioo_subset_Icc_self hp)
  have hsq : Real.sqrt (1 - k xStar / k p.1) ^ 2 = 1 - k xStar / k p.1 :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hk_pos).mpr hk_le))
  have hfac : p.2 * (1 - p.2) - k xStar / (4 * k p.1) =
      (p.2 - canardLowerBranch k xStar p.1) * (canardUpperBranch k xStar p.1 - p.2) := by
    rw [canardLowerBranch_def, canardUpperBranch_def]
    calc p.2 * (1 - p.2) - k xStar / (4 * k p.1)
      _ = ((1 - k xStar / k p.1) - (2 * p.2 - 1) ^ 2) / 4 := by
          field_simp [hk_pos.ne']; ring
      _ = (Real.sqrt (1 - k xStar / k p.1) ^ 2 - (2 * p.2 - 1) ^ 2) / 4 := by rw [hsq]
      _ = (p.2 - (1 - Real.sqrt (1 - k xStar / k p.1)) / 2) *
            ((1 + Real.sqrt (1 - k xStar / k p.1)) / 2 - p.2) := by ring
  rw [mem_canardTrapRegion_iff, reducedHamiltonian_def]
  refine ⟨fun ⟨_, hlo, hhi⟩ ↦ ?_, fun hgt ↦ ⟨hp, ?_, ?_⟩⟩
  · have hpos : 0 < p.2 * (1 - p.2) - k xStar / (4 * k p.1) := by
      rw [hfac]; exact mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi)
    have hmul := mul_lt_mul_of_pos_left hpos hk_pos
    have hrhs : k p.1 * (k xStar / (4 * k p.1)) = k xStar / 4 := by field_simp [hk_pos.ne']
    linarith
  · have hpos : 0 < (p.2 - canardLowerBranch k xStar p.1) *
        (canardUpperBranch k xStar p.1 - p.2) := by
      rw [← hfac, sub_pos]
      have hdiv := div_lt_div_of_pos_right hgt hk_pos
      have hlhs : k p.1 * (p.2 * (1 - p.2)) / k p.1 = p.2 * (1 - p.2) :=
        mul_div_cancel_left₀ _ hk_pos.ne'
      have hrhs : (k xStar / 4) / k p.1 = k xStar / (4 * k p.1) := by ring
      linarith
    have hsum : canardLowerBranch k xStar p.1 ≤ canardUpperBranch k xStar p.1 := by
      rw [canardLowerBranch_def, canardUpperBranch_def]
      linarith [Real.sqrt_nonneg (1 - k xStar / k p.1)]
    nlinarith
  · have hpos : 0 < (p.2 - canardLowerBranch k xStar p.1) *
        (canardUpperBranch k xStar p.1 - p.2) := by
      rw [← hfac, sub_pos]
      have hdiv := div_lt_div_of_pos_right hgt hk_pos
      have hlhs : k p.1 * (p.2 * (1 - p.2)) / k p.1 = p.2 * (1 - p.2) :=
        mul_div_cancel_left₀ _ hk_pos.ne'
      have hrhs : (k xStar / 4) / k p.1 = k xStar / (4 * k p.1) := by ring
      linarith
    have hsum : canardLowerBranch k xStar p.1 ≤ canardUpperBranch k xStar p.1 := by
      rw [canardLowerBranch_def, canardUpperBranch_def]
      linarith [Real.sqrt_nonneg (1 - k xStar / k p.1)]
    nlinarith

/-- **Remark 3**: Every auxiliary fold point `(\xi_0, 1/2)` with `\xi_0 \in (0, 1) \setminus
\{x^\ast\}`
lies strictly inside `\mathcal{N}`, while `\mathcal{N}` does not intersect `\xi = x^\ast`. -/
theorem extra_fold_zero_mem_canardTrapRegion {k : ℝ → ℝ} {xStar ξ₀ : ℝ}
    (hk : IsBottleneck k xStar) (hξ₀ : ξ₀ ∈ Ioo 0 1) (hne : ξ₀ ≠ xStar) :
    (ξ₀, 1 / 2) ∈ canardTrapRegion k xStar := by
  rw [mem_canardTrapRegion_iff_hamiltonian hk hξ₀, reducedHamiltonian_apply]
  have hlt := hk.lt_of_ne (Ioo_subset_Icc_self hξ₀) hne
  linarith

theorem not_mem_canardTrapRegion_at_xStar {k : ℝ → ℝ} {xStar : ℝ}
    (hk : IsBottleneck k xStar) (ρ : ℝ) :
    (xStar, ρ) ∉ canardTrapRegion k xStar := by
  rw [mem_canardTrapRegion_iff_hamiltonian hk hk.mem_Ioo]
  exact not_lt.mpr (reducedHamiltonian_le_quarter (hk.pos hk.mem_Icc).le ρ)

/-! ## 5. Section 3 Supergaussian Bottleneck Profile -/

/-- Supergaussian bottleneck width profile
`k(\xi) = w_e - (w_e - w_m) \exp(-|(\xi - \xi_0)/d|^6)` from Section 3. -/
noncomputable def supergaussianBottleneck (wE wM d ξ₀ ξ : ℝ) : ℝ :=
  wE - (wE - wM) * Real.exp (-(((ξ - ξ₀) / d) ^ 6))

theorem supergaussianBottleneck_def (wE wM d ξ₀ ξ : ℝ) :
    supergaussianBottleneck wE wM d ξ₀ ξ =
      wE - (wE - wM) * Real.exp (-(((ξ - ξ₀) / d) ^ 6)) := rfl

@[simp, grind =] theorem supergaussianBottleneck_center (wE wM d ξ₀ : ℝ) :
    supergaussianBottleneck wE wM d ξ₀ ξ₀ = wM := by
  rw [supergaussianBottleneck_def]; simp

/-- The Section 3 supergaussian profile `k(\xi) = w_e - (w_e - w_m) \exp(-((\xi - \xi_0)/d)^6)`
is `C^2([0, 1])`, strictly positive, and attains a unique strict global minimum at `\xi_0` with
`k'(\xi_0) = 0` and degenerate second derivative `k''(\xi_0) = 0` (so it does not satisfy the
quadratic nondegeneracy condition `k''(\xi_0) > 0` of `IsBottleneck`). -/
theorem supergaussianBottleneck_properties {wE wM d ξ₀ : ℝ}
    (hwM : 0 < wM) (hwE : wM < wE) (hd : 0 < d) :
    ContDiffOn ℝ 2 (supergaussianBottleneck wE wM d ξ₀) (Icc 0 1) ∧
      (∀ ξ ∈ Icc 0 1, 0 < supergaussianBottleneck wE wM d ξ₀ ξ) ∧
      (∀ ξ ∈ Icc 0 1, ξ ≠ ξ₀ →
        supergaussianBottleneck wE wM d ξ₀ ξ₀ < supergaussianBottleneck wE wM d ξ₀ ξ) ∧
      deriv (supergaussianBottleneck wE wM d ξ₀) ξ₀ = 0 ∧
      deriv (deriv (supergaussianBottleneck wE wM d ξ₀)) ξ₀ = 0 := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hgap : 0 < wE - wM := sub_pos.mpr hwE
  have hcd : ContDiffOn ℝ 2 (supergaussianBottleneck wE wM d ξ₀) (Icc 0 1) := by
    have hlin : ContDiff ℝ 2 (fun ξ : ℝ ↦ (ξ - ξ₀) / d) :=
      (contDiff_id.sub contDiff_const).div_const d
    exact (contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_exp.comp (hlin.pow 6).neg))).contDiffOn
  have hd1 : ∀ ξ : ℝ, HasDerivAt (supergaussianBottleneck wE wM d ξ₀)
      (6 * (wE - wM) / d * ((ξ - ξ₀) / d) ^ 5 * Real.exp (-(((ξ - ξ₀) / d) ^ 6))) ξ := by
    intro ξ
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - ξ₀) / d) (1 / d) ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const ξ₀).div_const d
    have hpow : HasDerivAt (fun x : ℝ ↦ ((x - ξ₀) / d) ^ 6)
        (6 * ((ξ - ξ₀) / d) ^ 5 * (1 / d)) ξ :=
      hlin.pow 6
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(((x - ξ₀) / d) ^ 6)))
        (Real.exp (-(((ξ - ξ₀) / d) ^ 6)) * -(6 * ((ξ - ξ₀) / d) ^ 5 * (1 / d))) ξ :=
      hpow.neg.exp
    exact ((hasDerivAt_const ξ wE).sub (hexp.const_mul (wE - wM))).congr_deriv (by ring)
  have hderiv_eq : deriv (supergaussianBottleneck wE wM d ξ₀) =
      fun ξ ↦ 6 * (wE - wM) / d * ((ξ - ξ₀) / d) ^ 5 * Real.exp (-(((ξ - ξ₀) / d) ^ 6)) :=
    funext fun ξ ↦ (hd1 ξ).deriv
  have hd2 : HasDerivAt (deriv (supergaussianBottleneck wE wM d ξ₀)) 0 ξ₀ := by
    rw [hderiv_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - ξ₀) / d) (1 / d) ξ₀ := by
      simpa using ((hasDerivAt_id ξ₀).sub_const ξ₀).div_const d
    have hpow : HasDerivAt (fun x : ℝ ↦ ((x - ξ₀) / d) ^ 5)
        (5 * ((ξ₀ - ξ₀) / d) ^ 4 * (1 / d)) ξ₀ :=
      hlin.pow 5
    have hexp_d : DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (-(((x - ξ₀) / d) ^ 6))) ξ₀ := by
      fun_prop
    have hprod := (hpow.const_mul (6 * (wE - wM) / d)).mul hexp_d.hasDerivAt
    refine hprod.congr_deriv ?_; simp
  refine ⟨hcd, ?_, ?_, by rw [(hd1 ξ₀).deriv]; simp, hd2.deriv⟩
  · intro ξ _
    rw [supergaussianBottleneck_def]
    have hexp_le : Real.exp (-(((ξ - ξ₀) / d) ^ 6)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      have heven : ((ξ - ξ₀) / d) ^ 6 = (((ξ - ξ₀) / d) ^ 3) ^ 2 := by ring
      rw [heven]; exact sq_nonneg _
    nlinarith
  · intro ξ _ hne
    rw [supergaussianBottleneck_center, supergaussianBottleneck_def]
    have hpow_pos : 0 < ((ξ - ξ₀) / d) ^ 6 := by
      have heven : ((ξ - ξ₀) / d) ^ 6 = (((ξ - ξ₀) / d) ^ 3) ^ 2 := by ring
      rw [heven]
      exact sq_pos_of_ne_zero (pow_ne_zero 3 (div_ne_zero (sub_ne_zero.mpr hne) hd_ne))
    have hexp_lt : Real.exp (-(((ξ - ξ₀) / d) ^ 6)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpow_pos)
    nlinarith

theorem not_isBottleneck_supergaussianBottleneck {wE wM d ξ₀ : ℝ}
    (hwM : 0 < wM) (hwE : wM < wE) (hd : 0 < d) :
    ¬ IsBottleneck (supergaussianBottleneck wE wM d ξ₀) ξ₀ := by
  intro h
  have hd2 := (supergaussianBottleneck_properties (ξ₀ := ξ₀) hwM hwE hd).2.2.2.2
  linarith [h.deriv2_pos]

end Papers.arxiv_2211_16652
