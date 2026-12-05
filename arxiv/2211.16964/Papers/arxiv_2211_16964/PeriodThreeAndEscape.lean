module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinícius S. Borges, Marcio Eisencraft, "A
   filtered H\'enon map", arXiv:2211.16964, https://arxiv.org/abs/2211.16964, DOI:
   https://doi.org/10.1016/j.chaos.2022.112865. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16964.JacobianAndStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Period-Three Attractors, Escape to Infinity, and Bisector Stability Contrast

Formalization of Section 3.2 (`lines 220–237`, `\label{fig:Henonbifu1}` and
`\label{fig:Henonorbit1}`) and the divergence/stability contrast along the bisector
`c₀ + c₁ = 0` of Vinícius S. Borges and Marcio Eisencraft, *A filtered Hénon map*
(`CSF-Vinicius-Marcio-Final.tex`, `arXiv:2211.16964`):

1. **Three-step chain rule**: `step3Jac` and `hasFDerivAt_iterate_three_filteredHenonMap`, built
   from `filteredHenonJacobian` and `hasFDerivAt_filteredHenonMap`.
2. **Newton-preconditioned Banach contraction criterion**: `newtonPeriod3Map`,
   `newtonPeriod3Map_fixedPoint_iff`, `hasFDerivAt_newtonPeriod3Map`,
   `existsUnique_periodThree_of_ball`, and `minimalPeriod_three_of_ne`.
3. **Computer-assisted rigorous period-three attractors**:
   `exists_stable_periodThree_05_0708` (`(c₀, c₁) = (1 / 2, 708 / 1000)`) and
   `exists_stable_periodThree_05_0707` (`(c₀, c₁) = (1 / 2, 707 / 1000)`), establishing unique
   exponentially stable period-three orbits in `10⁻⁴`-balls around explicit rational centers via
   interval bounds and the Schur–Cohn criterion.
4. **Escape to infinity and bisector stability contrast**:
   `filteredHenonMap_escape_two_steps`, `tendsto_norm_iterate_atTop_of_escape`,
   `tendsto_norm_iterate_atTop_threeHalves`, and `bisector_always_locally_stable_paper`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_16964`:

* `step3Jac`, `step3Jac_def`, `hasFDerivAt_iterate_three_filteredHenonMap`.
* `newtonPeriod3Map`, `newtonPeriod3Map_def`, `newtonPeriod3Map_fixedPoint_iff`,
  `hasFDerivAt_newtonPeriod3Map`, `existsUnique_periodThree_of_ball`, `minimalPeriod_three_of_ne`.
* `exists_stable_periodThree_05_0708`, `exists_stable_periodThree_05_0707`.
* `filteredHenonMap_escape_two_steps`, `tendsto_norm_iterate_atTop_of_escape`,
  `tendsto_norm_iterate_atTop_threeHalves`, `bisector_always_locally_stable_paper`.

## Source correspondence

* `CSF-Vinicius-Marcio-Final.tex`, Section 3.2
  (`lines 220–237`):
  - Divergence for large positive `(c₀, c₁)` versus stability along `c₀ + c₁ = 0` (`line 220`):
    `filteredHenonMap_escape_two_steps`,
    `tendsto_norm_iterate_atTop_of_escape`, `tendsto_norm_iterate_atTop_threeHalves`,
    `bisector_always_locally_stable_paper`.
  - Coexisting / emerging stable period-three attractors at `(c₀, c₁) = (0.5, 0.708)` and
    `(0.5, 0.707)` (`lines 226–237`):
    `exists_stable_periodThree_05_0708`, `exists_stable_periodThree_05_0707`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_16964

open Filter
open scoped NNReal Topology

/-! ### 1. Three-Step Chain Rule -/

section ThreeStepChainRule

/-- Three-step chain-rule Jacobian matrix of `(filteredHenonMap α β c₀ c₁)^[3]` at `x`. -/
def step3Jac (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let F := filteredHenonMap α β c₀ c₁
  filteredHenonJacobian β c₀ c₁ (F (F x)) *
    filteredHenonJacobian β c₀ c₁ (F x) *
    filteredHenonJacobian β c₀ c₁ x

/-- Definitional unfolding of `step3Jac`. -/
lemma step3Jac_def (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    step3Jac α β c₀ c₁ x =
      filteredHenonJacobian β c₀ c₁
        (filteredHenonMap α β c₀ c₁ (filteredHenonMap α β c₀ c₁ x)) *
      filteredHenonJacobian β c₀ c₁ (filteredHenonMap α β c₀ c₁ x) *
      filteredHenonJacobian β c₀ c₁ x := rfl

/-- Three-step chain rule for `(filteredHenonMap α β c₀ c₁)^[3]`. -/
theorem hasFDerivAt_iterate_three_filteredHenonMap (α β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ((filteredHenonMap α β c₀ c₁)^[3])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (step3Jac α β c₀ c₁ x)) x := by
  let F := filteredHenonMap α β c₀ c₁
  have h0 := hasFDerivAt_filteredHenonMap α β c₀ c₁ x
  have h1 := hasFDerivAt_filteredHenonMap α β c₀ c₁ (F x)
  have h2 := hasFDerivAt_filteredHenonMap α β c₀ c₁ (F (F x))
  have h210 : HasFDerivAt (F ∘ fun y ↦ F (F y))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonJacobian β c₀ c₁ (F (F x)))).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonJacobian β c₀ c₁ (F x))).comp
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonJacobian β c₀ c₁ x)))) x :=
    h2.comp x (h1.comp x h0)
  have heq : (F ∘ fun y ↦ F (F y)) = F^[3] := rfl
  rw [heq] at h210
  refine h210.congr_fderiv ?_
  rw [step3Jac_def, map_mul, map_mul]
  rfl

end ThreeStepChainRule

/-! ### 2. Newton-Preconditioned Contraction Criterion for Period-3 Orbits -/

section NewtonContraction

/-- Preconditioned Newton-type map `x ↦ x - A (F^[3] x - x)` for `F = filteredHenonMap α β c₀ c₁`.
Preconditioning `x ↦ x - F^[3] x` by `A` corresponds to evaluating `newtonPeriod3Map` at `-A`. -/
noncomputable def newtonPeriod3Map (α β c₀ c₁ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x - (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ((filteredHenonMap α β c₀ c₁)^[3] x - x)

/-- Definitional unfolding of `newtonPeriod3Map`. -/
lemma newtonPeriod3Map_def (α β c₀ c₁ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    newtonPeriod3Map α β c₀ c₁ A x =
      x - (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        ((filteredHenonMap α β c₀ c₁)^[3] x - x) := rfl

/-- When `A.det ≠ 0`, fixed points of `newtonPeriod3Map α β c₀ c₁ A` are precisely fixed points
of `(filteredHenonMap α β c₀ c₁)^[3]`. -/
theorem newtonPeriod3Map_fixedPoint_iff (α β c₀ c₁ : ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    newtonPeriod3Map α β c₀ c₁ A x = x ↔ (filteredHenonMap α β c₀ c₁)^[3] x = x := by
  rw [newtonPeriod3Map_def, sub_eq_self]
  constructor
  · intro h
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
    have h0 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) h
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) ((filteredHenonMap α β c₀ c₁)^[3] x - x)) =
        (filteredHenonMap α β c₀ c₁)^[3] x - x := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) A) _ = _
      rw [← map_mul, hinv, map_one]; rfl
    rw [h1, map_zero, sub_eq_zero] at h0
    exact h0
  · intro h; rw [h, sub_self, map_zero]

/-- Fréchet derivative of `newtonPeriod3Map α β c₀ c₁ A` at `x`. -/
theorem hasFDerivAt_newtonPeriod3Map (α β c₀ c₁ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (newtonPeriod3Map α β c₀ c₁ A)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - A * (step3Jac α β c₀ c₁ x - 1))) x := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) x
  have hsub := (hasFDerivAt_iterate_three_filteredHenonMap α β c₀ c₁ x).sub hid
  have htot : HasFDerivAt (newtonPeriod3Map α β c₀ c₁ A)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (step3Jac α β c₀ c₁ x) -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
    hid.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.comp x hsub)
  refine htot.congr_fderiv ?_
  rw [map_sub, map_mul, map_sub, map_one]
  rfl

/-- **Newton-preconditioned Banach contraction criterion**: if `A.det ≠ 0` and on the closed ball
`Metric.closedBall p₀ r` (`r > 0`) the preconditioned Jacobian satisfies
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - A * (1 - step3Jac α β c₀ c₁ x))‖ ≤ κ` (`κ < 1`) with
initial residual `‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (F^[3] p₀ - p₀)‖ ≤ (1 - κ) * r`, then
`F^[3]` has a unique fixed point in `Metric.closedBall p₀ r`. -/
theorem existsUnique_periodThree_of_ball (α β c₀ c₁ : ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (p₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    {κ : ℝ≥0} (hκ : κ < 1)
    (hderiv : ∀ x ∈ Metric.closedBall p₀ r,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (1 - A * (1 - step3Jac α β c₀ c₁ x))‖ ≤ (κ : ℝ))
    (hres : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A
        ((filteredHenonMap α β c₀ c₁)^[3] p₀ - p₀)‖ ≤ (1 - (κ : ℝ)) * r) :
    ∃! pstar ∈ Metric.closedBall p₀ r, (filteredHenonMap α β c₀ c₁)^[3] pstar = pstar := by
  let G := newtonPeriod3Map α β c₀ c₁ (-A)
  let G' : EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - A * (1 - step3Jac α β c₀ c₁ x))
  have hG_fd : ∀ x ∈ Metric.closedBall p₀ r, HasFDerivWithinAt G (G' x)
      (Metric.closedBall p₀ r) x := fun x _ ↦ by
    have hfd := hasFDerivAt_newtonPeriod3Map α β c₀ c₁ (-A) x
    rw [show 1 - (-A) * (step3Jac α β c₀ c₁ x - 1) =
      1 - A * (1 - step3Jac α β c₀ c₁ x) by noncomm_ring] at hfd
    exact hfd.hasFDerivWithinAt
  have hLip_bound : ∀ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ Metric.closedBall p₀ r → y ∈ Metric.closedBall p₀ r →
      ‖G y - G x‖ ≤ (κ : ℝ) * ‖y - x‖ := fun x y hx hy ↦
    (convex_closedBall p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le hG_fd hderiv hx hy
  have hMaps : Set.MapsTo G (Metric.closedBall p₀ r) (Metric.closedBall p₀ r) := by
    intro x hx
    have hGp₀ : G p₀ - p₀ =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A ((filteredHenonMap α β c₀ c₁)^[3] p₀ - p₀) := by
      simp only [G, newtonPeriod3Map_def, map_neg, neg_apply, sub_neg_eq_add, add_sub_cancel_left]
    have hxp₀ : ‖x - p₀‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have h1 : ‖G x - G p₀‖ ≤ (κ : ℝ) * r :=
      (hLip_bound p₀ x (Metric.mem_closedBall_self hr.le) hx).trans
        (mul_le_mul_of_nonneg_left hxp₀ κ.coe_nonneg)
    have htri : ‖G x - p₀‖ ≤ ‖G x - G p₀‖ + ‖G p₀ - p₀‖ := by
      rw [show G x - p₀ = (G x - G p₀) + (G p₀ - p₀) by abel]
      exact norm_add_le _ _
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [hGp₀ ▸ hres]
  have hContract : ContractingWith κ (hMaps.restrict G _ _) := by
    refine ⟨hκ, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change dist (G x) (G y) ≤ (κ : ℝ) * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    exact hLip_bound y x hy hx
  have hAdet : (-A).det ≠ 0 := by rw [Matrix.det_neg, Fintype.card_fin]; simpa using hA
  obtain ⟨pstar, hpstar_mem, hpstar_fix, _⟩ :=
    hContract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps
      (Metric.mem_closedBall_self hr.le) (edist_ne_top p₀ (G p₀))
  have hpstar_p3 : (filteredHenonMap α β c₀ c₁)^[3] pstar = pstar :=
    (newtonPeriod3Map_fixedPoint_iff α β c₀ c₁ hAdet pstar).mp hpstar_fix
  refine ⟨pstar, ⟨hpstar_mem, hpstar_p3⟩, ?_⟩
  rintro q ⟨hq_mem, hq_p3⟩
  have hq_fix : G q = q := (newtonPeriod3Map_fixedPoint_iff α β c₀ c₁ hAdet q).mpr hq_p3
  have hdist : ‖q - pstar‖ ≤ (κ : ℝ) * ‖q - pstar‖ :=
    calc ‖q - pstar‖ = ‖G q - G pstar‖ := by rw [hq_fix, hpstar_fix.eq]
      _ ≤ (κ : ℝ) * ‖q - pstar‖ := hLip_bound pstar q hpstar_mem hq_mem
  have hzero : ‖q - pstar‖ = 0 := by nlinarith [norm_nonneg (q - pstar), show (κ : ℝ) < 1 from hκ]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- If `F^[3] p = p` and `F p ≠ p`, then `p` has minimal period `3` under `F`. -/
theorem minimalPeriod_three_of_ne {α : Type*} {F : α → α} {p : α}
    (hp3 : F^[3] p = p) (hp1 : F p ≠ p) : Function.minimalPeriod F p = 3 := by
  have hper : Function.IsPeriodicPt F 3 p := hp3
  have hpos : 0 < Function.minimalPeriod F p := hper.minimalPeriod_pos (by omega)
  have hle : Function.minimalPeriod F p ≤ 3 := hper.minimalPeriod_le (by omega)
  have hne1 : Function.minimalPeriod F p ≠ 1 := fun h1 ↦
    hp1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
  rcases hper.minimalPeriod_dvd with ⟨k, hk⟩
  interval_cases m : Function.minimalPeriod F p <;> omega

end NewtonContraction

/-! ### 3. Rigorous Period-Three Attractors at `(c₀, c₁) = (1/2, 708/1000)` and `(1/2, 707/1000)` -/

section PeriodThreeAttractors

private noncomputable def step3JacAt (c₁ p₀₀ p₀₁ p₁₀ p₂₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  filteredHenonJacobian (3 / 10) (1 / 2) c₁ (planeVec p₂₀ p₁₀) *
    filteredHenonJacobian (3 / 10) (1 / 2) c₁ (planeVec p₁₀ p₀₀) *
    filteredHenonJacobian (3 / 10) (1 / 2) c₁ (planeVec p₀₀ p₀₁)

private def precondAt (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a₀₀
    | 0, 1 => a₀₁
    | 1, 0 => a₁₀
    | 1, 1 => a₁₁

private lemma abs_sum_coeff_sub_le (c₁ : ℝ) (hc₁ : 0 ≤ c₁) (u v : EuclideanSpace ℝ (Fin 2)) :
    |(1 / 2 * u 0 + c₁ * u 1) - (1 / 2 * v 0 + c₁ * v 1)| ≤
      (1 / 2) * |u 0 - v 0| + c₁ * |u 1 - v 1| := by
  rw [show (1 / 2 * u 0 + c₁ * u 1) - (1 / 2 * v 0 + c₁ * v 1) =
      (1 / 2) * (u 0 - v 0) + c₁ * (u 1 - v 1) by ring]
  calc |(1 / 2) * (u 0 - v 0) + c₁ * (u 1 - v 1)|
      ≤ |(1 / 2) * (u 0 - v 0)| + |c₁ * (u 1 - v 1)| := abs_add_le _ _
    _ = (1 / 2) * |u 0 - v 0| + c₁ * |u 1 - v 1| := by
        rw [abs_mul (1 / 2 : ℝ), abs_mul c₁, abs_of_nonneg (by norm_num), abs_of_nonneg hc₁]

private lemma abs_filteredHenonMap_zero_sub_le {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    {u v : EuclideanSpace ℝ (Fin 2)} {δ₀ δ₁ S : ℝ}
    (hu0 : |u 0 - v 0| ≤ δ₀) (hu1 : |u 1 - v 1| ≤ δ₁)
    (hS : |1 / 2 * v 0 + c₁ * v 1| ≤ S) :
    |(filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ u) 0 -
        (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ v) 0| ≤
      (2 * S + ((1 / 2) * δ₀ + c₁ * δ₁)) * ((1 / 2) * δ₀ + c₁ * δ₁) + (3 / 10) * δ₁ := by
  let su : ℝ := 1 / 2 * u 0 + c₁ * u 1
  let sv : ℝ := 1 / 2 * v 0 + c₁ * v 1
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS
  have hδ0 : 0 ≤ δ₀ := (abs_nonneg _).trans hu0
  have hδ1 : 0 ≤ δ₁ := (abs_nonneg _).trans hu1
  have hds : |su - sv| ≤ (1 / 2) * δ₀ + c₁ * δ₁ :=
    (abs_sum_coeff_sub_le c₁ hc₁ u v).trans (by gcongr)
  have hsum : |su + sv| ≤ 2 * S + ((1 / 2) * δ₀ + c₁ * δ₁) := by
    rw [show su + sv = (su - sv) + 2 * sv by ring]
    calc |(su - sv) + 2 * sv| ≤ |su - sv| + 2 * |sv| := by
          simpa only [abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
            abs_add_le (su - sv) (2 * sv)
      _ ≤ 2 * S + ((1 / 2) * δ₀ + c₁ * δ₁) := by linarith
  have hdiff : (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ u) 0 -
      (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ v) 0 =
      -((su + sv) * (su - sv)) + (3 / 10) * (u 1 - v 1) := by
    rw [filteredHenonMap_zero, filteredHenonMap_zero, paperBeta_def]; dsimp [su, sv]; ring
  rw [hdiff]
  calc |-((su + sv) * (su - sv)) + (3 / 10) * (u 1 - v 1)|
      ≤ |su + sv| * |su - sv| + (3 / 10) * |u 1 - v 1| := by
        simpa only [abs_neg, abs_mul (su + sv), abs_mul (3 / 10 : ℝ),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)] using
          abs_add_le (-((su + sv) * (su - sv))) ((3 / 10) * (u 1 - v 1))
    _ ≤ (2 * S + ((1 / 2) * δ₀ + c₁ * δ₁)) * ((1 / 2) * δ₀ + c₁ * δ₁) + (3 / 10) * δ₁ := by
        gcongr

private lemma abs_filteredHenonJacobian_sub_le {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁_le : c₁ ≤ 3 / 4)
    {u v : EuclideanSpace ℝ (Fin 2)} {δs : ℝ}
    (hds : |1 / 2 * u 0 + c₁ * u 1 - (1 / 2 * v 0 + c₁ * v 1)| ≤ δs) (i j : Fin 2) :
    |(filteredHenonJacobian paperBeta (1 / 2) c₁ u -
        filteredHenonJacobian paperBeta (1 / 2) c₁ v) i j| ≤ (3 / 2) * δs := by
  have hδs : 0 ≤ δs := (abs_nonneg _).trans hds
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      filteredHenonJacobian_zero_zero, filteredHenonJacobian_zero_one,
      filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one]
  · rw [show -2 * (1 / 2) * (1 / 2 * u 0 + c₁ * u 1) -
        (-2 * (1 / 2) * (1 / 2 * v 0 + c₁ * v 1)) =
        -(1 / 2 * u 0 + c₁ * u 1 - (1 / 2 * v 0 + c₁ * v 1)) by ring, abs_neg]
    linarith
  · rw [show -2 * c₁ * (1 / 2 * u 0 + c₁ * u 1) + paperBeta -
        (-2 * c₁ * (1 / 2 * v 0 + c₁ * v 1) + paperBeta) =
        (-2 * c₁) * (1 / 2 * u 0 + c₁ * u 1 - (1 / 2 * v 0 + c₁ * v 1)) by ring,
      abs_mul (-2 * c₁), show |-2 * c₁| = 2 * c₁ by
        rw [abs_mul (-2 : ℝ) c₁, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg hc₁]]
    calc 2 * c₁ * |1 / 2 * u 0 + c₁ * u 1 - (1 / 2 * v 0 + c₁ * v 1)|
        ≤ 2 * (3 / 4) * δs := by gcongr
      _ = (3 / 2) * δs := by ring
  · rw [sub_self, abs_zero]; positivity
  · rw [sub_self, abs_zero]; positivity

private lemma abs_filteredHenonJacobian_entry_le {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁_le : c₁ ≤ 3 / 4)
    {u : EuclideanSpace ℝ (Fin 2)} {S : ℝ} (hS : |1 / 2 * u 0 + c₁ * u 1| ≤ S) (i j : Fin 2) :
    |filteredHenonJacobian paperBeta (1 / 2) c₁ u i j| ≤ max 1 ((3 / 2) * S + 3 / 10) := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, filteredHenonJacobian_zero_zero,
      filteredHenonJacobian_zero_one, filteredHenonJacobian_one_zero,
      filteredHenonJacobian_one_one]
  · rw [show -2 * (1 / 2) * (1 / 2 * u 0 + c₁ * u 1) = -(1 / 2 * u 0 + c₁ * u 1) by ring, abs_neg]
    exact hS.trans (le_trans (by linarith) (le_max_right 1 _))
  · rw [paperBeta_def]
    calc |-2 * c₁ * (1 / 2 * u 0 + c₁ * u 1) + 3 / 10|
        ≤ 2 * c₁ * |1 / 2 * u 0 + c₁ * u 1| + 3 / 10 := by
          simpa only [abs_mul (-2 * c₁), show |-2 * c₁| = 2 * c₁ by
              rw [abs_mul (-2 : ℝ) c₁, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg hc₁],
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)] using
            abs_add_le (-2 * c₁ * (1 / 2 * u 0 + c₁ * u 1)) (3 / 10)
      _ ≤ 2 * (3 / 4) * S + 3 / 10 := by gcongr
      _ ≤ max 1 ((3 / 2) * S + 3 / 10) := by linarith [le_max_right (1 : ℝ) ((3 / 2) * S + 3 / 10)]
  · norm_num
  · norm_num

private lemma abs_matrix_mul_entry_le {X Y : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hX : ∀ i j, |X i j| ≤ a) (hY : ∀ i j, |Y i j| ≤ b) (i j : Fin 2) :
    |(X * Y) i j| ≤ 2 * a * b := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  calc |X i 0 * Y 0 j + X i 1 * Y 1 j|
      ≤ |X i 0| * |Y 0 j| + |X i 1| * |Y 1 j| := by
        simpa only [abs_mul] using abs_add_le (X i 0 * Y 0 j) (X i 1 * Y 1 j)
    _ ≤ a * b + a * b := add_le_add
        (mul_le_mul (hX i 0) (hY 0 j) (abs_nonneg _) ha)
        (mul_le_mul (hX i 1) (hY 1 j) (abs_nonneg _) ha)
    _ = 2 * a * b := by ring

private lemma abs_matrix_mul3_entry_le {X Y Z : Matrix (Fin 2) (Fin 2) ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : ∀ i j, |X i j| ≤ a) (hY : ∀ i j, |Y i j| ≤ b) (hZ : ∀ i j, |Z i j| ≤ c)
    (i j : Fin 2) :
    |(X * Y * Z) i j| ≤ 4 * a * b * c :=
  (abs_matrix_mul_entry_le (mul_nonneg (mul_nonneg zero_le_two ha) hb)
    (abs_matrix_mul_entry_le ha hX hY) hZ i j).trans_eq (by ring)

private lemma opNorm_toEuclideanCLM_le_of_entry_abs_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ 2 * C := by
  refine (opNorm_toEuclideanCLM_le_frobenius M).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  have hsq : ∀ i j, M i j ^ 2 ≤ C ^ 2 := fun i j ↦ by
    simpa [sq_abs] using sq_le_sq' (by linarith [neg_abs_le (M i j), hM i j])
      (by linarith [le_abs_self (M i j), hM i j])
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1, show (2 * C) ^ 2 = 4 * C ^ 2 by ring]

private lemma abs_F_ball_step_le {c₁ r S : ℝ} (hc₁ : 0 ≤ c₁) (hc₁_le : c₁ ≤ 3 / 4)
    (hr : 0 ≤ r) (hr_le : r ≤ 1 / 10000) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu0 : |u 0 - v 0| ≤ r) (hu1 : |u 1 - v 1| ≤ r)
    (hS : |1 / 2 * v 0 + c₁ * v 1| ≤ S) :
    |(filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ u) 0 -
        (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ v) 0| ≤
      (2 * S + 1 / 10) * ((5 / 4) * r) + (3 / 10) * r := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS
  have hcoeff : 1 / 2 * r + c₁ * r ≤ (5 / 4) * r := by
    have : c₁ * r ≤ (3 / 4) * r := mul_le_mul_of_nonneg_right hc₁_le hr; linarith
  have hsum : 2 * S + (1 / 2 * r + c₁ * r) ≤ 2 * S + 1 / 10 := by linarith
  have hmul : (2 * S + (1 / 2 * r + c₁ * r)) * (1 / 2 * r + c₁ * r) ≤
      (2 * S + 1 / 10) * ((5 / 4) * r) := mul_le_mul hsum hcoeff (by positivity) (by positivity)
  exact (abs_filteredHenonMap_zero_sub_le hc₁ hu0 hu1 hS).trans (add_le_add hmul le_rfl)

private lemma step3Jac_sub_entry_abs_le {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁_le : c₁ ≤ 3 / 4)
    {p₀ x : EuclideanSpace ℝ (Fin 2)}
    (hs0 : |1 / 2 * p₀ 0 + c₁ * p₀ 1| ≤ 1 / 5)
    (hs1 : |1 / 2 * (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ p₀) 0 +
      c₁ * (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ p₀) 1| ≤ 2)
    (hs2 : |1 / 2 * (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁
        (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ p₀)) 0 +
      c₁ * (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁
        (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ p₀)) 1| ≤ 1 / 2)
    (hx : x ∈ Metric.closedBall p₀ (1 / 10000)) (i j : Fin 2) :
    |(step3Jac paperAlpha paperBeta (1 / 2) c₁ x -
        step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀) i j| ≤ 1 / 50 := by
  let F := filteredHenonMap paperAlpha paperBeta (1 / 2) c₁
  let r : ℝ := 1 / 10000
  have hnorm : ‖x - p₀‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx0 : |x 0 - p₀ 0| ≤ r := by
    simpa only [PiLp.sub_apply] using (abs_apply_le_norm (x - p₀) 0).trans hnorm
  have hx1 : |x 1 - p₀ 1| ≤ r := by
    simpa only [PiLp.sub_apply] using (abs_apply_le_norm (x - p₀) 1).trans hnorm
  have hsum_le : ∀ (u v : EuclideanSpace ℝ (Fin 2)) (δ₀ δ₁ : ℝ),
      |u 0 - v 0| ≤ δ₀ → |u 1 - v 1| ≤ δ₁ → 0 ≤ δ₁ →
      |1 / 2 * u 0 + c₁ * u 1 - (1 / 2 * v 0 + c₁ * v 1)| ≤ 1 / 2 * δ₀ + 3 / 4 * δ₁ :=
    fun u v δ₀ δ₁ h0 h1 hd1 ↦ (abs_sum_coeff_sub_le c₁ hc₁ u v).trans (by
      have hmul : c₁ * |u 1 - v 1| ≤ 3 / 4 * δ₁ :=
        mul_le_mul hc₁_le h1 (abs_nonneg _) (by norm_num)
      linarith)
  have hds0 : |1 / 2 * x 0 + c₁ * x 1 - (1 / 2 * p₀ 0 + c₁ * p₀ 1)| ≤ (5 / 4) * r :=
    (hsum_le x p₀ r r hx0 hx1 (by dsimp [r]; norm_num)).trans (by linarith)
  have hF0 : |(F x) 0 - (F p₀) 0| ≤ r :=
    (abs_F_ball_step_le hc₁ hc₁_le (by dsimp [r]; norm_num) (by dsimp [r]; norm_num)
      hx0 hx1 hs0).trans (by norm_num)
  have hF1 : |(F x) 1 - (F p₀) 1| ≤ r := by simpa only [F, filteredHenonMap_one] using hx0
  have hds1 : |1 / 2 * (F x) 0 + c₁ * (F x) 1 - (1 / 2 * (F p₀) 0 + c₁ * (F p₀) 1)| ≤
      (5 / 4) * r :=
    (hsum_le (F x) (F p₀) r r hF0 hF1 (by dsimp [r]; norm_num)).trans (by linarith)
  have hFF0 : |(F (F x)) 0 - (F (F p₀)) 0| ≤ 6 * r :=
    (abs_F_ball_step_le hc₁ hc₁_le (by dsimp [r]; norm_num) (by dsimp [r]; norm_num)
      hF0 hF1 hs1).trans (by norm_num)
  have hFF1 : |(F (F x)) 1 - (F (F p₀)) 1| ≤ r := by simpa only [F, filteredHenonMap_one] using hF0
  have hds2 : |1 / 2 * (F (F x)) 0 + c₁ * (F (F x)) 1 -
      (1 / 2 * (F (F p₀)) 0 + c₁ * (F (F p₀)) 1)| ≤ 4 * r :=
    (hsum_le (F (F x)) (F (F p₀)) (6 * r) r hFF0 hFF1 (by dsimp [r]; norm_num)).trans
      (by dsimp [r]; norm_num)
  let J₀ := filteredHenonJacobian paperBeta (1 / 2) c₁ x
  let J₁ := filteredHenonJacobian paperBeta (1 / 2) c₁ (F x)
  let J₂ := filteredHenonJacobian paperBeta (1 / 2) c₁ (F (F x))
  let K₀ := filteredHenonJacobian paperBeta (1 / 2) c₁ p₀
  let K₁ := filteredHenonJacobian paperBeta (1 / 2) c₁ (F p₀)
  let K₂ := filteredHenonJacobian paperBeta (1 / 2) c₁ (F (F p₀))
  have hJ₀_bd : ∀ a b, |J₀ a b| ≤ 1 := fun a b ↦ by
    have htri : |1 / 2 * x 0 + c₁ * x 1| ≤
        |1 / 2 * x 0 + c₁ * x 1 - (1 / 2 * p₀ 0 + c₁ * p₀ 1)| + |1 / 2 * p₀ 0 + c₁ * p₀ 1| := by
      simpa only [sub_zero] using abs_sub_le (1 / 2 * x 0 + c₁ * x 1) (1 / 2 * p₀ 0 + c₁ * p₀ 1) 0
    have hsx : |1 / 2 * x 0 + c₁ * x 1| ≤ 1 / 4 := by dsimp [r] at hds0; linarith
    exact (abs_filteredHenonJacobian_entry_le hc₁ hc₁_le hsx a b).trans (by norm_num)
  have hJ₁_bd : ∀ a b, |J₁ a b| ≤ 7 / 2 := fun a b ↦ by
    have htri : |1 / 2 * (F x) 0 + c₁ * (F x) 1| ≤
        |1 / 2 * (F x) 0 + c₁ * (F x) 1 - (1 / 2 * (F p₀) 0 + c₁ * (F p₀) 1)| +
          |1 / 2 * (F p₀) 0 + c₁ * (F p₀) 1| := by
      simpa only [sub_zero] using abs_sub_le (1 / 2 * (F x) 0 + c₁ * (F x) 1)
        (1 / 2 * (F p₀) 0 + c₁ * (F p₀) 1) 0
    have hsFx : |1 / 2 * (F x) 0 + c₁ * (F x) 1| ≤ 21 / 10 := by dsimp [r] at hds1; linarith
    exact (abs_filteredHenonJacobian_entry_le hc₁ hc₁_le hsFx a b).trans (by norm_num)
  have hK₁_bd : ∀ a b, |K₁ a b| ≤ 7 / 2 := fun a b ↦
    (abs_filteredHenonJacobian_entry_le hc₁ hc₁_le hs1 a b).trans (by norm_num)
  have hK₂_bd : ∀ a b, |K₂ a b| ≤ 6 / 5 := fun a b ↦
    (abs_filteredHenonJacobian_entry_le hc₁ hc₁_le hs2 a b).trans (by norm_num)
  have hdJ₀ : ∀ a b, |(J₀ - K₀) a b| ≤ 2 * r := fun a b ↦
    (abs_filteredHenonJacobian_sub_le hc₁ hc₁_le hds0 a b).trans (by dsimp [r]; linarith)
  have hdJ₁ : ∀ a b, |(J₁ - K₁) a b| ≤ 2 * r := fun a b ↦
    (abs_filteredHenonJacobian_sub_le hc₁ hc₁_le hds1 a b).trans (by dsimp [r]; linarith)
  have hdJ₂ : ∀ a b, |(J₂ - K₂) a b| ≤ 6 * r := fun a b ↦
    (abs_filteredHenonJacobian_sub_le hc₁ hc₁_le hds2 a b).trans (by dsimp [r]; linarith)
  rw [show step3Jac paperAlpha paperBeta (1 / 2) c₁ x -
      step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀ =
      (J₂ - K₂) * J₁ * J₀ + K₂ * (J₁ - K₁) * J₀ + K₂ * K₁ * (J₀ - K₀) by
    rw [step3Jac_def, step3Jac_def]; dsimp [J₀, J₁, J₂, K₀, K₁, K₂, F]; noncomm_ring]
  have ht1 := abs_matrix_mul3_entry_le (by dsimp [r]; positivity) (by norm_num)
    hdJ₂ hJ₁_bd hJ₀_bd i j
  have ht2 := abs_matrix_mul3_entry_le (by norm_num) (by dsimp [r]; positivity)
    hK₂_bd hdJ₁ hJ₀_bd i j
  have ht3 := abs_matrix_mul3_entry_le (by norm_num) (by norm_num) hK₂_bd hK₁_bd hdJ₀ i j
  have hadd3 : ∀ A B C : Matrix (Fin 2) (Fin 2) ℝ,
      |(A + B + C) i j| ≤ |A i j| + |B i j| + |C i j| := fun A B C ↦ by
    calc |(A + B + C) i j| ≤ |(A + B) i j| + |C i j| := by
          simpa only [Matrix.add_apply] using abs_add_le _ _
      _ ≤ _ := by gcongr; simpa only [Matrix.add_apply] using abs_add_le _ _
  exact (hadd3 _ _ _).trans ((add_le_add (add_le_add ht1 ht2) ht3).trans (by dsimp [r]; norm_num))

private lemma isDiscreteExpStable_of_step3Jac_bounds
    {c₁ : ℝ} {p₀ pstar : EuclideanSpace ℝ (Fin 2)}
    (hpstar_fix : (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁)^[3] pstar = pstar)
    (hdiff : ∀ i j, |(step3Jac paperAlpha paperBeta (1 / 2) c₁ pstar -
      step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀) i j| ≤ 1 / 50)
    (hJ_bd : ∀ i j, |step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀ i j| ≤ 2)
    (hsc1 : 1 / 4 < 1 - (step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀).trace +
      (step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀).det)
    (hsc2 : 1 / 4 < 1 + (step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀).trace +
      (step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀).det)
    (hdet : (step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀).det < 1 / 2) :
    IsDiscreteExpStable ((filteredHenonMap paperAlpha paperBeta (1 / 2) c₁)^[3]) pstar := by
  let M := step3Jac paperAlpha paperBeta (1 / 2) c₁ pstar
  let M₀ := step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀
  have hM_bd : ∀ i j, |M i j| ≤ 101 / 50 := fun i j ↦ by
    have htri : |M i j| ≤ |M i j - M₀ i j| + |M₀ i j| := by
      simpa only [sub_zero] using abs_sub_le (M i j) (M₀ i j) 0
    have hd : |M i j - M₀ i j| ≤ 1 / 50 := hdiff i j
    have hb : |M₀ i j| ≤ 2 := hJ_bd i j
    linarith
  have htr : |M.trace - M₀.trace| ≤ 1 / 25 := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two,
      show M 0 0 + M 1 1 - (M₀ 0 0 + M₀ 1 1) = (M 0 0 - M₀ 0 0) + (M 1 1 - M₀ 1 1) by ring]
    have h00 : |M 0 0 - M₀ 0 0| ≤ 1 / 50 := hdiff 0 0
    have h11 : |M 1 1 - M₀ 1 1| ≤ 1 / 50 := hdiff 1 1
    exact (abs_add_le _ _).trans (by linarith)
  have hdet_diff : |M.det - M₀.det| ≤ 1 / 5 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two,
      show (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M₀ 0 0 * M₀ 1 1 - M₀ 0 1 * M₀ 1 0) =
        ((M 0 0 - M₀ 0 0) * M 1 1 + M₀ 0 0 * (M 1 1 - M₀ 1 1)) -
        ((M 0 1 - M₀ 0 1) * M 1 0 + M₀ 0 1 * (M 1 0 - M₀ 1 0)) by ring]
    have hm (a b c d : ℝ) (ha : |a| ≤ 1 / 50) (hb : |b| ≤ 101 / 50)
        (hc : |c| ≤ 2) (hd : |d| ≤ 1 / 50) : |a * b + c * d| ≤ 1 / 10 :=
      calc |a * b + c * d| ≤ |a| * |b| + |c| * |d| := by
            simpa only [abs_mul] using abs_add_le (a * b) (c * d)
        _ ≤ (1 / 50) * (101 / 50) + 2 * (1 / 50) := by gcongr
        _ ≤ 1 / 10 := by norm_num
    have h1 : |(M 0 0 - M₀ 0 0) * M 1 1 + M₀ 0 0 * (M 1 1 - M₀ 1 1)| ≤ 1 / 10 :=
      hm _ _ _ _ (hdiff 0 0) (hM_bd 1 1) (hJ_bd 0 0) (hdiff 1 1)
    have h2 : |(M 0 1 - M₀ 0 1) * M 1 0 + M₀ 0 1 * (M 1 0 - M₀ 1 0)| ≤ 1 / 10 :=
      hm _ _ _ _ (hdiff 0 1) (hM_bd 1 0) (hJ_bd 0 1) (hdiff 1 0)
    exact (abs_sub _ _).trans (by linarith)
  have htr_le := abs_le.mp htr
  have hdet_le := abs_le.mp hdet_diff
  have hspec : matrixMaxEigModulus M < 1 := by
    rw [matrixMaxEigModulus_def, quadSpectralRadius_lt_one_iff]
    refine ⟨by linarith, by linarith, by linarith⟩
  exact isDiscreteExpStable_of_matrixMaxEigModulus_lt_one hpstar_fix
    (hasFDerivAt_iterate_three_filteredHenonMap paperAlpha paperBeta (1 / 2) c₁ pstar) hspec

private lemma exists_stable_periodThree_of_rat (c₁ p₀₀ p₀₁ p₁₀ p₂₀ a₀₀ a₀₁ a₁₀ a₁₁ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₁_le : c₁ ≤ 3 / 4)
    (hp1_eq : 7 / 5 - (1 / 2 * p₀₀ + c₁ * p₀₁) ^ 2 + 3 / 10 * p₀₁ = p₁₀)
    (hp2_eq : 7 / 5 - (1 / 2 * p₁₀ + c₁ * p₀₀) ^ 2 + 3 / 10 * p₀₀ = p₂₀)
    (hAdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0)
    (hA00 : |a₀₀| ≤ 5 / 2) (hA01 : |a₀₁| ≤ 5 / 2) (hA10 : |a₁₀| ≤ 5 / 2) (hA11 : |a₁₁| ≤ 5 / 2)
    (hs0 : |1 / 2 * p₀₀ + c₁ * p₀₁| ≤ 1 / 5)
    (hs1 : |1 / 2 * p₁₀ + c₁ * p₀₀| ≤ 2) (hs2 : |1 / 2 * p₂₀ + c₁ * p₁₀| ≤ 1 / 2)
    (hM0 : ∑ i : Fin 2, ∑ j : Fin 2,
      (1 - precondAt a₀₀ a₀₁ a₁₀ a₁₁ * (1 - step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀)) i j ^ 2 ≤
        (1 / 100) ^ 2)
    (hres0 :
      (a₀₀ * ((7 / 5 - (1 / 2 * p₂₀ + c₁ * p₁₀) ^ 2 + 3 / 10 * p₁₀) - p₀₀) +
          a₀₁ * (p₂₀ - p₀₁)) ^ 2 +
        (a₁₀ * ((7 / 5 - (1 / 2 * p₂₀ + c₁ * p₁₀) ^ 2 + 3 / 10 * p₁₀) - p₀₀) +
          a₁₁ * (p₂₀ - p₀₁)) ^ 2 ≤ (1 / 100000) ^ 2)
    (hJ_bd : ∀ i j, |step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀ i j| ≤ 2)
    (hsc1 : 1 / 4 < 1 - (step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀).trace +
      (step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀).det)
    (hsc2 : 1 / 4 < 1 + (step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀).trace +
      (step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀).det)
    (hdet : (step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀).det < 1 / 2) (hne_diag : 1 < |p₀₀ - p₀₁|) :
    ∃ pstar ∈ Metric.closedBall (planeVec p₀₀ p₀₁) (1 / 10000),
      Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁) pstar = 3 ∧
      IsDiscreteExpStable ((filteredHenonMap paperAlpha paperBeta (1 / 2) c₁)^[3]) pstar := by
  let p₀ := planeVec p₀₀ p₀₁
  let A := precondAt a₀₀ a₀₁ a₁₀ a₁₁
  let F := filteredHenonMap paperAlpha paperBeta (1 / 2) c₁
  have hp1 : F p₀ = planeVec p₁₀ p₀₀ := by
    rw [planeVec_ext]
    simpa only [F, p₀, filteredHenonMap_zero, filteredHenonMap_one, planeVec_zero, planeVec_one,
      paperAlpha_def, paperBeta_def, and_true] using hp1_eq
  have hp2 : F (F p₀) = planeVec p₂₀ p₁₀ := by
    rw [hp1, planeVec_ext]
    simpa only [F, filteredHenonMap_zero, filteredHenonMap_one, planeVec_zero, planeVec_one,
      paperAlpha_def, paperBeta_def, and_true] using hp2_eq
  have hstep3 : step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀ = step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀ := by
    rw [step3Jac_def]
    change filteredHenonJacobian paperBeta (1 / 2) c₁ (F (F p₀)) *
      filteredHenonJacobian paperBeta (1 / 2) c₁ (F p₀) *
      filteredHenonJacobian paperBeta (1 / 2) c₁ p₀ = step3JacAt c₁ p₀₀ p₀₁ p₁₀ p₂₀
    rw [hp2, hp1, paperBeta_def]
    rfl
  have hs0' : |1 / 2 * p₀ 0 + c₁ * p₀ 1| ≤ 1 / 5 := by
    simpa only [p₀, planeVec_zero, planeVec_one] using hs0
  have hs1' : |1 / 2 * (F p₀) 0 + c₁ * (F p₀) 1| ≤ 2 := by
    simpa only [hp1, planeVec_zero, planeVec_one] using hs1
  have hs2' : |1 / 2 * (F (F p₀)) 0 + c₁ * (F (F p₀)) 1| ≤ 1 / 2 := by
    simpa only [hp2, planeVec_zero, planeVec_one] using hs2
  have hAdet' : A.det ≠ 0 := by rw [Matrix.det_fin_two]; exact hAdet
  have hA_bd : ∀ i j, |A i j| ≤ 5 / 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [A, precondAt, Matrix.of_apply] <;> assumption
  have hM0_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
      (1 - A * (1 - step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀))‖ ≤ 1 / 100 :=
    (opNorm_toEuclideanCLM_le_frobenius _).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [hstep3]; exact hM0⟩)
  have hA_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ 5 := by
    simpa only [show (2 : ℝ) * (5 / 2) = 5 by ring] using
      opNorm_toEuclideanCLM_le_of_entry_abs_le A (by norm_num) hA_bd
  have hderiv : ∀ x ∈ Metric.closedBall p₀ (1 / 10000),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (1 - A * (1 - step3Jac paperAlpha paperBeta (1 / 2) c₁ x))‖ ≤ ((1 / 4 : ℝ≥0) : ℝ) := by
    intro x hx
    rw [show 1 - A * (1 - step3Jac paperAlpha paperBeta (1 / 2) c₁ x) =
        (1 - A * (1 - step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀)) +
        A * (step3Jac paperAlpha paperBeta (1 / 2) c₁ x -
          step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀) by noncomm_ring, map_add, map_mul]
    have hdJ : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (step3Jac paperAlpha paperBeta (1 / 2) c₁ x -
          step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀)‖ ≤ 1 / 25 := by
      simpa only [show (2 : ℝ) * (1 / 50) = 1 / 25 by ring] using
        opNorm_toEuclideanCLM_le_of_entry_abs_le _ (by norm_num)
          (step3Jac_sub_entry_abs_le hc₁ hc₁_le hs0' hs1' hs2' hx)
    calc ‖_ + _‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
            (1 - A * (1 - step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀))‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
            (step3Jac paperAlpha paperBeta (1 / 2) c₁ x -
              step3Jac paperAlpha paperBeta (1 / 2) c₁ p₀)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ 1 / 100 + 5 * (1 / 25) := by gcongr
      _ ≤ ((1 / 4 : ℝ≥0) : ℝ) := by norm_num
  have hres : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (F^[3] p₀ - p₀)‖ ≤
      (1 - ((1 / 4 : ℝ≥0) : ℝ)) * (1 / 10000) := by
    have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (F^[3] p₀ - p₀)‖ ^ 2 ≤
        (1 / 100000 : ℝ) ^ 2 := by
      rw [norm_sq_planeVec]
      have hp3 : F^[3] p₀ = F (F (F p₀)) := rfl
      rw [hp3, hp2]
      simp only [F, filteredHenonMap_zero, filteredHenonMap_one, planeVec_zero, planeVec_one,
        paperAlpha_def, paperBeta_def, Matrix.ofLp_toEuclideanCLM, PiLp.sub_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, A, precondAt, Matrix.of_apply]
      simpa only [p₀, planeVec_zero, planeVec_one] using hres0
    exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm_sq).trans (by norm_num)
  obtain ⟨pstar, ⟨hpstar_mem, hpstar_fix⟩, _⟩ :=
    existsUnique_periodThree_of_ball paperAlpha paperBeta (1 / 2) c₁ hAdet' p₀
      (by norm_num : (0 : ℝ) < 1 / 10000) (by norm_num : (1 / 4 : ℝ≥0) < 1) hderiv hres
  have hpstar_ne : F pstar ≠ pstar := by
    intro hfix
    have h01 : pstar 0 = pstar 1 := by
      simpa only [F, filteredHenonMap_one] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hfix
    have hnorm : ‖pstar - p₀‖ ≤ 1 / 10000 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hpstar_mem
    have hx0 : |pstar 0 - p₀ 0| ≤ 1 / 10000 := by
      simpa only [PiLp.sub_apply] using (abs_apply_le_norm (pstar - p₀) 0).trans hnorm
    have hx1 : |pstar 1 - p₀ 1| ≤ 1 / 10000 := by
      simpa only [PiLp.sub_apply] using (abs_apply_le_norm (pstar - p₀) 1).trans hnorm
    have hdiff_coord : |p₀ 0 - p₀ 1| ≤ |pstar 0 - p₀ 0| + |pstar 1 - p₀ 1| := by
      rw [show p₀ 0 - p₀ 1 = (pstar 1 - p₀ 1) - (pstar 0 - p₀ 0) by linarith]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    have hne' : 1 < |p₀ 0 - p₀ 1| := by simpa only [p₀, planeVec_zero, planeVec_one] using hne_diag
    linarith
  exact ⟨pstar, hpstar_mem, minimalPeriod_three_of_ne hpstar_fix hpstar_ne,
    isDiscreteExpStable_of_step3Jac_bounds hpstar_fix
      (step3Jac_sub_entry_abs_le hc₁ hc₁_le hs0' hs1' hs2' hpstar_mem)
      (by rw [hstep3]; exact hJ_bd) (by rw [hstep3]; exact hsc1)
      (by rw [hstep3]; exact hsc2) (by rw [hstep3]; exact hdet)⟩

/-- **Fig. 4(c) (`c₀ = 0.5, c₁ = 0.708`)**: there exists a unique exponentially stable period-three
orbit of `filteredHenonMap paperAlpha paperBeta (1 / 2) (708 / 1000)` inside the closed ball of
radius `10⁻⁴` centered at `(1667621 / 1000000, -1053833 / 1000000)`. -/
theorem exists_stable_periodThree_05_0708 :
    ∃ pstar ∈ Metric.closedBall (planeVec (1667621 / 1000000) (-1053833 / 1000000)) (1 / 10000),
      Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (1 / 2) (708 / 1000)) pstar =
        3 ∧
      IsDiscreteExpStable ((filteredHenonMap paperAlpha paperBeta (1 / 2) (708 / 1000))^[3])
        pstar := by
  refine exists_stable_periodThree_of_rat (708 / 1000) (1667621 / 1000000) (-1053833 / 1000000)
    (1050936896967721 / 976562500000000)
    (-4020056476371423696435875308841 / 3814697265625000000000000000000)
    (1586 / 1000) (79 / 1000) (-2415 / 1000) (647 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
  · simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      step3JacAt, precondAt, Matrix.of_apply, filteredHenonJacobian_zero_zero,
      filteredHenonJacobian_zero_one, filteredHenonJacobian_one_zero,
      filteredHenonJacobian_one_one, planeVec_zero, planeVec_one]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp only [step3JacAt, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one, filteredHenonJacobian_zero_zero,
      filteredHenonJacobian_zero_one, filteredHenonJacobian_one_zero,
      filteredHenonJacobian_one_one, planeVec_zero, planeVec_one] <;> norm_num
  · simp only [step3JacAt, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, filteredHenonJacobian_zero_zero, filteredHenonJacobian_zero_one,
      filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one,
      planeVec_zero, planeVec_one]; norm_num
  · simp only [step3JacAt, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, filteredHenonJacobian_zero_zero, filteredHenonJacobian_zero_one,
      filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one,
      planeVec_zero, planeVec_one]; norm_num
  · simp only [step3JacAt, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      filteredHenonJacobian_zero_zero, filteredHenonJacobian_zero_one,
      filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one,
      planeVec_zero, planeVec_one]; norm_num

/-- **Fig. 4(b) (`c₀ = 0.5, c₁ = 0.707`)**: there exists a unique exponentially stable period-three
orbit of `filteredHenonMap paperAlpha paperBeta (1 / 2) (707 / 1000)` inside the closed ball of
radius `10⁻⁴` centered at `(1666639 / 1000000, -1047667 / 1000000)`. -/
theorem exists_stable_periodThree_05_0707 :
    ∃ pstar ∈ Metric.closedBall (planeVec (1666639 / 1000000) (-1047667 / 1000000)) (1 / 10000),
      Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (1 / 2) (707 / 1000)) pstar =
        3 ∧
      IsDiscreteExpStable ((filteredHenonMap paperAlpha paperBeta (1 / 2) (707 / 1000))^[3])
        pstar := by
  refine exists_stable_periodThree_of_rat (707 / 1000) (1666639 / 1000000) (-1047667 / 1000000)
    (1077121633620417239 / 1000000000000000000)
    (-4190666628543888411492311112448383121 / 4000000000000000000000000000000000000)
    (1601 / 1000) (78 / 1000) (-2443 / 1000) (656 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
  · simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      step3JacAt, precondAt, Matrix.of_apply, filteredHenonJacobian_zero_zero,
      filteredHenonJacobian_zero_one, filteredHenonJacobian_one_zero,
      filteredHenonJacobian_one_one, planeVec_zero, planeVec_one]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp only [step3JacAt, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one, filteredHenonJacobian_zero_zero,
      filteredHenonJacobian_zero_one, filteredHenonJacobian_one_zero,
      filteredHenonJacobian_one_one, planeVec_zero, planeVec_one] <;> norm_num
  · simp only [step3JacAt, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, filteredHenonJacobian_zero_zero, filteredHenonJacobian_zero_one,
      filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one,
      planeVec_zero, planeVec_one]; norm_num
  · simp only [step3JacAt, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, filteredHenonJacobian_zero_zero, filteredHenonJacobian_zero_one,
      filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one,
      planeVec_zero, planeVec_one]; norm_num
  · simp only [step3JacAt, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      filteredHenonJacobian_zero_zero, filteredHenonJacobian_zero_one,
      filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one,
      planeVec_zero, planeVec_one]; norm_num

end PeriodThreeAttractors

/-! ### 4. Escape to Infinity and Bisector Stability Contrast -/

section EscapeAndBisector

/-- Two-step geometric escape lemma for `filteredHenonMap`: inside the trapping quadrant
`x 0 ≤ -R ∧ x 1 ≤ -R` with `(c₀ + c₁) ^ 2 * R ^ 2 - α ≥ 2 * R`, two steps double the escape
radius to `-2 * R` and propagate the quadratic growth inequality to `2 * R`. -/
theorem filteredHenonMap_escape_two_steps {α β c₀ c₁ R : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hR : 0 < R)
    (hquad : (c₀ + c₁) ^ 2 * R ^ 2 - α ≥ 2 * R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ≤ -R ∧ x 1 ≤ -R) :
    ((filteredHenonMap α β c₀ c₁)^[2] x) 0 ≤ -2 * R ∧
      ((filteredHenonMap α β c₀ c₁)^[2] x) 1 ≤ -2 * R ∧
      (c₀ + c₁) ^ 2 * (2 * R) ^ 2 - α ≥ 2 * (2 * R) := by
  let F := filteredHenonMap α β c₀ c₁
  have step_bound : ∀ y : EuclideanSpace ℝ (Fin 2), y 0 ≤ -R → y 1 ≤ -R → (F y) 0 ≤ -2 * R := by
    intro y hy0 hy1
    have hsum_le : c₀ * y 0 + c₁ * y 1 ≤ -(c₀ + c₁) * R := by nlinarith
    have hsum_nonneg : 0 ≤ (c₀ + c₁) * R := by positivity
    have hsq : (c₀ + c₁) ^ 2 * R ^ 2 ≤ (c₀ * y 0 + c₁ * y 1) ^ 2 := by
      have h1 : (c₀ + c₁) * R ≤ -(c₀ * y 0 + c₁ * y 1) := by linarith
      nlinarith
    have hβy : β * y 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
    change (filteredHenonMap α β c₀ c₁ y) 0 ≤ -2 * R
    rw [filteredHenonMap_zero]
    linarith
  have hy0 : (F x) 0 ≤ -2 * R := step_bound x hx.1 hx.2
  have hy1 : (F x) 1 ≤ -R := by
    change (filteredHenonMap α β c₀ c₁ x) 1 ≤ -R; rw [filteredHenonMap_one]; exact hx.1
  have hz1 : (F (F x)) 1 ≤ -2 * R := by
    change (filteredHenonMap α β c₀ c₁ (F x)) 1 ≤ -2 * R; rw [filteredHenonMap_one]; exact hy0
  exact ⟨step_bound (F x) (by linarith) hy1, hz1, by nlinarith⟩

/-- Unbounded divergence (`‖F^[n] x‖ → ∞`) from any point in the escape quadrant
`x 0 ≤ -R ∧ x 1 ≤ -R` satisfying `(c₀ + c₁) ^ 2 * R ^ 2 - α ≥ 2 * R`. -/
theorem tendsto_norm_iterate_atTop_of_escape {α β c₀ c₁ R : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hR : 0 < R)
    (hquad : (c₀ + c₁) ^ 2 * R ^ 2 - α ≥ 2 * R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ≤ -R ∧ x 1 ≤ -R) :
    Tendsto (fun n : ℕ ↦ ‖(filteredHenonMap α β c₀ c₁)^[n] x‖) atTop atTop := by
  let F := filteredHenonMap α β c₀ c₁
  have heven : ∀ k : ℕ, (F^[2 * k] x) 0 ≤ -(2 : ℝ) ^ k * R ∧
      (F^[2 * k] x) 1 ≤ -(2 : ℝ) ^ k * R ∧
      (c₀ + c₁) ^ 2 * ((2 : ℝ) ^ k * R) ^ 2 - α ≥ 2 * ((2 : ℝ) ^ k * R) := by
    intro k
    induction k with
    | zero => simpa using ⟨hx.1, hx.2, hquad⟩
    | succ k ih =>
      rcases ih with ⟨hk0, hk1, hk_quad⟩
      have h2 := filteredHenonMap_escape_two_steps hα hβ hc₀ hc₁
        (by positivity : 0 < (2 : ℝ) ^ k * R) hk_quad ⟨by linarith, by linarith⟩
      have hpow1 : -(2 : ℝ) ^ (k + 1) * R = -2 * ((2 : ℝ) ^ k * R) := by ring
      have hpow2 : (2 : ℝ) ^ (k + 1) * R = 2 * ((2 : ℝ) ^ k * R) := by ring
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply, hpow1, hpow2]
      exact ⟨by linarith [h2.1], by linarith [h2.2.1], by linarith [h2.2.2]⟩
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ (n / 2) * R ≤ ‖F^[n] x‖ := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk0 := (heven k).1
      rw [show (2 * k) / 2 = k by omega]
      have hnonneg : (2 : ℝ) ^ k * R ≤ |(F^[2 * k] x) 0| := by
        rw [abs_of_nonpos (by linarith [(show 0 < (2 : ℝ) ^ k * R by positivity)])]; linarith
      exact hnonneg.trans (abs_apply_le_norm _ 0)
    · have hk0 := (heven k).1
      rw [show (2 * k + 1) / 2 = k by omega, Function.iterate_succ_apply']
      have hk1 : (F (F^[2 * k] x)) 1 ≤ -(2 : ℝ) ^ k * R := by
        change (filteredHenonMap α β c₀ c₁ (F^[2 * k] x)) 1 ≤ _
        rw [filteredHenonMap_one]
        exact hk0
      have hnonneg : (2 : ℝ) ^ k * R ≤ |(F (F^[2 * k] x)) 1| := by
        rw [abs_of_nonpos (by linarith [(show 0 < (2 : ℝ) ^ k * R by positivity)])]; linarith
      exact hnonneg.trans (abs_apply_le_norm _ 1)
  have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun n hn ↦ by omega⟩
  exact tendsto_atTop_mono hbound
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hdiv).atTop_mul_const hR)

/-- **Fig. 2 divergence witness (`(c₀, c₁) = (3 / 2, 3 / 2)`)**: starting from the origin
`planeVec 0 0` in the unit square, three iterations enter the escape quadrant `x 0 ≤ -3 ∧ x 1 ≤ -3`,
so the orbit norm diverges to `+∞`. -/
theorem tendsto_norm_iterate_atTop_threeHalves :
    (((filteredHenonMap paperAlpha paperBeta (3 / 2) (3 / 2))^[3] (planeVec 0 0)) 0 ≤ -3 ∧
      ((filteredHenonMap paperAlpha paperBeta (3 / 2) (3 / 2))^[3] (planeVec 0 0)) 1 ≤ -3) ∧
      Tendsto (fun n : ℕ ↦
        ‖(filteredHenonMap paperAlpha paperBeta (3 / 2) (3 / 2))^[n] (planeVec 0 0)‖)
        atTop atTop := by
  let F := filteredHenonMap paperAlpha paperBeta (3 / 2) (3 / 2)
  have h3 : (F^[3] (planeVec 0 0)) 0 ≤ -3 ∧ (F^[3] (planeVec 0 0)) 1 ≤ -3 := by
    have hp1 : F (planeVec 0 0) = planeVec (7 / 5) 0 := by
      rw [planeVec_ext]
      simp only [F, filteredHenonMap_zero, filteredHenonMap_one, planeVec_zero, planeVec_one,
        paperAlpha_def, paperBeta_def]; norm_num
    have hp2 : F (F (planeVec 0 0)) = planeVec (-301 / 100) (7 / 5) := by
      rw [hp1, planeVec_ext]
      simp only [F, filteredHenonMap_zero, filteredHenonMap_one, planeVec_zero, planeVec_one,
        paperAlpha_def, paperBeta_def]; norm_num
    have hstep3 : F^[3] (planeVec 0 0) = F (F (F (planeVec 0 0))) := rfl
    rw [hstep3, hp2]
    simp only [F, filteredHenonMap_zero, filteredHenonMap_one, planeVec_zero, planeVec_one,
      paperAlpha_def, paperBeta_def]
    constructor <;> norm_num
  refine ⟨h3, ?_⟩
  have htail : Tendsto (fun m : ℕ ↦ ‖F^[m] (F^[3] (planeVec 0 0))‖) atTop atTop :=
    tendsto_norm_iterate_atTop_of_escape (by rw [paperAlpha_def]; norm_num)
      (by rw [paperBeta_def]; norm_num) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) < 3) (by rw [paperAlpha_def]; norm_num) h3
  rw [← tendsto_add_atTop_iff_nat 3]
  simpa only [Function.iterate_add_apply] using htail

/-- **Bisector stability contrast (`line 220`, `Fig. 2`)**: for every `c₀ : ℝ` (including
arbitrarily large `|c₀|`), along the anti-diagonal `c₀ + c₁ = 0` the unique fixed point
`planeDiag 2` of `filteredHenonMap paperAlpha paperBeta c₀ (-c₀)` is locally exponentially
stable. -/
theorem bisector_always_locally_stable_paper (c₀ : ℝ) :
    IsDiscreteExpStable (filteredHenonMap paperAlpha paperBeta c₀ (-c₀)) (planeDiag 2) := by
  let F := filteredHenonMap paperAlpha paperBeta c₀ (-c₀)
  have hfix : F (planeDiag 2) = planeDiag 2 := by
    have hfp := (fixedPoints_filteredHenonMap_paper_eq_singleton_iff c₀ (-c₀)).2 (add_neg_cancel c₀)
    have hmem : planeDiag 2 ∈ Function.fixedPoints F := by
      change planeDiag 2 ∈ Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ (-c₀))
      rw [hfp]
      exact Set.mem_singleton _
    exact hmem
  have hspec :
      matrixMaxEigModulus (filteredHenonJacobian paperBeta c₀ (-c₀) (planeDiag 2)) < 1 := by
    rw [matrixMaxEigModulus_def, quadSpectralRadius_lt_one_iff,
      trace_filteredHenonJacobian, det_filteredHenonJacobian]
    simp only [planeDiag_zero, planeDiag_one, paperBeta_def]
    norm_num
  exact isDiscreteExpStable_of_matrixMaxEigModulus_lt_one hfix
    (hasFDerivAt_filteredHenonMap paperAlpha paperBeta c₀ (-c₀) (planeDiag 2)) hspec

end EscapeAndBisector

end Papers.arxiv_2211_16964
