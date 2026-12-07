module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12246.Subproblem

import TauCeti.MeasureTheory.Function.Holder

/-!
# Sensitivity Analysis and Stability Estimates (`arXiv:2211.12246v7`, Section 3.1)

Perturbation identities and Hölder stability estimates for subproblem minimizers $(u_A, y_A, p_A)$
with respect to support variations $\chi_A - \chi_B$, together with shared $L^1 \to L^p$
characteristic-difference Hölder estimates.

## Main declarations

- `Papers.arxiv_2211_12246.lem_diff_J_final` (`lem_diff_J_final`): preliminary value difference
  expansion for subproblem minimizers.
- `Papers.arxiv_2211_12246.lem_diff_uy` (`lem_diff_uy`): monotone state/control estimate
  $\mu \|u_B - u_A\|_{L^2}^2 + \|y_B - y_A\|_Y^2 \le \int_\Omega (\chi_A - \chi_B) (p_A u_B -
  p_B u_A)$ for $\mu \ge 0$.
- `Papers.arxiv_2211_12246.stabilityConstK`, `Papers.arxiv_2211_12246.thm_stability`
  (`thm_stability`): Hölder stability of $(p_A, u_A, y_A)$ in $L^q(\Omega) \times L^2(\Omega)
  \times Y$ with exponent $\frac{1}{2} - \frac{1}{q}$.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Section 3.1:
- Lemma 3.1 (`top.tex:531–539`): `lem_diff_J_final`
- Lemma 3.2 (`top.tex:573–582`): `lem_diff_uy`
- Theorem 3.3 (`top.tex:614–622`): `thm_stability`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff InnerProductSpace

namespace Papers.arxiv_2211_12246

section PerturbationAndStability

private lemma l2_norm_sq_eq_integral_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  calc ‖f‖ ^ 2 = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq f).symm
    _ = ∫ x, ⟪f x, f x⟫_ℝ ∂μ := L2.inner_def f f
    _ = ∫ x, (f x) ^ 2 ∂μ := integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, sq])

/-- Integration helper: for a minimizer `uA` of `(P_A)`, `g ∘ uA` is finite a.e., `(g ∘ uA).toReal`
is integrable, and `costIntegral` equals the Bochner integral. -/
lemma integrable_g_toReal_of_isMin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    (∀ᵐ x ∂(volume.restrict Ω), g (uA x) ≠ ⊤) ∧
      Integrable (fun x ↦ (g (uA x)).toReal) (volume.restrict Ω) ∧
      costIntegral (volume.restrict Ω) g uA =
        ((∫ x, (g (uA x)).toReal ∂(volume.restrict Ω) : ℝ) : EReal) :=
  costIntegral_integrable_of_ne_top hg (controlObj_ne_top_of_isMin hg hmin).2

/-- Integrability of `x ↦ charFun A x * p x * (u₁ x - u₂ x)` for `p, u₁, u₂ ∈ L²(Ω)`. -/
lemma integrable_sub_mul_adjoint {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (p u₁ u₂ : Lp ℝ 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ charFun A x * p x * (u₁ x - u₂ x)) (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  refine (L2.integrable_inner (𝕜 := ℝ) (chiMulCLM μ hA p) (u₁ - u₂)).congr ?_
  filter_upwards [chiMulCLM_coeFn_mul μ hA p, Lp.coeFn_sub u₁ u₂] with x hp hx
  rw [RCLike.inner_apply, conj_trivial, hp, hx, Pi.sub_apply]
  ring

/-- Integrability of `x ↦ (charFun A x - charFun B x) * (p x * u x)` for `p, u ∈ L²(Ω)`. -/
lemma integrable_diffChar_mul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (A B : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    (p u : Lp ℝ 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ (charFun A x - charFun B x) * (p x * u x)) (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  have h1 : Integrable (fun x ↦ ⟪(chiMulCLM μ hA p - chiMulCLM μ hB p : _ → ℝ) x, u x⟫_ℝ) μ :=
    L2.integrable_inner (𝕜 := ℝ) (chiMulCLM μ hA p - chiMulCLM μ hB p) u
  refine h1.congr ?_
  filter_upwards [Lp.coeFn_sub (chiMulCLM μ hA p) (chiMulCLM μ hB p),
    chiMulCLM_coeFn_mul μ hA p, chiMulCLM_coeFn_mul μ hB p] with x hsub hAp hBp
  rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hAp, hBp]
  ring

/-- Difference of set integrals equals integral against `charFun A - charFun B`. -/
lemma setIntegral_sub_eq_integral_diffChar {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    {f : E → ℝ} (hf : Integrable f μ) :
    ∫ x in A, f x ∂μ - ∫ x in B, f x ∂μ = ∫ x, (charFun A x - charFun B x) * f x ∂μ := by
  rw [setIntegral_eq_integral_charFun_mul hA f, setIntegral_eq_integral_charFun_mul hB f]
  have hfiA : Integrable (fun x ↦ charFun A x * f x) μ := by
    refine (hf.indicator₀ hA).congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  have hfiB : Integrable (fun x ↦ charFun B x * f x) μ := by
    refine (hf.indicator₀ hB).congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ B <;> simp [hx]
  rw [← integral_sub hfiA hfiB]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply]; ring

/-- **Preliminary value difference expansion** (Lemma 3.1, `top.tex:531–539`): under `(A1)`–`(A3)`
and `(A6)`, for minimizers `uA` of `(P_A)` and `uB` of `(P_B)`,
`J(A) - J(B) + 1/2 ‖y_B - y_A‖² = ∫_Ω (g(u_A) - g(u_B) + χ_A p_A (u_A - u_B) +
(χ_A - χ_B)(β + p_A u_B))`. -/
theorem lem_diff_J_final {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
        (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 =
      ∫ x, ((g (uA x)).toReal - (g (uB x)).toReal +
        (charFun A x * adjointOf Ω S yd A hA uA x) * (uA x - uB x) +
        (charFun A x - charFun B x) *
          (β x + adjointOf Ω S yd A hA uA x * uB x)) ∂(volume.restrict Ω) := by
  let μ := volume.restrict Ω
  let pA := adjointOf Ω S yd A hA uA
  let yA := stateOf Ω S A hA uA
  let yB := stateOf Ω S B hB uB
  obtain ⟨-, hgA_int, hgA_eq⟩ := integrable_g_toReal_of_isMin hg hminA
  obtain ⟨-, hgB_int, hgB_eq⟩ := integrable_g_toReal_of_isMin hg hminB
  have hvalA : valueFunc Ω S yd g β A hA =
      (1 / 2 : ℝ) * ‖yA - yd‖ ^ 2 + ∫ x in A, β x ∂μ + ∫ x, (g (uA x)).toReal ∂μ := by
    have h1 := (controlObj_eq_coe_valueFunc_of_isMin hg hβ hminA).1
    rw [controlObj_def, ← stateOf_def, hgA_eq, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
    exact h1.symm
  have hvalB : valueFunc Ω S yd g β B hB =
      (1 / 2 : ℝ) * ‖yB - yd‖ ^ 2 + ∫ x in B, β x ∂μ + ∫ x, (g (uB x)).toReal ∂μ := by
    have h1 := (controlObj_eq_coe_valueFunc_of_isMin hg hβ hminB).1
    rw [controlObj_def, ← stateOf_def, hgB_eq, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
    exact h1.symm
  have hexp := half_norm_sq_state_sub S yd hA hB uA uB
  have hinner_eq : -⟪pA, chiMulCLM μ hB uB - chiMulCLM μ hA uA⟫_ℝ =
      ∫ x, ((charFun A x * pA x) * (uA x - uB x) +
        (charFun A x - charFun B x) * (pA x * uB x)) ∂μ := by
    rw [inner_chiMulCLM_sub μ hA hB pA uB uA, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hsplit_main : valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
      (1 / 2 : ℝ) * ‖yB - yA‖ ^ 2 =
      (∫ x, (g (uA x)).toReal ∂μ - ∫ x, (g (uB x)).toReal ∂μ) +
        (-⟪pA, chiMulCLM μ hB uB - chiMulCLM μ hA uA⟫_ℝ) +
        (∫ x in A, β x ∂μ - ∫ x in B, β x ∂μ) := by
    rw [hvalA, hvalB]
    have htrack : (1 / 2 : ℝ) * ‖yA - yd‖ ^ 2 - (1 / 2 : ℝ) * ‖yB - yd‖ ^ 2 +
        (1 / 2 : ℝ) * ‖yB - yA‖ ^ 2 =
        -⟪pA, chiMulCLM μ hB uB - chiMulCLM μ hA uA⟫_ℝ := by
      dsimp only [yA, yB, pA]; linarith [hexp]
    linarith
  have hi_g : Integrable (fun x ↦ (g (uA x)).toReal - (g (uB x)).toReal) μ := hgA_int.sub hgB_int
  have hi_p1 : Integrable (fun x ↦ charFun A x * pA x * (uA x - uB x)) μ :=
    integrable_sub_mul_adjoint hA pA uA uB
  have hi_p2 : Integrable (fun x ↦ (charFun A x - charFun B x) * (pA x * uB x)) μ :=
    integrable_diffChar_mul A B hA hB pA uB
  have hi_β : Integrable (fun x ↦ (charFun A x - charFun B x) * β x) μ := by
    refine ((hβ.indicator₀ hA).sub (hβ.indicator₀ hB)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hi_p : Integrable (fun x ↦ charFun A x * pA x * (uA x - uB x) +
      (charFun A x - charFun B x) * (pA x * uB x)) μ := hi_p1.add hi_p2
  have hcomb1 : (∫ x, (g (uA x)).toReal - (g (uB x)).toReal ∂μ) +
      (∫ x, (charFun A x * pA x * (uA x - uB x) +
        (charFun A x - charFun B x) * (pA x * uB x)) ∂μ) =
      ∫ x, ((g (uA x)).toReal - (g (uB x)).toReal +
        (charFun A x * pA x * (uA x - uB x) +
          (charFun A x - charFun B x) * (pA x * uB x))) ∂μ :=
    (integral_add hi_g hi_p).symm
  have hcomb2 : (∫ x, ((g (uA x)).toReal - (g (uB x)).toReal +
        (charFun A x * pA x * (uA x - uB x) +
          (charFun A x - charFun B x) * (pA x * uB x))) ∂μ) +
      (∫ x, (charFun A x - charFun B x) * β x ∂μ) =
      ∫ x, ((g (uA x)).toReal - (g (uB x)).toReal +
        charFun A x * pA x * (uA x - uB x) +
        (charFun A x - charFun B x) * (β x + pA x * uB x)) ∂μ := by
    have hadd := integral_add (hi_g.add hi_p) hi_β
    refine hadd.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    dsimp only [Pi.add_apply]; ring
  have hg_sub : ∫ x, (g (uA x)).toReal ∂μ - ∫ x, (g (uB x)).toReal ∂μ =
      ∫ x, (g (uA x)).toReal - (g (uB x)).toReal ∂μ := (integral_sub hgA_int hgB_int).symm
  have hβ_sub : ∫ x in A, β x ∂μ - ∫ x in B, β x ∂μ =
      ∫ x, (charFun A x - charFun B x) * β x ∂μ :=
    setIntegral_sub_eq_integral_diffChar hA hB hβ
  dsimp only [yA, yB, pA, μ] at hsplit_main hg_sub hinner_eq hβ_sub hcomb1 hcomb2
  rw [hsplit_main, hg_sub, hinner_eq, hβ_sub, hcomb1, hcomb2]

/-- **Monotone state and control estimate** (Lemma 3.2, `top.tex:573–582`): under `(A1)`–`(A3)` and
$\mu$-strong convexity ($\mu \ge 0$, covering both `(A4)` and $\mu = 0$), for any minimizers `uA` of
`(P_A)` and `uB` of `(P_B)` (without assuming `(A6)` $\beta \in L^1$),
`μ * ‖uB - uA‖^2 + ‖yB - yA‖^2 ≤ ∫_Ω (χ_A - χ_B) * (p_A * u_B - p_B * u_A)`. -/
theorem lem_diff_uy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {μ : ℝ} (hμ : IsStrongConvexCost g μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    μ * ‖uB - uA‖ ^ 2 + ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
      ∫ x, (charFun A x - charFun B x) *
        (adjointOf Ω S yd A hA uA x * uB x - adjointOf Ω S yd B hB uB x * uA x)
        ∂(volume.restrict Ω) := by
  let μ_vol := volume.restrict Ω
  let pA := adjointOf Ω S yd A hA uA
  let pB := adjointOf Ω S yd B hB uB
  let yA := stateOf Ω S A hA uA
  let yB := stateOf Ω S B hB uB
  have hy_norm : ‖yB - yA‖ ^ 2 = ⟪yA - yd - (yB - yd), yA - yB⟫_ℝ := by
    have h1 : yA - yd - (yB - yd) = -(yB - yA) := by abel
    have h2 : yA - yB = -(yB - yA) := by abel
    rw [h1, h2, inner_neg_neg, real_inner_self_eq_norm_sq]
  have hy_inner : ‖yB - yA‖ ^ 2 =
      ⟪pA - pB, chiMulCLM μ_vol hA uA - chiMulCLM μ_vol hB uB⟫_ℝ := by
    rw [hy_norm]
    calc ⟪yA - yd - (yB - yd), yA - yB⟫_ℝ
        = ⟪yA - yd - (yB - yd), S (chiMulCLM μ_vol hA uA - chiMulCLM μ_vol hB uB)⟫_ℝ := by
          dsimp only [yA, yB, μ_vol]
          rw [stateOf_def, stateOf_def, map_sub]
      _ = ⟪S.adjoint (yA - yd - (yB - yd)), chiMulCLM μ_vol hA uA - chiMulCLM μ_vol hB uB⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪pA - pB, chiMulCLM μ_vol hA uA - chiMulCLM μ_vol hB uB⟫_ℝ := by
          dsimp only [pA, pB, μ_vol]
          rw [adjointOf_def, adjointOf_def, map_sub]
  have hi_1 : Integrable (fun x ↦ (charFun A x * pA x - charFun B x * pB x) * (uA x - uB x))
      μ_vol := by
    refine ((integrable_sub_mul_adjoint hA pA uA uB).sub
      (integrable_sub_mul_adjoint hB pB uA uB)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hi_2 : Integrable (fun x ↦ (charFun A x - charFun B x) * (pA x * uB x - pB x * uA x))
      μ_vol := by
    refine ((integrable_diffChar_mul A B hA hB pA uB).sub
      (integrable_diffChar_mul A B hA hB pB uA)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hy_eq : ‖yB - yA‖ ^ 2 =
      ∫ x, (charFun A x * pA x - charFun B x * pB x) * (uA x - uB x) ∂μ_vol +
        ∫ x, (charFun A x - charFun B x) * (pA x * uB x - pB x * uA x) ∂μ_vol := by
    rw [hy_inner, L2.inner_def, ← integral_add hi_1 hi_2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub pA pB,
      Lp.coeFn_sub (chiMulCLM μ_vol hA uA) (chiMulCLM μ_vol hB uB),
      chiMulCLM_coeFn_mul μ_vol hA uA, chiMulCLM_coeFn_mul μ_vol hB uB] with x hp hchi hAu hBu
    rw [RCLike.inner_apply, conj_trivial, hp, hchi, Pi.sub_apply, Pi.sub_apply, hAu, hBu]
    ring
  have hae_mono : ∀ᵐ x ∂μ_vol,
      (charFun A x * pA x - charFun B x * pB x) * (uA x - uB x) ≤ -(μ * (uB x - uA x) ^ 2) := by
    filter_upwards [subproblemMin_ae_mem_realSubdiff hΩ hg hminA,
      subproblemMin_ae_mem_realSubdiff hΩ hg hminB] with x hxA hxB
    have hm := hμ.subgrad_mono hg hxA hxB
    linarith [show (uB x - uA x) ^ 2 = (uA x - uB x) ^ 2 by ring,
      show (-(charFun B x * pB x) - -(charFun A x * pA x)) * (uB x - uA x) =
        -((charFun A x * pA x - charFun B x * pB x) * (uA x - uB x)) by ring]
  have hi_sq : Integrable (fun x ↦ -(μ * (uB x - uA x) ^ 2)) μ_vol := by
    have hi : Integrable (fun x ↦ ((uB - uA : Lp ℝ 2 μ_vol) x) ^ 2) μ_vol := by
      refine (L2.integrable_inner (𝕜 := ℝ) (uB - uA) (uB - uA)).congr (Eventually.of_forall ?_)
      intro x
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, sq]
    refine (hi.const_mul μ).neg.congr ?_
    filter_upwards [Lp.coeFn_sub uB uA] with x hx
    rw [Pi.neg_apply, hx, Pi.sub_apply]
  have hint_mono : ∫ x, (charFun A x * pA x - charFun B x * pB x) * (uA x - uB x) ∂μ_vol ≤
      -(μ * ‖uB - uA‖ ^ 2) := by
    calc ∫ x, (charFun A x * pA x - charFun B x * pB x) * (uA x - uB x) ∂μ_vol
        ≤ ∫ x, -(μ * (uB x - uA x) ^ 2) ∂μ_vol := integral_mono_ae hi_1 hi_sq hae_mono
      _ = -(μ * ∫ x, ((uB - uA : Lp ℝ 2 μ_vol) x) ^ 2 ∂μ_vol) := by
          rw [integral_neg, ← integral_const_mul]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub uB uA] with x hx
          rw [hx, Pi.sub_apply]
      _ = -(μ * ‖uB - uA‖ ^ 2) := by rw [l2_norm_sq_eq_integral_sq (uB - uA)]
  have hgoal : μ * ‖uB - uA‖ ^ 2 + ‖yB - yA‖ ^ 2 ≤
      ∫ x, (charFun A x - charFun B x) * (pA x * uB x - pB x * uA x) ∂μ_vol := by
    linarith [hy_eq, hint_mono]
  exact hgoal

/-- Canonical positive Hölder stability constant `K` for `thm_stability` (`6 < q ≤ ∞`). -/
def stabilityConstK {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) (μ : ℝ) : ℝ :=
  let μ' := min (μ / 2) ((μ / 2) / (‖sstarSLift hS‖ + 1) ^ 2)
  (‖sstarSLift hS‖ + 2) * (4 * (boundP hS μ / 2 + boundM yd μ) / min 1 μ')

/-- Definitional unfolding of `stabilityConstK`. -/
theorem stabilityConstK_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) (μ : ℝ) :
    stabilityConstK hS μ =
      let μ' := min (μ / 2) ((μ / 2) / (‖sstarSLift hS‖ + 1) ^ 2)
      (‖sstarSLift hS‖ + 2) * (4 * (boundP hS μ / 2 + boundM yd μ) / min 1 μ') := by rfl

/-- Positivity `0 < stabilityConstK hS μ` when `0 < μ`. -/
theorem stabilityConstK_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) {μ : ℝ} (hμ : 0 < μ) :
    0 < stabilityConstK hS μ := by
  rw [stabilityConstK_def]
  have hP := boundP_pos hS μ
  have hM := boundM_pos yd μ
  have hn1 : 0 < ‖sstarSLift hS‖ + 1 := by positivity
  have hn2 : 0 < ‖sstarSLift hS‖ + 2 := by positivity
  have hμ' : 0 < min (μ / 2) ((μ / 2) / (‖sstarSLift hS‖ + 1) ^ 2) :=
    lt_min (half_pos hμ) (div_pos (half_pos hμ) (sq_pos_of_pos hn1))
  have hm : 0 < min 1 (min (μ / 2) ((μ / 2) / (‖sstarSLift hS‖ + 1) ^ 2)) :=
    lt_min zero_lt_one hμ'
  positivity

private lemma toReal_eLpNorm_diffChar_top_le_one {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {A B : Set E} (hA : NullMeasurableSet A μ)
    (hB : NullMeasurableSet B μ) :
    (eLpNorm (fun x ↦ charFun A x - charFun B x) ⊤ μ).toReal ≤ 1 := by
  have hle : eLpNorm (fun x ↦ charFun A x - charFun B x) ⊤ μ ≤ 1 := by
    have hb := eLpNorm_le_of_ae_bound (p := ⊤) ((aesm_charFun hA).sub (aesm_charFun hB))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.sub_apply, abs_charFun_sub]
        exact (charFun_nonneg_le_one _ _).2)
    have hb' : eLpNorm (charFun A - charFun B) ⊤ μ ≤ 1 := by
      simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, ENNReal.rpow_zero,
        ENNReal.ofReal_one, one_mul] using hb
    exact hb'
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- Three-factor Hölder bound for `|(charFun A - charFun B) * (f * g)|` with `f ∈ L^q`,
`g ∈ L^2`, and `q ≥ 2`. -/
lemma eLpNorm_diffChar_mul_le_holder {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    {q : ℝ≥0∞} (hq : 2 ≤ q) {f g : E → ℝ}
    (hf : MemLp f q μ) (hg : MemLp g 2 μ) :
    |∫ x, (charFun A x - charFun B x) * (f x * g x) ∂μ| ≤
      (μ.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) *
        ((eLpNorm f q μ).toReal * (eLpNorm g 2 μ).toReal) := by
  let s : ℝ≥0∞ := (1 - (q⁻¹ + 2⁻¹))⁻¹
  have hq2' : q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hq
  have hsum_le : q⁻¹ + 2⁻¹ ≤ (1 : ℝ≥0∞) := by
    have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    exact (add_le_add hq2' le_rfl).trans_eq h2
  have hs_inv : s⁻¹ = 1 - (q⁻¹ + 2⁻¹) := inv_inv _
  have hsub_add : q⁻¹ + 2⁻¹ + s⁻¹ = 1 := by
    rw [hs_inv, add_tsub_cancel_of_le hsum_le]
  let q' : ℝ≥0∞ := (2⁻¹ + s⁻¹)⁻¹
  have hq'_inv : q'⁻¹ = 2⁻¹ + s⁻¹ := inv_inv _
  have hqq' : q.HolderConjugate q' := by
    refine ⟨?_⟩
    rw [hq'_inv, ← add_assoc, hsub_add, inv_one]
  have hs0 : s ≠ 0 := by
    intro h0
    have := congrArg (·⁻¹) h0
    simp only [ENNReal.inv_zero, hs_inv] at this
    exact ENNReal.sub_ne_top (by norm_num) this
  have heLp_s2 : eLpNorm (fun x ↦ (charFun A x - charFun B x) * g x) q' μ ≤
      eLpNorm (fun x ↦ charFun A x - charFun B x) s μ * eLpNorm g 2 μ := by
    refine eLpNorm_smul_le_mul_eLpNorm (hpqr := ⟨by rw [hq'_inv, add_comm]⟩)
      ((aesm_charFun hA).sub (aesm_charFun hB)) hg.aestronglyMeasurable
  have heLp_full : ‖∫ x, f x * ((charFun A x - charFun B x) * g x) ∂μ‖ₑ ≤
      eLpNorm f q μ * (eLpNorm (fun x ↦ charFun A x - charFun B x) s μ * eLpNorm g 2 μ) := by
    calc ‖∫ x, f x * ((charFun A x - charFun B x) * g x) ∂μ‖ₑ
        ≤ eLpNorm f q μ * eLpNorm (fun x ↦ (charFun A x - charFun B x) * g x) q' μ := by
          change ‖∫ x, f x • ((charFun A x - charFun B x) * g x) ∂μ‖ₑ ≤ _
          exact TauCeti.enorm_integral_smul_le (p := q) (q := q')
      _ ≤ eLpNorm f q μ * (eLpNorm (fun x ↦ charFun A x - charFun B x) s μ * eLpNorm g 2 μ) := by
          gcongr
  have hchi_le : (eLpNorm (fun x ↦ charFun A x - charFun B x) s μ).toReal ≤
      (μ.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) := by
    by_cases hst : s = ⊤
    · have hexp0 : (1 / 2 : ℝ) - (q⁻¹).toReal = 0 := by
        have hs0' : s⁻¹ = 0 := by rw [hst, ENNReal.inv_top]
        rw [hs_inv] at hs0'
        have h1 : (1 : ℝ≥0∞) ≤ q⁻¹ + 2⁻¹ := tsub_eq_zero_iff_le.mp hs0'
        have h2 : q⁻¹ + 2⁻¹ = 1 := le_antisymm hsum_le h1
        have h3 : q⁻¹ = 2⁻¹ := by
          have h2' : 2⁻¹ + q⁻¹ = 2⁻¹ + 2⁻¹ := by
            rw [add_comm, h2, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          exact (ENNReal.add_right_inj (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mp h2'
        rw [h3]; norm_num
      rw [hexp0, Real.rpow_zero, hst]
      exact toReal_eLpNorm_diffChar_top_le_one hA hB
    · rw [toReal_eLpNorm_charFun_sub_eq μ hA hB hs0 hst]
      refine le_of_eq (congrArg ((μ.real (A ∆ B)) ^ ·) ?_)
      have h1 : (1 : ℝ≥0∞) = q⁻¹ + 2⁻¹ + s⁻¹ := hsub_add.symm
      have hs_toReal : s⁻¹.toReal = 1 / s.toReal := by
        rw [one_div, ENNReal.toReal_inv]
      have hne_top : q⁻¹ ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (hsum_le.trans' le_self_add)
      have hsum_real := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne_top, by simp⟩)
        (ENNReal.inv_ne_top.mpr hs0), ENNReal.toReal_add hne_top (by simp), ENNReal.toReal_one,
        hs_toReal] at hsum_real
      have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by simp [one_div]
      linarith
  have hfin : eLpNorm f q μ * (eLpNorm (fun x ↦ charFun A x - charFun B x) s μ * eLpNorm g 2 μ) ≠
      ⊤ := by
    refine ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.mul_ne_top ?_ hg.eLpNorm_ne_top)
    exact (memLp_charFun_sub hA hB s).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin heLp_full
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  have hcomm : ∫ x, (charFun A x - charFun B x) * (f x * g x) ∂μ =
      ∫ x, f x * ((charFun A x - charFun B x) * g x) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hcomm]
  calc |∫ x, f x * ((charFun A x - charFun B x) * g x) ∂μ|
      ≤ (eLpNorm f q μ).toReal *
          ((eLpNorm (fun x ↦ charFun A x - charFun B x) s μ).toReal * (eLpNorm g 2 μ).toReal) :=
        hreal
    _ ≤ (eLpNorm f q μ).toReal * ((μ.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) *
          (eLpNorm g 2 μ).toReal) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hchi_le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = (μ.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) *
          ((eLpNorm f q μ).toReal * (eLpNorm g 2 μ).toReal) := by ring

/-- Two-term Hölder estimate for `|∫ (χ_A - χ_B) * (p₁ u₂ - p₂ u₁)|` when `p₁, p₂ ∈ L^q` and
`u₁, u₂ ∈ L²`. -/
lemma diffChar_holder_two_pair {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {q : ℝ≥0∞} (hq : 2 ≤ q) {p₁ p₂ u₁ u₂ : Lp ℝ 2 (volume.restrict Ω)}
    (hp₁ : MemLp (p₁ : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω))
    (hp₂ : MemLp (p₂ : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)) :
    |∫ x, (charFun A x - charFun B x) * (p₁ x * u₂ x - p₂ x * u₁ x) ∂(volume.restrict Ω)| ≤
      ((volume.restrict Ω).real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) *
        ((eLpNorm (p₁ : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal * ‖u₂ - u₁‖ +
          (eLpNorm (p₁ - p₂ : EuclideanSpace ℝ (Fin d) → ℝ) q
            (volume.restrict Ω)).toReal * ‖u₁‖) := by
  let μ := volume.restrict Ω
  let _ : IsFiniteMeasure μ := hΩ.isFiniteMeasure_restrict
  have hi1 : Integrable (fun x ↦ (charFun A x - charFun B x) * (p₁ x * (u₂ - u₁) x)) μ :=
    integrable_diffChar_mul A B hA hB p₁ (u₂ - u₁)
  have hi2 : Integrable (fun x ↦ (charFun A x - charFun B x) * ((p₁ x - p₂ x) * u₁ x)) μ := by
    refine (integrable_diffChar_mul A B hA hB (p₁ - p₂) u₁).congr ?_
    filter_upwards [Lp.coeFn_sub p₁ p₂] with x hx
    rw [hx, Pi.sub_apply]
  have hsplit : ∫ x, (charFun A x - charFun B x) * (p₁ x * u₂ x - p₂ x * u₁ x) ∂μ =
      ∫ x, (charFun A x - charFun B x) * (p₁ x * (u₂ - u₁) x) ∂μ +
        ∫ x, (charFun A x - charFun B x) * ((p₁ x - p₂ x) * u₁ x) ∂μ := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u₂ u₁] with x hu
    rw [hu, Pi.sub_apply]
    ring
  have hp12_mem : MemLp (p₁ - p₂ : EuclideanSpace ℝ (Fin d) → ℝ) q μ := hp₁.sub hp₂
  have h1 := eLpNorm_diffChar_mul_le_holder hA hB hq hp₁ (Lp.memLp (u₂ - u₁))
  have h2 := eLpNorm_diffChar_mul_le_holder hA hB hq hp12_mem (Lp.memLp u₁)
  simp only [Pi.sub_apply] at h2
  rw [← Lp.norm_def] at h1 h2
  rw [hsplit]
  calc |∫ x, (charFun A x - charFun B x) * (p₁ x * (u₂ - u₁) x) ∂μ +
          ∫ x, (charFun A x - charFun B x) * ((p₁ x - p₂ x) * u₁ x) ∂μ|
      ≤ |∫ x, (charFun A x - charFun B x) * (p₁ x * (u₂ - u₁) x) ∂μ| +
          |∫ x, (charFun A x - charFun B x) * ((p₁ x - p₂ x) * u₁ x) ∂μ| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Weighted Cauchy-Schwarz linear bound: `w₁ a^2 + w₂ b^2 + c^2 ≤ D (a + b)` implies
`a + b + c ≤ 4 D / min 1 (min w₁ w₂)` for nonnegative `a, b, c, D`. -/
lemma sq_sum_le_const_mul_sum_of_weighted_sq {a b c D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hD : 0 ≤ D)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hineq : w₁ * a ^ 2 + w₂ * b ^ 2 + c ^ 2 ≤ D * (a + b)) :
    a + b + c ≤ 4 * D / min 1 (min w₁ w₂) := by
  let w : ℝ := min 1 (min w₁ w₂)
  have hw_pos : 0 < w := lt_min zero_lt_one (lt_min hw₁ hw₂)
  have hw_le1 : w ≤ 1 := min_le_left _ _
  have hw_lew1 : w ≤ w₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hw_lew2 : w ≤ w₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hnorm : w * (a ^ 2 + b ^ 2 + c ^ 2) ≤ w₁ * a ^ 2 + w₂ * b ^ 2 + c ^ 2 := by
    have h1 : w * a ^ 2 ≤ w₁ * a ^ 2 := mul_le_mul_of_nonneg_right hw_lew1 (sq_nonneg a)
    have h2 : w * b ^ 2 ≤ w₂ * b ^ 2 := mul_le_mul_of_nonneg_right hw_lew2 (sq_nonneg b)
    have h3 : w * c ^ 2 ≤ 1 * c ^ 2 := mul_le_mul_of_nonneg_right hw_le1 (sq_nonneg c)
    linarith
  have hcs : (a + b + c) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have hquad : w * (a + b + c) ^ 2 ≤ 4 * D * (a + b + c) := by
    calc w * (a + b + c) ^ 2
        ≤ w * (4 * (a ^ 2 + b ^ 2 + c ^ 2)) := mul_le_mul_of_nonneg_left hcs hw_pos.le
      _ = 4 * (w * (a ^ 2 + b ^ 2 + c ^ 2)) := by ring
      _ ≤ 4 * (D * (a + b)) := mul_le_mul_of_nonneg_left (hnorm.trans hineq) (by norm_num)
      _ ≤ 4 * (D * (a + b + c)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hD) (by norm_num)
          linarith
      _ = 4 * D * (a + b + c) := by ring
  rcases eq_or_lt_of_le (show 0 ≤ a + b + c by linarith) with h0 | hpos
  · rw [← h0]; positivity
  · have hlin : w * (a + b + c) ≤ 4 * D := by nlinarith
    exact (le_div_iff₀' hw_pos).mpr hlin

private lemma adjoint_sub_eLpNorm_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    (eLpNorm (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
        EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal ≤
      ‖sstarSLift hS‖ * ‖uA - uB‖ := by
  let μ := volume.restrict Ω
  have hchiA := chiMulCLM_eq_self_of_isSubproblemMin hg hminA
  have hchiB := chiMulCLM_eq_self_of_isSubproblemMin hg hminB
  have hadj_diff : adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB =
      S.adjoint (S (uA - uB)) := by
    rw [adjointOf_def, adjointOf_def, ← S.adjoint.map_sub]
    congr 1
    rw [stateOf_def, stateOf_def, hchiA, hchiB, S.map_sub]
    abel
  have hae : (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] ⇑(sstarSLift hS (uA - uB)) := by
    filter_upwards [Lp.coeFn_sub (adjointOf Ω S yd A hA uA) (adjointOf Ω S yd B hB uB),
      sstarSLift_coeFn hS (uA - uB)] with x hsub hlift
    have hx : (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB : Lp ℝ 2 μ) x =
        S.adjoint (S (uA - uB)) x := by
      rw [hadj_diff]
    change adjointOf Ω S yd A hA uA x - adjointOf Ω S yd B hB uB x = _
    rw [← Pi.sub_apply (⇑(adjointOf Ω S yd A hA uA)) (⇑(adjointOf Ω S yd B hB uB)),
      ← hsub, hx, ← hlift]
  calc (eLpNorm (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
        EuclideanSpace ℝ (Fin d) → ℝ) q μ).toReal
      = (eLpNorm ⇑(sstarSLift hS (uA - uB)) q μ).toReal :=
        congrArg ENNReal.toReal (eLpNorm_congr_ae hae)
    _ = ‖sstarSLift hS (uA - uB)‖ := (Lp.norm_def _).symm
    _ ≤ ‖sstarSLift hS‖ * ‖uA - uB‖ := (sstarSLift hS).le_opNorm (uA - uB)

/-- **Hölder stability of subproblem solutions** (Theorem 3.3, `top.tex:614–622`): under
`(A1)`–`(A5)` (for `6 < q ≤ ∞`, with exponent `(1/2 : ℝ) - (q⁻¹).toReal`, resolving `1/q = 0` at
`q = ⊤`), for all measurable `A, B ⊆ Ω` and minimizers `(uA, yA, pA)`, `(uB, yB, pB)`,
`‖pA - pB‖_{L^q} + ‖uA - uB‖_{L²} + ‖yB - yA‖_Y ≤ stabilityConstK hS μ * |A ∆ B|^(1/2 - 1/q)`. -/
theorem thm_stability {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    (eLpNorm (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
        EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal +
      ‖uA - uB‖ + ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ≤
      stabilityConstK hS μ *
        ((volume.restrict Ω).real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let pA := adjointOf Ω S yd A hA uA
  let pB := adjointOf Ω S yd B hB uB
  let yA := stateOf Ω S A hA uA
  let yB := stateOf Ω S B hB uB
  have hq2 : (2 : ℝ≥0∞) ≤ q :=
    le_trans (by norm_num : (2 : ℝ≥0∞) ≤ 6) hS.six_lt_q.le
  obtain ⟨-, -, -, hpA_mem, hpA_P2, -⟩ := cor_linfty_bound hΩ hg hμ hS hminA
  obtain ⟨-, -, -, hpB_mem, -, -⟩ := cor_linfty_bound hΩ hg hμ hS hminB
  have huyA := lem_bound_uy hg hμ hminA
  have huA_M : ‖uA‖ ≤ boundM yd μ := by linarith [norm_nonneg (yA - yd)]
  have hp_lift := adjoint_sub_eLpNorm_le hg hS hA hB hminA hminB
  let pNorm : ℝ := (eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal
  have hpNorm_nonneg : 0 ≤ pNorm := ENNReal.toReal_nonneg
  let μ' : ℝ := min (μ / 2) ((μ / 2) / (‖sstarSLift hS‖ + 1) ^ 2)
  have hn1_pos : 0 < ‖sstarSLift hS‖ + 1 := by positivity
  have hμ'_pos : 0 < μ' := lt_min (half_pos hμ.mu_pos)
    (div_pos (half_pos hμ.mu_pos) (sq_pos_of_pos hn1_pos))
  have hw_p : μ' * pNorm ^ 2 ≤ (μ / 2) * ‖uB - uA‖ ^ 2 := by
    have hp_le1 : pNorm ≤ (‖sstarSLift hS‖ + 1) * ‖uB - uA‖ := by
      rw [norm_sub_rev]
      exact hp_lift.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hsq : pNorm ^ 2 ≤ (‖sstarSLift hS‖ + 1) ^ 2 * ‖uB - uA‖ ^ 2 := by
      calc pNorm ^ 2 ≤ ((‖sstarSLift hS‖ + 1) * ‖uB - uA‖) ^ 2 :=
            pow_le_pow_left₀ hpNorm_nonneg hp_le1 2
        _ = (‖sstarSLift hS‖ + 1) ^ 2 * ‖uB - uA‖ ^ 2 := mul_pow _ _ 2
    have hμ'_div : μ' ≤ (μ / 2) / (‖sstarSLift hS‖ + 1) ^ 2 := min_le_right _ _
    have hμ_pos := hμ.mu_pos
    calc μ' * pNorm ^ 2
        ≤ ((μ / 2) / (‖sstarSLift hS‖ + 1) ^ 2) * ((‖sstarSLift hS‖ + 1) ^ 2 * ‖uB - uA‖ ^ 2) :=
          mul_le_mul hμ'_div hsq (sq_nonneg _) (by positivity)
      _ = (μ / 2) * ‖uB - uA‖ ^ 2 := by field_simp [hn1_pos.ne']
  have hw_u : μ' * ‖uB - uA‖ ^ 2 ≤ (μ / 2) * ‖uB - uA‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hdiff_uy := lem_diff_uy hΩ hg hμ.toIsStrongConvexCost hA hB hminA hminB
  have hholder := (le_abs_self _).trans
    (diffChar_holder_two_pair hΩ hA hB hq2 (u₁ := uA) (u₂ := uB) hpA_mem hpB_mem)
  have hD_le : (eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal * ‖uB - uA‖ +
      pNorm * ‖uA‖ ≤ (boundP hS μ / 2 + boundM yd μ) * (pNorm + ‖uB - uA‖) := by
    have hP_pos : 0 ≤ boundP hS μ / 2 := by linarith [boundP_pos hS μ]
    have hM_pos : 0 ≤ boundM yd μ := (boundM_pos yd μ).le
    nlinarith [norm_nonneg (uB - uA)]
  let rpowTerm : ℝ := (μ_vol.real (A ∆ B)) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal)
  have hrpow_nn : 0 ≤ rpowTerm := Real.rpow_nonneg measureReal_nonneg _
  have hineq_sq : μ' * pNorm ^ 2 + μ' * ‖uB - uA‖ ^ 2 + ‖yB - yA‖ ^ 2 ≤
      (rpowTerm * (boundP hS μ / 2 + boundM yd μ)) * (pNorm + ‖uB - uA‖) := by
    calc μ' * pNorm ^ 2 + μ' * ‖uB - uA‖ ^ 2 + ‖yB - yA‖ ^ 2
        ≤ (μ / 2) * ‖uB - uA‖ ^ 2 + (μ / 2) * ‖uB - uA‖ ^ 2 + ‖yB - yA‖ ^ 2 := by linarith
      _ = μ * ‖uB - uA‖ ^ 2 + ‖yB - yA‖ ^ 2 := by ring
      _ ≤ ∫ x, (charFun A x - charFun B x) * (pA x * uB x - pB x * uA x) ∂μ_vol := hdiff_uy
      _ ≤ rpowTerm * ((eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal * ‖uB - uA‖ +
            pNorm * ‖uA‖) := hholder
      _ ≤ rpowTerm * ((boundP hS μ / 2 + boundM yd μ) * (pNorm + ‖uB - uA‖)) :=
            mul_le_mul_of_nonneg_left hD_le hrpow_nn
      _ = (rpowTerm * (boundP hS μ / 2 + boundM yd μ)) * (pNorm + ‖uB - uA‖) := by ring
  have hsum := sq_sum_le_const_mul_sum_of_weighted_sq hpNorm_nonneg (norm_nonneg (uB - uA))
    (norm_nonneg (yB - yA)) (mul_nonneg hrpow_nn (by linarith [boundP_pos hS μ, boundM_pos yd μ]))
    hμ'_pos hμ'_pos hineq_sq
  have hmin_idem : min 1 (min μ' μ') = min 1 μ' := by simp [min_self]
  rw [hmin_idem] at hsum
  have hn2_ge1 : 1 ≤ ‖sstarSLift hS‖ + 2 := by linarith [norm_nonneg (sstarSLift hS)]
  have hmain_le : pNorm + ‖uA - uB‖ + ‖yB - yA‖ ≤
      (‖sstarSLift hS‖ + 2) *
        (4 * (rpowTerm * (boundP hS μ / 2 + boundM yd μ)) / min 1 μ') := by
    have heq_norm : ‖uA - uB‖ = ‖uB - uA‖ := norm_sub_rev uA uB
    have hsum_pos : 0 ≤ 4 * (rpowTerm * (boundP hS μ / 2 + boundM yd μ)) / min 1 μ' := by
      have hm_pos : 0 < min 1 μ' := lt_min zero_lt_one hμ'_pos
      have hP_pos := boundP_pos hS μ
      have hM_pos := boundM_pos yd μ
      positivity
    calc pNorm + ‖uA - uB‖ + ‖yB - yA‖
        = pNorm + ‖uB - uA‖ + ‖yB - yA‖ := by rw [heq_norm]
      _ ≤ 4 * (rpowTerm * (boundP hS μ / 2 + boundM yd μ)) / min 1 μ' := hsum
      _ = 1 * (4 * (rpowTerm * (boundP hS μ / 2 + boundM yd μ)) / min 1 μ') := (one_mul _).symm
      _ ≤ (‖sstarSLift hS‖ + 2) *
            (4 * (rpowTerm * (boundP hS μ / 2 + boundM yd μ)) / min 1 μ') :=
          mul_le_mul_of_nonneg_right hn2_ge1 hsum_pos
  calc pNorm + ‖uA - uB‖ + ‖yB - yA‖
      ≤ (‖sstarSLift hS‖ + 2) *
          (4 * (rpowTerm * (boundP hS μ / 2 + boundM yd μ)) / min 1 μ') := hmain_le
    _ = stabilityConstK hS μ * rpowTerm := by
        rw [stabilityConstK_def]
        dsimp only
        ring

/-- Single-factor $L^1 \to L^q$ Hölder bound for `|∫ (χ_A - χ_B) * f|` with `f ∈ L^{q/2}` and
`2 ≤ q`. -/
lemma integral_diffChar_sub_barH_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    {q : ℝ≥0∞} (hq : 2 ≤ q) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f (q / 2) (volume.restrict Ω)) :
    |∫ x, (charFun A x - charFun B x) * f x ∂(volume.restrict Ω)| ≤
      ((volume.restrict Ω).real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) *
        (eLpNorm f (q / 2) (volume.restrict Ω)).toReal := by
  let μ := volume.restrict Ω
  let _ : IsFiniteMeasure μ := hΩ.isFiniteMeasure_restrict
  let q2 : ℝ≥0∞ := q / 2
  let s : ℝ≥0∞ := (1 - q2⁻¹)⁻¹
  have hq2_ge1 : 1 ≤ q2 := by
    change 1 ≤ q / 2
    rcases eq_or_ne q ⊤ with rfl | hqt
    · rw [ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      exact le_top
    · rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
      exact hq
  have hq2_inv_le1 : q2⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq2_ge1
  have hs_inv : s⁻¹ = 1 - q2⁻¹ := inv_inv _
  have hqq2 : q2.HolderConjugate s := by
    refine ⟨?_⟩
    rw [hs_inv, add_tsub_cancel_of_le hq2_inv_le1, inv_one]
  have heLp_full : ‖∫ x, (charFun A x - charFun B x) • f x ∂μ‖ₑ ≤
      eLpNorm (fun x ↦ charFun A x - charFun B x) s μ * eLpNorm f q2 μ :=
    TauCeti.enorm_integral_smul_le (p := s) (q := q2)
  have hs0 : s ≠ 0 := by
    intro h0
    have := congrArg (·⁻¹) h0
    simp only [ENNReal.inv_zero, hs_inv] at this
    exact ENNReal.sub_ne_top (by norm_num) this
  have hchi_le : (eLpNorm (fun x ↦ charFun A x - charFun B x) s μ).toReal ≤
      (μ.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) := by
    have hinv_q2 : (q2⁻¹).toReal = 2 * (q⁻¹).toReal := by
      dsimp only [q2]
      rcases eq_or_ne q ⊤ with rfl | hqt
      · rw [ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
        simp
      · rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          inv_inv, ENNReal.toReal_mul]
        norm_num
    by_cases hst : s = ⊤
    · have hs_inv0 : s⁻¹ = 0 := by rw [hst, ENNReal.inv_top]
      have hq2_inv1 : q2⁻¹ = 1 := by
        have h1 := hqq2.inv_add_inv_eq_one
        rwa [hs_inv0, add_zero] at h1
      have h1_eq : 1 - 2 * (q⁻¹).toReal = 0 := by
        rw [← hinv_q2, hq2_inv1, ENNReal.toReal_one, sub_self]
      rw [h1_eq, Real.rpow_zero, hst]
      exact toReal_eLpNorm_diffChar_top_le_one hA hB
    · rw [toReal_eLpNorm_charFun_sub_eq μ hA hB hs0 hst]
      refine le_of_eq (congrArg ((μ.real (A ∆ B)) ^ ·) ?_)
      have h1 := hqq2.inv_add_inv_eq_one
      have hq2_nt : q2⁻¹ ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq2_inv_le1
      have hs_nt : s⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hs0
      have hinv_s : (s⁻¹).toReal = 1 / s.toReal := by rw [one_div, ENNReal.toReal_inv]
      have hreal := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add hq2_nt hs_nt, ENNReal.toReal_one, hinv_s] at hreal
      linarith [hinv_q2]
  have hfin : eLpNorm (fun x ↦ charFun A x - charFun B x) s μ * eLpNorm f q2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top (memLp_charFun_sub hA hB s).eLpNorm_ne_top hf.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin heLp_full
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hreal
  simp only [smul_eq_mul] at hreal
  calc |∫ x, (charFun A x - charFun B x) * f x ∂μ|
      ≤ (eLpNorm (fun x ↦ charFun A x - charFun B x) s μ).toReal * (eLpNorm f q2 μ).toReal :=
        hreal
    _ ≤ (μ.real (A ∆ B)) ^ (1 - 2 * (q⁻¹).toReal) * (eLpNorm f q2 μ).toReal :=
        mul_le_mul_of_nonneg_right hchi_le ENNReal.toReal_nonneg

end PerturbationAndStability

end Papers.arxiv_2211_12246

end

end
