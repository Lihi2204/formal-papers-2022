module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v1), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.HypergradientBounds

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain 3-Agent Stochastic Witness (`arXiv:2212.02376v1`)

Concrete non-degenerate 3-agent heterogeneous stochastic bilevel problem over the 3-node path graph
witnessing joint satisfiability of all assumptions of `arXiv:2212.02376v1`, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.witnessNet`, `Papers.arxiv_2212_02376.witnessNet_lam_pos`,
  `Papers.arxiv_2212_02376.witnessNet_lam_lt_one`.
* `Papers.arxiv_2212_02376.witnessPiF`, `Papers.arxiv_2212_02376.witnessPiG`,
  `Papers.arxiv_2212_02376.rad`, `Papers.arxiv_2212_02376.witnessFStoch`,
  `Papers.arxiv_2212_02376.witnessGStoch`, `Papers.arxiv_2212_02376.witnessProblem`,
  `Papers.arxiv_2212_02376.witnessParams`.
* `Papers.arxiv_2212_02376.witness_upperLevel`, `Papers.arxiv_2212_02376.witness_lowerLevel`,
  `Papers.arxiv_2212_02376.witness_oracle`, `Papers.arxiv_2212_02376.witness_stochObj`,
  `Papers.arxiv_2212_02376.witness_stochGrad`, `Papers.arxiv_2212_02376.witness_L_f_pos`,
  `Papers.arxiv_2212_02376.witness_μ_g_lt_L_g`,
  `Papers.arxiv_2212_02376.witness_globalUpperObj_ge`,
  `Papers.arxiv_2212_02376.witness_heterogeneous`,
  `Papers.arxiv_2212_02376.witness_stochastic_f`,
  `Papers.arxiv_2212_02376.witness_stochastic_g`.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec5_ConvergenceAnalysis.tex:58-163` (`\label{asmp_up}`–`\label{asmp_sg}`):
  3-agent heterogeneous stochastic witness and joint assumption verification (`witness_*`).
-/

public section

open MeasureTheory Set Optimization.Bilevel
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

/-! ### 1. Private Scalar Calculus and `WithLp 2` Norm Helpers -/

section Helpers

private lemma abs_fst_le_withLp_two (x y : ℝ) : |x| ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  have hsq : |x| ^ 2 ≤ ‖WithLp.toLp 2 (x, y)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2
    linarith [sq_nonneg ‖y‖]
  nlinarith [abs_nonneg x, norm_nonneg (WithLp.toLp 2 (x, y))]

private lemma abs_snd_le_withLp_two (x y : ℝ) : |y| ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  have hsq : |y| ^ 2 ≤ ‖WithLp.toLp 2 (x, y)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2
    linarith [sq_nonneg ‖x‖]
  nlinarith [abs_nonneg y, norm_nonneg (WithLp.toLp 2 (x, y))]

private lemma hasGradientAt_real_iff_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} :
    HasGradientAt f d x ↔ HasDerivAt f d x := by
  rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.hasDerivAt
  · convert h.hasFDerivAt using 1
    ext
    simp

private lemma partialGradX_of_hasDerivAt {f : ℝ → ℝ → ℝ} {x y d : ℝ}
    (hd : HasDerivAt (fun x' ↦ f x' y) d x) :
    partialGradX f x y = d := by
  rw [partialGradX_apply]
  exact (hasGradientAt_real_iff_hasDerivAt.mpr hd).gradient

private lemma partialGradY_of_hasDerivAt {f : ℝ → ℝ → ℝ} {x y d : ℝ}
    (hd : HasDerivAt (f x) d y) :
    partialGradY f x y = d := by
  rw [partialGradY_apply]
  exact (hasGradientAt_real_iff_hasDerivAt.mpr hd).gradient

private lemma partialHessXY_of_deriv {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x y d : ℝ}
    (hgrad : ∀ x', gradient (g x') y = φ x') (hd : HasDerivAt φ d x) :
    partialHessXY g x y = d • ContinuousLinearMap.id ℝ ℝ := by
  rw [partialHessXY_apply, show (fun x' ↦ gradient (g x') y) = φ from funext hgrad]
  have hfd : fderiv ℝ φ x = d • ContinuousLinearMap.id ℝ ℝ := by
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
  rw [hfd, map_smul, ContinuousLinearMap.adjoint_id]

private lemma partialHessYY_of_deriv {g : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {x y d : ℝ}
    (hgrad : ∀ y', gradient (g x) y' = ψ y') (hd : HasDerivAt ψ d y) :
    partialHessYY g x y = d • ContinuousLinearMap.id ℝ ℝ := by
  rw [partialHessYY_apply, show gradient (g x) = ψ from funext hgrad]
  rw [hd.hasFDerivAt.fderiv]
  ext
  simp

private lemma contDiff_withLp_of_prod {n : WithTop ℕ∞} {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (fun z : WithLp 2 (ℝ × ℝ) ↦ φ (z.fst, z.snd)) :=
  hφ.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff

private lemma norm_neumannProdCLM_le_one {K : ℕ} (L_g : ℝ) (H : Fin (K + 1) → (ℝ →L[ℝ] ℝ))
    (hbound : ∀ j, ‖ContinuousLinearMap.id ℝ ℝ - L_g⁻¹ • H j‖ ≤ 1) (k : Fin K) :
    ‖neumannProdCLM L_g H k‖ ≤ 1 := by
  rw [neumannProdCLM_def]
  change ‖(List.ofFn fun j : Fin k.val ↦
    ContinuousLinearMap.id ℝ ℝ - L_g⁻¹ • H ⟨j.val + 1, by omega⟩).prod‖ ≤ 1
  have hprod : ∀ l : List (ℝ →L[ℝ] ℝ), (∀ B ∈ l, ‖B‖ ≤ 1) → ‖l.prod‖ ≤ 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hl
      rw [List.prod_cons]
      have hsub : ‖b * bs.prod‖ ≤ ‖b‖ * ‖bs.prod‖ :=
        ContinuousLinearMap.opNorm_comp_le b bs.prod
      have hmul : ‖b‖ * ‖bs.prod‖ ≤ 1 * 1 :=
        mul_le_mul hl.1 (ih hl.2) (norm_nonneg _) zero_le_one
      linarith
  refine hprod _ fun B hB ↦ ?_
  rw [List.mem_ofFn] at hB
  rcases hB with ⟨j, rfl⟩
  exact hbound _

end Helpers

/-! ### 1. Non-Degenerate 3-Agent Stochastic Intended-Domain Witness -/

/-- Canonical 3-agent Metropolis consensus network on the path graph `0 — 1 — 2`. -/
noncomputable def witnessNet : ConsensusNetwork (Fin 3) :=
  metropolisConsensusNetwork SimpleGraph.pathGraphFin3

theorem witnessNet_def :
    witnessNet = metropolisConsensusNetwork SimpleGraph.pathGraphFin3 := by rfl

/-- The 3-agent path consensus network has strictly positive spectral radius parameter `λ > 0`. -/
theorem witnessNet_lam_pos : 0 < witnessNet.lam := by
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  rw [ConsensusNetwork.lam_of_two_le_card witnessNet hcard]
  have hcongr : ∀ {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ} (h1 : M₁.IsHermitian) (h2 : M₂.IsHermitian)
      (hc1 hc2 : 2 ≤ Fintype.card (Fin 3)), M₁ = M₂ →
      Matrix.secondEigenvalueNorm h1 hc1 = Matrix.secondEigenvalueNorm h2 hc2 := by
    rintro M _ h1 h2 hc1 hc2 rfl; rfl
  rw [hcongr witnessNet.isHermitian
    SimpleGraph.pathGraphFin3.isHermitian_metropolisConsensusMatrix
    hcard (by decide) (by rw [witnessNet_def, metropolisConsensusNetwork_M])]
  exact SimpleGraph.secondEigenvalueNorm_pathGraphFin3_pos

/-- The 3-agent path consensus network has strictly contractive parameter `λ < 1`. -/
theorem witnessNet_lam_lt_one : witnessNet.lam < 1 := by
  rw [witnessNet_def]
  exact metropolisConsensusNetwork_lam_lt_one SimpleGraph.connected_pathGraphFin3

/-- Uniform Rademacher sample distribution on `Fin 2` for the upper-level oracle. -/
noncomputable def witnessPiF : Fin 3 → Measure (Fin 2) :=
  fun _ ↦ uniformFinMeasure 2

@[simp]
theorem witnessPiF_apply (i : Fin 3) : witnessPiF i = uniformFinMeasure 2 := by rfl

/-- Uniform Rademacher sample distribution on `Fin 2` for the lower-level oracle. -/
noncomputable def witnessPiG : Fin 3 → Measure (Fin 2) :=
  fun _ ↦ uniformFinMeasure 2

@[simp]
theorem witnessPiG_apply (i : Fin 3) : witnessPiG i = uniformFinMeasure 2 := by rfl

/-- Symmetric Rademacher sign map on `Fin 2` (`0 ↦ 1`, `1 ↦ -1`). -/
def rad (b : Fin 2) : ℝ :=
  if b = 0 then 1 else -1

@[simp]
theorem rad_zero : rad 0 = 1 := by rfl

@[simp]
theorem rad_one : rad 1 = -1 := by rfl

/-- Samplewise upper-level objective `f_i(x, y; ξ)` with heterogeneous lower-level coupling and
symmetric Rademacher upper-level perturbation. -/
noncomputable def witnessFStoch (i : Fin 3) (ξ : Fin 2) (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2 + (1 + (i : ℝ) / 4) * Real.sin y + (1 / 4 : ℝ) * rad ξ * Real.sin x

@[simp]
theorem witnessFStoch_apply (i : Fin 3) (ξ : Fin 2) (x y : ℝ) :
    witnessFStoch i ξ x y =
      (1 / 2 : ℝ) * x ^ 2 + (1 + (i : ℝ) / 4) * Real.sin y +
        (1 / 4 : ℝ) * rad ξ * Real.sin x := by
  rfl

/-- Samplewise lower-level objective `g_i(x, y; ζ)` with heterogeneous cross-coupling and
symmetric Rademacher lower-level perturbation. -/
noncomputable def witnessGStoch (i : Fin 3) (ζ : Fin 2) (x y : ℝ) : ℝ :=
  y ^ 2 - ((1 + (i : ℝ) / 4) / 2) * x * y + (1 / 4 : ℝ) * rad ζ * Real.sin y

@[simp]
theorem witnessGStoch_apply (i : Fin 3) (ζ : Fin 2) (x y : ℝ) :
    witnessGStoch i ζ x y =
      y ^ 2 - ((1 + (i : ℝ) / 4) / 2) * x * y + (1 / 4 : ℝ) * rad ζ * Real.sin y := by
  rfl

/-- Expected 3-agent decentralized bilevel problem matching `𝔼[witnessFStoch]` and
`𝔼[witnessGStoch]`. -/
noncomputable def witnessProblem : DecentralizedBilevelProblem (Fin 3) ℝ ℝ where
  f i x y := (1 / 2 : ℝ) * x ^ 2 + (1 + (i : ℝ) / 4) * Real.sin y
  g i x y := y ^ 2 - ((1 + (i : ℝ) / 4) / 2) * x * y

@[simp]
theorem witnessProblem_f (i : Fin 3) (x y : ℝ) :
    witnessProblem.f i x y = (1 / 2 : ℝ) * x ^ 2 + (1 + (i : ℝ) / 4) * Real.sin y := by rfl

@[simp]
theorem witnessProblem_g (i : Fin 3) (x y : ℝ) :
    witnessProblem.g i x y = y ^ 2 - ((1 + (i : ℝ) / 4) / 2) * x * y := by rfl

/-- Explicit regularity and variance parameters for the 3-agent witness at Neumann truncation
depth `K`. -/
def witnessParams (K : ℕ) : BilevelParams where
  L_fx := 2
  L_fy := 2
  C_fy := 2
  μ_g := 1
  L_g := 4
  L_gxy := 0
  L_gyy := 1
  C_gxy := 1
  σ_f := 5 + (K : ℝ)
  σ_g := 1

theorem witnessParams_def (K : ℕ) :
    witnessParams K =
      { L_fx := 2, L_fy := 2, C_fy := 2, μ_g := 1, L_g := 4,
        L_gxy := 0, L_gyy := 1, C_gxy := 1, σ_f := 5 + (K : ℝ), σ_g := 1 } := by rfl

section WitnessDerivatives

private lemma witness_coeff_bounds (i : Fin 3) :
    (1 : ℝ) ≤ 1 + (i : ℝ) / 4 ∧ 1 + (i : ℝ) / 4 ≤ 3 / 2 := by
  fin_cases i <;> norm_num

private lemma abs_rad (b : Fin 2) : |rad b| = 1 := by
  fin_cases b <;> norm_num

private lemma witnessFStoch_gradX (i : Fin 3) (ξ : Fin 2) (x y : ℝ) :
    partialGradX (witnessFStoch i ξ) x y = x + (1 / 4 : ℝ) * rad ξ * Real.cos x := by
  refine partialGradX_of_hasDerivAt ?_
  have h1 : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * x' ^ 2) x x := by
    simpa using (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
  have h2 : HasDerivAt (fun x' : ℝ ↦ (1 / 4 : ℝ) * rad ξ * Real.sin x')
      ((1 / 4 : ℝ) * rad ξ * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul _
  simpa [witnessFStoch_apply] using (h1.add_const ((1 + (i : ℝ) / 4) * Real.sin y)).fun_add h2

private lemma witnessFStoch_gradY (i : Fin 3) (ξ : Fin 2) (x y : ℝ) :
    partialGradY (witnessFStoch i ξ) x y = (1 + (i : ℝ) / 4) * Real.cos y := by
  refine partialGradY_of_hasDerivAt ?_
  have h1 : HasDerivAt (fun y' : ℝ ↦ (1 + (i : ℝ) / 4) * Real.sin y')
      ((1 + (i : ℝ) / 4) * Real.cos y) y :=
    (Real.hasDerivAt_sin y).const_mul _
  have h2 := ((h1.const_add ((1 / 2 : ℝ) * x ^ 2)).add_const
    ((1 / 4 : ℝ) * rad ξ * Real.sin x))
  convert h2 using 1
  ext y'
  simp [witnessFStoch_apply]

private lemma witnessF_gradX (i : Fin 3) (x y : ℝ) :
    partialGradX (witnessProblem.f i) x y = x := by
  refine partialGradX_of_hasDerivAt ?_
  have h1 : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * x' ^ 2) x x := by
    simpa using (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
  simpa [witnessProblem_f] using h1.add_const ((1 + (i : ℝ) / 4) * Real.sin y)

private lemma witnessF_gradY (i : Fin 3) (x y : ℝ) :
    partialGradY (witnessProblem.f i) x y = (1 + (i : ℝ) / 4) * Real.cos y := by
  refine partialGradY_of_hasDerivAt ?_
  have hfun : witnessProblem.f i x =
      fun y' : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + (1 + (i : ℝ) / 4) * Real.sin y' :=
    funext (witnessProblem_f i x)
  rw [hfun]
  have h1 : HasDerivAt (fun y' : ℝ ↦ (1 + (i : ℝ) / 4) * Real.sin y')
      ((1 + (i : ℝ) / 4) * Real.cos y) y :=
    (Real.hasDerivAt_sin y).const_mul _
  exact h1.const_add ((1 / 2 : ℝ) * x ^ 2)

private lemma witnessGStoch_gradY (i : Fin 3) (ζ : Fin 2) (x y : ℝ) :
    partialGradY (witnessGStoch i ζ) x y =
      2 * y - ((1 + (i : ℝ) / 4) / 2) * x + (1 / 4 : ℝ) * rad ζ * Real.cos y := by
  refine partialGradY_of_hasDerivAt ?_
  have hfun : witnessGStoch i ζ x = fun y' : ℝ ↦
      y' ^ 2 - ((1 + (i : ℝ) / 4) / 2) * x * y' + (1 / 4 : ℝ) * rad ζ * Real.sin y' :=
    funext (witnessGStoch_apply i ζ x)
  rw [hfun]
  have h1 : HasDerivAt (fun y' : ℝ ↦ y' ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have h2 : HasDerivAt (fun y' : ℝ ↦ ((1 + (i : ℝ) / 4) / 2) * x * y')
      (((1 + (i : ℝ) / 4) / 2) * x) y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul (((1 + (i : ℝ) / 4) / 2) * x)
  have h3 : HasDerivAt (fun y' : ℝ ↦ (1 / 4 : ℝ) * rad ζ * Real.sin y')
      ((1 / 4 : ℝ) * rad ζ * Real.cos y) y :=
    (Real.hasDerivAt_sin y).const_mul _
  convert (h1.fun_sub h2).fun_add h3 using 1

private lemma witnessG_gradY (i : Fin 3) (x y : ℝ) :
    partialGradY (witnessProblem.g i) x y = 2 * y - ((1 + (i : ℝ) / 4) / 2) * x := by
  refine partialGradY_of_hasDerivAt ?_
  have hfun : witnessProblem.g i x = fun y' : ℝ ↦ y' ^ 2 - ((1 + (i : ℝ) / 4) / 2) * x * y' :=
    funext (witnessProblem_g i x)
  rw [hfun]
  have h1 : HasDerivAt (fun y' : ℝ ↦ y' ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have h2 : HasDerivAt (fun y' : ℝ ↦ ((1 + (i : ℝ) / 4) / 2) * x * y')
      (((1 + (i : ℝ) / 4) / 2) * x) y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul (((1 + (i : ℝ) / 4) / 2) * x)
  convert h1.fun_sub h2 using 1

private lemma witnessGStoch_hessXY (i : Fin 3) (ζ : Fin 2) (x y : ℝ) :
    partialHessXY (witnessGStoch i ζ) x y =
      (-((1 + (i : ℝ) / 4) / 2)) • ContinuousLinearMap.id ℝ ℝ := by
  refine partialHessXY_of_deriv (fun x' ↦ by
    rw [← partialGradY_apply, witnessGStoch_gradY]) ?_
  have hd : HasDerivAt (fun x' : ℝ ↦ ((1 + (i : ℝ) / 4) / 2) * x')
      ((1 + (i : ℝ) / 4) / 2) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((1 + (i : ℝ) / 4) / 2)
  have hd2 := ((hasDerivAt_const x (2 * y)).fun_sub hd).add_const
    ((1 / 4 : ℝ) * rad ζ * Real.cos y)
  simpa only [zero_sub, add_zero] using hd2

private lemma witnessG_hessXY (i : Fin 3) (x y : ℝ) :
    partialHessXY (witnessProblem.g i) x y =
      (-((1 + (i : ℝ) / 4) / 2)) • ContinuousLinearMap.id ℝ ℝ := by
  refine partialHessXY_of_deriv (fun x' ↦ by
    rw [← partialGradY_apply, witnessG_gradY]) ?_
  have hd : HasDerivAt (fun x' : ℝ ↦ ((1 + (i : ℝ) / 4) / 2) * x')
      ((1 + (i : ℝ) / 4) / 2) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((1 + (i : ℝ) / 4) / 2)
  simpa only [zero_sub] using (hasDerivAt_const x (2 * y)).fun_sub hd

private lemma witnessGStoch_hessYY (i : Fin 3) (ζ : Fin 2) (x y : ℝ) :
    partialHessYY (witnessGStoch i ζ) x y =
      (2 - (1 / 4 : ℝ) * rad ζ * Real.sin y) • ContinuousLinearMap.id ℝ ℝ := by
  refine partialHessYY_of_deriv (fun y' ↦ by
    rw [← partialGradY_apply, witnessGStoch_gradY]) ?_
  have h1 : HasDerivAt (fun y' : ℝ ↦ 2 * y') 2 y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul 2
  have h2 : HasDerivAt (fun y' : ℝ ↦ (1 / 4 : ℝ) * rad ζ * Real.cos y')
      ((1 / 4 : ℝ) * rad ζ * (-Real.sin y)) y :=
    (Real.hasDerivAt_cos y).const_mul _
  simpa only [mul_neg, ← sub_eq_add_neg] using
    (h1.sub_const (((1 + (i : ℝ) / 4) / 2) * x)).fun_add h2

private lemma witnessG_hessYY (i : Fin 3) (x y : ℝ) :
    partialHessYY (witnessProblem.g i) x y = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  refine partialHessYY_of_deriv (fun y' ↦ by
    rw [← partialGradY_apply, witnessG_gradY]) ?_
  have h1 : HasDerivAt (fun y' : ℝ ↦ 2 * y') 2 y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul 2
  exact h1.sub_const (((1 + (i : ℝ) / 4) / 2) * x)

end WitnessDerivatives

/-- `UpperLevelAssumption` holds for `witnessProblem.f` and `witnessParams K`. -/
theorem witness_upperLevel (K : ℕ) :
    UpperLevelAssumption witnessProblem.f (witnessParams K) := by
  refine ⟨by norm_num [witnessParams_def], by norm_num [witnessParams_def],
    by norm_num [witnessParams_def], ?_, ?_, ?_, ?_⟩
  · intro i
    refine contDiff_withLp_of_prod (φ := fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * p.1 ^ 2 + (1 + (i : ℝ) / 4) * Real.sin p.2) ?_
    fun_prop
  · intro i x₁ y₁ x₂ y₂
    rw [witnessF_gradX, witnessF_gradX, witnessParams_def]
    simpa [Real.norm_eq_abs] using
      calc |x₁ - x₂| ≤ ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := abs_fst_le_withLp_two _ _
        _ ≤ 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
            linarith [norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))]
  · intro i x₁ y₁ x₂ y₂
    rw [witnessF_gradY, witnessF_gradY, witnessParams_def, ← mul_sub, Real.norm_eq_abs, abs_mul]
    have hcoeff := (witness_coeff_bounds i).2
    have hcoeff0 : 0 ≤ 1 + (i : ℝ) / 4 := by linarith [(witness_coeff_bounds i).1]
    rw [abs_of_nonneg hcoeff0]
    calc (1 + (i : ℝ) / 4) * |Real.cos y₁ - Real.cos y₂|
        ≤ (3 / 2 : ℝ) * |y₁ - y₂| :=
          mul_le_mul hcoeff (Real.abs_cos_sub_cos_le y₁ y₂) (abs_nonneg _) (by norm_num)
      _ ≤ 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
          nlinarith [abs_snd_le_withLp_two (x₁ - x₂) (y₁ - y₂),
            norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))]
  · intro i x y
    rw [witnessF_gradY, witnessParams_def, Real.norm_eq_abs, abs_mul]
    have hcoeff0 : 0 ≤ 1 + (i : ℝ) / 4 := by linarith [(witness_coeff_bounds i).1]
    rw [abs_of_nonneg hcoeff0]
    nlinarith [(witness_coeff_bounds i).2, Real.abs_cos_le_one y]

/-- `LowerLevelAssumption` holds for `witnessProblem.g` and `witnessParams K`. -/
theorem witness_lowerLevel (K : ℕ) :
    LowerLevelAssumption witnessProblem.g (witnessParams K) := by
  refine ⟨by norm_num [witnessParams_def], by norm_num [witnessParams_def],
    by norm_num [witnessParams_def], by norm_num [witnessParams_def],
    by norm_num [witnessParams_def], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine contDiff_withLp_of_prod (φ := fun p : ℝ × ℝ ↦
      p.2 ^ 2 - ((1 + (i : ℝ) / 4) / 2) * p.1 * p.2) ?_
    fun_prop
  · intro i x₁ y₁ x₂ y₂
    rw [witnessG_gradY, witnessG_gradY, witnessParams_def, Real.norm_eq_abs]
    have hcoeff0 : 0 ≤ (1 + (i : ℝ) / 4) / 2 := by linarith [(witness_coeff_bounds i).1]
    have hcoeff1 : (1 + (i : ℝ) / 4) / 2 ≤ 3 / 4 := by linarith [(witness_coeff_bounds i).2]
    have heq : 2 * y₁ - ((1 + (i : ℝ) / 4) / 2) * x₁ -
        (2 * y₂ - ((1 + (i : ℝ) / 4) / 2) * x₂) =
        2 * (y₁ - y₂) - ((1 + (i : ℝ) / 4) / 2) * (x₁ - x₂) := by ring
    rw [heq]
    calc |2 * (y₁ - y₂) - ((1 + (i : ℝ) / 4) / 2) * (x₁ - x₂)|
        ≤ |2 * (y₁ - y₂)| + |((1 + (i : ℝ) / 4) / 2) * (x₁ - x₂)| := abs_sub _ _
      _ = 2 * |y₁ - y₂| + ((1 + (i : ℝ) / 4) / 2) * |x₁ - x₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hcoeff0]
      _ ≤ 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ +
          (3 / 4 : ℝ) * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
          gcongr
          · exact abs_snd_le_withLp_two _ _
          · exact abs_fst_le_withLp_two _ _
      _ ≤ 4 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
          linarith [norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))]
  · intro i x
    rw [witnessParams_def]
    refine PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge convex_univ
      (g := fun y' ↦ 2 * y' - ((1 + (i : ℝ) / 4) / 2) * x) (g' := fun _ ↦ 2)
      (fun y _ ↦ ?_) (fun y _ ↦ ?_) (fun _ _ ↦ by norm_num)
    · have hg : HasGradientAt (witnessProblem.g i x)
          (gradient (witnessProblem.g i x) y) y :=
        ((by dsimp [witnessProblem]; fun_prop :
          DifferentiableAt ℝ (witnessProblem.g i x) y)).hasGradientAt
      rw [← partialGradY_apply, witnessG_gradY] at hg
      exact hasGradientAt_real_iff_hasDerivAt.mp hg
    · simpa only [mul_one, sub_zero] using
        ((hasDerivAt_id' y).const_mul 2).sub_const (((1 + (i : ℝ) / 4) / 2) * x)
  · intro i x₁ y₁ x₂ y₂
    rw [witnessG_hessXY, witnessG_hessXY, witnessParams_def]
    simp
  · intro i x₁ y₁ x₂ y₂
    rw [witnessG_hessYY, witnessG_hessYY, witnessParams_def]
    simp [norm_nonneg]
  · intro i x y
    rw [witnessG_hessXY, witnessParams_def, norm_smul, ContinuousLinearMap.norm_id,
      mul_one, Real.norm_eq_abs, abs_neg]
    have hcoeff0 : 0 ≤ (1 + (i : ℝ) / 4) / 2 := by linarith [(witness_coeff_bounds i).1]
    rw [abs_of_nonneg hcoeff0]
    linarith [(witness_coeff_bounds i).2]

/-- Unbiased stochastic first- and second-order oracle linking `(witnessFStoch, witnessGStoch)`
under `(witnessPiF, witnessPiG)` to `witnessProblem`. -/
theorem witness_oracle :
    StochasticBilevelOracle witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch := by
  have hprobF : ∀ i, IsProbabilityMeasure (witnessPiF i) := fun i ↦ by
    rw [witnessPiF_apply]; infer_instance
  have hprobG : ∀ i, IsProbabilityMeasure (witnessPiG i) := fun i ↦ by
    rw [witnessPiG_apply]; infer_instance
  refine ⟨hprobF, hprobG, fun i _ _ ↦ by have := hprobF i; exact Integrable.of_finite,
    fun i _ _ ↦ by have := hprobF i; exact Integrable.of_finite,
    fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
    fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
    fun i _ _ ↦ by have := hprobG i; exact Integrable.of_finite,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i x y
    rw [witnessPiF_apply, integral_uniformFinMeasure, Fin.sum_univ_two]
    simp only [witnessFStoch_gradX, witnessF_gradX, rad_zero, rad_one, smul_eq_mul]
    ring
  · intro i x y
    rw [witnessPiF_apply, integral_uniformFinMeasure, Fin.sum_univ_two]
    simp only [witnessFStoch_gradY, witnessF_gradY, smul_eq_mul]
    ring
  · intro i x y
    rw [witnessPiG_apply, integral_uniformFinMeasure, Fin.sum_univ_two]
    simp only [witnessGStoch_gradY, witnessG_gradY, rad_zero, rad_one, smul_eq_mul]
    ring
  · intro i x y
    rw [witnessPiG_apply, integral_uniformFinMeasure, Fin.sum_univ_two]
    simp only [witnessGStoch_hessXY, witnessG_hessXY]
    ext
    simp
    linarith
  · intro i x y
    rw [witnessPiG_apply, integral_uniformFinMeasure, Fin.sum_univ_two]
    simp only [witnessGStoch_hessYY, witnessG_hessYY, rad_zero, rad_one]
    ext
    simp
    ring

/-- Samplewise upper- and lower-level regularity for `witnessFStoch` and `witnessGStoch`. -/
theorem witness_stochObj (K : ℕ) :
    StochasticObjAssumption witnessFStoch witnessGStoch (witnessParams K) := by
  refine ⟨fun ξ ↦ ?_, fun ζ ↦ ?_⟩
  · refine ⟨by norm_num [witnessParams_def], by norm_num [witnessParams_def],
      by norm_num [witnessParams_def], ?_, ?_, ?_, ?_⟩
    · intro i
      refine contDiff_withLp_of_prod (φ := fun p : ℝ × ℝ ↦
        (1 / 2 : ℝ) * p.1 ^ 2 + (1 + (i : ℝ) / 4) * Real.sin p.2 +
          (1 / 4 : ℝ) * rad ξ * Real.sin p.1) ?_
      fun_prop
    · intro i x₁ y₁ x₂ y₂
      rw [witnessFStoch_gradX, witnessFStoch_gradX, witnessParams_def, Real.norm_eq_abs]
      have heq : (x₁ + (1 / 4 : ℝ) * rad ξ * Real.cos x₁) -
          (x₂ + (1 / 4 : ℝ) * rad ξ * Real.cos x₂) =
          (x₁ - x₂) + (1 / 4 : ℝ) * rad ξ * (Real.cos x₁ - Real.cos x₂) := by ring
      rw [heq]
      calc |(x₁ - x₂) + (1 / 4 : ℝ) * rad ξ * (Real.cos x₁ - Real.cos x₂)|
          ≤ |x₁ - x₂| + |(1 / 4 : ℝ) * rad ξ * (Real.cos x₁ - Real.cos x₂)| := abs_add_le _ _
        _ = |x₁ - x₂| + (1 / 4 : ℝ) * |Real.cos x₁ - Real.cos x₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_rad, mul_one]
        _ ≤ |x₁ - x₂| + (1 / 4 : ℝ) * |x₁ - x₂| :=
            add_le_add_right (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x₁ x₂)
              (by norm_num)) _
        _ ≤ 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
            nlinarith [abs_fst_le_withLp_two (x₁ - x₂) (y₁ - y₂),
              norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))]
    · intro i x₁ y₁ x₂ y₂
      rw [witnessFStoch_gradY, witnessFStoch_gradY, witnessParams_def, ← mul_sub,
        Real.norm_eq_abs, abs_mul]
      have hcoeff0 : 0 ≤ 1 + (i : ℝ) / 4 := by linarith [(witness_coeff_bounds i).1]
      rw [abs_of_nonneg hcoeff0]
      calc (1 + (i : ℝ) / 4) * |Real.cos y₁ - Real.cos y₂|
          ≤ (3 / 2 : ℝ) * |y₁ - y₂| :=
            mul_le_mul (witness_coeff_bounds i).2 (Real.abs_cos_sub_cos_le y₁ y₂)
              (abs_nonneg _) (by norm_num)
        _ ≤ 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
            nlinarith [abs_snd_le_withLp_two (x₁ - x₂) (y₁ - y₂),
              norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))]
    · intro i x y
      rw [witnessFStoch_gradY, witnessParams_def, Real.norm_eq_abs, abs_mul]
      have hcoeff0 : 0 ≤ 1 + (i : ℝ) / 4 := by linarith [(witness_coeff_bounds i).1]
      rw [abs_of_nonneg hcoeff0]
      nlinarith [(witness_coeff_bounds i).2, Real.abs_cos_le_one y]
  · refine ⟨by norm_num [witnessParams_def], by norm_num [witnessParams_def],
      by norm_num [witnessParams_def], by norm_num [witnessParams_def],
      by norm_num [witnessParams_def], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine contDiff_withLp_of_prod (φ := fun p : ℝ × ℝ ↦
        p.2 ^ 2 - ((1 + (i : ℝ) / 4) / 2) * p.1 * p.2 +
          (1 / 4 : ℝ) * rad ζ * Real.sin p.2) ?_
      fun_prop
    · intro i x₁ y₁ x₂ y₂
      rw [witnessGStoch_gradY, witnessGStoch_gradY, witnessParams_def, Real.norm_eq_abs]
      have hcoeff0 : 0 ≤ (1 + (i : ℝ) / 4) / 2 := by linarith [(witness_coeff_bounds i).1]
      have hcoeff1 : (1 + (i : ℝ) / 4) / 2 ≤ 3 / 4 := by linarith [(witness_coeff_bounds i).2]
      have heq : (2 * y₁ - ((1 + (i : ℝ) / 4) / 2) * x₁ + (1 / 4 : ℝ) * rad ζ * Real.cos y₁) -
          (2 * y₂ - ((1 + (i : ℝ) / 4) / 2) * x₂ + (1 / 4 : ℝ) * rad ζ * Real.cos y₂) =
          2 * (y₁ - y₂) - ((1 + (i : ℝ) / 4) / 2) * (x₁ - x₂) +
            (1 / 4 : ℝ) * rad ζ * (Real.cos y₁ - Real.cos y₂) := by ring
      rw [heq]
      calc |2 * (y₁ - y₂) - ((1 + (i : ℝ) / 4) / 2) * (x₁ - x₂) +
              (1 / 4 : ℝ) * rad ζ * (Real.cos y₁ - Real.cos y₂)|
          ≤ |2 * (y₁ - y₂) - ((1 + (i : ℝ) / 4) / 2) * (x₁ - x₂)| +
              |(1 / 4 : ℝ) * rad ζ * (Real.cos y₁ - Real.cos y₂)| := abs_add_le _ _
        _ ≤ (|2 * (y₁ - y₂)| + |((1 + (i : ℝ) / 4) / 2) * (x₁ - x₂)|) +
              (1 / 4 : ℝ) * |Real.cos y₁ - Real.cos y₂| := by
            gcongr
            · exact abs_sub _ _
            · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_rad, mul_one]
        _ ≤ (2 * |y₁ - y₂| + ((1 + (i : ℝ) / 4) / 2) * |x₁ - x₂|) + (1 / 4 : ℝ) * |y₁ - y₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hcoeff0]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le y₁ y₂) (by norm_num)) _
        _ ≤ 4 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
            nlinarith [abs_fst_le_withLp_two (x₁ - x₂) (y₁ - y₂),
              abs_snd_le_withLp_two (x₁ - x₂) (y₁ - y₂),
              norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))]
    · intro i x
      rw [witnessParams_def]
      refine PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge convex_univ
        (g := fun y' ↦ 2 * y' - ((1 + (i : ℝ) / 4) / 2) * x +
          (1 / 4 : ℝ) * rad ζ * Real.cos y')
        (g' := fun y' ↦ 2 - (1 / 4 : ℝ) * rad ζ * Real.sin y')
        (fun y _ ↦ ?_) (fun y _ ↦ ?_) (fun y _ ↦ ?_)
      · have hdiff : DifferentiableAt ℝ (witnessGStoch i ζ x) y := by
          rw [show witnessGStoch i ζ x = fun y' ↦
              y' ^ 2 - ((1 + (i : ℝ) / 4) / 2) * x * y' + (1 / 4 : ℝ) * rad ζ * Real.sin y' from
            funext (witnessGStoch_apply i ζ x)]
          fun_prop
        have hg : HasGradientAt (witnessGStoch i ζ x)
            (gradient (witnessGStoch i ζ x) y) y := hdiff.hasGradientAt
        rw [← partialGradY_apply, witnessGStoch_gradY] at hg
        exact hasGradientAt_real_iff_hasDerivAt.mp hg
      · have h1 : HasDerivAt (fun y' : ℝ ↦ 2 * y') 2 y := by
          simpa only [mul_one] using (hasDerivAt_id' y).const_mul 2
        have h2 : HasDerivAt (fun y' : ℝ ↦ (1 / 4 : ℝ) * rad ζ * Real.cos y')
            ((1 / 4 : ℝ) * rad ζ * (-Real.sin y)) y :=
          (Real.hasDerivAt_cos y).const_mul _
        simpa only [mul_neg, ← sub_eq_add_neg] using
          (h1.sub_const (((1 + (i : ℝ) / 4) / 2) * x)).fun_add h2
      · have hle : |(1 / 4 : ℝ) * rad ζ * Real.sin y| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_rad, mul_one]
          nlinarith [Real.abs_sin_le_one y]
        linarith [(abs_le.mp hle).2]
    · intro i x₁ y₁ x₂ y₂
      rw [witnessGStoch_hessXY, witnessGStoch_hessXY, witnessParams_def]
      simp
    · intro i x₁ y₁ x₂ y₂
      rw [witnessGStoch_hessYY, witnessGStoch_hessYY, witnessParams_def, ← sub_smul, norm_smul,
        ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      have heq : 2 - (1 / 4 : ℝ) * rad ζ * Real.sin y₁ -
          (2 - (1 / 4 : ℝ) * rad ζ * Real.sin y₂) =
          -(1 / 4 : ℝ) * rad ζ * (Real.sin y₁ - Real.sin y₂) := by ring
      rw [heq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_rad, mul_one]
      calc (1 / 4 : ℝ) * |Real.sin y₁ - Real.sin y₂|
          ≤ (1 / 4 : ℝ) * |y₁ - y₂| := mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le y₁ y₂)
            (by norm_num)
        _ ≤ 1 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
            nlinarith [abs_snd_le_withLp_two (x₁ - x₂) (y₁ - y₂),
              norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))]
    · intro i x y
      rw [witnessGStoch_hessXY, witnessParams_def, norm_smul,
        ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_neg]
      have hcoeff0 : 0 ≤ (1 + (i : ℝ) / 4) / 2 := by linarith [(witness_coeff_bounds i).1]
      rw [abs_of_nonneg hcoeff0]
      linarith [(witness_coeff_bounds i).2]

/-- Bounded variance assumption for `witnessProblem` and `witnessParams K` for every `K ≥ 1`. -/
theorem witness_stochGrad (K : ℕ) [NeZero K] :
    StochasticGradAssumption witnessProblem witnessPiF witnessPiG
      witnessFStoch witnessGStoch (witnessParams K) K := by
  have hup := witness_upperLevel K
  have hlo := witness_lowerLevel K
  have hμL : (witnessParams K).μ_g ≤ (witnessParams K).L_g := by
    norm_num [witnessParams_def]
  have hprobF : ∀ i, IsProbabilityMeasure (witnessPiF i) := fun i ↦ by
    rw [witnessPiF_apply]; infer_instance
  have hprobG : ∀ i, IsProbabilityMeasure (witnessPiG i) := fun i ↦ by
    rw [witnessPiG_apply]; infer_instance
  have hbound_diff : ∀ (i : Fin 3) (x y : ℝ) (s : NeumannSample (Fin 2) (Fin 2) K),
      ‖neumannHypergradEst (witnessFStoch i) (witnessGStoch i) (witnessParams K).L_g K x y s -
          surrogateHypergrad (witnessProblem.f i) (witnessProblem.g i) x y -
          biasVec witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch
            (witnessParams K).L_g K i x y‖ ≤ (witnessParams K).σ_f := by
    intro i x y s
    have hEst_le : ‖neumannHypergradEst (witnessFStoch i) (witnessGStoch i)
          (witnessParams K).L_g K x y s -
          surrogateHypergrad (witnessProblem.f i) (witnessProblem.g i) x y‖ ≤
        (1 / 4 : ℝ) + (K : ℝ) / 2 + 2 := by
      rw [neumannHypergradEst_apply, surrogateHypergrad_apply, witnessFStoch_gradX,
        witnessF_gradX, witnessParams_def]
      dsimp only
      have hdiff_eq : (x + (1 / 4 : ℝ) * rad s.1 * Real.cos x -
            ((K : ℝ) / 4) • partialHessXY (witnessGStoch i (s.2.1 0)) x y
              (neumannProdCLM 4 (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2
                (partialGradY (witnessFStoch i s.1) x y))) -
          (x - partialHessXY (witnessProblem.g i) x y
            (Ring.inverse (partialHessYY (witnessProblem.g i) x y)
              (partialGradY (witnessProblem.f i) x y))) =
          (1 / 4 : ℝ) * rad s.1 * Real.cos x -
            ((K : ℝ) / 4) • partialHessXY (witnessGStoch i (s.2.1 0)) x y
              (neumannProdCLM 4 (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2
                (partialGradY (witnessFStoch i s.1) x y)) +
            partialHessXY (witnessProblem.g i) x y
              (Ring.inverse (partialHessYY (witnessProblem.g i) x y)
                (partialGradY (witnessProblem.f i) x y)) := by
        ring
      rw [hdiff_eq]
      have ht1 : ‖(1 / 4 : ℝ) * rad s.1 * Real.cos x‖ ≤ 1 / 4 := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_rad, mul_one]
        nlinarith [Real.abs_cos_le_one x]
      have ht2 : ‖((K : ℝ) / 4) • partialHessXY (witnessGStoch i (s.2.1 0)) x y
          (neumannProdCLM 4 (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2
            (partialGradY (witnessFStoch i s.1) x y))‖ ≤ (K : ℝ) / 2 := by
        have hP : ‖neumannProdCLM 4
            (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2‖ ≤ 1 := by
          refine norm_neumannProdCLM_le_one 4 _ (fun j ↦ ?_) s.2.2
          rw [witnessGStoch_hessYY]
          have hsub : ContinuousLinearMap.id ℝ ℝ -
              (4 : ℝ)⁻¹ • ((2 - (1 / 4 : ℝ) * rad (s.2.1 j) * Real.sin y) •
                ContinuousLinearMap.id ℝ ℝ) =
              (1 / 2 + (1 / 16 : ℝ) * rad (s.2.1 j) * Real.sin y) •
                ContinuousLinearMap.id ℝ ℝ := by
            ext; simp; ring
          rw [hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one,
            Real.norm_eq_abs]
          have hsin : |(1 / 16 : ℝ) * rad (s.2.1 j) * Real.sin y| ≤ 1 / 16 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_rad, mul_one]
            nlinarith [Real.abs_sin_le_one y]
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp hsin).1, (abs_le.mp hsin).2]
        have hfy : ‖partialGradY (witnessFStoch i s.1) x y‖ ≤ 2 := by
          have := ((witness_stochObj K).sample_upper s.1).bound_gradY i x y
          rwa [witnessParams_def] at this
        have hxy : ‖partialHessXY (witnessGStoch i (s.2.1 0)) x y‖ ≤ 1 := by
          have := ((witness_stochObj K).sample_lower (s.2.1 0)).bound_hessXY i x y
          rwa [witnessParams_def] at this
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc ((K : ℝ) / 4) * ‖partialHessXY (witnessGStoch i (s.2.1 0)) x y
              (neumannProdCLM 4 (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2
                (partialGradY (witnessFStoch i s.1) x y))‖
            ≤ ((K : ℝ) / 4) * (‖partialHessXY (witnessGStoch i (s.2.1 0)) x y‖ *
                ‖neumannProdCLM 4 (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2
                  (partialGradY (witnessFStoch i s.1) x y)‖) := by
              gcongr; exact (partialHessXY _ x y).le_opNorm _
          _ ≤ ((K : ℝ) / 4) * (1 * (1 * 2)) := by
              gcongr
              calc ‖neumannProdCLM 4 _ s.2.2 (partialGradY (witnessFStoch i s.1) x y)‖
                  ≤ ‖neumannProdCLM 4 _ s.2.2‖ * ‖partialGradY (witnessFStoch i s.1) x y‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ 1 * 2 := by gcongr
          _ = (K : ℝ) / 2 := by ring
      have ht3 : ‖partialHessXY (witnessProblem.g i) x y
          (Ring.inverse (partialHessYY (witnessProblem.g i) x y)
            (partialGradY (witnessProblem.f i) x y))‖ ≤ 2 := by
        have hxy := hlo.bound_hessXY i x y
        have hfy := hup.bound_gradY i x y
        rw [witnessParams_def] at hxy hfy
        have hinv : ‖Ring.inverse (partialHessYY (witnessProblem.g i) x y)‖ ≤ 1 := by
          simpa [witnessParams_def] using
            norm_ringInverse_partialHessYY_le hlo.μ_g_pos (hlo.strongConvex_y i x)
              (hlo.contDiff_g_snd i x) y
        calc ‖partialHessXY (witnessProblem.g i) x y
              (Ring.inverse (partialHessYY (witnessProblem.g i) x y)
                (partialGradY (witnessProblem.f i) x y))‖
            ≤ ‖partialHessXY (witnessProblem.g i) x y‖ *
                ‖Ring.inverse (partialHessYY (witnessProblem.g i) x y)
                  (partialGradY (witnessProblem.f i) x y)‖ :=
              (partialHessXY (witnessProblem.g i) x y).le_opNorm _
          _ ≤ 1 * (1 * 2) := by
              gcongr
              calc ‖Ring.inverse (partialHessYY (witnessProblem.g i) x y)
                    (partialGradY (witnessProblem.f i) x y)‖
                  ≤ ‖Ring.inverse (partialHessYY (witnessProblem.g i) x y)‖ *
                      ‖partialGradY (witnessProblem.f i) x y‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ 1 * 2 := by gcongr
          _ = 2 := by ring
      calc ‖(1 / 4 : ℝ) * rad s.1 * Real.cos x -
              ((K : ℝ) / 4) • partialHessXY (witnessGStoch i (s.2.1 0)) x y
                (neumannProdCLM 4 (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2
                  (partialGradY (witnessFStoch i s.1) x y)) +
              partialHessXY (witnessProblem.g i) x y
                (Ring.inverse (partialHessYY (witnessProblem.g i) x y)
                  (partialGradY (witnessProblem.f i) x y))‖
          ≤ ‖(1 / 4 : ℝ) * rad s.1 * Real.cos x -
              ((K : ℝ) / 4) • partialHessXY (witnessGStoch i (s.2.1 0)) x y
                (neumannProdCLM 4 (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2
                  (partialGradY (witnessFStoch i s.1) x y))‖ +
              ‖partialHessXY (witnessProblem.g i) x y
                (Ring.inverse (partialHessYY (witnessProblem.g i) x y)
                  (partialGradY (witnessProblem.f i) x y))‖ := norm_add_le _ _
        _ ≤ (‖(1 / 4 : ℝ) * rad s.1 * Real.cos x‖ +
              ‖((K : ℝ) / 4) • partialHessXY (witnessGStoch i (s.2.1 0)) x y
                (neumannProdCLM 4 (fun j ↦ partialHessYY (witnessGStoch i (s.2.1 j)) x y) s.2.2
                  (partialGradY (witnessFStoch i s.1) x y))‖) +
              ‖partialHessXY (witnessProblem.g i) x y
                (Ring.inverse (partialHessYY (witnessProblem.g i) x y)
                  (partialGradY (witnessProblem.f i) x y))‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ 1 / 4 + (K : ℝ) / 2 + 2 := by linarith
    have hbias_le : ‖biasVec witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch
        (witnessParams K).L_g K i x y‖ ≤ 2 := by
      have hb := norm_biasVec_le (K := K) hup hlo hμL witness_oracle i x y
      have h1 : (1 - (witnessParams K).μ_g / (witnessParams K).L_g) ^ K ≤ 1 := by
        rw [witnessParams_def]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (witnessParams K).C_gxy * (witnessParams K).C_fy / (witnessParams K).μ_g = 2 := by
        norm_num [witnessParams_def]
      calc ‖biasVec witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch
            (witnessParams K).L_g K i x y‖
          ≤ (witnessParams K).C_gxy * (witnessParams K).C_fy / (witnessParams K).μ_g *
              (1 - (witnessParams K).μ_g / (witnessParams K).L_g) ^ K := hb
        _ ≤ 2 * 1 := by rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 2 := mul_one 2
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    calc ‖neumannHypergradEst (witnessFStoch i) (witnessGStoch i) (witnessParams K).L_g K x y s -
            surrogateHypergrad (witnessProblem.f i) (witnessProblem.g i) x y -
            biasVec witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch
              (witnessParams K).L_g K i x y‖
        ≤ ‖neumannHypergradEst (witnessFStoch i) (witnessGStoch i)
              (witnessParams K).L_g K x y s -
              surrogateHypergrad (witnessProblem.f i) (witnessProblem.g i) x y‖ +
            ‖biasVec witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch
              (witnessParams K).L_g K i x y‖ := norm_sub_le _ _
      _ ≤ (1 / 4 + (K : ℝ) / 2 + 2) + 2 := add_le_add hEst_le hbias_le
      _ ≤ (witnessParams K).σ_f := by rw [witnessParams_def]; dsimp only; linarith
  refine ⟨by rw [witnessParams_def]; positivity, by norm_num [witnessParams_def],
    fun _ _ _ ↦ Integrable.of_finite, ?_, fun _ _ _ ↦ Integrable.of_finite, ?_⟩
  · intro i x y
    have := hprobF i
    have := hprobG i
    have hle : ∀ s, ‖neumannHypergradEst (witnessFStoch i) (witnessGStoch i)
          (witnessParams K).L_g K x y s -
          surrogateHypergrad (witnessProblem.f i) (witnessProblem.g i) x y -
          biasVec witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch
            (witnessParams K).L_g K i x y‖ ^ 2 ≤ (witnessParams K).σ_f ^ 2 := fun s ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbound_diff i x y s) 2
    calc (∫ s, ‖neumannHypergradEst (witnessFStoch i) (witnessGStoch i)
            (witnessParams K).L_g K x y s -
            surrogateHypergrad (witnessProblem.f i) (witnessProblem.g i) x y -
            biasVec witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch
              (witnessParams K).L_g K i x y‖ ^ 2
          ∂neumannSampleMeasure (witnessPiF i) (witnessPiG i) K)
        ≤ ∫ _s, (witnessParams K).σ_f ^ 2
          ∂neumannSampleMeasure (witnessPiF i) (witnessPiG i) K :=
          integral_mono Integrable.of_finite (integrable_const _) hle
      _ = (witnessParams K).σ_f ^ 2 := by simp [integral_const]
  · intro i x y
    have := hprobG i
    have hle : ∀ ζ : Fin 2, ‖partialGradY (witnessGStoch i ζ) x y -
          partialGradY (witnessProblem.g i) x y‖ ^ 2 ≤ (witnessParams K).σ_g ^ 2 := fun ζ ↦ by
      rw [witnessGStoch_gradY, witnessG_gradY, witnessParams_def]
      dsimp only
      have hdiff : 2 * y - ((1 + (i : ℝ) / 4) / 2) * x + (1 / 4 : ℝ) * rad ζ * Real.cos y -
          (2 * y - ((1 + (i : ℝ) / 4) / 2) * x) = (1 / 4 : ℝ) * rad ζ * Real.cos y := by ring
      rw [hdiff, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow]
      have hrad2 : rad ζ ^ 2 = 1 := by fin_cases ζ <;> norm_num
      have hcos2 : Real.cos y ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_le_one y]
      rw [hrad2]
      nlinarith
    calc (∫ ζ, ‖partialGradY (witnessGStoch i ζ) x y -
            partialGradY (witnessProblem.g i) x y‖ ^ 2 ∂witnessPiG i)
        ≤ ∫ _ζ, (witnessParams K).σ_g ^ 2 ∂witnessPiG i :=
          integral_mono Integrable.of_finite (integrable_const _) hle
      _ = (witnessParams K).σ_g ^ 2 := by simp [integral_const]

/-- Strict positivity `0 < (witnessParams K).L_f`. -/
theorem witness_L_f_pos (K : ℕ) : 0 < (witnessParams K).L_f := by
  rw [BilevelParams.L_f_def, surrogateLipConst_apply, witnessParams_def]
  norm_num

/-- Strict smoothness gap `μ_g < L_g` for `witnessParams K`. -/
theorem witness_μ_g_lt_L_g (K : ℕ) : (witnessParams K).μ_g < (witnessParams K).L_g := by
  norm_num [witnessParams_def]

/-- Uniform lower bound `-2 ≤ witnessProblem.globalUpperObj x` across all `x : ℝ`. -/
theorem witness_globalUpperObj_ge (x : ℝ) : (-2 : ℝ) ≤ witnessProblem.globalUpperObj x := by
  rw [DecentralizedBilevelProblem.globalUpperObj_apply, Fintype.card_fin]
  have hloc : ∀ i : Fin 3, (-2 : ℝ) ≤ witnessProblem.localUpperObj i x := fun i ↦ by
    rw [DecentralizedBilevelProblem.localUpperObj_apply, witnessProblem_f]
    have hx2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * x ^ 2 := by positivity
    have hcoeff0 : 0 ≤ 1 + (i : ℝ) / 4 := by linarith [(witness_coeff_bounds i).1]
    have hsin : (-1 : ℝ) ≤ Real.sin (witnessProblem.yStar i x) := Real.neg_one_le_sin _
    have hprod : (-2 : ℝ) ≤ (1 + (i : ℝ) / 4) * Real.sin (witnessProblem.yStar i x) := by
      nlinarith [(witness_coeff_bounds i).2]
    linarith
  have hsum : (-6 : ℝ) ≤ ∑ i : Fin 3, witnessProblem.localUpperObj i x := by
    rw [Fin.sum_univ_three]
    linarith [hloc 0, hloc 1, hloc 2]
  linarith

/-- Agent heterogeneity: agents `0` and `1` have distinct local upper-level objectives. -/
theorem witness_heterogeneous :
    witnessProblem.f 0 0 (Real.pi / 2) ≠ witnessProblem.f 1 0 (Real.pi / 2) := by
  simp [witnessProblem_f, Real.sin_pi_div_two]

/-- Upper-level stochastic non-degeneracy across Rademacher outcomes `0` and `1`. -/
theorem witness_stochastic_f :
    witnessFStoch 0 0 (Real.pi / 2) 0 ≠ witnessFStoch 0 1 (Real.pi / 2) 0 := by
  simp [witnessFStoch_apply, Real.sin_pi_div_two]
  norm_num

/-- Lower-level stochastic non-degeneracy across Rademacher outcomes `0` and `1`. -/
theorem witness_stochastic_g :
    witnessGStoch 0 0 0 (Real.pi / 2) ≠ witnessGStoch 0 1 0 (Real.pi / 2) := by
  simp [witnessGStoch_apply, Real.sin_pi_div_two]
  norm_num

end Papers.arxiv_2212_02376
