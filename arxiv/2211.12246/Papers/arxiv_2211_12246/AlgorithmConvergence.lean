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

public import Papers.arxiv_2211_12246.DirectionSelection
public import Papers.arxiv_2211_12246.NonStronglyConvex

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Topological Gradient Descent Algorithm and Convergence (`arXiv:2211.12246v7`, Sections 6.3–6.4)

Reduced value-function expansion along descent sets (`lem_diff_J_reduced`), existence of Armijo
step sizes (`lem_exist_tk`), the topological gradient descent algorithm (Algorithm 1) formalized
via `IsTopGradAlgTrace` and well-definedness existence theorems, summability of step-weighted
residuals (`lem_conv_basic`), and the main convergence and finite-termination theorems
(`thm_convergence`).

## Main declarations

- `Papers.arxiv_2211_12246.topResidual` (Eq. (6.1)): optimality-violation residual
  $\rho_A := (DJ(A))^- = \min(DJ(A), 0)$ and its $L^1$ equivalence with `defectDelta`.
- `Papers.arxiv_2211_12246.lem_diff_J_reduced_of_expansion`,
  `Papers.arxiv_2211_12246.lem_diff_J_reduced`,
  `Papers.arxiv_2211_12246.lem_diff_J_reduced_nsc` (Lemma 6.4): reduced expansion of
  $J(A \triangle D) - J(A)$ along subsets $D \subseteq R_k$.
- `Papers.arxiv_2211_12246.SatisfiesArmijoDescent` (Eq. (6.5)),
  `Papers.arxiv_2211_12246.lem_exist_tk_of_reduced`,
  `Papers.arxiv_2211_12246.lem_exist_tk`,
  `Papers.arxiv_2211_12246.lem_exist_tk_nsc` (Lemma 6.5): existence of Armijo step sizes
  when $\|\rho_k\|_{L^1(\Omega)} > 0$.
- `Papers.arxiv_2211_12246.IsTopGradAlgTrace`, `Papers.arxiv_2211_12246.exists_topGradAlgTrace`,
  `Papers.arxiv_2211_12246.exists_topGradAlgTrace_nsc` (Algorithm 1): Algorithm 1 trace
  specification and deterministic realization.
- `Papers.arxiv_2211_12246.lem_conv_basic` (Lemma 6.6): strict value decrease and
  summability $\sum_{k=0}^\infty t_k \|\rho_k\|_{L^1(\Omega)} < \infty$.
- `Papers.arxiv_2211_12246.thm_convergence`,
  `Papers.arxiv_2211_12246.thm_convergence_nsc` (Theorem 6.7): exact
  dichotomy between finite termination at a $\delta_{\mathrm{tol}}$-solution and an infinite
  minimizing sequence with $\|\rho_k\|_{L^1(\Omega)} \to 0$, plus finite termination for
  $\delta_{\mathrm{tol}} > 0$.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Sections 6.3–6.4:
- Eq. (6.1) (`top.tex:1115–1117`): `topResidual`
- Eq. (6.5) (`top.tex:1252–1254`): `SatisfiesArmijoDescent`
- Lemma 6.4 (`top.tex:1282–1287`): `lem_diff_J_reduced_of_expansion`, `lem_diff_J_reduced`,
  `lem_diff_J_reduced_nsc`
- Lemma 6.5 (`top.tex:1304–1310`): `lem_exist_tk_of_reduced`, `lem_exist_tk`, `lem_exist_tk_nsc`
- Algorithm 1 (`top.tex:1336–1365`): `IsTopGradAlgTrace`, `exists_topGradAlgTrace`,
  `exists_topGradAlgTrace_nsc`
- Lemma 6.6 (`top.tex:1376–1386`): `lem_conv_basic`
- Theorem 6.7 (`top.tex:1398–1407`): `thm_convergence`, `thm_convergence_nsc`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff InnerProductSpace

namespace Papers.arxiv_2211_12246

section ResidualAndReducedExpansion

/-- Topological optimality residual (Eq. (6.1), `top.tex:1115–1117`):
$\rho_A(x) := (DJ(A)(x))^- = \min(DJ(A)(x), 0)$. -/
def topResidual {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (topDeriv Ω S yd g β A hA x) 0

/-- Definitional unfolding of `topResidual`. -/
theorem topResidual_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (x : EuclideanSpace ℝ (Fin d)) :
    topResidual Ω S yd g β A hA x = min (topDeriv Ω S yd g β A hA x) 0 := by rfl

/-- Pointwise nonpositivity `topResidual ... x ≤ 0`. -/
theorem topResidual_nonpos {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (x : EuclideanSpace ℝ (Fin d)) :
    topResidual Ω S yd g β A hA x ≤ 0 :=
  min_le_right _ _

/-- On `descentSupport (topResidual ...)`, the topological derivative equals `topResidual`. -/
theorem topDeriv_eq_topResidual_of_mem_descentSupport {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ descentSupport (topResidual Ω S yd g β A hA)) :
    topDeriv Ω S yd g β A hA x = topResidual Ω S yd g β A hA x := by
  rw [mem_descentSupport_iff, topResidual_def] at hx
  rw [topResidual_def]
  rcases le_or_gt (topDeriv Ω S yd g β A hA x) 0 with hle | hgt
  · rw [min_eq_left hle]
  · exfalso; exact hx (min_eq_right hgt.le)

/-- Integrability of `topResidual` whenever `topDeriv` agrees a.e. with `topSign A * f` for
`f ∈ L^1(Ω)`. -/
theorem integrable_topResidual_of_ae_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f (volume.restrict Ω))
    (htop_ae : ∀ᵐ x ∂(volume.restrict Ω),
      topDeriv Ω S yd g β A hA x = topSign A x * f x) :
    Integrable (topResidual Ω S yd g β A hA) (volume.restrict Ω) := by
  let μ_vol := volume.restrict Ω
  have hsf : Integrable (fun x ↦ topSign A x * f x) μ_vol := by
    refine ((hf.indicator₀ hA.compl).sub (hf.indicator₀ hA)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    by_cases hx : x ∈ A
    · have hnx : x ∉ Aᶜ := not_not.mpr hx
      simp [hx, hnx]
    · have hxc : x ∈ Aᶜ := hx
      simp [hx, hxc]
  refine (hsf.inf (integrable_zero _ _ _)).congr ?_
  filter_upwards [htop_ae] with x hx
  rw [topResidual_def, hx]; rfl

/-- Identical equality between `∫ |topResidual ...|` and `defectDelta` whenever `topDeriv`
admits the formula `topSign A * (β + barH(p_A))` a.e. -/
theorem integral_abs_topResidual_eq_defectDelta {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {uA : Lp ℝ 2 (volume.restrict Ω)}
    (hbarH_int : Integrable (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)
      (volume.restrict Ω))
    (htop_ae : ∀ᵐ x ∂(volume.restrict Ω),
      topDeriv Ω S yd g β A hA x =
        topSign A x * (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)) :
    ∫ x, |topResidual Ω S yd g β A hA x| ∂(volume.restrict Ω) =
      defectDelta Ω S yd g β A hA uA :=
  (defectDelta_eq_neg_integral_min_topDeriv hβ hA hbarH_int htop_ae).2.symm

/-- **Reduced expansion along descent sets** (Lemma 6.4 general form, `top.tex:1282–1287`):
if `J(B) - J(A)` has an integral expansion against `f ∈ L¹(Ω)` with remainder `C |B ∆ A|^{1 + ν}`
and `DJ(A) = σ(A) f` a.e., then for every null-measurable `D ⊆ descentSupport (topResidual ... A)`,
`J(A ∆ D) - J(A) ≤ ∫ |χ_{A ∆ D} - χ_A| * ρ_A + C |(A ∆ D) ∆ A|^{1 + ν}`. -/
theorem lem_diff_J_reduced_of_expansion {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C ν : ℝ}
    (hexp : ∀ (B : Set (EuclideanSpace ℝ (Fin d)))
      (hB : NullMeasurableSet B (volume.restrict Ω)),
      |valueFunc Ω S yd g β B hB - valueFunc Ω S yd g β A hA -
          ∫ x, (charFun B x - charFun A x) * f x ∂(volume.restrict Ω)| ≤
        C * ((volume.restrict Ω).real (B ∆ A)) ^ (1 + ν))
    (htop_ae : ∀ᵐ x ∂(volume.restrict Ω), topDeriv Ω S yd g β A hA x = topSign A x * f x)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_sub : D ⊆ descentSupport (topResidual Ω S yd g β A hA))
    (hD_nm : NullMeasurableSet D (volume.restrict Ω)) :
    valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff hD_nm) - valueFunc Ω S yd g β A hA ≤
      (∫ x, |charFun (A ∆ D) x - charFun A x| *
          topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)) +
        C * ((volume.restrict Ω).real ((A ∆ D) ∆ A)) ^ (1 + ν) := by
  let μ_vol := volume.restrict Ω
  have h1 := (abs_le.mp (hexp (A ∆ D) (hA.symmDiff hD_nm))).2
  have hint_eq :
      ∫ x, (charFun (A ∆ D) x - charFun A x) * f x ∂μ_vol =
        ∫ x, |charFun (A ∆ D) x - charFun A x| * topResidual Ω S yd g β A hA x ∂μ_vol := by
    refine integral_congr_ae ?_
    filter_upwards [htop_ae] with x hx
    have hsymm : (A ∆ D) ∆ A = D := by ext y; simp only [mem_symmDiff]; tauto
    have habs : |charFun (A ∆ D) x - charFun A x| = charFun D x := by
      rw [abs_charFun_sub, hsymm]
    have hsign := charFun_sub_mul_topSign_eq_abs (A ∆ D) A x
    have hrew : (charFun (A ∆ D) x - charFun A x) * f x =
        |charFun (A ∆ D) x - charFun A x| * (topSign A x * f x) := by
      calc (charFun (A ∆ D) x - charFun A x) * f x
          = (charFun (A ∆ D) x - charFun A x) * ((topSign A x * topSign A x) * f x) := by
              rw [topSign_mul_self, one_mul]
        _ = ((charFun (A ∆ D) x - charFun A x) * topSign A x) * (topSign A x * f x) := by ring
        _ = |charFun (A ∆ D) x - charFun A x| * (topSign A x * f x) := by rw [hsign]
    rw [hrew, ← hx, habs]
    by_cases hxD : x ∈ D
    · rw [charFun_of_mem hxD, one_mul, one_mul,
        topDeriv_eq_topResidual_of_mem_descentSupport (hD_sub hxD)]
    · rw [charFun_of_notMem hxD, zero_mul, zero_mul]
  dsimp only [μ_vol] at hint_eq
  linarith

/-- **Reduced expansion along descent sets (Lemma 6.4, `top.tex:1282–1287`, strongly convex
case)**: under `(A1)`–`(A6)` for $d \ge 1$, there exist explicit $C > 0, \nu > 0$ independent of
$A, D$ such that for every measurable $A$ and $D \subseteq R_A$,
$J(A \triangle D) - J(A) \le \int_\Omega |\chi_{A \triangle D} - \chi_A| \rho_A +
C |D|^{1 + \nu}$. -/
theorem lem_diff_J_reduced {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    ∃ (C ν : ℝ), 0 < C ∧ 0 < ν ∧
      ∀ {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
        {D : Set (EuclideanSpace ℝ (Fin d))},
        D ⊆ descentSupport (topResidual Ω S yd g β A hA) →
        (hD_nm : NullMeasurableSet D (volume.restrict Ω)) →
        valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff hD_nm) - valueFunc Ω S yd g β A hA ≤
          (∫ x, |charFun (A ∆ D) x - charFun A x| *
              topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)) +
            C * ((volume.restrict Ω).real ((A ∆ D) ∆ A)) ^ (1 + ν) := by
  let C : ℝ := boundP hS μ * stabilityConstK hS μ
  let ν : ℝ := (1 / 2 : ℝ) - 3 * (q⁻¹).toReal
  have hC : 0 < C := mul_pos (boundP_pos hS μ) (stabilityConstK_pos hS hμ.mu_pos)
  have hν : 0 < ν := by
    dsimp only [ν]
    have hqinv : (q⁻¹).toReal < 1 / 6 := by
      rcases eq_or_ne q ⊤ with rfl | _
      · simp
      · have hlt : (6 : ℝ≥0∞) < q := hS.six_lt_q
        have h6 : ((6 : ℝ≥0∞)⁻¹).toReal = 1 / 6 := by simp [one_div]
        have hq0 : q ≠ 0 := (lt_trans (by norm_num) hlt).ne'
        rw [← h6, ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hq0) (by simp)]
        exact ENNReal.inv_lt_inv.mpr hlt
    linarith
  have hexp_eq : 1 + ν = 3 * ((1 / 2 : ℝ) - (q⁻¹).toReal) := by dsimp only [ν]; ring
  refine ⟨C, ν, hC, hν, fun {A} hA {D} hD_sub hD_nm ↦ ?_⟩
  obtain ⟨uA, hminA, -⟩ := (existsUnique_subproblemMin hg hμ hA (S := S) (yd := yd) (β := β)).1
  have htop := topDeriv_ae_eq hΩ hg hμ hS hβ hA hminA
  refine lem_diff_J_reduced_of_expansion hA (C := C) (ν := ν) (fun B hB ↦ ?_) htop hD_sub hD_nm
  obtain ⟨uB, hminB, -⟩ := (existsUnique_subproblemMin hg hμ hB (S := S) (yd := yd) (β := β)).1
  have hexp := thm_exp_valuef hΩ hg hμ hS hβ hB hA hminB hminA
  have hnn1 : 0 ≤ (μ / 2 : ℝ) * (∫ x in B ∩ A, (uA x - uB x) ^ 2 ∂(volume.restrict Ω)) :=
    mul_nonneg (div_nonneg hμ.mu_pos.le zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * ‖stateOf Ω S A hA uA - stateOf Ω S B hB uB‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [hexp_eq]
  linarith

/-- **Reduced expansion along descent sets (Lemma 6.4, `top.tex:1282–1287`, non-strongly-convex
case)**: under `(A1)`–`(A3)`, `(A4')`, `(A5')`, `(A6)` for $d \ge 1$. -/
theorem lem_diff_J_reduced_nsc {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    ∃ (C ν : ℝ), 0 < C ∧ 0 < ν ∧
      ∀ {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
        {D : Set (EuclideanSpace ℝ (Fin d))},
        D ⊆ descentSupport (topResidual Ω S yd g β A hA) →
        (hD_nm : NullMeasurableSet D (volume.restrict Ω)) →
        valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff hD_nm) - valueFunc Ω S yd g β A hA ≤
          (∫ x, |charFun (A ∆ D) x - charFun A x| *
              topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)) +
            C * ((volume.restrict Ω).real ((A ∆ D) ∆ A)) ^ (1 + ν) := by
  let C : ℝ := boundPNsc hS yd g * stabilityConstKNsc hS yd g
  let ν : ℝ := (1 / 2 : ℝ) - (3 / 2 : ℝ) * (q⁻¹).toReal
  have hC : 0 < C := mul_pos (boundPNsc_pos hS yd g) (stabilityConstKNsc_pos hS yd g)
  have hν : 0 < ν := by
    dsimp only [ν]
    have hqinv : (q⁻¹).toReal < 1 / 3 := by
      rcases eq_or_ne q ⊤ with rfl | _
      · simp
      · have hlt : (3 : ℝ≥0∞) < q := hS.three_lt_q
        have h3 : ((3 : ℝ≥0∞)⁻¹).toReal = 1 / 3 := by simp [one_div]
        have hq0 : q ≠ 0 := (lt_trans (by norm_num) hlt).ne'
        rw [← h3, ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hq0) (by simp)]
        exact ENNReal.inv_lt_inv.mpr hlt
    linarith
  have hexp_eq : 1 + ν = (3 / 2 : ℝ) * (1 - (q⁻¹).toReal) := by dsimp only [ν]; ring
  refine ⟨C, ν, hC, hν, fun {A} hA {D} hD_sub hD_nm ↦ ?_⟩
  obtain ⟨uA, hminA, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hA
  have htop := topDeriv_ae_eq_nsc hΩ hg hbdd hS hβ hA hminA
  refine lem_diff_J_reduced_of_expansion hA (C := C) (ν := ν) (fun B hB ↦ ?_) htop hD_sub hD_nm
  obtain ⟨uB, hminB, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hB
  have hexp := thm_exp_valuef_nsc hΩ hg hbdd hS hβ hB hA hminB hminA
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖stateOf Ω S A hA uA - stateOf Ω S B hB uB‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [hexp_eq]
  linarith

end ResidualAndReducedExpansion

section ArmijoStepSize

/-- Armijo line-search descent condition (Eq. `(6.5)`, `top.tex:1252–1254`):
$J(A \triangle D) \le J(A) + \sigma \int_\Omega |\chi_{A \triangle D} - \chi_A| \rho_A \, dx$. -/
def SatisfiesArmijoDescent {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : NullMeasurableSet D (volume.restrict Ω)) : Prop :=
  valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff hD) ≤
    valueFunc Ω S yd g β A hA +
      σ * ∫ x, |charFun (A ∆ D) x - charFun A x| *
        topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)

/-- Definitional characterization of `SatisfiesArmijoDescent`. -/
@[simp, grind =]
theorem satisfiesArmijoDescent_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ} {σ : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {D : Set (EuclideanSpace ℝ (Fin d))} {hD : NullMeasurableSet D (volume.restrict Ω)} :
    SatisfiesArmijoDescent Ω S yd g β σ A hA D hD ↔
      valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff hD) ≤
        valueFunc Ω S yd g β A hA +
          σ * ∫ x, |charFun (A ∆ D) x - charFun A x| *
            topResidual Ω S yd g β A hA x ∂(volume.restrict Ω) := Iff.rfl

private lemma armijo_excess_le_of_reduced {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ C ν : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C) (hν : 0 < ν)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {t : ℝ} (ht_nn : 0 ≤ t) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsDescentDirection (volume.restrict Ω) (topResidual Ω S yd g β A hA) t D)
    (hred : valueFunc Ω S yd g β (A ∆ D)
        (hA.symmDiff (isDescentDirection_iff.mp hD).2.1) - valueFunc Ω S yd g β A hA ≤
      (∫ x, |charFun (A ∆ D) x - charFun A x| *
          topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)) +
        C * ((volume.restrict Ω).real ((A ∆ D) ∆ A)) ^ (1 + ν)) :
    valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff (isDescentDirection_iff.mp hD).2.1) -
      valueFunc Ω S yd g β A hA -
      σ * (∫ x, |charFun (A ∆ D) x - charFun A x| *
        topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)) ≤
      -(1 - σ) * (∫ x, |topResidual Ω S yd g β A hA x| ∂(volume.restrict Ω)) * t +
        C * ((volume.restrict Ω).real (descentSupport (topResidual Ω S yd g β A hA))) ^ (1 + ν) *
          t ^ (1 + ν) := by
  let μ_vol := volume.restrict Ω
  let ρ := topResidual Ω S yd g β A hA
  have hsymm : (A ∆ D) ∆ A = D := by ext x; simp only [mem_symmDiff]; tauto
  have hdesc := (lem_diffchi_rho (Eventually.of_forall (topResidual_nonpos Ω S yd g β A hA))
    A hD).2
  have h1σ : 0 ≤ 1 - σ := by linarith [hσ.2]
  have hstep1 : (1 - σ) * ∫ x, |charFun (A ∆ D) x - charFun A x| * ρ x ∂μ_vol ≤
      -(1 - σ) * (∫ x, |ρ x| ∂μ_vol) * t := by
    have := mul_le_mul_of_nonneg_left hdesc h1σ
    linarith
  have hmeas_le : μ_vol.real ((A ∆ D) ∆ A) ≤ t * μ_vol.real (descentSupport ρ) := by
    rw [hsymm]; exact (isDescentDirection_iff.mp hD).2.2.2
  have hrpow_le : (μ_vol.real ((A ∆ D) ∆ A)) ^ (1 + ν) ≤
      (μ_vol.real (descentSupport ρ)) ^ (1 + ν) * t ^ (1 + ν) := by
    calc (μ_vol.real ((A ∆ D) ∆ A)) ^ (1 + ν)
        ≤ (t * μ_vol.real (descentSupport ρ)) ^ (1 + ν) :=
            Real.rpow_le_rpow measureReal_nonneg hmeas_le (by linarith)
      _ = t ^ (1 + ν) * (μ_vol.real (descentSupport ρ)) ^ (1 + ν) :=
            Real.mul_rpow ht_nn measureReal_nonneg
      _ = (μ_vol.real (descentSupport ρ)) ^ (1 + ν) * t ^ (1 + ν) := mul_comm _ _
  have hrem_le : C * (μ_vol.real ((A ∆ D) ∆ A)) ^ (1 + ν) ≤
      C * (μ_vol.real (descentSupport ρ)) ^ (1 + ν) * t ^ (1 + ν) := by
    have := mul_le_mul_of_nonneg_left hrpow_le hC.le
    linarith
  linarith

/-- **Existence of Armijo step sizes (Lemma 6.5, `top.tex:1304–1310` — general form)**: whenever
`C, ν > 0` give the reduced expansion at `A`, `σ ∈ (0, 1)`, and `0 < ∫ |ρ_A|`, there exists
`t_tilde ∈ (0, 1]` such that every `t ∈ (0, t_tilde]` and every `D` satisfying `(6.2)` satisfies
the Armijo descent condition `(6.5)`. -/
theorem lem_exist_tk_of_reduced {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ C ν : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C) (hν : 0 < ν)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (hρ_pos : 0 < ∫ x, |topResidual Ω S yd g β A hA x| ∂(volume.restrict Ω))
    (hred : ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      D ⊆ descentSupport (topResidual Ω S yd g β A hA) →
      (hD_nm : NullMeasurableSet D (volume.restrict Ω)) →
      valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff hD_nm) - valueFunc Ω S yd g β A hA ≤
        (∫ x, |charFun (A ∆ D) x - charFun A x| *
            topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)) +
          C * ((volume.restrict Ω).real ((A ∆ D) ∆ A)) ^ (1 + ν)) :
    ∃ t_tilde : ℝ, 0 < t_tilde ∧ t_tilde ≤ 1 ∧
      ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) t_tilde →
        ∀ {D : Set (EuclideanSpace ℝ (Fin d))}
          (hD : IsDescentDirection (volume.restrict Ω) (topResidual Ω S yd g β A hA) t D),
          SatisfiesArmijoDescent Ω S yd g β σ A hA D (isDescentDirection_iff.mp hD).2.1 := by
  let μ_vol := volume.restrict Ω
  let ρ := topResidual Ω S yd g β A hA
  let R := μ_vol.real (descentSupport ρ)
  let N := ∫ x, |ρ x| ∂μ_vol
  let denom : ℝ := C * R ^ (1 + ν) + 1
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    have : 0 ≤ C * R ^ (1 + ν) := mul_nonneg hC.le (Real.rpow_nonneg measureReal_nonneg _)
    linarith
  have hnum_pos : 0 < (1 - σ) * N := mul_pos (by linarith [hσ.2]) hρ_pos
  let t₀ : ℝ := min 1 (((1 - σ) * N / denom) ^ ν⁻¹)
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hnum_pos hdenom_pos) _)
  refine ⟨t₀, ht₀_pos, min_le_left _ _, fun {t} ht {D} hD ↦ ?_⟩
  obtain ⟨hD_sub, hD_nm, -, -⟩ := isDescentDirection_iff.mp hD
  have hex := armijo_excess_le_of_reduced hσ hC hν hA ht.1.le hD (hred hD_sub hD_nm)
  have ht_le_pow : t ≤ ((1 - σ) * N / denom) ^ ν⁻¹ := ht.2.trans (min_le_right _ _)
  have ht_nu_le : t ^ ν ≤ (1 - σ) * N / denom := by
    calc t ^ ν ≤ (((1 - σ) * N / denom) ^ ν⁻¹) ^ ν := Real.rpow_le_rpow ht.1.le ht_le_pow hν.le
      _ = (1 - σ) * N / denom := by
          rw [← Real.rpow_mul (div_pos hnum_pos hdenom_pos).le, inv_mul_cancel₀ hν.ne',
            Real.rpow_one]
  have hcoeff_le : C * R ^ (1 + ν) * t ^ ν ≤ (1 - σ) * N := by
    have hCR_le : C * R ^ (1 + ν) ≤ denom := by dsimp only [denom]; linarith
    calc C * R ^ (1 + ν) * t ^ ν
        ≤ denom * t ^ ν := mul_le_mul_of_nonneg_right hCR_le (Real.rpow_nonneg ht.1.le _)
      _ ≤ denom * ((1 - σ) * N / denom) := mul_le_mul_of_nonneg_left ht_nu_le hdenom_pos.le
      _ = (1 - σ) * N := mul_div_cancel₀ _ hdenom_pos.ne'
  have ht_pow_eq : t ^ (1 + ν) = t * t ^ ν := by
    rw [Real.rpow_add ht.1, Real.rpow_one]
  have hrhs_nonpos : -(1 - σ) * N * t + C * R ^ (1 + ν) * t ^ (1 + ν) ≤ 0 := by
    rw [ht_pow_eq]
    have := mul_le_mul_of_nonneg_right hcoeff_le ht.1.le
    linarith
  rw [satisfiesArmijoDescent_iff]
  linarith

/-- **Existence of Armijo step sizes (Lemma 6.5, `top.tex:1304–1310`, strongly convex case)**:
under `(A1)`–`(A6)` for $d \ge 1$, if `0 < ∫ |ρ_A|`, there exists `t_tilde ∈ (0, 1]` such that
Armijo descent `(6.5)` holds for every `t ∈ (0, t_tilde]` and feasible descent direction `D`. -/
theorem lem_exist_tk {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (hρ_pos : 0 < ∫ x, |topResidual Ω S yd g β A hA x| ∂(volume.restrict Ω)) :
    ∃ t_tilde : ℝ, 0 < t_tilde ∧ t_tilde ≤ 1 ∧
      ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) t_tilde →
        ∀ {D : Set (EuclideanSpace ℝ (Fin d))}
          (hD : IsDescentDirection (volume.restrict Ω) (topResidual Ω S yd g β A hA) t D),
          SatisfiesArmijoDescent Ω S yd g β σ A hA D (isDescentDirection_iff.mp hD).2.1 := by
  obtain ⟨C, ν, hC, hν, hred⟩ := lem_diff_J_reduced hΩ hg hμ hS hβ
  exact lem_exist_tk_of_reduced hσ hC hν hA hρ_pos (fun hsub hnm ↦ hred hA hsub hnm)

/-- **Existence of Armijo step sizes (Lemma 6.5, `top.tex:1304–1310`, non-strongly-convex
case)**: under `(A1)`–`(A3)`, `(A4')`, `(A5')`, `(A6)` for $d \ge 1$. -/
theorem lem_exist_tk_nsc {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (hρ_pos : 0 < ∫ x, |topResidual Ω S yd g β A hA x| ∂(volume.restrict Ω)) :
    ∃ t_tilde : ℝ, 0 < t_tilde ∧ t_tilde ≤ 1 ∧
      ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) t_tilde →
        ∀ {D : Set (EuclideanSpace ℝ (Fin d))}
          (hD : IsDescentDirection (volume.restrict Ω) (topResidual Ω S yd g β A hA) t D),
          SatisfiesArmijoDescent Ω S yd g β σ A hA D (isDescentDirection_iff.mp hD).2.1 := by
  obtain ⟨C, ν, hC, hν, hred⟩ := lem_diff_J_reduced_nsc hΩ hg hbdd hS hβ
  exact lem_exist_tk_of_reduced hσ hC hν hA hρ_pos (fun hsub hnm ↦ hred hA hsub hnm)

end ArmijoStepSize

section AlgorithmAndConvergence

/-- Trace specification for **Algorithm 1** (`top.tex:1336–1365`).
Captures any valid execution starting from `A₀` with backtracking ratio `τ ∈ (0, 1)`, Armijo
parameter `σ ∈ (0, 1)`, and stopping tolerance `δ_tol ≥ 0`:
- `stop = some m`: for `k < m`, `δ_tol < ‖ρ_k‖_{L¹}` and step `k` selects the smallest `j : ℕ`
  (`t_k = τ^j`) whose candidate maximal-mass direction `D k` satisfies Armijo descent (so whenever
  `0 < jStep k`, the previous trial `τ^(jStep k - 1)` fails Armijo descent on its maximal-mass
  candidate), setting `A (k + 1) = A k ∆ D k`; at `k = m`, `‖ρ_m‖_{L¹} ≤ δ_tol`.
- `stop = none`: for every `k : ℕ`, `δ_tol < ‖ρ_k‖_{L¹}` and step `k` executes the same Armijo
  backtracking update. -/
structure IsTopGradAlgTrace {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ σ δ_tol : ℝ) (A₀ : Set (EuclideanSpace ℝ (Fin d)))
    (A : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
    (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (stop : Option ℕ) : Prop where
  /-- Backtracking ratio `τ ∈ (0, 1)`. -/
  hτ : τ ∈ Set.Ioo (0 : ℝ) 1
  /-- Armijo parameter `σ ∈ (0, 1)`. -/
  hσ : σ ∈ Set.Ioo (0 : ℝ) 1
  /-- Nonnegativity of tolerance `δ_tol ≥ 0`. -/
  hδ : 0 ≤ δ_tol
  /-- Initial iterate `A 0 = A₀`. -/
  hinit : A 0 = A₀
  /-- Stopping / continuation residual criterion. -/
  hstop_cond : match stop with
    | some m =>
        (∀ k < m, δ_tol < ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂(volume.restrict Ω)) ∧
        (∫ x, |topResidual Ω S yd g β (A m) (hA m) x| ∂(volume.restrict Ω) ≤ δ_tol)
    | none =>
        ∀ k, δ_tol < ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂(volume.restrict Ω)
  /-- Maximal-mass descent direction `(6.3)` at every active step `k`. -/
  hmax : ∀ k, (∀ m, stop = some m → k < m) →
    IsMaxDescentDirection (volume.restrict Ω) (topResidual Ω S yd g β (A k) (hA k))
      (τ ^ jStep k) (D k)
  /-- Descent direction `(6.2)` at every active step `k`. -/
  hdesc : ∀ k, (∀ m, stop = some m → k < m) →
    IsDescentDirection (volume.restrict Ω) (topResidual Ω S yd g β (A k) (hA k))
      (τ ^ jStep k) (D k)
  /-- Armijo acceptance `(6.5)` at every active step `k`. -/
  harmijo : ∀ k (hk : ∀ m, stop = some m → k < m),
    SatisfiesArmijoDescent Ω S yd g β σ (A k) (hA k) (D k)
      (isDescentDirection_iff.mp (hdesc k hk)).2.1
  /-- Backtracking minimality: whenever `0 < jStep k` at an active step `k`, the preceding trial
  step `τ ^ (jStep k - 1)` fails the Armijo descent condition for some maximal descent set `D'`. -/
  hmin_backtrack : ∀ k, (∀ m, stop = some m → k < m) → 0 < jStep k →
    ∃ D', ∃ (hD' : IsDescentDirection (volume.restrict Ω)
      (topResidual Ω S yd g β (A k) (hA k)) (τ ^ (jStep k - 1)) D'),
      IsMaxDescentDirection (volume.restrict Ω)
        (topResidual Ω S yd g β (A k) (hA k)) (τ ^ (jStep k - 1)) D' ∧
      ¬ SatisfiesArmijoDescent Ω S yd g β σ (A k) (hA k) D' (isDescentDirection_iff.mp hD').2.1
  /-- Symmetric-difference iterate update `A (k + 1) = A k ∆ D k` at every active step `k`. -/
  hupdate : ∀ k, (∀ m, stop = some m → k < m) → A (k + 1) = A k ∆ D k

/-- **Well-definedness of Algorithm 1 (existence of a canonical deterministic trace)**:
whenever `topResidual` is integrable and `lem_exist_tk` holds at every measurable set `A`,
Algorithm 1 admits a well-defined execution trace starting from any measurable `A₀`. -/
theorem exists_topGradAlgTrace_of_reduced {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {τ σ δ_tol : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 ≤ δ_tol)
    {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hρ_int : ∀ (A : Set (EuclideanSpace ℝ (Fin d)))
      (hA : NullMeasurableSet A (volume.restrict Ω)),
      Integrable (topResidual Ω S yd g β A hA) (volume.restrict Ω))
    (hred : ∀ {A : Set (EuclideanSpace ℝ (Fin d))}
      (hA : NullMeasurableSet A (volume.restrict Ω))
      {D : Set (EuclideanSpace ℝ (Fin d))},
      D ⊆ descentSupport (topResidual Ω S yd g β A hA) →
      (hD_nm : NullMeasurableSet D (volume.restrict Ω)) →
      valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff hD_nm) - valueFunc Ω S yd g β A hA ≤
        (∫ x, |charFun (A ∆ D) x - charFun A x| *
            topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)) +
          C * ((volume.restrict Ω).real ((A ∆ D) ∆ A)) ^ (1 + ν))
    {A₀ : Set (EuclideanSpace ℝ (Fin d))} (hA₀ : NullMeasurableSet A₀ (volume.restrict Ω)) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
      (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin d))) (stop : Option ℕ),
      IsTopGradAlgTrace Ω S yd g β τ σ δ_tol A₀ A hA jStep D stop := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let _ : IsAtomless μ_vol := isAtomless_volume_restrict hΩ.nullMeasurable
  let SSet := {X : Set (EuclideanSpace ℝ (Fin d)) // NullMeasurableSet X μ_vol}
  have hpow_mem (j : ℕ) : τ ^ j ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨pow_pos hτ.1 j, pow_le_one₀ hτ.1.le hτ.2.le⟩
  let cand (X : SSet) (j : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    maxDescentSet (hρ_int X.1 X.2) (hpow_mem j)
  have hcand_max (X : SSet) (j : ℕ) :
      IsMaxDescentDirection μ_vol (topResidual Ω S yd g β X.1 X.2) (τ ^ j) (cand X j) :=
    maxDescentSet_isMax (hρ_int X.1 X.2) (hpow_mem j)
  have hcand_desc (X : SSet) (j : ℕ) :
      IsDescentDirection μ_vol (topResidual Ω S yd g β X.1 X.2) (τ ^ j) (cand X j) :=
    maxDescentSet_isDescent (hρ_int X.1 X.2) (hpow_mem j)
  have hex_j (X : SSet) (hpos : 0 < ∫ x, |topResidual Ω S yd g β X.1 X.2 x| ∂μ_vol) :
      ∃ j : ℕ, SatisfiesArmijoDescent Ω S yd g β σ X.1 X.2 (cand X j)
        (isDescentDirection_iff.mp (hcand_desc X j)).2.1 := by
    obtain ⟨t₀, ht₀_pos, -, ht₀⟩ := lem_exist_tk_of_reduced hσ hC hν X.2 hpos
      (fun hsub hnm ↦ hred X.2 hsub hnm)
    have hlim : Tendsto (fun j : ℕ ↦ τ ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hτ.1.le hτ.2
    obtain ⟨j, hj⟩ := (hlim.eventually (Iio_mem_nhds ht₀_pos)).exists
    exact ⟨j, ht₀ ⟨pow_pos hτ.1 j, le_of_lt hj⟩ (hcand_desc X j)⟩
  let stepPair (X : SSet) : SSet × ℕ × Set (EuclideanSpace ℝ (Fin d)) :=
    if h : 0 < ∫ x, |topResidual Ω S yd g β X.1 X.2 x| ∂μ_vol then
      let j := @Nat.find _ (fun _ ↦ Classical.propDecidable _) (hex_j X h)
      let D := cand X j
      (⟨X.1 ∆ D, X.2.symmDiff (isDescentDirection_iff.mp (hcand_desc X j)).2.1⟩, j, D)
    else (X, 0, ∅)
  let seq : ℕ → SSet := Nat.rec ⟨A₀, hA₀⟩ fun _ X ↦ (stepPair X).1
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ (seq k).1
  have hA : ∀ k, NullMeasurableSet (A k) μ_vol := fun k ↦ (seq k).2
  let jStep : ℕ → ℕ := fun k ↦ (stepPair (seq k)).2.1
  let D : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ (stepPair (seq k)).2.2
  let stop : Option ℕ :=
    @dite _ (∃ k, ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂μ_vol ≤ δ_tol)
      (Classical.propDecidable _)
      (fun h ↦ some (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h))
      (fun _ ↦ none)
  have hstep_pos : ∀ k, 0 < ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂μ_vol →
      IsMaxDescentDirection μ_vol (topResidual Ω S yd g β (A k) (hA k)) (τ ^ jStep k) (D k) ∧
      IsDescentDirection μ_vol (topResidual Ω S yd g β (A k) (hA k)) (τ ^ jStep k) (D k) ∧
      (∀ (hdesc_k : IsDescentDirection μ_vol (topResidual Ω S yd g β (A k) (hA k))
        (τ ^ jStep k) (D k)),
        SatisfiesArmijoDescent Ω S yd g β σ (A k) (hA k) (D k)
          (isDescentDirection_iff.mp hdesc_k).2.1) ∧
      (0 < jStep k → ∃ D', ∃ (hD' : IsDescentDirection μ_vol
          (topResidual Ω S yd g β (A k) (hA k)) (τ ^ (jStep k - 1)) D'),
          IsMaxDescentDirection μ_vol
            (topResidual Ω S yd g β (A k) (hA k)) (τ ^ (jStep k - 1)) D' ∧
          ¬ SatisfiesArmijoDescent Ω S yd g β σ (A k) (hA k) D'
              (isDescentDirection_iff.mp hD').2.1) ∧
      A (k + 1) = A k ∆ D k := fun k hk_pos ↦ by
    let j₀ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) (hex_j (seq k) hk_pos)
    have hsp : stepPair (seq k) =
        (⟨(seq k).1 ∆ cand (seq k) j₀,
            (seq k).2.symmDiff (isDescentDirection_iff.mp (hcand_desc (seq k) j₀)).2.1⟩,
          j₀, cand (seq k) j₀) := by
      dsimp only [stepPair]
      exact dite_eq_left hk_pos
    have hj_eq : jStep k = j₀ := by dsimp only [jStep]; rw [hsp]
    have hD_eq : D k = cand (seq k) j₀ := by dsimp only [D]; rw [hsp]
    have hA_eq : A (k + 1) = A k ∆ D k := by
      change (stepPair (seq k)).1.1 = (seq k).1 ∆ (stepPair (seq k)).2.2
      rw [hsp]
    have hspec : SatisfiesArmijoDescent Ω S yd g β σ (seq k).1 (seq k).2 (cand (seq k) j₀)
        (isDescentDirection_iff.mp (hcand_desc (seq k) j₀)).2.1 :=
      @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (hex_j (seq k) hk_pos)
    refine ⟨?_, ?_, ?_, ?_, hA_eq⟩
    · rw [hj_eq, hD_eq]; exact hcand_max (seq k) j₀
    · rw [hj_eq, hD_eq]; exact hcand_desc (seq k) j₀
    · intro _; simp_rw [hD_eq]; exact hspec
    · intro hj_pos
      rw [hj_eq] at hj_pos ⊢
      refine ⟨cand (seq k) (j₀ - 1), hcand_desc (seq k) _, hcand_max (seq k) _, ?_⟩
      exact @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) (hex_j (seq k) hk_pos)
        (j₀ - 1) (Nat.sub_lt hj_pos Nat.one_pos)
  have hactive_pos : ∀ k, (∀ m, stop = some m → k < m) →
      δ_tol < ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂μ_vol := by
    intro k hk
    by_cases hex : ∃ n, ∫ x, |topResidual Ω S yd g β (A n) (hA n) x| ∂μ_vol ≤ δ_tol
    · let m₀ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
      have hstop_eq : stop = some m₀ := by dsimp only [stop]; exact dite_eq_left hex
      have hlt : k < m₀ := hk m₀ hstop_eq
      exact lt_of_not_ge (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex k hlt)
    · push Not at hex
      exact hex k
  refine ⟨A, hA, jStep, D, stop, ⟨hτ, hσ, hδ, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · by_cases hex : ∃ n, ∫ x, |topResidual Ω S yd g β (A n) (hA n) x| ∂μ_vol ≤ δ_tol
    · let m₀ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
      have hstop_eq : stop = some m₀ := by dsimp only [stop]; exact dite_eq_left hex
      rw [hstop_eq]
      exact ⟨fun k hk ↦ lt_of_not_ge (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex k hk),
        @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex⟩
    · have hstop_eq : stop = none := by dsimp only [stop]; exact dite_eq_right hex
      rw [hstop_eq]
      push Not at hex
      exact hex
  · intro k hk
    exact (hstep_pos k (lt_of_le_of_lt hδ (hactive_pos k hk))).1
  · intro k hk
    exact (hstep_pos k (lt_of_le_of_lt hδ (hactive_pos k hk))).2.1
  · intro k hk
    have hpos := lt_of_le_of_lt hδ (hactive_pos k hk)
    exact (hstep_pos k hpos).2.2.1 (hstep_pos k hpos).2.1
  · intro k hk hj
    exact (hstep_pos k (lt_of_le_of_lt hδ (hactive_pos k hk))).2.2.2.1 hj
  · intro k hk
    exact (hstep_pos k (lt_of_le_of_lt hδ (hactive_pos k hk))).2.2.2.2

/-- **Well-definedness of Algorithm 1 (strongly convex case `(A1)`–`(A6)`)**. -/
theorem exists_topGradAlgTrace {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {τ σ δ_tol : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 ≤ δ_tol)
    {A₀ : Set (EuclideanSpace ℝ (Fin d))} (hA₀ : NullMeasurableSet A₀ (volume.restrict Ω)) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
      (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin d))) (stop : Option ℕ),
      IsTopGradAlgTrace Ω S yd g β τ σ δ_tol A₀ A hA jStep D stop := by
  obtain ⟨C, ν, hC, hν, hred⟩ := lem_diff_J_reduced hΩ hg hμ hS hβ
  refine exists_topGradAlgTrace_of_reduced hΩ hτ hσ hδ hC hν (fun A hA ↦ ?_) hred hA₀
  obtain ⟨uA, hminA, -⟩ := (existsUnique_subproblemMin hg hμ hA (S := S) (yd := yd) (β := β)).1
  exact integrable_topResidual_of_ae_eq hA
    (hβ.add (integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hA uA))
    (topDeriv_ae_eq hΩ hg hμ hS hβ hA hminA)

/-- **Well-definedness of Algorithm 1 (non-strongly-convex case `(A1)`–`(A3), (A4'), (A5'),
(A6)`)**. -/
theorem exists_topGradAlgTrace_nsc {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {τ σ δ_tol : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 ≤ δ_tol)
    {A₀ : Set (EuclideanSpace ℝ (Fin d))} (hA₀ : NullMeasurableSet A₀ (volume.restrict Ω)) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
      (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin d))) (stop : Option ℕ),
      IsTopGradAlgTrace Ω S yd g β τ σ δ_tol A₀ A hA jStep D stop := by
  obtain ⟨C, ν, hC, hν, hred⟩ := lem_diff_J_reduced_nsc hΩ hg hbdd hS hβ
  refine exists_topGradAlgTrace_of_reduced hΩ hτ hσ hδ hC hν (fun A hA ↦ ?_) hred hA₀
  obtain ⟨uA, hminA, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hA
  exact integrable_topResidual_of_ae_eq hA
    (hβ.add (integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hA uA))
    (topDeriv_ae_eq_nsc hΩ hg hbdd hS hβ hA hminA)

/-- **Basic convergence lemma (Lemma 6.6, `top.tex:1376–1394`)**: for any infinite
execution (`stop = none`) of Algorithm 1 under `(A3)` and `(A6)`, the objective sequence is strictly
decreasing (`J(A_{k+1}) < J(A_k)`) and the step-weighted residuals are summable:
`Summable (fun k ↦ τ ^ jStep k * ∫ x, |topResidual ... (A k) x|)`. -/
theorem lem_conv_basic {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {τ σ δ_tol : ℝ} {A₀ : Set (EuclideanSpace ℝ (Fin d))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω)}
    {jStep : ℕ → ℕ} {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (htrace : IsTopGradAlgTrace Ω S yd g β τ σ δ_tol A₀ A hA jStep D none) :
    (∀ k, valueFunc Ω S yd g β (A (k + 1)) (hA (k + 1)) < valueFunc Ω S yd g β (A k) (hA k)) ∧
      Summable (fun k ↦
        τ ^ jStep k * ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂(volume.restrict Ω)) := by
  let μ_vol := volume.restrict Ω
  have hactive : ∀ k, ∀ m, (none : Option ℕ) = some m → k < m := fun _ _ h ↦ by cases h
  have hstep_ineq (k : ℕ) :
      valueFunc Ω S yd g β (A (k + 1)) (hA (k + 1)) - valueFunc Ω S yd g β (A k) (hA k) ≤
        - σ * (τ ^ jStep k * ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂μ_vol) := by
    have hdesc := htrace.hdesc k (hactive k)
    have harm := htrace.harmijo k (hactive k)
    have hupd := htrace.hupdate k (hactive k)
    have hdesc_nm := (isDescentDirection_iff.mp hdesc).2.1
    have hval_eq : valueFunc Ω S yd g β (A (k + 1)) (hA (k + 1)) =
        valueFunc Ω S yd g β (A k ∆ D k) ((hA k).symmDiff hdesc_nm) :=
      valueFunc_congr_ae S yd g β (hA (k + 1)) ((hA k).symmDiff hdesc_nm)
        (hupd ▸ ae_of_all _ fun _ ↦ Iff.rfl)
    have hchi := (lem_diffchi_rho
      (Eventually.of_forall (topResidual_nonpos Ω S yd g β (A k) (hA k))) (A k) hdesc).2
    rw [satisfiesArmijoDescent_iff] at harm
    have hmul := mul_le_mul_of_nonneg_left hchi htrace.hσ.1.le
    rw [hval_eq]
    linarith
  have hstrict : ∀ k, valueFunc Ω S yd g β (A (k + 1)) (hA (k + 1)) <
      valueFunc Ω S yd g β (A k) (hA k) := fun k ↦ by
    have hρ_pos : 0 < ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂μ_vol :=
      lt_of_le_of_lt htrace.hδ (htrace.hstop_cond k)
    have ht_pos : 0 < τ ^ jStep k := pow_pos htrace.hτ.1 (jStep k)
    have hneg : 0 < σ * (τ ^ jStep k * ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂μ_vol) :=
      mul_pos htrace.hσ.1 (mul_pos ht_pos hρ_pos)
    linarith [hstep_ineq k]
  refine ⟨hstrict, ?_⟩
  let a : ℕ → ℝ := fun k ↦
    τ ^ jStep k * ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂μ_vol
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg (pow_nonneg htrace.hτ.1.le _) (integral_nonneg fun _ ↦ abs_nonneg _)
  refine summable_of_sum_range_le (c := (valueFunc Ω S yd g β (A 0) (hA 0) +
      ∫ x, |β x| ∂μ_vol) / σ) ha_nn fun n ↦ ?_
  have htele : ∀ n : ℕ, σ * (∑ k ∈ Finset.range n, a k) ≤
      valueFunc Ω S yd g β (A 0) (hA 0) - valueFunc Ω S yd g β (A n) (hA n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep_ineq k]
  have hlow := neg_lintegral_abs_beta_le_valueFunc S yd hg hβ (hA n)
  have hbound : σ * (∑ k ∈ Finset.range n, a k) ≤
      valueFunc Ω S yd g β (A 0) (hA 0) + ∫ x, |β x| ∂μ_vol := by
    linarith [htele n]
  exact (le_div_iff₀' htrace.hσ.1).mpr hbound

/-- **Abstract convergence theorem (Theorem 6.7 core, `top.tex:1398–1407`)**: given a uniform
reduced expansion `(C, ν)` and optimality-defect error bound `J(A) - inf J ≤ ∫ |ρ_A|`, any
execution trace of Algorithm 1 satisfies the exact `Xor` dichotomy between finite termination at
a `δ_tol`-solution and an infinite sequence with `‖ρ_k‖_{L¹} → 0` and `J(A_k) → inf J`;
moreover `0 < δ_tol` forces finite termination. -/
theorem thm_convergence_of_reduced {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hred : ∀ {A : Set (EuclideanSpace ℝ (Fin d))}
      (hA : NullMeasurableSet A (volume.restrict Ω))
      {D : Set (EuclideanSpace ℝ (Fin d))},
      D ⊆ descentSupport (topResidual Ω S yd g β A hA) →
      (hD_nm : NullMeasurableSet D (volume.restrict Ω)) →
      valueFunc Ω S yd g β (A ∆ D) (hA.symmDiff hD_nm) - valueFunc Ω S yd g β A hA ≤
        (∫ x, |charFun (A ∆ D) x - charFun A x| *
            topResidual Ω S yd g β A hA x ∂(volume.restrict Ω)) +
          C * ((volume.restrict Ω).real ((A ∆ D) ∆ A)) ^ (1 + ν))
    (herr : ∀ (A : Set (EuclideanSpace ℝ (Fin d)))
      (hA : NullMeasurableSet A (volume.restrict Ω)),
      valueFunc Ω S yd g β A hA -
        sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
          (hB : NullMeasurableSet B (volume.restrict Ω)),
          r = valueFunc Ω S yd g β B hB} ≤
        ∫ x, |topResidual Ω S yd g β A hA x| ∂(volume.restrict Ω))
    {τ σ δ_tol : ℝ} {A₀ : Set (EuclideanSpace ℝ (Fin d))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω)}
    {jStep : ℕ → ℕ} {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {stop : Option ℕ}
    (htrace : IsTopGradAlgTrace Ω S yd g β τ σ δ_tol A₀ A hA jStep D stop) :
    Xor
      (∃ m : ℕ, stop = some m ∧
        valueFunc Ω S yd g β (A m) (hA m) -
          sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
            (hB : NullMeasurableSet B (volume.restrict Ω)),
            r = valueFunc Ω S yd g β B hB} ≤ δ_tol)
      (stop = none ∧
        Tendsto (fun k ↦ ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂(volume.restrict Ω))
          atTop (𝓝 0) ∧
        Tendsto (fun k ↦ valueFunc Ω S yd g β (A k) (hA k)) atTop
          (𝓝 (sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
            (hB : NullMeasurableSet B (volume.restrict Ω)),
            r = valueFunc Ω S yd g β B hB}))) ∧
    (0 < δ_tol → ∃ m : ℕ, stop = some m) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let Jinf : ℝ := sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : NullMeasurableSet B μ_vol), r = valueFunc Ω S yd g β B hB}
  obtain ⟨-, hbdd_nm, -⟩ := bddBelow_and_iInf_valueFuncOnAlg S yd hg hβ
  cases hstop : stop with
  | some m =>
    rw [hstop] at htrace
    have hρm : ∫ x, |topResidual Ω S yd g β (A m) (hA m) x| ∂μ_vol ≤ δ_tol := htrace.hstop_cond.2
    have hsol_m : valueFunc Ω S yd g β (A m) (hA m) - Jinf ≤ δ_tol :=
      (herr (A m) (hA m)).trans hρm
    refine ⟨Or.inl ⟨⟨m, rfl, hsol_m⟩, fun h ↦ by cases h.1⟩, fun _ ↦ ⟨m, rfl⟩⟩
  | none =>
    rw [hstop] at htrace
    have hactive : ∀ k, ∀ m, (none : Option ℕ) = some m → k < m :=
      fun _ _ h ↦ by cases h
    have hsumm := (lem_conv_basic hg hβ htrace).2
    let N : ℕ → ℝ := fun k ↦ ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂μ_vol
    have hN_nn : ∀ k, 0 ≤ N k := fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _
    let CΩ : ℝ := C * (μ_vol.real Set.univ) ^ (1 + ν) * τ ^ (-ν) + 1
    have hCΩ_pos : 0 < CΩ := by
      dsimp only [CΩ]
      have h1 : 0 ≤ C * (μ_vol.real Set.univ) ^ (1 + ν) * τ ^ (-ν) :=
        mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg measureReal_nonneg _))
          (Real.rpow_nonneg htrace.hτ.1.le _)
      linarith
    have h1σ_pos : 0 < 1 - σ := by linarith [htrace.hσ.2]
    let c₀ : ℝ := ((1 - σ) / CΩ) ^ ν⁻¹
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos h1σ_pos hCΩ_pos) _
    have hterm_le (k : ℕ) :
        min (N k) (c₀ * (N k) ^ (1 + ν⁻¹)) ≤ τ ^ jStep k * N k := by
      by_cases hj : jStep k = 0
      · rw [hj, pow_zero, one_mul]
        exact min_le_left _ _
      · have hj_pos : 0 < jStep k := Nat.pos_of_ne_zero hj
        obtain ⟨D', hD', -, hnot_arm⟩ := htrace.hmin_backtrack k (hactive k) hj_pos
        rw [satisfiesArmijoDescent_iff, not_le] at hnot_arm
        let t_prev : ℝ := τ ^ (jStep k - 1)
        have ht_prev_pos : 0 < t_prev := pow_pos htrace.hτ.1 _
        obtain ⟨hD'_sub, hD'_nm, -, -⟩ := isDescentDirection_iff.mp hD'
        have hex := armijo_excess_le_of_reduced htrace.hσ hC hν (hA k) ht_prev_pos.le hD'
          (hred (hA k) hD'_sub hD'_nm)
        have hR_le : μ_vol.real (descentSupport (topResidual Ω S yd g β (A k) (hA k))) ≤
            μ_vol.real Set.univ :=
          measureReal_mono (subset_univ _)
        have hRpow_le :
            (μ_vol.real (descentSupport (topResidual Ω S yd g β (A k) (hA k)))) ^ (1 + ν) ≤
              (μ_vol.real Set.univ) ^ (1 + ν) :=
          Real.rpow_le_rpow measureReal_nonneg hR_le (by linarith)
        have hpos_rhs : 0 < -(1 - σ) * N k * t_prev +
            C * (μ_vol.real Set.univ) ^ (1 + ν) * t_prev ^ (1 + ν) := by
          have h1 : 0 < -(1 - σ) * N k * t_prev +
              C * (μ_vol.real (descentSupport (topResidual Ω S yd g β (A k) (hA k)))) ^ (1 + ν) *
                t_prev ^ (1 + ν) := by linarith
          have h2 : C * (μ_vol.real (descentSupport
                (topResidual Ω S yd g β (A k) (hA k)))) ^ (1 + ν) * t_prev ^ (1 + ν) ≤
              C * (μ_vol.real Set.univ) ^ (1 + ν) * t_prev ^ (1 + ν) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRpow_le hC.le)
              (Real.rpow_nonneg ht_prev_pos.le _)
          linarith
        have ht_prev_eq : t_prev ^ (1 + ν) = t_prev * t_prev ^ ν := by
          rw [Real.rpow_add ht_prev_pos, Real.rpow_one]
        rw [ht_prev_eq] at hpos_rhs
        have hstep_bound : (1 - σ) * N k ≤ C * (μ_vol.real Set.univ) ^ (1 + ν) * t_prev ^ ν := by
          nlinarith [ht_prev_pos]
        have ht_ratio : t_prev = τ ^ jStep k * τ⁻¹ := by
          dsimp only [t_prev]
          have hjk : jStep k = (jStep k - 1) + 1 := (Nat.sub_add_cancel hj_pos).symm
          have hτne : τ ≠ 0 := htrace.hτ.1.ne'
          calc τ ^ (jStep k - 1) = τ ^ (jStep k - 1) * τ * τ⁻¹ := by field_simp [hτne]
            _ = τ ^ ((jStep k - 1) + 1) * τ⁻¹ := by rw [pow_succ]
            _ = τ ^ jStep k * τ⁻¹ := by rw [← hjk]
        have ht_prev_nu : t_prev ^ ν = (τ ^ jStep k) ^ ν * τ ^ (-ν) := by
          rw [ht_ratio, Real.mul_rpow (pow_nonneg htrace.hτ.1.le _) (inv_nonneg.mpr htrace.hτ.1.le),
            Real.inv_rpow htrace.hτ.1.le, Real.rpow_neg htrace.hτ.1.le]
        have hstep2 : (1 - σ) * N k ≤ CΩ * (τ ^ jStep k) ^ ν := by
          rw [ht_prev_nu] at hstep_bound
          have hC_le : C * (μ_vol.real Set.univ) ^ (1 + ν) * τ ^ (-ν) ≤ CΩ := by
            dsimp only [CΩ]; linarith
          calc (1 - σ) * N k
              ≤ C * (μ_vol.real Set.univ) ^ (1 + ν) * ((τ ^ jStep k) ^ ν * τ ^ (-ν)) :=
                hstep_bound
            _ = (C * (μ_vol.real Set.univ) ^ (1 + ν) * τ ^ (-ν)) * (τ ^ jStep k) ^ ν := by ring
            _ ≤ CΩ * (τ ^ jStep k) ^ ν :=
                mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (pow_nonneg htrace.hτ.1.le _) _)
        have hdiv_le : ((1 - σ) / CΩ) * N k ≤ (τ ^ jStep k) ^ ν := by
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀' hCΩ_pos).mpr hstep2
        have htk_lb : c₀ * (N k) ^ ν⁻¹ ≤ τ ^ jStep k := by
          have h1 := Real.rpow_le_rpow
            (mul_nonneg (div_nonneg h1σ_pos.le hCΩ_pos.le) (hN_nn k)) hdiv_le
            (inv_nonneg.mpr hν.le)
          rw [Real.mul_rpow (div_nonneg h1σ_pos.le hCΩ_pos.le) (hN_nn k),
            ← Real.rpow_mul (pow_nonneg htrace.hτ.1.le _), mul_inv_cancel₀ hν.ne',
            Real.rpow_one] at h1
          exact h1
        have hprod_lb : c₀ * (N k) ^ (1 + ν⁻¹) ≤ τ ^ jStep k * N k := by
          have hN_pos : 0 < N k := lt_of_le_of_lt htrace.hδ (htrace.hstop_cond k)
          have hpow_add : (N k) ^ (1 + ν⁻¹) = (N k) ^ ν⁻¹ * N k := by
            rw [Real.rpow_add hN_pos, Real.rpow_one, mul_comm]
          rw [hpow_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right htk_lb hN_pos.le
        exact (min_le_right _ _).trans hprod_lb
    have hmin_summ : Summable (fun k ↦ min (N k) (c₀ * (N k) ^ (1 + ν⁻¹))) :=
      Summable.of_nonneg_of_le
        (fun k ↦ le_min (hN_nn k) (mul_nonneg hc₀_pos.le (Real.rpow_nonneg (hN_nn k) _)))
        hterm_le hsumm
    have hmin_zero : Tendsto (fun k ↦ min (N k) (c₀ * (N k) ^ (1 + ν⁻¹))) atTop (𝓝 0) :=
      hmin_summ.tendsto_atTop_zero
    have hN_zero : Tendsto N atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ₁ : ℝ := min ε (c₀ * ε ^ (1 + ν⁻¹))
      have hδ₁_pos : 0 < δ₁ :=
        lt_min hε (mul_pos hc₀_pos (Real.rpow_pos_of_pos hε _))
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hmin_zero) δ₁ hδ₁_pos
      refine ⟨K, fun k hk ↦ ?_⟩
      have hlt : min (N k) (c₀ * (N k) ^ (1 + ν⁻¹)) < δ₁ := by
        have hnn : 0 ≤ min (N k) (c₀ * (N k) ^ (1 + ν⁻¹)) :=
          le_min (hN_nn k) (mul_nonneg hc₀_pos.le (Real.rpow_nonneg (hN_nn k) _))
        have h1 := hK k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hN_nn k)]
      by_contra hge
      push Not at hge
      have hpow_ge : c₀ * ε ^ (1 + ν⁻¹) ≤ c₀ * (N k) ^ (1 + ν⁻¹) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hε.le hge (by positivity)) hc₀_pos.le
      have hmin_ge : δ₁ ≤ min (N k) (c₀ * (N k) ^ (1 + ν⁻¹)) :=
        le_min ((min_le_left _ _).trans hge) ((min_le_right _ _).trans hpow_ge)
      linarith
    have hJ_lim : Tendsto (fun k ↦ valueFunc Ω S yd g β (A k) (hA k)) atTop (𝓝 Jinf) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hN_zero.const_add Jinf) (fun k ↦ ?_) (fun k ↦ ?_)
      · exact csInf_le hbdd_nm ⟨A k, hA k, rfl⟩
      · linarith [herr (A k) (hA k)]
    refine ⟨Or.inr ⟨⟨rfl, hN_zero, hJ_lim⟩, fun ⟨_, hm, _⟩ ↦ by cases hm⟩, ?_⟩
    intro hδ_pos
    exfalso
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hN_zero) δ_tol hδ_pos
    have hlt : N K < δ_tol := by
      have h1 := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hN_nn K)] at h1
    linarith [htrace.hstop_cond K]

/-- **Main convergence theorem (Theorem 6.7, `top.tex:1398–1407`, strongly convex case
`(A1)`–`(A6)`)**: for any trace of Algorithm 1 under `(A1)`–`(A6)` for $d \ge 1$, exactly one of
finite termination at a $\delta_{\mathrm{tol}}$-solution or an infinite minimizing sequence with
$\|\rho_k\|_{L^1(\Omega)} \to 0$ holds; in particular $\delta_{\mathrm{tol}} > 0$ guarantees
finite termination. -/
theorem thm_convergence {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {τ σ δ_tol : ℝ} {A₀ : Set (EuclideanSpace ℝ (Fin d))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω)}
    {jStep : ℕ → ℕ} {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {stop : Option ℕ}
    (htrace : IsTopGradAlgTrace Ω S yd g β τ σ δ_tol A₀ A hA jStep D stop) :
    Xor
      (∃ m : ℕ, stop = some m ∧
        valueFunc Ω S yd g β (A m) (hA m) -
          sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
            (hB : NullMeasurableSet B (volume.restrict Ω)),
            r = valueFunc Ω S yd g β B hB} ≤ δ_tol)
      (stop = none ∧
        Tendsto (fun k ↦ ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂(volume.restrict Ω))
          atTop (𝓝 0) ∧
        Tendsto (fun k ↦ valueFunc Ω S yd g β (A k) (hA k)) atTop
          (𝓝 (sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
            (hB : NullMeasurableSet B (volume.restrict Ω)),
            r = valueFunc Ω S yd g β B hB}))) ∧
    (0 < δ_tol → ∃ m : ℕ, stop = some m) := by
  obtain ⟨C, ν, hC, hν, hred⟩ := lem_diff_J_reduced hΩ hg hμ hS hβ
  refine thm_convergence_of_reduced hΩ hg hβ hC hν hred (fun B hB ↦ ?_) htrace
  obtain ⟨uB, hminB, -⟩ := (existsUnique_subproblemMin hg hμ hB (S := S) (yd := yd) (β := β)).1
  have herr := (lem_error_est hΩ hg hμ hS hβ hB hminB).2.1
  have hbarH_int :=
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hB uB
  have hdef := integral_abs_topResidual_eq_defectDelta hβ hB hbarH_int
    (topDeriv_ae_eq hΩ hg hμ hS hβ hB hminB)
  rwa [hdef]

/-- **Main convergence theorem (Theorem 6.7, `top.tex:1398–1407`, non-strongly-convex case
`(A1)`–`(A3), (A4'), (A5'), (A6)`)**. -/
theorem thm_convergence_nsc {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {τ σ δ_tol : ℝ} {A₀ : Set (EuclideanSpace ℝ (Fin d))}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω)}
    {jStep : ℕ → ℕ} {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {stop : Option ℕ}
    (htrace : IsTopGradAlgTrace Ω S yd g β τ σ δ_tol A₀ A hA jStep D stop) :
    Xor
      (∃ m : ℕ, stop = some m ∧
        valueFunc Ω S yd g β (A m) (hA m) -
          sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
            (hB : NullMeasurableSet B (volume.restrict Ω)),
            r = valueFunc Ω S yd g β B hB} ≤ δ_tol)
      (stop = none ∧
        Tendsto (fun k ↦ ∫ x, |topResidual Ω S yd g β (A k) (hA k) x| ∂(volume.restrict Ω))
          atTop (𝓝 0) ∧
        Tendsto (fun k ↦ valueFunc Ω S yd g β (A k) (hA k)) atTop
          (𝓝 (sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
            (hB : NullMeasurableSet B (volume.restrict Ω)),
            r = valueFunc Ω S yd g β B hB}))) ∧
    (0 < δ_tol → ∃ m : ℕ, stop = some m) := by
  obtain ⟨C, ν, hC, hν, hred⟩ := lem_diff_J_reduced_nsc hΩ hg hbdd hS hβ
  refine thm_convergence_of_reduced hΩ hg hβ hC hν hred (fun B hB ↦ ?_) htrace
  obtain ⟨uB, hminB, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hB
  have herr := (lem_error_est_nsc hΩ hg hbdd hS hβ hB hminB).2.1
  have hbarH_int :=
    integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hB uB
  have hdef := integral_abs_topResidual_eq_defectDelta hβ hB hbarH_int
    (topDeriv_ae_eq_nsc hΩ hg hbdd hS hβ hB hminB)
  rwa [hdef]

end AlgorithmAndConvergence

end Papers.arxiv_2211_12246

end
