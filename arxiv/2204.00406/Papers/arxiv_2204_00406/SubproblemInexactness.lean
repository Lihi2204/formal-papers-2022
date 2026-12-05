module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00406.SubproblemObjective

import TauCeti.Analysis.Convex.Strong

/-!
# Controlling the Inexactness of the Stochastic Proximal Point Update

Formalizes Section 5 (`sec:inexactness`) of `arXiv:2204.00406` (`v1`), relating the dual
subproblem gradient stopping tolerance `‖∇ 𝒰(ξ)‖ ≤ ε_sub` (`alg:semismooth_newton`) to the
dual error `‖ξ - hatXi‖` and primal step inexactness `‖x⁺ - x̂⁺‖`:

* Equation (5.1) (`eqn:inexactness_xi`, `spp_article.tex:508-511`):
  `norm_sub_minimizer_le_of_norm_subprobV_le`.
* Batch-adjoint operator bound (`spp_article.tex:530-531`): `norm_batchAdjointCLM_le`.
* Proposition 5.1 (`prop:inexactness_bound`, `spp_article.tex:516-533`):
  `inexactness_bound_prop`.
* Bridge to `IsInexactSNSSPStep` (`alg:snspp` + `alg:semismooth_newton`):
  `isInexactSNSSPStep_of_norm_subprobV_le`, `norm_batchAdjointCLM_sub_le`,
  `norm_snsppUpdate_sub_exact_le`.

## Main declarations

* `Papers.arxiv_2204_00406.norm_sub_minimizer_le_of_norm_subprobV_le`
* `Papers.arxiv_2204_00406.norm_batchAdjointCLM_le`
* `Papers.arxiv_2204_00406.inexactness_bound_prop`
* `Papers.arxiv_2204_00406.isInexactSNSSPStep_of_norm_subprobV_le`
* `Papers.arxiv_2204_00406.norm_batchAdjointCLM_sub_le`
* `Papers.arxiv_2204_00406.norm_snsppUpdate_sub_exact_le`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

*  (lines 500--511): `norm_sub_minimizer_le_of_norm_subprobV_le`.
*  (lines 515--534): `norm_batchAdjointCLM_le`,
  `inexactness_bound_prop`, `isInexactSNSSPStep_of_norm_subprobV_le`,
  `norm_batchAdjointCLM_sub_le`, `norm_snsppUpdate_sub_exact_le`.

## Formalization Notes

* In `prop:inexactness_bound` (`spp_article.tex:517-523`), `b > 0` (`b ∈ [N]`) and
  `0 ≤ ε_sub` (since `‖ξ - hatXi‖ ≤ ε_sub / μ_*`) are implicit from `alg:semismooth_newton`.
-/

public section

noncomputable section

open Finset Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace
  RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

section Inexactness

private lemma strongConvexOn_subprobU_domainD {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn (domainD P MA.gamma κ) (muStar MA) (subprobU P MA.gamma α κ x v) := by
  have hsc := (subprobUEreal_isStrongConvexEReal MA hα κ x v).2
  refine ⟨convex_domainD MA κ, fun u hu w hw a b ha hb hab ↦ ?_⟩
  have h1 := hsc.2
    ((subprobUEreal_ne_top_iff P MA.gamma α κ x v u).2.mpr
      (domainD_subset_effDomainE P MA.gamma κ hu))
    ((subprobUEreal_ne_top_iff P MA.gamma α κ x v w).2.mpr
      (domainD_subset_effDomainE P MA.gamma κ hw))
    ha hb hab
  simpa only [subprobU_def] using h1

/-- Equation (5.1) (`eqn:inexactness_xi`, `spp_article.tex:508-511`):
on the open domain `domainD`, strong convexity of `𝒰` with modulus `μ_*` yields
`‖ξ - hatXi‖ ≤ μ_*⁻¹ * ‖𝒱(ξ)‖` for the unique minimizer `hatXi ∈ 𝒟` of `𝒰`. -/
theorem norm_sub_minimizer_le_of_norm_subprobV_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    {α : ℝ≥0} (hα : 0 < α) (hb : 0 < b) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n))
    {ξ hatXi : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ) (hhat_dom : hatXi ∈ domainD P MA.gamma κ)
    (hhat_V0 : subprobV P MA.gamma α κ x v hatXi = 0) :
    ‖ξ - hatXi‖ ≤ (muStar MA)⁻¹ * ‖subprobV P MA.gamma α κ x v ξ‖ := by
  have hμ : 0 < muStar MA := muStar_pos MA
  rcases eq_or_ne ξ hatXi with rfl | hne
  · simp [hhat_V0]
  · have hsc := strongConvexOn_subprobU_domainD MA hα κ x v
    have hfdξ := (hasGradientAt_subprobU MA CA hα hb κ x v hξ).hasFDerivAt.hasFDerivWithinAt
      (s := domainD P MA.gamma κ)
    have hfdh :=
      (hasGradientAt_subprobU MA CA hα hb κ x v hhat_dom).hasFDerivAt.hasFDerivWithinAt
        (s := domainD P MA.gamma κ)
    have h1 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc hξ hhat_dom hfdξ
    have h2 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc hhat_dom hξ hfdh
    rw [hhat_V0, map_zero, zero_apply, add_zero] at h2
    rw [InnerProductSpace.toDual_apply_apply, norm_sub_rev hatXi ξ] at h1
    have hinner : ⟪subprobV P MA.gamma α κ x v ξ, hatXi - ξ⟫_ℝ ≤
        -muStar MA * ‖ξ - hatXi‖ ^ 2 := by linarith
    have hcs := abs_real_inner_le_norm (subprobV P MA.gamma α κ x v ξ) (hatXi - ξ)
    have hneg : -⟪subprobV P MA.gamma α κ x v ξ, hatXi - ξ⟫_ℝ ≤
        ‖subprobV P MA.gamma α κ x v ξ‖ * ‖ξ - hatXi‖ := by
      rw [norm_sub_rev hatXi ξ] at hcs
      linarith [(abs_le.1 hcs).1]
    have hnpos : 0 < ‖ξ - hatXi‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmul : muStar MA * ‖ξ - hatXi‖ ≤ ‖subprobV P MA.gamma α κ x v ξ‖ := by
      nlinarith
    rw [← div_eq_inv_mul, le_div_iff₀' hμ]
    exact hmul

/-- Batch-adjoint operator estimate (`prop:inexactness_bound`, `spp_article.tex:530-531`):
for `0 < b`, `‖𝒜_S^⊤ ζ‖ ≤ (aBar P)^{1/2} / b^{1/2} * ‖ζ‖`. -/
theorem norm_batchAdjointCLM_le {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (hb : 0 < b) (κ : Fin b → Fin N)
    (ζ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    ‖batchAdjointCLM P κ ζ‖ ≤ Real.sqrt (aBar P) / Real.sqrt (b : ℝ) * ‖ζ‖ := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsqb : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb'
  have ha_nn : 0 ≤ Real.sqrt (aBar P) := Real.sqrt_nonneg _
  rw [batchAdjointCLM_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb'.le)]
  have hsum : ‖∑ j : Fin b, (P.A (κ j))ᵀ.toEuclideanLin (ζ j)‖ ≤
      Real.sqrt (aBar P) * ∑ j : Fin b, ‖ζ j‖ := by
    calc ‖∑ j : Fin b, (P.A (κ j))ᵀ.toEuclideanLin (ζ j)‖
        ≤ ∑ j : Fin b, ‖(P.A (κ j))ᵀ.toEuclideanLin (ζ j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin b, ‖(P.A (κ j))ᵀ‖ * ‖ζ j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ Matrix.norm_toEuclideanLin_le _ _
      _ = ∑ j : Fin b, ‖P.A (κ j)‖ * ‖ζ j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.l2_opNorm_transpose]
      _ ≤ ∑ j : Fin b, Real.sqrt (aBar P) * ‖ζ j‖ := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (norm_A_le_sqrt_aBar P (κ j)) (norm_nonneg _)
      _ = Real.sqrt (aBar P) * ∑ j : Fin b, ‖ζ j‖ := by rw [← Finset.mul_sum]
  have hcs : ∑ j : Fin b, ‖ζ j‖ ≤ Real.sqrt (b : ℝ) * ‖ζ‖ := by
    have hsq : (∑ j : Fin b, (1 : ℝ) * ‖ζ j‖) ^ 2 ≤
        (∑ _j : Fin b, (1 : ℝ) ^ 2) * ∑ j : Fin b, ‖ζ j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖ζ j‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← PiLp.norm_sq_eq_of_L2] at hsq
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.sqrt_mul hb'.le, Real.sqrt_sq (norm_nonneg ζ)] at hsqrt
    exact hsqrt
  calc (b : ℝ)⁻¹ * ‖∑ j : Fin b, (P.A (κ j))ᵀ.toEuclideanLin (ζ j)‖
      ≤ (b : ℝ)⁻¹ * (Real.sqrt (aBar P) * ∑ j : Fin b, ‖ζ j‖) := by
        gcongr
    _ ≤ (b : ℝ)⁻¹ * (Real.sqrt (aBar P) * (Real.sqrt (b : ℝ) * ‖ζ‖)) := by
        gcongr
    _ = Real.sqrt (aBar P) / Real.sqrt (b : ℝ) * ‖ζ‖ := by
        have hbb : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb'.le
        calc (b : ℝ)⁻¹ * (Real.sqrt (aBar P) * (Real.sqrt (b : ℝ) * ‖ζ‖))
            = (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ))⁻¹ *
                (Real.sqrt (aBar P) * (Real.sqrt (b : ℝ) * ‖ζ‖)) := by rw [hbb]
          _ = Real.sqrt (aBar P) / Real.sqrt (b : ℝ) * ‖ζ‖ := by
              field_simp [hsqb.ne']

/-- Proposition 5.1 (`prop:inexactness_bound`, `spp_article.tex:516-533`):
under `(A1)` and `(A4)`, if `hatXi` is the unique minimizer of `𝒰` in `𝒟` and `ξ ∈ 𝒟`
satisfies `‖𝒱(ξ)‖ ≤ εSub`, then setting `x⁺ = prox_{α φ}(x - α 𝒜_S^⊤ ξ + v)` and
`x̂⁺ = prox_{α φ}(x - α 𝒜_S^⊤ hatXi + v)`, we have
`‖ξ - hatXi‖ ≤ εSub / μ_*` and
`‖x⁺ - x̂⁺‖ ≤ α * ‖𝒜_S^⊤ (ξ - hatXi)‖ ≤ (α * aBar^{1/2} / (μ_* * b^{1/2})) * εSub`. -/
theorem inexactness_bound_prop {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n)) {εSub : ℝ}
    {ξ hatXi : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ) (hhat_dom : hatXi ∈ domainD P MA.gamma κ)
    (hhat_V0 : subprobV P MA.gamma α κ x v hatXi = 0)
    (hε : ‖subprobV P MA.gamma α κ x v ξ‖ ≤ εSub) :
    let xPlus := TauCeti.proximalMap P.phi α (subprobZ P α κ x v ξ)
    let hatXPlus := TauCeti.proximalMap P.phi α (subprobZ P α κ x v hatXi)
    ‖ξ - hatXi‖ ≤ εSub / muStar MA ∧
      ‖xPlus - hatXPlus‖ ≤ (α : ℝ) * ‖batchAdjointCLM P κ (ξ - hatXi)‖ ∧
      (α : ℝ) * ‖batchAdjointCLM P κ (ξ - hatXi)‖ ≤
        (α : ℝ) * Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * εSub := by
  intro xPlus hatXPlus
  have hμ : 0 < muStar MA := muStar_pos MA
  have hxi : ‖ξ - hatXi‖ ≤ εSub / muStar MA := by
    calc ‖ξ - hatXi‖
        ≤ (muStar MA)⁻¹ * ‖subprobV P MA.gamma α κ x v ξ‖ :=
          norm_sub_minimizer_le_of_norm_subprobV_le MA CA hα hb κ x v hξ hhat_dom hhat_V0
      _ ≤ (muStar MA)⁻¹ * εSub := by gcongr
      _ = εSub / muStar MA := by rw [div_eq_inv_mul]
  have hprox : ‖xPlus - hatXPlus‖ ≤ (α : ℝ) * ‖batchAdjointCLM P κ (ξ - hatXi)‖ := by
    have hlip := (TauCeti.lipschitzWith_proximalMap P.phi_proper P.phi_convex P.phi_lsc
      hα).dist_le_mul (subprobZ P α κ x v ξ) (subprobZ P α κ x v hatXi)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
    have hdiff : subprobZ P α κ x v ξ - subprobZ P α κ x v hatXi =
        -((α : ℝ) • batchAdjointCLM P κ (ξ - hatXi)) := by
      simp only [subprobZ_apply, map_sub, smul_sub]; abel
    refine hlip.trans ?_
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg α.coe_nonneg]
  have hadj : (α : ℝ) * ‖batchAdjointCLM P κ (ξ - hatXi)‖ ≤
      (α : ℝ) * Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * εSub := by
    have h1 := mul_le_mul_of_nonneg_left (norm_batchAdjointCLM_le P hb κ (ξ - hatXi)) α.coe_nonneg
    have h2 : (α : ℝ) * (Real.sqrt (aBar P) / Real.sqrt (b : ℝ) * ‖ξ - hatXi‖) ≤
        (α : ℝ) * (Real.sqrt (aBar P) / Real.sqrt (b : ℝ) * (εSub / muStar MA)) := by
      gcongr
    refine h1.trans (h2.trans_eq ?_)
    ring
  exact ⟨hxi, hprox, hadj⟩

/-- Bridge from `alg:semismooth_newton` termination `‖subprobV ... ξ‖ ≤ εSub` to the inexact step
predicate `IsInexactSNSSPStep` (`alg:snspp`). -/
theorem isInexactSNSSPStep_of_norm_subprobV_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    {α : ℝ≥0} (hα : 0 < α) (hb : 0 < b) (κ : Fin b → Fin N)
    (x xTilde : EuclideanSpace ℝ (Fin n)) {εSub : ℝ}
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ)
    (hε : ‖subprobV P MA.gamma α κ x (-hatVShift P MA.gamma α κ x xTilde) ξ‖ ≤ εSub) :
    IsInexactSNSSPStep P MA.gamma α εSub (muStar MA) κ x xTilde
      (snsppUpdate P MA.gamma α κ x xTilde ξ) ξ := by
  obtain ⟨hatXi, ⟨hhat_dom, _, hhat_V0, _, _⟩, _⟩ :=
    existsUnique_minimizer_subprobUEreal MA CA hα hb κ x (-hatVShift P MA.gamma α κ x xTilde)
  have hxi : ‖ξ - hatXi‖ ≤ εSub / muStar MA := by
    calc ‖ξ - hatXi‖
        ≤ (muStar MA)⁻¹ *
            ‖subprobV P MA.gamma α κ x (-hatVShift P MA.gamma α κ x xTilde) ξ‖ :=
          norm_sub_minimizer_le_of_norm_subprobV_le MA CA hα hb κ x
            (-hatVShift P MA.gamma α κ x xTilde) hξ hhat_dom hhat_V0
      _ ≤ (muStar MA)⁻¹ * εSub := by gcongr; exact inv_nonneg.mpr (muStar_pos MA).le
      _ = εSub / muStar MA := by rw [div_eq_inv_mul]
  rw [isInexactSNSSPStep_iff]
  refine ⟨rfl, hatXi, fun j ↦ ?_, hxi⟩
  have hVj := congrArg (fun v ↦ v j) hhat_V0
  simp only [subprobV_apply, PiLp.zero_apply, sub_eq_zero] at hVj
  have hsubz : subprobZ P α κ x (-hatVShift P MA.gamma α κ x xTilde) hatXi =
      x - (α : ℝ) • batchAdjointCLM P κ hatXi - hatVShift P MA.gamma α κ x xTilde := by
    simp only [subprobZ_apply, sub_eq_add_neg]
  have hinv := (gradient_fenchelConjugate_hatFI_eq_iff MA CA (κ j)
    ((P.A (κ j)).toEuclideanLin (snsppUpdate P MA.gamma α κ x xTilde hatXi)) (hatXi j)).mp ?_
  · exact hinv
  · refine ⟨(mem_domainD_iff P MA.gamma κ hatXi).mp hhat_dom j, ?_⟩
    simpa only [snsppUpdate_apply, hsubz] using hVj

/-- Error bounds extracted directly from `IsInexactSNSSPStep`: dual residual `‖𝒜_S^⊤ (ξ - x̂i)‖`
and primal step error `‖x⁺ - x̂⁺‖`. -/
theorem norm_batchAdjointCLM_sub_le {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    {ε μStar : ℝ} (_hμ : 0 < μStar) (hb : 0 < b) {κ : Fin b → Fin N}
    {ξ xiExact : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hnorm : ‖ξ - xiExact‖ ≤ ε / μStar) :
    ‖batchAdjointCLM P κ (ξ - xiExact)‖ ≤
      Real.sqrt (aBar P) / (μStar * Real.sqrt (b : ℝ)) * ε := by
  have h1 := norm_batchAdjointCLM_le P hb κ (ξ - xiExact)
  have h2 : Real.sqrt (aBar P) / Real.sqrt (b : ℝ) * ‖ξ - xiExact‖ ≤
      Real.sqrt (aBar P) / Real.sqrt (b : ℝ) * (ε / μStar) := by
    gcongr
  refine h1.trans (h2.trans_eq ?_)
  ring

/-- Primal inexactness bound directly from `IsInexactSNSSPStep` (`prop:inexactness_bound`). -/
theorem norm_snsppUpdate_sub_exact_le {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) {γ : Fin N → ℝ} {α : ℝ≥0} (hα : 0 < α)
    {ε μStar : ℝ} (hμ : 0 < μStar) (hb : 0 < b) {κ : Fin b → Fin N}
    {x xTilde xNext : EuclideanSpace ℝ (Fin n)}
    {ξ xiExact : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hxNext : xNext = snsppUpdate P γ α κ x xTilde ξ) (hnorm : ‖ξ - xiExact‖ ≤ ε / μStar) :
    ‖xNext - snsppUpdate P γ α κ x xTilde xiExact‖ ≤
      (α : ℝ) * Real.sqrt (aBar P) / (μStar * Real.sqrt (b : ℝ)) * ε := by
  rw [hxNext, snsppUpdate_apply, snsppUpdate_apply]
  have hlip := (TauCeti.lipschitzWith_proximalMap P.phi_proper P.phi_convex P.phi_lsc
    hα).dist_le_mul
    (x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P γ α κ x xTilde)
    (x - (α : ℝ) • batchAdjointCLM P κ xiExact - hatVShift P γ α κ x xTilde)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
  have hdiff : (x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P γ α κ x xTilde) -
      (x - (α : ℝ) • batchAdjointCLM P κ xiExact - hatVShift P γ α κ x xTilde) =
      -((α : ℝ) • batchAdjointCLM P κ (ξ - xiExact)) := by
    simp only [map_sub, smul_sub]; abel
  calc ‖TauCeti.proximalMap P.phi α
          (x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P γ α κ x xTilde) -
        TauCeti.proximalMap P.phi α
          (x - (α : ℝ) • batchAdjointCLM P κ xiExact - hatVShift P γ α κ x xTilde)‖
      ≤ ‖-((α : ℝ) • batchAdjointCLM P κ (ξ - xiExact))‖ := by rwa [← hdiff]
    _ = (α : ℝ) * ‖batchAdjointCLM P κ (ξ - xiExact)‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg α.coe_nonneg]
    _ ≤ (α : ℝ) * (Real.sqrt (aBar P) / (μStar * Real.sqrt (b : ℝ)) * ε) := by
        gcongr; exact norm_batchAdjointCLM_sub_le P hμ hb hnorm
    _ = (α : ℝ) * Real.sqrt (aBar P) / (μStar * Real.sqrt (b : ℝ)) * ε := by ring

end Inexactness

end Papers.arxiv_2204_00406
