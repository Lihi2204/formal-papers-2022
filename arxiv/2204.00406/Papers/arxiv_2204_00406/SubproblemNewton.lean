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

public import PaperLib.Optimization.FirstOrder.SemismoothNewton
public import Papers.arxiv_2204_00406.SubproblemObjective

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Strong

/-!
# Subproblem Semismooth Newton Method and Convergence

Formalizes Algorithm 4.1 (`alg:semismooth_newton`) and Theorem 4.4 (`thm:ssn_convergence`) of
`arXiv:2204.00406` (`v1`), building on `Papers.arxiv_2204_00406.SubproblemObjective`:

* Armijo line search on the open domain `domainD`: `subprobArmijoExp`, `exists_subprobArmijo`,
  `subprobArmijoExp_spec`, `subprobArmijoExp_min`, `subprobArmijoExp_eq_zero`.
* Global and local Q-superlinear convergence (`ssn_subprob_convergence`), finite termination at
  any `0 < ε_sub` (`exists_iter_norm_subprobV_le`), order-`(1 + min τ ν)` local convergence under
  `OrderConjugateAssumptions` (`ssn_subprob_order_convergence`), and the full-domain `𝒟 = ℝ^{m_S}`
  specialization (`ssn_subprob_convergence_univ`).

## Main declarations

* `Papers.arxiv_2204_00406.subprobArmijoExp`,
  `Papers.arxiv_2204_00406.exists_subprobArmijo`,
  `Papers.arxiv_2204_00406.ssn_subprob_convergence`,
  `Papers.arxiv_2204_00406.ssn_subprob_order_convergence`,
  `Papers.arxiv_2204_00406.ssn_subprob_convergence_univ`,
  `Papers.arxiv_2204_00406.exists_iter_norm_subprobV_le`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

* Algorithm 4.1 (, lines 436--462): `subprobArmijoExp`,
  `exists_subprobArmijo`, `exists_iter_norm_subprobV_le`.
* Theorem 4.4 (, lines 464--497): `ssn_subprob_convergence`,
  `ssn_subprob_order_convergence`, `ssn_subprob_convergence_univ`.

## Formalization Notes

* In `alg:semismooth_newton` and `thm:ssn_convergence` (`spp_article.tex:443-497`), the residual
  criterion `‖(W + η_j I) d^j + 𝒱(ξ^j)‖ ≤ min{η, ‖𝒱(ξ^j)‖^{1+τ}}` does not by itself force
  `d^j` to be a descent direction when `W` is ill-conditioned (cf. `Zhao2010` Prop. 3.3, which uses
  CG Galerkin orthogonality `⟪(W + η_j I) d^j + 𝒱(ξ^j), d^j⟫ ≤ 0`), and when `𝒟 ≠ ℝ^{m_S}`,
  uniform local Lipschitzness of `∇ 𝒰` and boundedness of `∂̂ 𝒱` on iterates require the sublevel
  set `{ξ | 𝒰(ξ) ≤ 𝒰(ξ^0)}` to remain inside the open set `𝒟`. `ssn_subprob_convergence` and
  `ssn_subprob_order_convergence` formalize the repaired statements with both conditions made
  explicit, and `ssn_subprob_convergence_univ` recovers the case `𝒟 = ℝ^{m_S}` without the
  sublevel assumption.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Algorithm 4.1 (`alg:semismooth_newton`) and Theorem 4.4 (`thm:ssn_convergence`) -/

section SubproblemSSN

/-- Armijo backtracking exponent on the open domain `domainD` (`alg:semismooth_newton`,
`spp_article.tex:450-454`): smallest `ℓ : ℕ` with `ξ + ρ ^ ℓ • d ∈ domainD` and Armijo decrease
`𝒰(ξ + ρ ^ ℓ • d) ≤ 𝒰(ξ) + γHat * ρ ^ ℓ * ⟪𝒱(ξ), d⟫`. -/
def subprobArmijoExp {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n)) (γHat ρ : ℝ)
    (ξ d : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, ξ + ρ ^ ℓ • d ∈ domainD P γ κ ∧
      subprobU P γ α κ x v (ξ + ρ ^ ℓ • d) ≤
        subprobU P γ α κ x v ξ + γHat * ρ ^ ℓ * ⟪subprobV P γ α κ x v ξ, d⟫_ℝ
    then Nat.find h else 0

/-- Unfolded definition of `subprobArmijoExp`. -/
theorem subprobArmijoExp_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (γHat ρ : ℝ) (ξ d : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    subprobArmijoExp P γ α κ x v γHat ρ ξ d = by
      classical
      exact if h : ∃ ℓ : ℕ, ξ + ρ ^ ℓ • d ∈ domainD P γ κ ∧
          subprobU P γ α κ x v (ξ + ρ ^ ℓ • d) ≤
            subprobU P γ α κ x v ξ + γHat * ρ ^ ℓ * ⟪subprobV P γ α κ x v ξ, d⟫_ℝ
        then Nat.find h else 0 := by
  rfl

/-- Well-definedness of Armijo backtracking on `domainD` whenever `ξ ∈ domainD` and
`⟪𝒱(ξ), d⟫ < 0` (`alg:semismooth_newton`). -/
theorem exists_subprobArmijo {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n)) {γHat ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγHat1 : γHat < 1)
    {ξ d : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ) (hdesc : ⟪subprobV P MA.gamma α κ x v ξ, d⟫_ℝ < 0) :
    ∃ ℓ : ℕ, ξ + ρ ^ ℓ • d ∈ domainD P MA.gamma κ ∧
      subprobU P MA.gamma α κ x v (ξ + ρ ^ ℓ • d) ≤
        subprobU P MA.gamma α κ x v ξ + γHat * ρ ^ ℓ * ⟪subprobV P MA.gamma α κ x v ξ, d⟫_ℝ := by
  have hfd := (hasGradientAt_subprobU MA CA hα hb κ x v hξ).hasFDerivAt
  have hpow : Tendsto (fun ℓ : ℕ ↦ ρ ^ ℓ) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1,
      .of_forall fun ℓ ↦ pow_pos hρ0 ℓ⟩
  have hpt : Tendsto (fun ℓ : ℕ ↦ ξ + ρ ^ ℓ • d) atTop (𝓝 ξ) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).smul_const d
    simpa using tendsto_const_nhds.add h0
  have hdom_ev : ∀ᶠ ℓ in atTop, ξ + ρ ^ ℓ • d ∈ domainD P MA.gamma κ :=
    hpt.eventually ((isOpen_domainD P MA.gamma κ).mem_nhds hξ)
  have hdir := hfd.hasRightDirDerivAt d
  simp only [InnerProductSpace.toDual_apply_apply] at hdir
  have hlim : Tendsto (fun ℓ : ℕ ↦ (ρ ^ ℓ)⁻¹ * (subprobU P MA.gamma α κ x v (ξ + ρ ^ ℓ • d) -
      subprobU P MA.gamma α κ x v ξ)) atTop (𝓝 ⟪subprobV P MA.gamma α κ x v ξ, d⟫_ℝ) := by
    simpa [Function.comp_def, smul_eq_mul] using hdir.comp hpow
  have hlt : ⟪subprobV P MA.gamma α κ x v ξ, d⟫_ℝ <
      γHat * ⟪subprobV P MA.gamma α κ x v ξ, d⟫_ℝ := by nlinarith
  obtain ⟨ℓ, hℓ_dom, hℓ_le⟩ := (hdom_ev.and (hlim.eventually (Iio_mem_nhds hlt))).exists
  refine ⟨ℓ, hℓ_dom, ?_⟩
  have hpos : 0 < ρ ^ ℓ := pow_pos hρ0 ℓ
  have hmul := mul_le_mul_of_nonneg_left hℓ_le.le hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  linarith

theorem subprobArmijoExp_spec {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {γ : Fin N → ℝ} {α : ℝ≥0} {κ : Fin b → Fin N} {x v : EuclideanSpace ℝ (Fin n)}
    {γHat ρ : ℝ} {ξ d : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (h : ∃ ℓ : ℕ, ξ + ρ ^ ℓ • d ∈ domainD P γ κ ∧
      subprobU P γ α κ x v (ξ + ρ ^ ℓ • d) ≤
        subprobU P γ α κ x v ξ + γHat * ρ ^ ℓ * ⟪subprobV P γ α κ x v ξ, d⟫_ℝ) :
    ξ + ρ ^ (subprobArmijoExp P γ α κ x v γHat ρ ξ d) • d ∈ domainD P γ κ ∧
      subprobU P γ α κ x v (ξ + ρ ^ (subprobArmijoExp P γ α κ x v γHat ρ ξ d) • d) ≤
        subprobU P γ α κ x v ξ +
          γHat * ρ ^ (subprobArmijoExp P γ α κ x v γHat ρ ξ d) *
            ⟪subprobV P γ α κ x v ξ, d⟫_ℝ := by
  classical
  simp only [subprobArmijoExp_def, h, ↓reduceDIte]
  exact Nat.find_spec h

theorem subprobArmijoExp_min {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {γ : Fin N → ℝ} {α : ℝ≥0} {κ : Fin b → Fin N} {x v : EuclideanSpace ℝ (Fin n)}
    {γHat ρ : ℝ} {ξ d : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    {ℓ : ℕ} (hℓ : ℓ < subprobArmijoExp P γ α κ x v γHat ρ ξ d) :
    ¬ (ξ + ρ ^ ℓ • d ∈ domainD P γ κ ∧
      subprobU P γ α κ x v (ξ + ρ ^ ℓ • d) ≤
        subprobU P γ α κ x v ξ + γHat * ρ ^ ℓ * ⟪subprobV P γ α κ x v ξ, d⟫_ℝ) := by
  classical
  by_cases h : ∃ k : ℕ, ξ + ρ ^ k • d ∈ domainD P γ κ ∧
      subprobU P γ α κ x v (ξ + ρ ^ k • d) ≤
        subprobU P γ α κ x v ξ + γHat * ρ ^ k * ⟪subprobV P γ α κ x v ξ, d⟫_ℝ
  · simp only [subprobArmijoExp_def, h, ↓reduceDIte] at hℓ
    exact Nat.find_min h hℓ
  · simp only [subprobArmijoExp_def, h, ↓reduceDIte] at hℓ
    exact absurd hℓ (Nat.not_lt_zero ℓ)

theorem subprobArmijoExp_eq_zero {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {γ : Fin N → ℝ} {α : ℝ≥0} {κ : Fin b → Fin N} {x v : EuclideanSpace ℝ (Fin n)}
    {γHat ρ : ℝ} {ξ d : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hdom : ξ + d ∈ domainD P γ κ)
    (harm : subprobU P γ α κ x v (ξ + d) ≤
      subprobU P γ α κ x v ξ + γHat * ⟪subprobV P γ α κ x v ξ, d⟫_ℝ) :
    subprobArmijoExp P γ α κ x v γHat ρ ξ d = 0 := by
  classical
  have h0 : ξ + ρ ^ 0 • d ∈ domainD P γ κ ∧
      subprobU P γ α κ x v (ξ + ρ ^ 0 • d) ≤
        subprobU P γ α κ x v ξ + γHat * ρ ^ 0 * ⟪subprobV P γ α κ x v ξ, d⟫_ℝ := by
    simpa using And.intro hdom harm
  have hex : ∃ ℓ : ℕ, ξ + ρ ^ ℓ • d ∈ domainD P γ κ ∧
      subprobU P γ α κ x v (ξ + ρ ^ ℓ • d) ≤
        subprobU P γ α κ x v ξ + γHat * ρ ^ ℓ * ⟪subprobV P γ α κ x v ξ, d⟫_ℝ := ⟨0, h0⟩
  rw [subprobArmijoExp_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)

private lemma apply_le_add_inner_add_div_norm_sq_on_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} {f : E → ℝ} {g : E → E} {L : ℝ}
    (hs : Convex ℝ s) (hL : 0 ≤ L) (hf : ∀ z ∈ s, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ y ∈ s, ∀ z ∈ s, ‖g y - g z‖ ≤ L * ‖y - z‖) {u w : E}
    (hu : u ∈ s) (hw : w ∈ s) :
    f w ≤ f u + ⟪g u, w - u⟫_ℝ + L / 2 * ‖w - u‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ u + t • (w - u)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    have heq : γ t = (1 - t) • u + t • w := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [heq]; exact hs hu hw (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f (γ t)) ⟪g (γ t), w - u⟫_ℝ t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hline : HasDerivAt γ (w - u) t := by
      have hid : HasDerivAt (fun y : ℝ ↦ y) 1 t := hasDerivAt_id t
      simpa only [γ, one_smul] using (hid.smul_const (w - u)).const_add u
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hf (γ t) (hγ_mem t ht)).comp_hasDerivAt t hline
  have hcont_g : ContinuousOn (fun t : ℝ ↦ g (γ t)) (Icc 0 1) := by
    intro t ht
    refine ContinuousWithinAt.mono ?_ subset_rfl
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases hwu : ‖w - u‖ = 0
    · refine ⟨1, one_pos, fun s hs _ ↦ ?_⟩
      have h0 : γ s = γ t := by
        have : w - u = 0 := norm_eq_zero.1 hwu
        simp [γ, this]
      simpa [h0] using hε
    · have hwu_pos : 0 < ‖w - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hwu)
      refine ⟨ε / ((L + 1) * ‖w - u‖), div_pos hε (by positivity), fun s hs hst ↦ ?_⟩
      have hlip_st := hlip (γ s) (hγ_mem s hs) (γ t) (hγ_mem t ht)
      have hdiff : γ s - γ t = (s - t) • (w - u) := by
        simp only [γ]; rw [add_sub_add_left_eq_sub, ← sub_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs] at hlip_st
      rw [dist_eq_norm]
      have habs : |s - t| < ε / ((L + 1) * ‖w - u‖) := by
        simpa [Real.dist_eq] using hst
      have hmul1 : L * (|s - t| * ‖w - u‖) ≤ (L + 1) * (|s - t| * ‖w - u‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) hwu_pos.le)
      have hmul2 : (L + 1) * (|s - t| * ‖w - u‖) <
          (L + 1) * (ε / ((L + 1) * ‖w - u‖) * ‖w - u‖) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right habs hwu_pos) (by positivity)
      calc ‖g (γ s) - g (γ t)‖ ≤ L * (|s - t| * ‖w - u‖) := hlip_st
        _ < (L + 1) * (ε / ((L + 1) * ‖w - u‖) * ‖w - u‖) := hmul1.trans_lt hmul2
        _ = ε := by field_simp [(by positivity : 0 < L + 1).ne', hwu_pos.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪g (γ t), w - u⟫_ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      ((hcont_g.inner continuousOn_const).integrableOn_Icc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [γ, one_smul, add_sub_cancel, zero_smul, add_zero] at hftc
  have hint_const : IntervalIntegrable (fun t : ℝ ↦ ⟪g u, w - u⟫_ℝ + L * t * ‖w - u‖ ^ 2)
      volume 0 1 :=
    ((continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)))
      |>.intervalIntegrable 0 1
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪g (γ t), w - u⟫_ℝ ≤ ⟪g u, w - u⟫_ℝ + L * t * ‖w - u‖ ^ 2 := fun t ht ↦ by
    have hcs : ⟪g (γ t) - g u, w - u⟫_ℝ ≤ ‖g (γ t) - g u‖ * ‖w - u‖ := real_inner_le_norm _ _
    have hlip_t := hlip (γ t) (hγ_mem t ht) u hu
    have hsub : γ t - u = t • (w - u) := by simp [γ]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip_t
    rw [inner_sub_left] at hcs
    nlinarith [norm_nonneg (w - u)]
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint hint_const hpt
  have hrhs : ∫ t in (0 : ℝ)..1, (⟪g u, w - u⟫_ℝ + L * t * ‖w - u‖ ^ 2) =
      ⟪g u, w - u⟫_ℝ + L / 2 * ‖w - u‖ ^ 2 := by
    have h1 : (fun t : ℝ ↦ ⟪g u, w - u⟫_ℝ + L * t * ‖w - u‖ ^ 2) =
        fun t ↦ ⟪g u, w - u⟫_ℝ + (L * ‖w - u‖ ^ 2) * t := by ext t; ring
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ ⟪g u, w - u⟫_ℝ * t + (L * ‖w - u‖ ^ 2) * (t * t / 2))
      (f' := fun t : ℝ ↦ ⟪g u, w - u⟫_ℝ + (L * ‖w - u‖ ^ 2) * t)
      (fun t _ ↦ by
        have d1 := (hasDerivAt_id t).const_mul ⟪g u, w - u⟫_ℝ
        have d2 := (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2).const_mul
          (L * ‖w - u‖ ^ 2)
        have hadd := d1.add d2
        change HasDerivAt (fun y : ℝ ↦ ⟪g u, w - u⟫_ℝ * y + L * ‖w - u‖ ^ 2 * (y * y / 2))
          (⟪g u, w - u⟫_ℝ * 1 + L * ‖w - u‖ ^ 2 * ((1 * t + t * 1) / 2)) t at hadd
        simpa [show (1 * t + t * 1) / 2 = t by ring] using hadd)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    rw [h1, h2]; ring
  linarith

private lemma pl_ineq_on_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {σ : ℝ} {f : E → ℝ} {g : E → E} {xBar : E} (_hs : Convex ℝ s) (hσ : 0 < σ)
    (hf : StrongConvexOn s σ f) (_hmin : IsMinOn f s xBar) (hxBar : xBar ∈ s)
    {x : E} (hx : x ∈ s) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    2 * σ * (f x - f xBar) ≤ ‖g x‖ ^ 2 := by
  have h1 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hf hx hxBar
    (hd.hasFDerivWithinAt (s := s))
  rw [innerSL_apply_apply] at h1
  have hsq : 0 ≤ ‖σ • (xBar - x) + g x‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow, real_inner_smul_left] at hsq
  have hsymm : ⟪xBar - x, g x⟫_ℝ = ⟪g x, xBar - x⟫_ℝ := real_inner_comm _ _
  have hdiff : f x - f xBar ≤ -(⟪g x, xBar - x⟫_ℝ + σ / 2 * ‖xBar - x‖ ^ 2) := by linarith
  nlinarith

private lemma strong_monotone_on_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {σ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn s σ f) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hdx : HasFDerivAt f (innerSL ℝ (g x)) x) (hdy : HasFDerivAt f (innerSL ℝ (g y)) y) :
    σ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  have h1 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hf hx hy
    (hdx.hasFDerivWithinAt (s := s))
  have h2 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hf hy hx
    (hdy.hasFDerivWithinAt (s := s))
  rw [innerSL_apply_apply, norm_sub_rev y x] at h1
  rw [innerSL_apply_apply] at h2
  have hlin : ⟪g x, y - x⟫_ℝ + ⟪g y, x - y⟫_ℝ = -⟪g x - g y, x - y⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
  linarith

private lemma ssn_eventually_unit_step_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {σ L r μ : ℝ} {f : E → ℝ} {g : E → E}
    {xBar : E} {x d : ℕ → E} (hr : 0 < r) (hσ : 0 < σ)
    (hconv : StrongConvexOn (Metric.ball xBar r) σ f)
    (hderiv : ∀ z ∈ Metric.ball xBar r, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ y ∈ Metric.ball xBar r, ∀ z ∈ Metric.ball xBar r, ‖g y - g z‖ ≤ L * ‖y - z‖)
    (_hmin : IsMinOn f (Metric.ball xBar r) xBar) (hg0 : g xBar = 0)
    (hdir : ∃ D, Optimization.HasRightDirDerivAt g D xBar) (hμ : μ < 1 / 2)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hsuper : ∀ ε > 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ ε * ‖x j - xBar‖) :
    ∀ᶠ j in atTop, x j + d j ∈ Metric.ball xBar r ∧
      f (x j + d j) ≤ f (x j) + μ * ⟪g (x j), d j⟫_ℝ := by
  by_cases hnt : Nontrivial E
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine Filter.Eventually.of_forall fun j ↦ ⟨?_, ?_⟩
    · rw [Subsingleton.elim (x j + d j) xBar]
      exact Metric.mem_ball_self hr
    · rw [Subsingleton.elim (x j + d j) xBar, Subsingleton.elim (x j) xBar,
        Subsingleton.elim (d j) 0, inner_zero_right, mul_zero, add_zero]
  obtain ⟨D, hD⟩ := hdir
  have hLnn : 0 ≤ L := by
    obtain ⟨y, hy⟩ := exists_ne xBar
    let z : E := xBar + (r / (2 * ‖y - xBar‖)) • (y - xBar)
    have hy0 : 0 < ‖y - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    have hz_norm : ‖z - xBar‖ = r / 2 := by
      simp only [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity :
        0 ≤ r / (2 * ‖y - xBar‖))]
      field_simp [hy0.ne']
    have hz_ball : z ∈ Metric.ball xBar r := by
      rw [Metric.mem_ball, dist_eq_norm, hz_norm]; linarith
    have hz_pos : 0 < ‖z - xBar‖ := by rw [hz_norm]; linarith
    have hle := hlip z hz_ball xBar (Metric.mem_ball_self hr)
    nlinarith [norm_nonneg (g z - g xBar)]
  have hglip_ball : LipschitzOnWith (Real.toNNReal L) g (Metric.ball xBar r) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun u hu v hv ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hLnn] using hlip u hu v hv
  let c : ℝ := (1 / 2 - μ) * σ
  have hc : 0 < c := mul_pos (by linarith) hσ
  let ε : ℝ := c / 3
  have hε : 0 < ε := by positivity
  let η : ℝ := min (1 / 2) (c / (3 * (L + 1) * (|μ| + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hc (by nlinarith [abs_nonneg μ]))
  have hshap := hD.eventually_norm_sub_le (Metric.ball_mem_nhds xBar hr) hglip_ball hε
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hshap
  have he_small : ∀ᶠ j in atTop, ‖x j - xBar‖ < min r r₀ :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hx).eventually (Iio_mem_nhds (lt_min hr hr₀))
  filter_upwards [he_small, hsuper η hη] with j hlt hsup
  set e := x j - xBar
  set w := x j + d j - xBar
  have hdw : d j = w - e := by simp only [w, e]; abel
  have hlt_r : ‖e‖ < r := hlt.trans_le (min_le_left _ _)
  have hlt_r0 : ‖e‖ < r₀ := hlt.trans_le (min_le_right _ _)
  have hxj_ball : x j ∈ Metric.ball xBar r := by rwa [Metric.mem_ball, dist_eq_norm]
  have hw_le_e : ‖w‖ ≤ (1 / 2) * ‖e‖ := hsup.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (norm_nonneg e))
  have hxjd_ball : x j + d j ∈ Metric.ball xBar r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hw_le_e.trans_lt (by nlinarith [norm_nonneg e])
  refine ⟨hxjd_ball, ?_⟩
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, xBar + t • e ∈ Metric.ball xBar r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg e) ht.2).trans_lt hlt_r
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ ⟪g (xBar + t • e), e⟫_ℝ) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 ?_
    have hcont : ContinuousOn (fun t : ℝ ↦ g (xBar + t • e)) (Icc 0 1) := fun t ht ↦ by
      have hcb : ContinuousAt (fun s : ℝ ↦ xBar + s • e) t :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hg_cont : ContinuousAt g (xBar + t • e) :=
        (hglip_ball.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (hseg_ball t ht)))
      exact (hg_cont.comp (f := fun s : ℝ ↦ xBar + s • e) hcb).continuousWithinAt
    exact (hcont.inner continuousOn_const).integrableOn_Icc
  have hftc : f (x j) - f xBar = ∫ t in (0 : ℝ)..1, ⟪g (xBar + t • e), e⟫_ℝ := by
    have hderiv' (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ f (xBar + s • e)) ⟪g (xBar + t • e), e⟫_ℝ t := by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hline : HasDerivAt (fun s : ℝ ↦ xBar + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add xBar
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hderiv (xBar + t • e) (hseg_ball t ht)).comp_hasDerivAt t hline
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint_g
    simpa [e, add_sub_cancel] using heq.symm
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t * ⟪D e, e⟫_ℝ - ε * t * ‖e‖ ^ 2 ≤ ⟪g (xBar + t • e), e⟫_ℝ := by
    have hmem : t • e ∈ Metric.ball (0 : E) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg e) ht.2).trans_lt hlt_r0
    have hsh : ‖g (xBar + t • e) - g xBar - D (t • e)‖ ≤ ε * ‖t • e‖ := hball hmem
    rw [hg0, sub_zero, hD.map_smul_nonneg ht.1, norm_smul, Real.norm_of_nonneg ht.1] at hsh
    have hcs : |⟪g (xBar + t • e) - t • D e, e⟫_ℝ| ≤ ε * t * ‖e‖ ^ 2 := by
      calc |⟪g (xBar + t • e) - t • D e, e⟫_ℝ|
          ≤ ‖g (xBar + t • e) - t • D e‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * (t * ‖e‖)) * ‖e‖ := mul_le_mul_of_nonneg_right hsh (norm_nonneg e)
        _ = ε * t * ‖e‖ ^ 2 := by ring
    rw [inner_sub_left, real_inner_smul_left] at hcs
    linarith [(abs_le.1 hcs).1]
  have hlow_int : 1 / 2 * ⟪D e, e⟫_ℝ - ε / 2 * ‖e‖ ^ 2 ≤ f (x j) - f xBar := by
    rw [hftc]
    have hint_l : IntervalIntegrable (fun t : ℝ ↦ t * ⟪D e, e⟫_ℝ - ε * t * ‖e‖ ^ 2) volume 0 1 :=
      ((continuous_id.mul continuous_const).sub
        ((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_l hint_g hpt
    have hlhs : ∫ t in (0 : ℝ)..1, (t * ⟪D e, e⟫_ℝ - ε * t * ‖e‖ ^ 2) =
        1 / 2 * ⟪D e, e⟫_ℝ - ε / 2 * ‖e‖ ^ 2 := by
      have heq : (fun t : ℝ ↦ t * ⟪D e, e⟫_ℝ - ε * t * ‖e‖ ^ 2) =
          fun t ↦ (⟪D e, e⟫_ℝ - ε * ‖e‖ ^ 2) * t := by ext t; ring
      have hint_id : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2)
          (f' := fun t : ℝ ↦ t)
          (fun t _ ↦ by
            have hd := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
            simpa [show (1 * t + t * 1) / 2 = t by ring] using hd)
          (continuous_id.intervalIntegrable 0 1)
        norm_num at h; exact h
      rw [heq, intervalIntegral.integral_const_mul, hint_id]; ring
    linarith
  have hDe_ge : ⟪g (x j), e⟫_ℝ - ε * ‖e‖ ^ 2 ≤ ⟪D e, e⟫_ℝ := by
    have hmem : e ∈ Metric.ball (0 : E) r₀ := by rwa [Metric.mem_ball, dist_zero_right]
    have hsh : ‖g (xBar + e) - g xBar - D e‖ ≤ ε * ‖e‖ := hball hmem
    rw [hg0, sub_zero, show xBar + e = x j by simp [e]] at hsh
    have hcs : |⟪g (x j) - D e, e⟫_ℝ| ≤ ε * ‖e‖ ^ 2 := by
      calc |⟪g (x j) - D e, e⟫_ℝ| ≤ ‖g (x j) - D e‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * ‖e‖) * ‖e‖ := mul_le_mul_of_nonneg_right hsh (norm_nonneg e)
        _ = ε * ‖e‖ ^ 2 := by ring
    rw [inner_sub_left] at hcs
    linarith [(abs_le.1 hcs).2]
  have hfx_low : 1 / 2 * ⟪g (x j), e⟫_ℝ - ε * ‖e‖ ^ 2 ≤ f (x j) - f xBar := by linarith
  have hfx_upp : f (x j + d j) - f xBar ≤ L / 2 * ‖w‖ ^ 2 := by
    have hq := apply_le_add_inner_add_div_norm_sq_on_convex (convex_ball xBar r) hLnn hderiv hlip
      (Metric.mem_ball_self hr) hxjd_ball
    rw [hg0, inner_zero_left, add_zero] at hq
    have hq' : f (x j + d j) ≤ f xBar + L / 2 * ‖w‖ ^ 2 := by simpa [w] using hq
    linarith
  have hge_sc : σ * ‖e‖ ^ 2 ≤ ⟪g (x j), e⟫_ℝ := by
    simpa [hg0, sub_zero] using strong_monotone_on_convex hconv hxj_ball (Metric.mem_ball_self hr)
      (hderiv (x j) hxj_ball) (hderiv xBar (Metric.mem_ball_self hr))
  have hgw : |⟪g (x j), w⟫_ℝ| ≤ L * η * ‖e‖ ^ 2 := by
    have hgl : ‖g (x j)‖ ≤ L * ‖e‖ := by
      simpa [hg0, e] using hlip (x j) hxj_ball xBar (Metric.mem_ball_self hr)
    calc |⟪g (x j), w⟫_ℝ| ≤ ‖g (x j)‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖e‖) * (η * ‖e‖) :=
          mul_le_mul hgl hsup (norm_nonneg w) (mul_nonneg hLnn (norm_nonneg e))
      _ = L * η * ‖e‖ ^ 2 := by ring
  have hw_sq : L / 2 * ‖w‖ ^ 2 ≤ L / 2 * η * ‖e‖ ^ 2 := by
    have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hsq : ‖w‖ ^ 2 ≤ η ^ 2 * ‖e‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg w) hsup 2
    have hη2 : η ^ 2 ≤ η := by nlinarith
    calc L / 2 * ‖w‖ ^ 2 ≤ L / 2 * (η ^ 2 * ‖e‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ L / 2 * (η * ‖e‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)) (by positivity)
      _ = L / 2 * η * ‖e‖ ^ 2 := by ring
  have hμgw : -(μ * ⟪g (x j), w⟫_ℝ) ≤ |μ| * L * η * ‖e‖ ^ 2 := by
    calc -(μ * ⟪g (x j), w⟫_ℝ) ≤ |μ * ⟪g (x j), w⟫_ℝ| := neg_le_abs _
      _ = |μ| * |⟪g (x j), w⟫_ℝ| := abs_mul _ _
      _ ≤ |μ| * (L * η * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left hgw (abs_nonneg μ)
      _ = |μ| * L * η * ‖e‖ ^ 2 := by ring
  have hη_bound : (L / 2 + |μ| * L) * η ≤ c / 3 := by
    have hL1 : 0 < L + 1 := by linarith
    have hμ1 : 0 < |μ| + 1 := by linarith [abs_nonneg μ]
    have hη_le : η ≤ c / (3 * (L + 1) * (|μ| + 1)) := min_le_right _ _
    have hfac : L / 2 + |μ| * L ≤ (L + 1) * (|μ| + 1) := by nlinarith [abs_nonneg μ]
    calc (L / 2 + |μ| * L) * η ≤ ((L + 1) * (|μ| + 1)) * (c / (3 * (L + 1) * (|μ| + 1))) :=
          mul_le_mul hfac hη_le hη.le (mul_nonneg hL1.le hμ1.le)
      _ = c / 3 := by field_simp [hL1.ne', hμ1.ne']
  have hgd_split : ⟪g (x j), d j⟫_ℝ = ⟪g (x j), w⟫_ℝ - ⟪g (x j), e⟫_ℝ := by
    rw [hdw, inner_sub_right]
  have hdiff : f (x j + d j) - f (x j) - μ * ⟪g (x j), d j⟫_ℝ ≤
      -(1 / 2 - μ) * ⟪g (x j), e⟫_ℝ + (ε + (L / 2 + |μ| * L) * η) * ‖e‖ ^ 2 := by
    rw [hgd_split]; linarith
  have hneg : -(1 / 2 - μ) * ⟪g (x j), e⟫_ℝ ≤ -c * ‖e‖ ^ 2 := by simp only [c]; nlinarith
  have htot : (ε + (L / 2 + |μ| * L) * η) * ‖e‖ ^ 2 ≤ c * ‖e‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by simp only [ε]; linarith) (sq_nonneg _)
  linarith

private lemma norm_subprob_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m) (hcoerc : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    {g : E → E} {xBar y d : E} (hg0 : g xBar = 0) :
    ‖y + d - xBar‖ ≤
      m⁻¹ * (‖H d + g y‖ + ‖g (xBar + (y - xBar)) - g xBar - H (y - xBar)‖) := by
  have hmul : m * ‖y + d - xBar‖ ≤ ‖H (y + d - xBar)‖ := by
    rcases eq_or_ne (y + d - xBar) 0 with h0 | hv
    · simp [h0]
    · have hvpos : 0 < ‖y + d - xBar‖ := norm_pos_iff.2 hv
      have hcs := (hcoerc (y + d - xBar)).trans (real_inner_le_norm (H (y + d - xBar)) _)
      nlinarith
  have hid : H (y + d - xBar) =
      (H d + g y) - (g (xBar + (y - xBar)) - g xBar - H (y - xBar)) := by
    rw [show y + d - xBar = (y - xBar) + d by abel, map_add, add_sub_cancel, hg0]; abel
  calc ‖y + d - xBar‖ = m⁻¹ * (m * ‖y + d - xBar‖) := by field_simp [hm.ne']
    _ ≤ m⁻¹ * ‖H (y + d - xBar)‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hm.le)
    _ ≤ m⁻¹ * (‖H d + g y‖ + ‖g (xBar + (y - xBar)) - g xBar - H (y - xBar)‖) := by
        rw [hid]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 hm.le)

private lemma strongConvexOn_subprobU_of_subset {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {s : Set (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))}
    (hs_sub : s ⊆ domainD P MA.gamma κ) (hs_conv : Convex ℝ s) :
    StrongConvexOn s (muStar MA) (subprobU P MA.gamma α κ x v) := by
  have hsc := (subprobUEreal_isStrongConvexEReal MA hα κ x v).2
  refine ⟨hs_conv, fun u hu w hw a b ha hb hab ↦ ?_⟩
  have h1 := hsc.2
    ((subprobUEreal_ne_top_iff P MA.gamma α κ x v u).2.mpr
      (domainD_subset_effDomainE P MA.gamma κ (hs_sub hu)))
    ((subprobUEreal_ne_top_iff P MA.gamma α κ x v w).2.mpr
      (domainD_subset_effDomainE P MA.gamma κ (hs_sub hw)))
    ha hb hab
  simpa only [subprobU_def] using h1

/-- Theorem 4.4 (`thm:ssn_convergence`, `spp_article.tex:464-473`, part 1):
under `(A1)–(A5)`, the Galerkin descent criterion `⟪(W_j + η_j I) d^j + 𝒱(ξ^j), d^j⟫ ≤ 0`,
and compact sublevel containment `{ξ | 𝒰(ξ) ≤ 𝒰(ξ^0)} ⊆ 𝒟`, the iterates `ξ^j` generated by
`alg:semismooth_newton` stay in `𝒟`, converge globally to the unique solution `hatXi ∈ 𝒟`,
eventually accept unit steps `ξ^{j+1} = ξ^j + d^j`, and converge Q-superlinearly
`ξ^{j+1} - hatXi =o[atTop] ξ^j - hatXi`. -/
theorem ssn_subprob_convergence {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {γHat η ρ τ τ₁ τ₂ : ℝ} (hγHat0 : 0 < γHat) (hγHat1 : γHat < 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1) (hτ₁0 : 0 < τ₁) (hτ₂0 : 0 < τ₂)
    {ξ d : ℕ → PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    {W : ℕ → PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →L[ℝ]
      PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ0 : ξ 0 ∈ domainD P MA.gamma κ)
    (hsub : {ζ | subprobUEreal P MA.gamma α κ x v ζ ≤
      (subprobU P MA.gamma α κ x v (ξ 0) : EReal)} ⊆ domainD P MA.gamma κ)
    (hW_mem : ∀ j, W j ∈ hatSurrogateJac P MA.gamma α κ x v (ξ j))
    (hres : ∀ j, ‖(W j + (τ₁ * min τ₂ ‖subprobV P MA.gamma α κ x v (ξ j)‖) •
        ContinuousLinearMap.id ℝ
          (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))) (d j) +
        subprobV P MA.gamma α κ x v (ξ j)‖ ≤
      min η (‖subprobV P MA.gamma α κ x v (ξ j)‖ ^ (1 + τ)))
    (hgal : ∀ j, ⟪(W j + (τ₁ * min τ₂ ‖subprobV P MA.gamma α κ x v (ξ j)‖) •
        ContinuousLinearMap.id ℝ
          (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))) (d j) +
        subprobV P MA.gamma α κ x v (ξ j), d j⟫_ℝ ≤ 0)
    (hstep : ∀ j, ξ (j + 1) =
      ξ j + ρ ^ (subprobArmijoExp P MA.gamma α κ x v γHat ρ (ξ j) (d j)) • d j) :
    ∃! hatXi, hatXi ∈ domainD P MA.gamma κ ∧ subprobV P MA.gamma α κ x v hatXi = 0 ∧
      (∀ j, ξ j ∈ domainD P MA.gamma κ) ∧
      Tendsto ξ atTop (𝓝 hatXi) ∧
      (∀ᶠ j in atTop, ξ (j + 1) = ξ j + d j) ∧
      (fun j ↦ ξ (j + 1) - hatXi) =o[atTop] (fun j ↦ ξ j - hatXi) := by
  let E := PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))
  let V := subprobV P MA.gamma α κ x v
  let U := subprobU P MA.gamma α κ x v
  let UE := subprobUEreal P MA.gamma α κ x v
  let D := domainD P MA.gamma κ
  let μStar := muStar MA
  have hμ_pos : 0 < μStar := muStar_pos MA
  obtain ⟨hatXi, ⟨hhat_dom, hhat_minE, hhat_V0, _, hhat_minU⟩, hhat_uniq⟩ :=
    existsUnique_minimizer_subprobUEreal MA CA hα hb κ x v
  have hsc_D : StrongConvexOn D μStar U :=
    strongConvexOn_subprobU_of_subset MA hα κ x v subset_rfl (convex_domainD MA κ)
  let S₀ : Set E := {ζ | UE ζ ≤ (U (ξ 0) : EReal)}
  have hξ0_S₀ : ξ 0 ∈ S₀ := by
    have hfin := (subprobUEreal_ne_top_iff P MA.gamma α κ x v (ξ 0)).2.mpr
      (domainD_subset_effDomainE P MA.gamma κ hξ0)
    have hbot := (subprobUEreal_ne_top_iff P MA.gamma α κ x v (ξ 0)).1
    change subprobUEreal P MA.gamma α κ x v (ξ 0) ≤
      ((subprobU P MA.gamma α κ x v (ξ 0) : ℝ) : EReal)
    rw [subprobU_def, EReal.coe_toReal hfin hbot]
  have hS₀_closed : IsClosed S₀ := by
    have hlsc := (subprobUEreal_inGamma0 MA CA hα κ x v).lowerSemicontinuous
    have heq : S₀ = (UE ⁻¹' Set.Ioi (U (ξ 0) : EReal))ᶜ := by
      ext ζ; simp [S₀, not_lt]
    rw [heq]
    exact (hlsc.isOpen_preimage (U (ξ 0) : EReal)).isClosed_compl
  have hS₀_bdd : Bornology.IsBounded S₀ := by
    obtain ⟨R, hR⟩ := (VariationalAnalysis.isCoercive_iff_forall_exists.mp
      (subprobUEreal_isCoercive MA hα κ x v)) (U (ξ 0) + 1)
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨max R 0, fun ζ hζ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hge := hR ζ ((le_max_left R 0).trans (not_le.mp hgt).le)
    have hle : UE ζ ≤ (U (ξ 0) : EReal) := hζ
    have hlt : UE ζ < ((U (ξ 0) + 1 : ℝ) : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : U (ξ 0) < U (ξ 0) + 1))
    exact hge.not_gt hlt
  have hS₀_compact : IsCompact S₀ :=
    Metric.isCompact_of_isClosed_isBounded hS₀_closed hS₀_bdd
  have hcover (y : E) (hy : y ∈ S₀) : ∃ r > (0 : ℝ), ∃ (K : ℝ≥0) (B : ℝ), 0 ≤ B ∧
      Metric.ball y r ⊆ D ∧ LipschitzOnWith K V (Metric.ball y r) ∧
      ∀ z ∈ Metric.ball y r, ∀ M ∈ hatSurrogateJac P MA.gamma α κ x v z, ‖M‖ ≤ B := by
    have hyD : y ∈ D := hsub hy
    have hss := subprobV_isSemismoothWrtAt MA CA hα hb κ x v hyD
    obtain ⟨K, U₁, hU₁, hlip₁⟩ := hss.1
    obtain ⟨B, hB, hbd₁⟩ := hss.2.1.exists_bound
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem ((isOpen_domainD P MA.gamma κ).mem_nhds hyD)
        (Filter.inter_mem hU₁ hbd₁))
    exact ⟨r, hr, K, B, hB, fun z hz ↦ (hball hz).1,
      hlip₁.mono fun z hz ↦ (hball hz).2.1, fun z hz M hM ↦ (hball hz).2.2 M hM⟩
  choose r_f hr_f K_f B_f hB_f hballD hlip_f hbd_f using hcover
  obtain ⟨t, ht_sub, ht_fin, hS₀_cov⟩ := hS₀_compact.elim_finite_subcover_image
    (c := fun y : E ↦ if hy : y ∈ S₀ then Metric.ball y (r_f y hy / 2) else ∅)
    (fun y hy ↦ by simp only [hy, ↓reduceDIte]; exact Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_biUnion hy
      (by simp only [hy, ↓reduceDIte]; exact Metric.mem_ball_self (half_pos (hr_f y hy))))
  let tF : Finset E := ht_fin.toFinset
  have ht_ne : tF.Nonempty := by
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hS₀_cov hξ0_S₀)
    exact ⟨y, ht_fin.mem_toFinset.mpr hy⟩
  have htF_sub : ∀ y ∈ tF, y ∈ S₀ := fun y hy ↦ ht_sub (ht_fin.mem_toFinset.mp hy)
  let rMin : ℝ := tF.inf' ht_ne fun y ↦ if hy : y ∈ S₀ then r_f y hy / 2 else 1
  have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff ht_ne).mpr fun y hy ↦ by
    have hy' := htF_sub y hy
    simp only [hy', ↓reduceDIte]
    exact half_pos (hr_f y hy')
  let LMax : ℝ := tF.sup' ht_ne fun y ↦ if hy : y ∈ S₀ then (K_f y hy : ℝ) else 0
  have hLMax_nn : 0 ≤ LMax := by
    obtain ⟨y, hy⟩ := ht_ne
    have hy' := htF_sub y hy
    exact le_trans (by simp [hy']) (Finset.le_sup' (f := fun z ↦
      if hz : z ∈ S₀ then (K_f z hz : ℝ) else 0) hy)
  have hV_cont : ContinuousOn V S₀ := fun y hy ↦ by
    have hy' : y ∈ D := hsub hy
    have hss := subprobV_isSemismoothWrtAt MA CA hα hb κ x v hy'
    obtain ⟨K, U₁, hU₁, hlip₁⟩ := hss.1
    exact (hlip₁.continuousOn.continuousAt hU₁).continuousWithinAt
  obtain ⟨VMax, hVMax_nn, hVMax⟩ : ∃ M ≥ (0 : ℝ), ∀ y ∈ S₀, ‖V y‖ ≤ M := by
    rcases hS₀_compact.exists_bound_of_continuousOn hV_cont with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, fun y hy ↦ (hM y hy).trans (le_max_left _ _)⟩
  have hη_bound (j : ℕ) : 0 ≤ τ₁ * min τ₂ ‖V (ξ j)‖ :=
    mul_nonneg hτ₁0.le (le_min hτ₂0.le (norm_nonneg _))
  have hcoerc_tilde (j : ℕ) (hξj : ξ j ∈ D) (w : E) :
      μStar * ‖w‖ ^ 2 ≤
        ⟪(W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E) w, w⟫_ℝ := by
    have h1 := hatSurrogateJac_coercive MA CA hα κ x v hξj (hW_mem j) w
    rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    dsimp only [μStar]
    linarith [h1, mul_nonneg (hη_bound j) (sq_nonneg ‖w‖)]
  have hstep_S₀ : ∀ j, ξ j ∈ S₀ := by
    intro j
    induction j with
    | zero => exact hξ0_S₀
    | succ j ih =>
      have hξjD : ξ j ∈ D := hsub ih
      have hdesc_le : ⟪V (ξ j), d j⟫_ℝ ≤ -μStar * ‖d j‖ ^ 2 :=
        Optimization.inner_grad_le_of_galerkin (hcoerc_tilde j hξjD) (hgal j)
      by_cases hd0 : d j = 0
      · have heq : ξ (j + 1) = ξ j := by rw [hstep j, hd0, smul_zero, add_zero]
        rwa [heq]
      · have hdesc : ⟪V (ξ j), d j⟫_ℝ < 0 := by
          have hsq : 0 < ‖d j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
          linarith [mul_pos hμ_pos hsq]
        have hex := exists_subprobArmijo MA CA hα hb κ x v hρ0 hρ1
          (by linarith : γHat < 1) hξjD hdesc
        obtain ⟨hdom1, harm1⟩ := subprobArmijoExp_spec hex
        have hdec : U (ξ (j + 1)) ≤ U (ξ j) := by
          rw [hstep j]
          have hnonpos : γHat * ρ ^ (subprobArmijoExp P MA.gamma α κ x v γHat ρ (ξ j) (d j)) *
              ⟪V (ξ j), d j⟫_ℝ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg hγHat0.le (pow_pos hρ0 _).le) hdesc.le
          linarith [harm1]
        have hfin1 := (subprobUEreal_ne_top_iff P MA.gamma α κ x v (ξ (j + 1))).2.mpr
          (domainD_subset_effDomainE P MA.gamma κ (by rwa [← hstep j] at hdom1))
        have hbot1 := (subprobUEreal_ne_top_iff P MA.gamma α κ x v (ξ (j + 1))).1
        change subprobUEreal P MA.gamma α κ x v (ξ (j + 1)) ≤
          (subprobU P MA.gamma α κ x v (ξ 0) : EReal)
        rw [← EReal.coe_toReal hfin1 hbot1, EReal.coe_le_coe_iff, ← subprobU_def]
        have hfinj := (subprobUEreal_ne_top_iff P MA.gamma α κ x v (ξ j)).2.mpr
          (domainD_subset_effDomainE P MA.gamma κ hξjD)
        have hbotj := (subprobUEreal_ne_top_iff P MA.gamma α κ x v (ξ j)).1
        have hUj : U (ξ j) ≤ U (ξ 0) := by
          have hle : UE (ξ j) ≤ (U (ξ 0) : EReal) := ih
          dsimp only [UE, U] at hle
          rwa [← EReal.coe_toReal hfinj hbotj, EReal.coe_le_coe_iff, ← subprobU_def] at hle
        exact hdec.trans hUj
  have hξ_D : ∀ j, ξ j ∈ D := fun j ↦ hsub (hstep_S₀ j)
  have hdesc_j : ∀ j, ⟪V (ξ j), d j⟫_ℝ ≤ -μStar * ‖d j‖ ^ 2 := fun j ↦
    Optimization.inner_grad_le_of_galerkin (hcoerc_tilde j (hξ_D j)) (hgal j)
  have hd_le_V (j : ℕ) : ‖d j‖ ≤ μStar⁻¹ * ‖V (ξ j)‖ := by
    by_cases hd0 : d j = 0
    · simp only [hd0, norm_zero]; positivity
    · have hdn : 0 < ‖d j‖ := norm_pos_iff.mpr hd0
      have h1 : μStar * ‖d j‖ ^ 2 ≤ -⟪V (ξ j), d j⟫_ℝ := by linarith [hdesc_j j]
      have h2 : -⟪V (ξ j), d j⟫_ℝ ≤ ‖V (ξ j)‖ * ‖d j‖ := by
        have := abs_real_inner_le_norm (V (ξ j)) (d j); linarith [(abs_le.1 this).1]
      have h3 : μStar * ‖d j‖ ≤ ‖V (ξ j)‖ := by nlinarith [h1, h2, hdn]
      rw [← div_eq_inv_mul, le_div_iff₀' hμ_pos]; exact h3
  have hd_bdd (j : ℕ) : ‖d j‖ ≤ μStar⁻¹ * VMax :=
    (hd_le_V j).trans (mul_le_mul_of_nonneg_left (hVMax _ (hstep_S₀ j)) (inv_nonneg.2 hμ_pos.le))
  have hBMax : ∃ BMax ≥ (0 : ℝ), ∀ j, ‖W j‖ ≤ BMax := by
    let B₀ : ℝ := tF.sup' ht_ne fun y ↦ if hy : y ∈ S₀ then B_f y hy else 0
    refine ⟨B₀, ?_, fun j ↦ ?_⟩
    · obtain ⟨y, hy⟩ := ht_ne
      have hy' := htF_sub y hy
      exact le_trans (by simp [hy', hB_f y hy']) (Finset.le_sup' (f := fun z ↦
        if hz : z ∈ S₀ then B_f z hz else 0) hy)
    · obtain ⟨y, hy, hyball⟩ := Set.mem_iUnion₂.mp (hS₀_cov (hstep_S₀ j))
      have hy' := ht_sub hy
      have hyF : y ∈ tF := ht_fin.mem_toFinset.mpr hy
      have hyball' : ξ j ∈ Metric.ball y (r_f y hy' / 2) := by
        simpa only [hy', ↓reduceDIte] using hyball
      have hmem : ξ j ∈ Metric.ball y (r_f y hy') :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hyball').trans_le (half_le_self (hr_f y hy').le))
      have hW_le := hbd_f y hy' (ξ j) hmem (W j) (hW_mem j)
      have hB_le : B_f y hy' ≤ B₀ := by
        have := Finset.le_sup' (f := fun z ↦ if hz : z ∈ S₀ then B_f z hz else 0) hyF
        simpa [hy'] using this
      exact hW_le.trans hB_le
  obtain ⟨BMax, hBMax_nn, hW_bdd⟩ := hBMax
  let Mtilde : ℝ := BMax + τ₁ * τ₂ + 1
  have hMtilde_pos : 0 < Mtilde := by positivity
  have hWtilde_bdd (j : ℕ) :
      ‖W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E‖ ≤ Mtilde := by
    have hnorm_id : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E‖
        ≤ ‖W j‖ + ‖(τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
      _ = ‖W j‖ + (τ₁ * min τ₂ ‖V (ξ j)‖) * ‖ContinuousLinearMap.id ℝ E‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hη_bound j)]
      _ ≤ BMax + (τ₁ * τ₂) * 1 := by
          gcongr
          · exact hW_bdd j
          · exact min_le_left _ _
      _ ≤ Mtilde := by simp only [Mtilde, mul_one, le_add_iff_nonneg_right]; exact zero_le_one
  let ρ_rel : ℝ := η ^ (τ / (1 + τ))
  have hρ_rel_lt1 : ρ_rel < 1 := (Optimization.min_rpow_le_rpow_mul le_rfl hη0 hη1 hτ0).2
  let c₂ : ℝ := (1 - ρ_rel) / Mtilde
  have hc₂_pos : 0 < c₂ := div_pos (sub_pos.2 hρ_rel_lt1) hMtilde_pos
  have hc₂_j (j : ℕ) : c₂ * ‖V (ξ j)‖ ≤ ‖d j‖ := by
    have hrel := (Optimization.min_rpow_le_rpow_mul (norm_nonneg (V (ξ j))) hη0 hη1 hτ0).1
    have hmul := Optimization.mul_norm_grad_le_of_norm_residual_le (hWtilde_bdd j)
      ((hres j).trans hrel)
    rw [div_mul_eq_mul_div, div_le_iff₀ hMtilde_pos]; linarith
  let αMin : ℝ := min 1 (min (ρ * rMin / (μStar⁻¹ * VMax + 1))
    (2 * ρ * (1 - γHat) * μStar / (LMax + 1)))
  have hαMin_pos : 0 < αMin := by
    have h1 : 0 < 1 - γHat := by linarith
    have h2 : 0 < μStar⁻¹ * VMax + 1 := by positivity
    have h3 : 0 < LMax + 1 := by linarith
    exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hstep_dec (j : ℕ) :
      U (ξ (j + 1)) - U hatXi ≤
        (1 - 2 * μStar * γHat * αMin * μStar * c₂ ^ 2) * (U (ξ j) - U hatXi) := by
    by_cases hd0 : d j = 0
    · have hV0 : V (ξ j) = 0 := by
        have hle := hc₂_j j; rw [hd0, norm_zero] at hle
        exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (V (ξ j))]) (norm_nonneg _))
      have hUeq : U (ξ j) - U hatXi = 0 := by
        have hmin_D : IsMinOn U D hatXi := fun ζ hζ ↦ hhat_minU ζ hζ
        have hpl' := pl_ineq_on_convex (convex_domainD MA κ) hμ_pos hsc_D hmin_D hhat_dom
          (hξ_D j) (hasGradientAt_subprobU MA CA hα hb κ x v (hξ_D j)).hasFDerivAt
        change 2 * μStar * (U (ξ j) - U hatXi) ≤ ‖V (ξ j)‖ ^ 2 at hpl'
        rw [hV0, norm_zero, sq, mul_zero] at hpl'
        have hge : 0 ≤ U (ξ j) - U hatXi := sub_nonneg.2 (hhat_minU _ (hξ_D j))
        have hpos : 0 < 2 * μStar := by positivity
        nlinarith [hpl', hge, hpos]
      have hx1 : ξ (j + 1) = ξ j := by rw [hstep j, hd0, smul_zero, add_zero]
      rw [hx1, hUeq, mul_zero]
    · have hdn_pos : 0 < ‖d j‖ := norm_pos_iff.2 hd0
      have hdesc_lt : ⟪V (ξ j), d j⟫_ℝ < 0 := by
        have hsq : 0 < ‖d j‖ ^ 2 := sq_pos_of_pos hdn_pos
        linarith [hdesc_j j, mul_pos hμ_pos hsq]
      have hex := exists_subprobArmijo MA CA hα hb κ x v hρ0 hρ1
        (by linarith : γHat < 1) (hξ_D j) hdesc_lt
      have harm := (subprobArmijoExp_spec hex).2
      set mExp := subprobArmijoExp P MA.gamma α κ x v γHat ρ (ξ j) (d j)
      have hα_ge : αMin ≤ ρ ^ mExp := by
        rcases Nat.eq_zero_or_pos mExp with hm0 | hmpos
        · rw [hm0, pow_zero]; exact min_le_left _ _
        · have hprev := subprobArmijoExp_min (P := P) (γ := MA.gamma) (α := α) (κ := κ)
            (x := x) (v := v) (γHat := γHat) (ρ := ρ) (ξ := ξ j) (d := d j)
            (Nat.sub_lt hmpos zero_lt_one)
          set ρPrev := ρ ^ (mExp - 1)
          have hm_eq : ρ ^ mExp = ρ * ρPrev := by
            conv_lhs =>
              rw [show mExp = (mExp - 1) + 1 from (Nat.sub_add_cancel hmpos).symm, pow_succ']
          by_cases hstep_big : rMin ≤ ρPrev * ‖d j‖
          · have h1 : rMin / (μStar⁻¹ * VMax + 1) ≤ ρPrev := by
              rw [div_le_iff₀ (by positivity)]
              calc rMin ≤ ρPrev * ‖d j‖ := hstep_big
                _ ≤ ρPrev * (μStar⁻¹ * VMax + 1) :=
                    mul_le_mul_of_nonneg_left ((hd_bdd j).trans (by linarith))
                      (pow_pos hρ0 _).le
            refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
            rw [hm_eq, show ρ * rMin / (μStar⁻¹ * VMax + 1) = ρ * (rMin / (μStar⁻¹ * VMax + 1))
              by ring]
            exact mul_le_mul_of_nonneg_left h1 hρ0.le
          · have hstep_lt : ρPrev * ‖d j‖ < rMin := not_le.mp hstep_big
            obtain ⟨y, hy, hyball⟩ := Set.mem_iUnion₂.mp (hS₀_cov (hstep_S₀ j))
            have hy' := ht_sub hy
            have hyF : y ∈ tF := ht_fin.mem_toFinset.mpr hy
            have hrMin_le : rMin ≤ r_f y hy' / 2 := by
              have := Finset.inf'_le (f := fun z ↦ if hz : z ∈ S₀ then r_f z hz / 2 else 1) hyF
              simpa [hy'] using this
            have hball_j : ξ j ∈ Metric.ball y (r_f y hy' / 2) := by
              simpa only [hy', ↓reduceDIte] using hyball
            have hball_step : ξ j + ρPrev • d j ∈ Metric.ball y (r_f y hy') := by
              rw [Metric.mem_ball, dist_eq_norm]
              calc ‖ξ j + ρPrev • d j - y‖ = ‖(ξ j - y) + ρPrev • d j‖ := by abel_nf
                _ ≤ ‖ξ j - y‖ + ‖ρPrev • d j‖ := norm_add_le _ _
                _ = ‖ξ j - y‖ + ρPrev * ‖d j‖ := by
                    rw [norm_smul, Real.norm_of_nonneg (pow_pos hρ0 _).le]
                _ < r_f y hy' / 2 + rMin :=
                    add_lt_add (by simpa [Metric.mem_ball, dist_eq_norm] using hball_j) hstep_lt
                _ ≤ r_f y hy' := by linarith
            have hdom_prev : ξ j + ρPrev • d j ∈ D := hballD y hy' hball_step
            have hfail_arm : U (ξ j) + γHat * ρPrev * ⟪V (ξ j), d j⟫_ℝ <
                U (ξ j + ρPrev • d j) :=
              not_le.mp fun hle ↦ hprev ⟨hdom_prev, hle⟩
            have hball_j' : ξ j ∈ Metric.ball y (r_f y hy') :=
              Metric.mem_ball.mpr ((Metric.mem_ball.mp hball_j).trans_le
                (half_le_self (hr_f y hy').le))
            have hL_le : (K_f y hy' : ℝ) ≤ LMax := by
              have := Finset.le_sup' (f := fun z ↦ if hz : z ∈ S₀ then (K_f z hz : ℝ) else 0) hyF
              simpa [hy'] using this
            have hq := apply_le_add_inner_add_div_norm_sq_on_convex (convex_ball y (r_f y hy'))
              (K_f y hy').coe_nonneg
              (fun z hz ↦ (hasGradientAt_subprobU MA CA hα hb κ x v (hballD y hy' hz)).hasFDerivAt)
              (fun u hu w hw ↦ by
                have := (lipschitzOnWith_iff_dist_le_mul.1 (hlip_f y hy')) _ hu _ hw
                simpa [dist_eq_norm] using this)
              hball_j' hball_step
            rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
              Real.norm_of_nonneg (pow_pos hρ0 _).le, mul_pow] at hq
            have h1 : (1 - γHat) * ρPrev * (-⟪V (ξ j), d j⟫_ℝ) <
                (K_f y hy' : ℝ) / 2 * ρPrev ^ 2 * ‖d j‖ ^ 2 := by
              linarith [hfail_arm, hq]
            have h2 : (1 - γHat) * ρPrev * (μStar * ‖d j‖ ^ 2) <
                (LMax + 1) / 2 * ρPrev ^ 2 * ‖d j‖ ^ 2 := by
              have hle1 : (1 - γHat) * ρPrev * (μStar * ‖d j‖ ^ 2) ≤
                  (1 - γHat) * ρPrev * (-⟪V (ξ j), d j⟫_ℝ) :=
                mul_le_mul_of_nonneg_left (by linarith [hdesc_j j])
                  (mul_nonneg (by linarith) (pow_pos hρ0 _).le)
              have hlt2 : (K_f y hy' : ℝ) / 2 * ρPrev ^ 2 * ‖d j‖ ^ 2 <
                  (LMax + 1) / 2 * ρPrev ^ 2 * ‖d j‖ ^ 2 := by
                have hpos : 0 < ρPrev ^ 2 * ‖d j‖ ^ 2 :=
                  mul_pos (sq_pos_of_pos (pow_pos hρ0 _)) (sq_pos_of_pos hdn_pos)
                calc (K_f y hy' : ℝ) / 2 * ρPrev ^ 2 * ‖d j‖ ^ 2
                    = ((K_f y hy' : ℝ) / 2) * (ρPrev ^ 2 * ‖d j‖ ^ 2) := by ring
                  _ < ((LMax + 1) / 2) * (ρPrev ^ 2 * ‖d j‖ ^ 2) :=
                      mul_lt_mul_of_pos_right (by linarith [hL_le]) hpos
                  _ = (LMax + 1) / 2 * ρPrev ^ 2 * ‖d j‖ ^ 2 := by ring
              exact hle1.trans_lt (h1.trans hlt2)
            have hpos_f : 0 < ρPrev * ‖d j‖ ^ 2 :=
              mul_pos (pow_pos hρ0 _) (sq_pos_of_pos hdn_pos)
            have hLMax1 : 0 < LMax + 1 := by linarith
            have hgt : 2 * (1 - γHat) * μStar / (LMax + 1) < ρPrev := by
              rw [div_lt_iff₀ hLMax1]
              have h2' : (2 * (1 - γHat) * μStar) * (ρPrev * ‖d j‖ ^ 2) <
                  (ρPrev * (LMax + 1)) * (ρPrev * ‖d j‖ ^ 2) := by
                calc (2 * (1 - γHat) * μStar) * (ρPrev * ‖d j‖ ^ 2)
                    = 2 * ((1 - γHat) * ρPrev * (μStar * ‖d j‖ ^ 2)) := by ring
                  _ < 2 * ((LMax + 1) / 2 * ρPrev ^ 2 * ‖d j‖ ^ 2) :=
                      mul_lt_mul_of_pos_left h2 two_pos
                  _ = (ρPrev * (LMax + 1)) * (ρPrev * ‖d j‖ ^ 2) := by ring
              exact lt_of_mul_lt_mul_right h2' hpos_f.le
            refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
            rw [hm_eq, show 2 * ρ * (1 - γHat) * μStar / (LMax + 1) =
              ρ * (2 * (1 - γHat) * μStar / (LMax + 1)) by ring]
            exact mul_le_mul_of_nonneg_left hgt.le hρ0.le
      have hdec1 : U (ξ (j + 1)) ≤ U (ξ j) - γHat * αMin * μStar * ‖d j‖ ^ 2 := by
        rw [hstep j]
        have h1 : γHat * ρ ^ mExp * ⟪V (ξ j), d j⟫_ℝ ≤ γHat * αMin * (-μStar * ‖d j‖ ^ 2) := by
          calc γHat * ρ ^ mExp * ⟪V (ξ j), d j⟫_ℝ
              ≤ γHat * ρ ^ mExp * (-μStar * ‖d j‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hdesc_j j) (mul_nonneg hγHat0.le (pow_pos hρ0 _).le)
            _ ≤ γHat * αMin * (-μStar * ‖d j‖ ^ 2) := by
                have hnn : 0 ≤ μStar * ‖d j‖ ^ 2 := mul_nonneg hμ_pos.le (sq_nonneg _)
                have hga : γHat * αMin ≤ γHat * ρ ^ mExp :=
                  mul_le_mul_of_nonneg_left hα_ge hγHat0.le
                have hprod := mul_le_mul_of_nonneg_right hga hnn
                linarith [hprod]
        linarith [harm, h1]
      have hdec2 : γHat * αMin * μStar * c₂ ^ 2 * ‖V (ξ j)‖ ^ 2 ≤
          γHat * αMin * μStar * ‖d j‖ ^ 2 := by
        have hsq : c₂ ^ 2 * ‖V (ξ j)‖ ^ 2 ≤ ‖d j‖ ^ 2 := by
          simpa only [mul_pow] using
            pow_le_pow_left₀ (mul_nonneg hc₂_pos.le (norm_nonneg _)) (hc₂_j j) 2
        calc γHat * αMin * μStar * c₂ ^ 2 * ‖V (ξ j)‖ ^ 2
            = (γHat * αMin * μStar) * (c₂ ^ 2 * ‖V (ξ j)‖ ^ 2) := by ring
          _ ≤ (γHat * αMin * μStar) * ‖d j‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
      have hpl := pl_ineq_on_convex (convex_domainD MA κ) hμ_pos hsc_D
        (fun ζ hζ ↦ hhat_minU ζ hζ) hhat_dom (hξ_D j)
        (hasGradientAt_subprobU MA CA hα hb κ x v (hξ_D j)).hasFDerivAt
      change 2 * μStar * (U (ξ j) - U hatXi) ≤ ‖V (ξ j)‖ ^ 2 at hpl
      have hpl_mul := mul_le_mul_of_nonneg_left hpl
        (by positivity : 0 ≤ γHat * αMin * μStar * c₂ ^ 2)
      calc U (ξ (j + 1)) - U hatXi
          ≤ (U (ξ j) - U hatXi) - γHat * αMin * μStar * ‖d j‖ ^ 2 := by linarith [hdec1]
        _ ≤ (U (ξ j) - U hatXi) - γHat * αMin * μStar * c₂ ^ 2 * ‖V (ξ j)‖ ^ 2 := by
            linarith [hdec2]
        _ ≤ (U (ξ j) - U hatXi) -
              γHat * αMin * μStar * c₂ ^ 2 * (2 * μStar * (U (ξ j) - U hatXi)) := by
            linarith [hpl_mul]
        _ = (1 - 2 * μStar * γHat * αMin * μStar * c₂ ^ 2) * (U (ξ j) - U hatXi) := by ring
  let q : ℝ := max 0 (1 - 2 * μStar * γHat * αMin * μStar * c₂ ^ 2)
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq1 : q < 1 := max_lt zero_lt_one (by
    have hpos : 0 < 2 * μStar * γHat * αMin * μStar * c₂ ^ 2 := by positivity
    linarith)
  have hgap_le (j : ℕ) : U (ξ j) - U hatXi ≤ q ^ j * (U (ξ 0) - U hatXi) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hge : 0 ≤ U (ξ j) - U hatXi := sub_nonneg.2 (hhat_minU _ (hξ_D j))
      calc U (ξ (j + 1)) - U hatXi
          ≤ (1 - 2 * μStar * γHat * αMin * μStar * c₂ ^ 2) * (U (ξ j) - U hatXi) := hstep_dec j
        _ ≤ q * (U (ξ j) - U hatXi) := mul_le_mul_of_nonneg_right (le_max_right _ _) hge
        _ ≤ q * (q ^ j * (U (ξ 0) - U hatXi)) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (j + 1) * (U (ξ 0) - U hatXi) := by rw [pow_succ']; ring
  have hgap_tend : Tendsto (fun j ↦ U (ξ j) - U hatXi) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ sub_nonneg.2 (hhat_minU _ (hξ_D j))) hgap_le
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (U (ξ 0) - U hatXi))
  have hsq_le (j : ℕ) : μStar / 2 * ‖ξ j - hatXi‖ ^ 2 ≤ U (ξ j) - U hatXi := by
    have h1 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc_D hhat_dom (hξ_D j)
      ((hasGradientAt_subprobU MA CA hα hb κ x v hhat_dom).hasFDerivAt.hasFDerivWithinAt
        (s := D))
    rw [hhat_V0, map_zero, zero_apply, add_zero] at h1
    linarith [h1]
  have hx_tend : Tendsto ξ atTop (𝓝 hatXi) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun j ↦ ‖ξ j - hatXi‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun j ↦ (le_div_iff₀ (show (0 : ℝ) < μStar / 2 by positivity)).2
          (by simpa only [mul_comm] using hsq_le j))
        (by simpa only [zero_div] using hgap_tend.div_const (μStar / 2))
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_tend.sqrt
  have hss_hat := subprobV_isSemismoothWrtAt MA CA hα hb κ x v hhat_dom
  obtain ⟨⟨Khat, Uhat, hUhat, hlip_hat⟩, _, hdir_hat, ho_hat⟩ := hss_hat
  have he_tend : Tendsto (fun j ↦ ξ j - hatXi) atTop (𝓝 (0 : E)) := by
    simpa only [sub_self] using hx_tend.sub (tendsto_const_nhds (x := hatXi))
  have hV_tend : Tendsto (fun j ↦ V (ξ j)) atTop (𝓝 (0 : E)) := by
    have hcont_hat : ContinuousAt V hatXi := hlip_hat.continuousOn.continuousAt hUhat
    have ht := hcont_hat.tendsto.comp hx_tend
    change Tendsto (fun j ↦ V (ξ j)) atTop (𝓝 (V hatXi)) at ht
    rwa [show V hatXi = 0 from hhat_V0] at ht
  have hsuper : ∀ ε > 0, ∀ᶠ j in atTop, ‖ξ j + d j - hatXi‖ ≤ ε * ‖ξ j - hatXi‖ := fun ε hε ↦ by
    let δ : ℝ := μStar * ε / 2
    have hδ : 0 < δ := by positivity
    have hpow0 : Tendsto (fun j ↦ (Khat : ℝ) ^ (1 + τ) * ‖ξ j - hatXi‖ ^ τ) atTop (𝓝 0) := by
      have h0 := ((tendsto_iff_norm_sub_tendsto_zero.1 hx_tend).rpow_const (Or.inr hτ0.le))
      rw [Real.zero_rpow hτ0.ne'] at h0
      simpa only [mul_zero] using h0.const_mul ((Khat : ℝ) ^ (1 + τ))
    have hev_t1 : ∀ᶠ j in atTop,
        τ₁ * ‖V (ξ j)‖ * μStar⁻¹ * (Khat : ℝ) ≤ δ / 2 := by
      have h0 : Tendsto (fun j ↦ τ₁ * ‖V (ξ j)‖ * μStar⁻¹ * (Khat : ℝ)) atTop (𝓝 0) := by
        simpa only [norm_zero, mul_zero, zero_mul] using
          (((hV_tend.norm.const_mul τ₁).mul_const μStar⁻¹).mul_const (Khat : ℝ))
      exact h0.eventually (Iic_mem_nhds (by positivity))
    filter_upwards [hx_tend.eventually hUhat, he_tend.eventually (ho_hat δ hδ),
      hpow0.eventually (Iic_mem_nhds (by positivity : δ / 2 > 0)), hev_t1]
      with j hxjU hoj hpowj hηj
    set e := ξ j - hatXi
    have hgl : ‖V (ξ j)‖ ≤ (Khat : ℝ) * ‖e‖ := by
      simpa only [dist_eq_norm, hhat_V0, sub_zero, e] using
        (lipschitzOnWith_iff_dist_le_mul.1 hlip_hat) _ hxjU _ (mem_of_mem_nhds hUhat)
    have h1τ : 0 < 1 + τ := by linarith
    have hr1 : ‖(W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E) (d j) +
        V (ξ j)‖ ≤ (δ / 2) * ‖e‖ := by
      have hmin := (hres j).trans (min_le_right _ _)
      refine hmin.trans ((Real.rpow_le_rpow (norm_nonneg _) hgl h1τ.le).trans ?_)
      rw [Real.mul_rpow Khat.coe_nonneg (norm_nonneg e)]
      conv_lhs =>
        rhs
        rw [show (1 : ℝ) + τ = τ + 1 by ring,
          Real.rpow_add_one' (norm_nonneg e) (by linarith : τ + 1 ≠ 0)]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpowj (norm_nonneg e)
    have hr2 : ‖(τ₁ * min τ₂ ‖V (ξ j)‖) • d j‖ ≤ (δ / 2) * ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hη_bound j)]
      calc τ₁ * min τ₂ ‖V (ξ j)‖ * ‖d j‖
          ≤ τ₁ * ‖V (ξ j)‖ * (μStar⁻¹ * ‖V (ξ j)‖) := by
            gcongr
            · exact min_le_right _ _
            · exact hd_le_V j
        _ = (τ₁ * ‖V (ξ j)‖ * μStar⁻¹) * ‖V (ξ j)‖ := by ring
        _ ≤ (τ₁ * ‖V (ξ j)‖ * μStar⁻¹) * ((Khat : ℝ) * ‖e‖) :=
            mul_le_mul_of_nonneg_left hgl
              (mul_nonneg (mul_nonneg hτ₁0.le (norm_nonneg _)) (inv_nonneg.2 hμ_pos.le))
        _ = (τ₁ * ‖V (ξ j)‖ * μStar⁻¹ * (Khat : ℝ)) * ‖e‖ := by ring
        _ ≤ (δ / 2) * ‖e‖ := mul_le_mul_of_nonneg_right hηj (norm_nonneg e)
    have hWj_res : ‖W j (d j) + V (ξ j)‖ ≤ δ * ‖e‖ := by
      have heq : W j (d j) + V (ξ j) =
          ((W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E) (d j) + V (ξ j)) -
            (τ₁ * min τ₂ ‖V (ξ j)‖) • d j := by
        rw [add_apply, smul_apply, ContinuousLinearMap.id_apply]; abel
      rw [heq]
      exact (norm_sub_le _ _).trans ((add_le_add hr1 hr2).trans_eq (by ring))
    have hstep_le := norm_subprob_step_le hμ_pos
      (fun w ↦ hatSurrogateJac_coercive MA CA hα κ x v (hξ_D j) (hW_mem j) w)
      (y := ξ j) (d := d j) hhat_V0
    calc ‖ξ j + d j - hatXi‖
        ≤ μStar⁻¹ * (δ * ‖e‖ + δ * ‖e‖) := hstep_le.trans <| mul_le_mul_of_nonneg_left
            (add_le_add hWj_res (hoj (W j) (by simpa [e] using hW_mem j))) (inv_nonneg.2 hμ_pos.le)
      _ = ε * ‖e‖ := by simp only [δ]; field_simp [hμ_pos.ne']; ring
  obtain ⟨rHat, hrHat, hball_hat⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_domainD P MA.gamma κ).mem_nhds hhat_dom) hUhat)
  have hunit := ssn_eventually_unit_step_ball hrHat hμ_pos
    (f := U) (g := V) (xBar := hatXi) (x := ξ) (d := d)
    (strongConvexOn_subprobU_of_subset MA hα κ x v
      (fun ζ hζ ↦ (hball_hat hζ).1) (convex_ball hatXi rHat))
    (fun z hz ↦ (hasGradientAt_subprobU MA CA hα hb κ x v (hball_hat hz).1).hasFDerivAt)
    (fun y hy z hz ↦ by
      have := (lipschitzOnWith_iff_dist_le_mul.1 hlip_hat) _ (hball_hat hy).2 _ (hball_hat hz).2
      simpa [dist_eq_norm] using this)
    (fun z hz ↦ hhat_minU z (hball_hat hz).1) hhat_V0 hdir_hat hγHat1 hx_tend hsuper
  have hstep1 : ∀ᶠ j in atTop, ξ (j + 1) = ξ j + d j := hunit.mono fun j hj ↦ by
    have h0 := subprobArmijoExp_eq_zero (P := P) (γ := MA.gamma) (α := α) (κ := κ)
      (x := x) (v := v) (γHat := γHat) (ρ := ρ) (hball_hat hj.1).1 hj.2
    rw [hstep j, h0, pow_zero, one_smul]
  refine ⟨hatXi, ⟨hhat_dom, hhat_V0, hξ_D, hx_tend, hstep1, ?_⟩, fun η' hη' ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hstep1, hsuper ε hε] with j hxj hsup
    rwa [hxj]
  · exact tendsto_nhds_unique hη'.2.2.2.1 hx_tend

/-- Finite termination of Algorithm 4.1 (`alg:semismooth_newton`, `spp_article.tex:442`):
under the hypotheses of `ssn_subprob_convergence`, for any stopping tolerance `0 < εSub`,
some iterate `ξ j` satisfies `‖𝒱(ξ j)‖ ≤ εSub`. -/
theorem exists_iter_norm_subprobV_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {γHat η ρ τ τ₁ τ₂ εSub : ℝ} (hγHat0 : 0 < γHat) (hγHat1 : γHat < 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1) (hτ₁0 : 0 < τ₁) (hτ₂0 : 0 < τ₂) (hε : 0 < εSub)
    {ξ d : ℕ → PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    {W : ℕ → PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →L[ℝ]
      PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ0 : ξ 0 ∈ domainD P MA.gamma κ)
    (hsub : {ζ | subprobUEreal P MA.gamma α κ x v ζ ≤
      (subprobU P MA.gamma α κ x v (ξ 0) : EReal)} ⊆ domainD P MA.gamma κ)
    (hW_mem : ∀ j, W j ∈ hatSurrogateJac P MA.gamma α κ x v (ξ j))
    (hres : ∀ j, ‖(W j + (τ₁ * min τ₂ ‖subprobV P MA.gamma α κ x v (ξ j)‖) •
        ContinuousLinearMap.id ℝ
          (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))) (d j) +
        subprobV P MA.gamma α κ x v (ξ j)‖ ≤
      min η (‖subprobV P MA.gamma α κ x v (ξ j)‖ ^ (1 + τ)))
    (hgal : ∀ j, ⟪(W j + (τ₁ * min τ₂ ‖subprobV P MA.gamma α κ x v (ξ j)‖) •
        ContinuousLinearMap.id ℝ
          (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))) (d j) +
        subprobV P MA.gamma α κ x v (ξ j), d j⟫_ℝ ≤ 0)
    (hstep : ∀ j, ξ (j + 1) =
      ξ j + ρ ^ (subprobArmijoExp P MA.gamma α κ x v γHat ρ (ξ j) (d j)) • d j) :
    ∃ j : ℕ, ‖subprobV P MA.gamma α κ x v (ξ j)‖ ≤ εSub := by
  obtain ⟨hatXi, ⟨hhat_dom, hhat_V0, _, hx_tend, _, _⟩, _⟩ :=
    ssn_subprob_convergence MA CA hα hb κ x v hγHat0 hγHat1 hη0 hη1 hρ0 hρ1 hτ0 _hτ1
      hτ₁0 hτ₂0 hξ0 hsub hW_mem hres hgal hstep
  obtain ⟨⟨_, Uhat, hUhat, hlip_hat⟩, _, _, _⟩ :=
    subprobV_isSemismoothWrtAt MA CA hα hb κ x v hhat_dom
  have hcont_V : ContinuousAt (subprobV P MA.gamma α κ x v) hatXi :=
    hlip_hat.continuousOn.continuousAt hUhat
  have hnorm_tend : Tendsto (fun j ↦ ‖subprobV P MA.gamma α κ x v (ξ j)‖) atTop (𝓝 0) := by
    simpa [hhat_V0] using (hcont_V.tendsto.comp hx_tend).norm
  exact (hnorm_tend.eventually (Iic_mem_nhds hε)).exists

/-- Theorem 4.4 (`thm:ssn_convergence`, `spp_article.tex:469-472`, part 2):
under `(A1)`, `(A2)`, `(Ã3)`, `(A4)`, and `(Ã5)` (`OrderConjugateAssumptions`), the
convergent sequence `{ξ^j}` satisfies the explicit local rate
`‖ξ^{j+1} - hatXi‖ = O(‖ξ^j - hatXi‖ ^ (1 + min τ ν))`. -/
theorem ssn_subprob_order_convergence {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (OCA : OrderConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {γHat η ρ τ τ₁ τ₂ : ℝ} (hγHat0 : 0 < γHat) (hγHat1 : γHat < 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτ₁0 : 0 < τ₁) (hτ₂0 : 0 < τ₂)
    {ξ d : ℕ → PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    {W : ℕ → PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →L[ℝ]
      PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ0 : ξ 0 ∈ domainD P MA.gamma κ)
    (hsub : {ζ | subprobUEreal P MA.gamma α κ x v ζ ≤
      (subprobU P MA.gamma α κ x v (ξ 0) : EReal)} ⊆ domainD P MA.gamma κ)
    (hW_mem : ∀ j, W j ∈ hatSurrogateJac P MA.gamma α κ x v (ξ j))
    (hres : ∀ j, ‖(W j + (τ₁ * min τ₂ ‖subprobV P MA.gamma α κ x v (ξ j)‖) •
        ContinuousLinearMap.id ℝ
          (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))) (d j) +
        subprobV P MA.gamma α κ x v (ξ j)‖ ≤
      min η (‖subprobV P MA.gamma α κ x v (ξ j)‖ ^ (1 + τ)))
    (hgal : ∀ j, ⟪(W j + (τ₁ * min τ₂ ‖subprobV P MA.gamma α κ x v (ξ j)‖) •
        ContinuousLinearMap.id ℝ
          (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))) (d j) +
        subprobV P MA.gamma α κ x v (ξ j), d j⟫_ℝ ≤ 0)
    (hstep : ∀ j, ξ (j + 1) =
      ξ j + ρ ^ (subprobArmijoExp P MA.gamma α κ x v γHat ρ (ξ j) (d j)) • d j) :
    ∃! hatXi, hatXi ∈ domainD P MA.gamma κ ∧ subprobV P MA.gamma α κ x v hatXi = 0 ∧
      (∀ j, ξ j ∈ domainD P MA.gamma κ) ∧
      Tendsto ξ atTop (𝓝 hatXi) ∧
      (∀ᶠ j in atTop, ξ (j + 1) = ξ j + d j) ∧
      (fun j ↦ ‖ξ (j + 1) - hatXi‖) =O[atTop]
        (fun j ↦ ‖ξ j - hatXi‖ ^ (1 + min τ OCA.nu)) := by
  let E := PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))
  let V := subprobV P MA.gamma α κ x v
  let μStar := muStar MA
  have hμ_pos : 0 < μStar := muStar_pos MA
  obtain ⟨hatXi, ⟨hhat_dom, hhat_V0, hξ_D, hx_tend, hstep1, _⟩, huniq⟩ :=
    ssn_subprob_convergence MA OCA.toConjugateAssumptions hα hb κ x v hγHat0 hγHat1 hη0 hη1
      hρ0 hρ1 hτ0 hτ1 hτ₁0 hτ₂0 hξ0 hsub hW_mem hres hgal hstep
  obtain ⟨hν, ⟨Khat, Uhat, hUhat, hlip_hat⟩, _, _, Css, hCss, hord⟩ :=
    subprobV_isOrderSemismoothWrtAt MA OCA hα hb κ x v hhat_dom
  have hxBarU : hatXi ∈ Uhat := mem_of_mem_nhds hUhat
  have he_tend : Tendsto (fun j ↦ ξ j - hatXi) atTop (𝓝 (0 : E)) := by
    simpa [sub_self] using hx_tend.sub (tendsto_const_nhds (x := hatXi))
  have hη_nn (j : ℕ) : 0 ≤ τ₁ * min τ₂ ‖V (ξ j)‖ :=
    mul_nonneg hτ₁0.le (le_min hτ₂0.le (norm_nonneg _))
  have hd_le_V (j : ℕ) : ‖d j‖ ≤ μStar⁻¹ * ‖V (ξ j)‖ := by
    have hcoerc_tilde (w : E) :
        μStar * ‖w‖ ^ 2 ≤
          ⟪(W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E) w, w⟫_ℝ := by
      have h1 := hatSurrogateJac_coercive MA OCA.toConjugateAssumptions hα κ x v
        (hξ_D j) (hW_mem j) w
      have hww : 0 ≤ ⟪w, w⟫_ℝ := real_inner_self_nonneg
      have hη_ww : 0 ≤ τ₁ * min τ₂ ‖V (ξ j)‖ * ⟪w, w⟫_ℝ := mul_nonneg (hη_nn j) hww
      have hid : ⟪(W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E) w, w⟫_ℝ =
          ⟪W j w, w⟫_ℝ + τ₁ * min τ₂ ‖V (ξ j)‖ * ⟪w, w⟫_ℝ := by
        rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
          real_inner_smul_left]
      rw [hid]
      linarith
    have hdesc := Optimization.inner_grad_le_of_galerkin hcoerc_tilde (hgal j)
    rcases eq_or_ne (d j) 0 with hd0 | hd0
    · simp only [hd0, norm_zero]; positivity
    · have hdn : 0 < ‖d j‖ := norm_pos_iff.mpr hd0
      have h1 : μStar * ‖d j‖ ^ 2 ≤ -⟪V (ξ j), d j⟫_ℝ := by linarith
      have h2 : -⟪V (ξ j), d j⟫_ℝ ≤ ‖V (ξ j)‖ * ‖d j‖ := by
        have := abs_real_inner_le_norm (V (ξ j)) (d j)
        linarith [(abs_le.1 this).1]
      have h3 : μStar * ‖d j‖ ≤ ‖V (ξ j)‖ := by nlinarith
      rwa [← div_eq_inv_mul, le_div_iff₀' hμ_pos]
  let C : ℝ := μStar⁻¹ * ((Khat : ℝ) ^ (1 + τ) + τ₁ * μStar⁻¹ * (Khat : ℝ) ^ 2 + Css)
  have h1min_pos : 0 < 1 + min τ OCA.nu := by linarith [lt_min hτ0 hν]
  have h1min_le_τ : 1 + min τ OCA.nu ≤ 1 + τ := by linarith [min_le_left τ OCA.nu]
  have h1min_le_ν : 1 + min τ OCA.nu ≤ 1 + OCA.nu := by linarith [min_le_right τ OCA.nu]
  have h1min_le_two : 1 + min τ OCA.nu ≤ 2 := by
    linarith [min_le_right τ OCA.nu, OCA.nu_le_one]
  have hev_bd : ∀ᶠ j in atTop,
      ‖ξ (j + 1) - hatXi‖ ≤ C * ‖ξ j - hatXi‖ ^ (1 + min τ OCA.nu) := by
    filter_upwards [hx_tend.eventually hUhat, he_tend.eventually hord,
      (tendsto_iff_norm_sub_tendsto_zero.1 hx_tend).eventually (Iic_mem_nhds zero_lt_one),
      hstep1] with j hxjU hordj he1 hxj_step
    rw [hxj_step]
    set e := ξ j - hatXi
    have he_eq : ξ j = hatXi + e := by simp [e]
    have hgl : ‖V (ξ j)‖ ≤ (Khat : ℝ) * ‖e‖ := by
      simpa [dist_eq_norm, hhat_V0, e] using
        (lipschitzOnWith_iff_dist_le_mul.1 hlip_hat) _ hxjU _ hxBarU
    have hr1 : ‖(W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E) (d j) +
        V (ξ j)‖ ≤ (Khat : ℝ) ^ (1 + τ) * ‖e‖ ^ (1 + min τ OCA.nu) := by
      have h1τ : 0 < 1 + τ := by linarith
      have hbase := ((hres j).trans (min_le_right _ _)).trans
        (Real.rpow_le_rpow (norm_nonneg _) hgl h1τ.le)
      rw [Real.mul_rpow Khat.coe_nonneg (norm_nonneg e)] at hbase
      refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg Khat.coe_nonneg _))
      rcases eq_or_ne ‖e‖ 0 with he0 | hene
      · simp [he0, h1τ.ne', h1min_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg e) (Ne.symm hene))
          he1 h1min_le_τ
    have hr2 : ‖(τ₁ * min τ₂ ‖V (ξ j)‖) • d j‖ ≤
        τ₁ * μStar⁻¹ * (Khat : ℝ) ^ 2 * ‖e‖ ^ (1 + min τ OCA.nu) := by
      rw [norm_smul, Real.norm_of_nonneg (hη_nn j)]
      have hmul : τ₁ * min τ₂ ‖V (ξ j)‖ * ‖d j‖ ≤ τ₁ * μStar⁻¹ * ((Khat : ℝ) * ‖e‖) ^ 2 := by
        calc τ₁ * min τ₂ ‖V (ξ j)‖ * ‖d j‖
            ≤ τ₁ * ‖V (ξ j)‖ * (μStar⁻¹ * ‖V (ξ j)‖) := by
              gcongr
              · exact min_le_right _ _
              · exact hd_le_V j
          _ = τ₁ * μStar⁻¹ * ‖V (ξ j)‖ ^ 2 := by ring
          _ ≤ τ₁ * μStar⁻¹ * ((Khat : ℝ) * ‖e‖) ^ 2 := by
              gcongr
      refine hmul.trans ?_
      rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast ‖e‖ 2, Nat.cast_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases eq_or_ne ‖e‖ 0 with he0 | hene
      · simp [he0, h1min_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg e) (Ne.symm hene))
          he1 h1min_le_two
    have hWj_res : ‖W j (d j) + V (ξ j)‖ ≤
        ((Khat : ℝ) ^ (1 + τ) + τ₁ * μStar⁻¹ * (Khat : ℝ) ^ 2) * ‖e‖ ^ (1 + min τ OCA.nu) := by
      have heq : W j (d j) + V (ξ j) =
          ((W j + (τ₁ * min τ₂ ‖V (ξ j)‖) • ContinuousLinearMap.id ℝ E) (d j) + V (ξ j)) -
            (τ₁ * min τ₂ ‖V (ξ j)‖) • d j := by
        rw [add_apply, smul_apply, ContinuousLinearMap.id_apply]
        abel
      rw [heq]
      exact (norm_sub_le _ _).trans ((add_le_add hr1 hr2).trans_eq (by ring))
    have hss_j : ‖V (hatXi + e) - V hatXi - W j e‖ ≤
        Css * ‖e‖ ^ (1 + min τ OCA.nu) := by
      have h0 := hordj (W j) (by simpa [e] using hW_mem j)
      refine h0.trans (mul_le_mul_of_nonneg_left ?_ hCss)
      rcases eq_or_ne ‖e‖ 0 with he0 | hene
      · have h1ν : (1 : ℝ) + OCA.nu ≠ 0 := by linarith
        simp [he0, h1ν, h1min_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg e) (Ne.symm hene))
          he1 h1min_le_ν
    have hstep_le := norm_subprob_step_le hμ_pos
      (fun w ↦ hatSurrogateJac_coercive MA OCA.toConjugateAssumptions hα κ x v
        (hξ_D j) (hW_mem j) w) (y := ξ j) (d := d j) hhat_V0
    refine hstep_le.trans ((mul_le_mul_of_nonneg_left (add_le_add hWj_res hss_j)
      (inv_nonneg.2 hμ_pos.le)).trans_eq ?_)
    simp only [C]; ring
  refine ⟨hatXi, ⟨hhat_dom, hhat_V0, hξ_D, hx_tend, hstep1, ?_⟩, fun η' hη' ↦ ?_⟩
  · exact Asymptotics.isBigO_iff.2 ⟨C, hev_bd.mono fun j hj ↦ by
      rwa [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]⟩
  · exact tendsto_nhds_unique hη'.2.2.2.1 hx_tend

/-- Full-domain specialization of `ssn_subprob_convergence` when `domainD P MA.gamma κ = Set.univ`
(for example, globally smooth strongly convex `hatFI` as in Student-t regression), where
initial domain membership and sublevel containment hold automatically. -/
theorem ssn_subprob_convergence_univ {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (hdom_univ : domainD P MA.gamma κ = Set.univ)
    {γHat η ρ τ τ₁ τ₂ : ℝ} (hγHat0 : 0 < γHat) (hγHat1 : γHat < 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1) (hτ₁0 : 0 < τ₁) (hτ₂0 : 0 < τ₂)
    {ξ d : ℕ → PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    {W : ℕ → PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →L[ℝ]
      PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hW_mem : ∀ j, W j ∈ hatSurrogateJac P MA.gamma α κ x v (ξ j))
    (hres : ∀ j, ‖(W j + (τ₁ * min τ₂ ‖subprobV P MA.gamma α κ x v (ξ j)‖) •
        ContinuousLinearMap.id ℝ
          (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))) (d j) +
        subprobV P MA.gamma α κ x v (ξ j)‖ ≤
      min η (‖subprobV P MA.gamma α κ x v (ξ j)‖ ^ (1 + τ)))
    (hgal : ∀ j, ⟪(W j + (τ₁ * min τ₂ ‖subprobV P MA.gamma α κ x v (ξ j)‖) •
        ContinuousLinearMap.id ℝ
          (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))) (d j) +
        subprobV P MA.gamma α κ x v (ξ j), d j⟫_ℝ ≤ 0)
    (hstep : ∀ j, ξ (j + 1) =
      ξ j + ρ ^ (subprobArmijoExp P MA.gamma α κ x v γHat ρ (ξ j) (d j)) • d j) :
    ∃! hatXi, hatXi ∈ domainD P MA.gamma κ ∧ subprobV P MA.gamma α κ x v hatXi = 0 ∧
      (∀ j, ξ j ∈ domainD P MA.gamma κ) ∧
      Tendsto ξ atTop (𝓝 hatXi) ∧
      (∀ᶠ j in atTop, ξ (j + 1) = ξ j + d j) ∧
      (fun j ↦ ξ (j + 1) - hatXi) =o[atTop] (fun j ↦ ξ j - hatXi) :=
  ssn_subprob_convergence MA CA hα hb κ x v hγHat0 hγHat1 hη0 hη1 hρ0 hρ1 hτ0 _hτ1 hτ₁0 hτ₂0
    (by rw [hdom_univ]; exact Set.mem_univ _)
    (fun ζ _ ↦ by rw [hdom_univ]; exact Set.mem_univ _)
    hW_mem hres hgal hstep

end SubproblemSSN

end Papers.arxiv_2204_00406
