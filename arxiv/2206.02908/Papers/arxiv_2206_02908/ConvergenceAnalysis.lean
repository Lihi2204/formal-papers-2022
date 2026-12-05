module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02908.MonotoneDescent

import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Subsequential Convergence and Criticality of Algorithm 1

This module formalizes in Lean with standard Lean axioms the first-order critical-point predicate
for `variationalEnergy`, Theorem 3.8 (subsequential strong convergence of Algorithm 1 in
$L^1([E_{\min}, E_{\max}] \times \Sigma) \times (L^q(\Omega))^{N_{\mathrm{mat}}}$ for every
$1 \le q < \infty$ and criticality of every limit point, building on Proposition 3.3 in
`MonotoneDescent.lean`), the specialization to uniform constant damping from Lemma 3.4 and
Remark 3.7, and a concrete 2D circular CT joint convergence witness from Section 3.6 of Georgios
Papanikos and Benedikt Wirth, *"A non-convex variational model for joint polyenergetic CT
reconstruction, sensor denoising and material decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.IsCriticalPointVariationalEnergy` (with `_def`, `_iff`, and
  `.variational_inequality_and_y_min`): first-order critical-point predicate for
  `variationalEnergy` together with simplex admissibility, $\mathrm{BV}(\Omega)$ regularity,
  global $y$-minimality, and the subdifferential variational inequality.
* `Papers.arxiv_2206_02908.dampedEM_limit_isCritical`,
  `Papers.arxiv_2206_02908.dampedEM_subseq_converges_and_critical`,
  `Papers.arxiv_2206_02908.dampedEM_constant_damping_converges`: Theorem 3.8 subsequential
  strong convergence in $L^1 \times (L^q)^{N_{\mathrm{mat}}}$ ($1 \le q < \infty$), criticality of
  every limit point, and uniform constant-damping convergence via `posDef_attenuationGramMatrix`
  and `exists_uniform_feasible_damping`.
* `Papers.arxiv_2206_02908.circularCT2D_joint_convergence_witness`: concrete 2D circular CT
  witness jointly inhabiting all hypotheses of `posDef_attenuationGramMatrix`,
  `exists_uniform_feasible_damping`, `monotone_descent_iterates`, and
  `dampedEM_subseq_converges_and_critical`.
* `Papers.arxiv_2206_02908.not_paper_coercivity_bound_circularCT2D`: 2D circular CT
  counterexample refuting the Step-1 coercivity inequality in Theorem 3.8 under all hypotheses.

## Source correspondence

* Section 3.6, Theorem 3.8: `IsCriticalPointVariationalEnergy`,
  `IsCriticalPointVariationalEnergy.variational_inequality_and_y_min`,
  `dampedEM_limit_isCritical`, `dampedEM_subseq_converges_and_critical`,
  `dampedEM_constant_damping_converges`.

## Formalization Notes

* In the proof of Theorem 3.8 (Section 3.6, `.tex:1935`), the coercivity bound writes
  $\sum_i \mathrm{TV}(w_i^k) - \frac{1}{2}\mathcal{L}^n(\Omega)(1 - 1/N_{\mathrm{mat}})^2 \le
  F(y^k, \boldsymbol{w}^k)$, omitting $\alpha, \beta$ and squaring $(1 - 1/N_{\mathrm{mat}})$;
  the sharp lower bound `variationalEnergy_ge_lower_bound` (and
  `regR2_bounds_of_isSimplexAdmissible`) is used here, and
  `not_paper_coercivity_bound_circularCT2D` refutes the literal inequality on 2D circular CT even
  for $\alpha = \beta = 1$ at every iterate $k \ge 0$.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Filter Function Matrix
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2206_02908

/-! ### Private Helpers -/

private lemma eLpNorm_add_le_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α → ℝ) :
    eLpNorm (fun x ↦ f x + g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
  eLpNorm_add_le (f := f) (g := g) one_le_two

private lemma norm_le_sum_four_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v₁ v₂ v₃ v₄ : Lp ℝ 2 μ)
    (hle : ∀ᵐ x ∂μ, |u x| ≤ |v₁ x| + |v₂ x| + |v₃ x| + |v₄ x|) :
    ‖u‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ := by
  have heLp : eLpNorm u 2 μ ≤
      eLpNorm v₁ 2 μ + eLpNorm v₂ 2 μ + eLpNorm v₃ 2 μ + eLpNorm v₄ 2 μ := by
    calc eLpNorm (u : α → ℝ) 2 μ
        ≤ eLpNorm (fun x ↦ |v₁ x| + |v₂ x| + |v₃ x| + |v₄ x|) 2 μ := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable u) (hle.mono fun x hx ↦ ?_)
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
          exact hx
      _ ≤ eLpNorm (fun x ↦ |v₁ x| + |v₂ x| + |v₃ x|) 2 μ + eLpNorm (fun x ↦ |v₄ x|) 2 μ :=
          eLpNorm_add_le_two _ _
      _ ≤ (eLpNorm (fun x ↦ |v₁ x| + |v₂ x|) 2 μ + eLpNorm (fun x ↦ |v₃ x|) 2 μ) +
            eLpNorm (fun x ↦ |v₄ x|) 2 μ := add_le_add (eLpNorm_add_le_two _ _) le_rfl
      _ ≤ ((eLpNorm (fun x ↦ |v₁ x|) 2 μ + eLpNorm (fun x ↦ |v₂ x|) 2 μ) +
            eLpNorm (fun x ↦ |v₃ x|) 2 μ) + eLpNorm (fun x ↦ |v₄ x|) 2 μ :=
          add_le_add (add_le_add (eLpNorm_add_le_two _ _) le_rfl) le_rfl
      _ = eLpNorm v₁ 2 μ + eLpNorm v₂ 2 μ + eLpNorm v₃ 2 μ + eLpNorm v₄ 2 μ := by
          simp_rw [show ∀ v : Lp ℝ 2 μ, eLpNorm (fun x ↦ |v x|) 2 μ = eLpNorm (v : α → ℝ) 2 μ from
            fun v ↦ eLpNorm_norm (v : α → ℝ) (Lp.aestronglyMeasurable v)]
  have hne (v : Lp ℝ 2 μ) : eLpNorm (v : α → ℝ) 2 μ ≠ ⊤ := Lp.eLpNorm_ne_top v
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (u : α → ℝ) 2 μ).toReal
      ≤ (eLpNorm v₁ 2 μ + eLpNorm v₂ 2 μ + eLpNorm v₃ 2 μ + eLpNorm v₄ 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨hne v₁, hne v₂⟩, hne v₃⟩, hne v₄⟩) heLp
    _ = (eLpNorm v₁ 2 μ).toReal + (eLpNorm v₂ 2 μ).toReal +
          (eLpNorm v₃ 2 μ).toReal + (eLpNorm v₄ 2 μ).toReal := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨hne v₁, hne v₂⟩, hne v₃⟩) (hne v₄),
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne v₁, hne v₂⟩) (hne v₃),
          ENNReal.toReal_add (hne v₁) (hne v₂)]

/-! ### 1. Critical-Point Predicate and Convergence Theorem (Theorem 3.8) -/

section Convergence

variable {n Nmat : ℕ} [Fact (2 ≤ n)] [NeZero Nmat]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- First-order critical-point predicate for `variationalEnergy` at
$(y, \boldsymbol{w}) \in L^1([E_{\min}, E_{\max}] \times \Sigma) \times
(L^2(\Omega))^{N_{\mathrm{mat}}}$ (`\eqref{eqn:ocW}` and `y = y_{\boldsymbol{w}}`):
1. $y = y_{\boldsymbol{w}}$ (`optimalPhotonCount`);
2. there exists an $L^2$-subgradient $\boldsymbol{p} \in \partial R_1(\boldsymbol{w})$ such that
   $$\mathscr{D}^*\Bigl(\int_{E_{\min}}^{E_{\max}} (y_{\boldsymbol{w}} -
     \mathscr{I}(\boldsymbol{w})) g_i\,\mathrm{d}E\Bigr) + \alpha p_i -
     \beta (w_i - N_{\mathrm{mat}}^{-1}) = 0$$
   almost everywhere on $\Omega$ for all $i = 1, \dots, N_{\mathrm{mat}}$. -/
def IsCriticalPointVariationalEnergy
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (α β : ℝ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w : MaterialDistributionLp Ω 2 Nmat) : Prop :=
  y = optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg hσ
      f w ∧
    ∃ p : MaterialDistributionLp Ω 2 Nmat, IsSubgradientR1L2 hΩb w p ∧
      ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω,
        backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
            hg_bdd hσ f hf_bdd w i z -
          backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
            hg_bdd w i z +
          α * p i z - β * (w i z - (Nmat : ℝ)⁻¹) = 0

omit [NeZero Nmat] in
/-- Definitional unfolding of `IsCriticalPointVariationalEnergy`. -/
theorem isCriticalPointVariationalEnergy_def
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (α β : ℝ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w : MaterialDistributionLp Ω 2 Nmat) :
    IsCriticalPointVariationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
        hg_nonneg hg_bdd hσ α β f hf_bdd y w ↔
      y = optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
          hg_nonneg hσ f w ∧
        ∃ p : MaterialDistributionLp Ω 2 Nmat, IsSubgradientR1L2 hΩb w p ∧
          ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω,
            backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
                hg_nonneg hg_bdd hσ f hf_bdd w i z -
              backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
                hg_nonneg hg_bdd w i z +
              α * p i z - β * (w i z - (Nmat : ℝ)⁻¹) = 0 := Iff.rfl

omit [NeZero Nmat] in
/-- Simp characterization of `IsCriticalPointVariationalEnergy`. -/
@[simp, grind =]
theorem isCriticalPointVariationalEnergy_iff
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (α β : ℝ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w : MaterialDistributionLp Ω 2 Nmat) :
    IsCriticalPointVariationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
        hg_nonneg hg_bdd hσ α β f hf_bdd y w ↔
      y = optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
          hg_nonneg hσ f w ∧
        ∃ p : MaterialDistributionLp Ω 2 Nmat, IsSubgradientR1L2 hΩb w p ∧
          ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω,
            backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
                hg_nonneg hg_bdd hσ f hf_bdd w i z -
              backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
                hg_nonneg hg_bdd w i z +
              α * p i z - β * (w i z - (Nmat : ℝ)⁻¹) = 0 := Iff.rfl

omit [NeZero Nmat] in
/-- Any critical point `(y, w)` of `variationalEnergy` satisfies simplex admissibility,
`BV(Ω)` regularity, global `y`-minimality `dataFidelity y w ≤ dataFidelity y' w`, and the
first-order subdifferential variational inequality. -/
theorem IsCriticalPointVariationalEnergy.variational_inequality_and_y_min
    {Emin Emax : ℝ} {I₀ : ℝ → ℝ} {hI₀_meas : Measurable I₀}
    {hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E}
    {hI₀_int : Integrable I₀ (energyMeasure Emin Emax)}
    {g : Fin Nmat → ℝ → ℝ} {hg_meas : ∀ i, Measurable (g i)}
    {hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E}
    {hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C}
    {σ α β : ℝ} {hσ : 0 < σ} (hα : 0 ≤ α)
    {f : Lp ℝ 2 (rayMeasure Ω ξ)} {hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf}
    {y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)}
    {w : MaterialDistributionLp Ω 2 Nmat}
    (hcrit : IsCriticalPointVariationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hg_bdd hσ α β f hf_bdd y w) :
    IsSimplexAdmissible w ∧
      (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w i)) ∧
      (∀ y' : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax),
        dataFidelity hΩb hdisj Emin Emax I₀ g σ f y (matLpToL1 hΩb 2 w) ≤
          dataFidelity hΩb hdisj Emin Emax I₀ g σ f y' (matLpToL1 hΩb 2 w)) ∧
      ∀ v : MaterialDistributionLp Ω 2 Nmat,
        ((∑ i : Fin Nmat, ∫ z,
          (backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
              hg_bdd w i z -
            backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
              hg_bdd hσ f hf_bdd w i z +
            β * (w i z - (Nmat : ℝ)⁻¹)) * (v i z - w i z) ∂domainMeasure Ω : ℝ) : EReal) +
          ((α : ℝ) : EReal) * regR1L2 hΩb w ≤
          ((α : ℝ) : EReal) * regR1L2 hΩb v := by
  have := isFiniteMeasure_domainMeasure hΩb
  rcases hcrit with ⟨hy_eq, p, hp_sub, hpde⟩
  obtain ⟨hr1_lt, hsub⟩ := (isSubgradientR1L2_iff hΩb).mp hp_sub
  obtain ⟨hw_adm, hw_bv⟩ := (regR1L2_lt_top_iff hΩb w).mp hr1_lt
  have hwL1_nn : IsNonnegMaterial (matLpToL1 hΩb 2 w) :=
    ((isSimplexAdmissible_matLpToL1_iff hΩb 2 w).mpr hw_adm).isNonnegMaterial
  have hy_eq' : y = optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hσ f (matLpToL1 hΩb 2 w) :=
    hy_eq.trans (optimalPhotonCount_matLpToL1_eq hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg hσ f hw_adm.isNonnegMaterial).symm
  refine ⟨hw_adm, hw_bv, fun y' ↦ ?_, fun v ↦ ?_⟩
  · rw [hy_eq']
    exact ((optimalPhotonCount_identities_and_minimality hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg hσ f hwL1_nn).2.2.2.2 y').1
  · have hsub_v := hsub v
    have heq_int :
        (∑ i : Fin Nmat, ∫ z,
          (backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
              hg_bdd w i z -
            backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
              hg_bdd hσ f hf_bdd w i z +
            β * (w i z - (Nmat : ℝ)⁻¹)) * (v i z - w i z) ∂domainMeasure Ω) =
        α * ∑ i : Fin Nmat, ∫ z, p i z * (v i z - w i z) ∂domainMeasure Ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hpde i] with z hz
      have h1 : backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
          hg_nonneg hg_bdd w i z -
          backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
            hg_bdd hσ f hf_bdd w i z + β * (w i z - (Nmat : ℝ)⁻¹) = α * p i z := by linarith
      rw [h1]; ring
    rw [heq_int]
    rcases eq_or_ne (regR1L2 hΩb v) ⊤ with htop | hne
    · rw [htop]
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp only [EReal.coe_zero, zero_mul, zero_add] at hsub_v ⊢
        exact le_rfl
      · rw [EReal.coe_mul_top_of_pos hα_pos]; exact le_top
    · rw [← EReal.coe_toReal hr1_lt.ne (regR1L2_ne_bot hΩb w),
        ← EReal.coe_toReal hne (regR1L2_ne_bot hΩb v),
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [← EReal.coe_toReal hr1_lt.ne (regR1L2_ne_bot hΩb w),
        ← EReal.coe_toReal hne (regR1L2_ne_bot hΩb v),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_v
      nlinarith

private lemma tendsto_wSeq_diff_L2_zero {Emin Emax : ℝ} {I₀ : ℝ → ℝ}
    {g : Fin Nmat → ℝ → ℝ}
    (hI₀_meas : Measurable I₀) (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
    (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)
    {σ α β ε η ω_hi : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hη0 : 0 < η)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k) (hω_hi : ∀ k, ω (k + 1) ≤ ω_hi)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {w₀ : MaterialDistributionLp Ω 2 Nmat}
    (hw₀_adm : IsSimplexAdmissible w₀)
    (hw₀_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w₀ i))
    (hcurv : ∀ k : ℕ,
      let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
        hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
        (wSeq k)
      curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) (wSeq k) (wSeq (k + 1)) ≤
        ((1 - η) / ω (k + 1)) * descentTermA b ε (wSeq k) (wSeq (k + 1))) :
    let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
    ∀ i : Fin Nmat, Tendsto (fun k : ℕ ↦ wSeq (k + 1) i - wSeq k i) atTop (𝓝 0) := by
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
  let bSeq := fun k : ℕ ↦ backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
    hg_meas hg_nonneg hg_bdd hσ f hf_bdd (wSeq k)
  have htend_A := tendsto_descentTermA_zero hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
    hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω hω_hi y₀ hw₀_adm
    hw₀_bv hcurv
  obtain ⟨cbp, hcbp_pos, hcbp⟩ := exists_pos_lower_bound_backprojWeightedY hΩb hdisj Emin Emax I₀
    hI₀_meas hI₀_int hcI hI₀_lb g hg_meas hg_nonneg hg_bdd hg_int_pos hσ f hf_bdd
  have hconst_pos : 0 < cbp / (1 + ε) := div_pos hcbp_pos (by linarith)
  change ∀ i : Fin Nmat, Tendsto (fun k : ℕ ↦ wSeq (k + 1) i - wSeq k i) atTop (𝓝 0)
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [sub_zero]
  have hnorm_sq_tend : Tendsto (fun k : ℕ ↦ ‖wSeq (k + 1) i - wSeq k i‖ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k : ℕ ↦ ((1 + ε) / cbp) * descentTermA (bSeq k) ε (wSeq k)
        (wSeq (k + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using htend_A.const_mul ((1 + ε) / cbp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hwk := dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
      hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm k
    have hterm_le : cbp / (1 + ε) * ‖wSeq (k + 1) i - wSeq k i‖ ^ 2 ≤
        ∫ z, bSeq k i z * (wSeq (k + 1) i z - wSeq k i z) ^ 2 / (wSeq k i z + ε)
          ∂domainMeasure Ω := by
      have hsq_eq : ‖wSeq (k + 1) i - wSeq k i‖ ^ 2 =
          ∫ z, (wSeq (k + 1) i z - wSeq k i z) ^ 2 ∂domainMeasure Ω := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae <| (Lp.coeFn_sub (wSeq (k + 1) i) (wSeq k i)).mono fun z hz ↦ ?_
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, Pi.sub_apply, sq]
      rw [hsq_eq, ← integral_const_mul]
      have hsq_int : Integrable (fun z ↦ (wSeq (k + 1) i z - wSeq k i z) ^ 2)
          (domainMeasure Ω) :=
        (((Lp.memLp (wSeq (k + 1) i)).sub (Lp.memLp (wSeq k i))).integrable_sq).congr
          (Eventually.of_forall fun _ ↦ rfl)
      have hrhs_int : Integrable
          (fun z ↦ bSeq k i z * (wSeq (k + 1) i z - wSeq k i z) ^ 2 / (wSeq k i z + ε))
          (domainMeasure Ω) := by
        have haesm : AEStronglyMeasurable
            (fun z ↦ bSeq k i z * (wSeq (k + 1) i z - wSeq k i z) ^ 2 / (wSeq k i z + ε))
            (domainMeasure Ω) :=
          (((Lp.aestronglyMeasurable (bSeq k i)).mul
            (((Lp.aestronglyMeasurable (wSeq (k + 1) i)).sub
              (Lp.aestronglyMeasurable (wSeq k i))).pow 2)).aemeasurable.div
            ((Lp.aestronglyMeasurable (wSeq k i)).add aestronglyMeasurable_const).aemeasurable
            ).aestronglyMeasurable
        have hbn : ∀ᵐ z ∂domainMeasure Ω, |bSeq k i z| ≤ ‖bSeq k i‖ := by
          filter_upwards [ae_le_eLpNormEssSup
            (f := (bSeq k i : EuclideanSpace ℝ (Fin n) → ℝ)) (μ := domainMeasure Ω)] with z hx
          have htop : eLpNormEssSup (bSeq k i : EuclideanSpace ℝ (Fin n) → ℝ)
              (domainMeasure Ω) ≠ ⊤ := by
            rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (bSeq k i))]
            exact Lp.eLpNorm_ne_top (bSeq k i)
          rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (bSeq k i))]
          simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono htop hx
        refine (hsq_int.const_mul (‖bSeq k i‖ / ε)).mono' haesm ?_
        filter_upwards [hbn, (isBoxAdmissible_def _).mp hwk.isBoxAdmissible i] with z hbz hbox
        have hden_ge : ε ≤ wSeq k i z + ε := by linarith [hbox.1]
        have hden_pos : 0 < wSeq k i z + ε := lt_of_lt_of_le hε hden_ge
        rw [Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg (sq_nonneg (wSeq (k + 1) i z - wSeq k i z)), abs_of_pos hden_pos]
        calc |bSeq k i z| * (wSeq (k + 1) i z - wSeq k i z) ^ 2 / (wSeq k i z + ε)
            ≤ ‖bSeq k i‖ * (wSeq (k + 1) i z - wSeq k i z) ^ 2 / ε :=
              div_le_div₀ (mul_nonneg (norm_nonneg _) (sq_nonneg _))
                (mul_le_mul_of_nonneg_right hbz (sq_nonneg _)) hε hden_ge
          _ = ‖bSeq k i‖ / ε * (wSeq (k + 1) i z - wSeq k i z) ^ 2 := by ring
      refine integral_mono_ae (hsq_int.const_mul _) hrhs_int ?_
      have hcbp_b : ∀ᵐ z ∂domainMeasure Ω, cbp ≤ bSeq k i z := by
        dsimp only [bSeq]; rw [backprojWeightedY_def]
        exact hcbp (wSeq k) hwk.isBoxAdmissible i
      filter_upwards [hcbp_b, (isBoxAdmissible_def _).mp hwk.isBoxAdmissible i] with z hbz hbox
      have hden_pos : 0 < wSeq k i z + ε := by linarith [hbox.1]
      have hden_le : wSeq k i z + ε ≤ 1 + ε := by linarith [hbox.2]
      calc cbp / (1 + ε) * (wSeq (k + 1) i z - wSeq k i z) ^ 2
          ≤ bSeq k i z / (wSeq k i z + ε) * (wSeq (k + 1) i z - wSeq k i z) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div₀ (hcbp_pos.le.trans hbz) hbz hden_pos hden_le) (sq_nonneg _)
        _ = bSeq k i z * (wSeq (k + 1) i z - wSeq k i z) ^ 2 / (wSeq k i z + ε) := by ring
    have hsum_le : cbp / (1 + ε) * ‖wSeq (k + 1) i - wSeq k i‖ ^ 2 ≤
        descentTermA (bSeq k) ε (wSeq k) (wSeq (k + 1)) := by
      rw [descentTermA_def]
      refine hterm_le.trans (Finset.single_le_sum (f := fun j : Fin Nmat ↦
        ∫ z, bSeq k j z * (wSeq (k + 1) j z - wSeq k j z) ^ 2 / (wSeq k j z + ε)
          ∂domainMeasure Ω) (fun j _ ↦ integral_nonneg_of_ae ?_) (Finset.mem_univ i))
      have hcbp_j : ∀ᵐ z ∂domainMeasure Ω, cbp ≤ bSeq k j z := by
        dsimp only [bSeq]; rw [backprojWeightedY_def]
        exact hcbp (wSeq k) hwk.isBoxAdmissible j
      filter_upwards [hcbp_j, (isBoxAdmissible_def _).mp hwk.isBoxAdmissible j] with z hbz hbox
      exact div_nonneg (mul_nonneg (hcbp_pos.le.trans hbz) (sq_nonneg _)) (by linarith [hbox.1])
    calc ‖wSeq (k + 1) i - wSeq k i‖ ^ 2
        = ((1 + ε) / cbp) * (cbp / (1 + ε) * ‖wSeq (k + 1) i - wSeq k i‖ ^ 2) := by
          field_simp [hcbp_pos.ne', (by linarith : (0 : ℝ) < 1 + ε).ne']
      _ ≤ ((1 + ε) / cbp) * descentTermA (bSeq k) ε (wSeq k) (wSeq (k + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_tend

/-- **Theorem 3.8 (Steps 2–3, , limit-point criticality)**: under the
hypotheses of Theorem 3.8, every limit point `(yLim, wLim)` of a subsequence of
`dampedEMIterates` in `L^1([E_min, E_max] × Σ) × (L^1(Ω))^{N_mat}` (hence in particular any
limit point in `L^1 × (L^q(Ω))^{N_mat}` for any `1 ≤ q ≤ ∞`) is simplex-admissible, belongs to
`(BV(Ω))^{N_mat}`, and satisfies `IsCriticalPointVariationalEnergy` after lifting `wLim` to
`(L^2(Ω))^{N_mat}`. -/
theorem dampedEM_limit_isCritical {Emin Emax : ℝ} {I₀ : ℝ → ℝ}
    {g : Fin Nmat → ℝ → ℝ}
    (hI₀_meas : Measurable I₀) (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
    (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)
    {σ α β ε η ω_lo ω_hi : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hη0 : 0 < η)
    (hω_lo : 0 < ω_lo)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (hω_bounds : ∀ k, ω_lo ≤ ω (k + 1) ∧ ω (k + 1) ≤ ω_hi)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {w₀ : MaterialDistributionLp Ω 2 Nmat}
    (hw₀_adm : IsSimplexAdmissible w₀)
    (hw₀_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w₀ i))
    (hcurv : ∀ k : ℕ,
      let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
        hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
        (wSeq k)
      curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) (wSeq k) (wSeq (k + 1)) ≤
        ((1 - η) / ω (k + 1)) * descentTermA b ε (wSeq k) (wSeq (k + 1)))
    {ρ : ℕ → ℕ} (hρ_mono : StrictMono ρ)
    {yLim : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)}
    {wLim : MaterialDistributionLp Ω 1 Nmat}
    (hy_tend : Tendsto (fun m ↦ dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
      hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀ (ρ m)) atTop (𝓝 yLim))
    (hw_tend : Tendsto (fun m ↦ matLpToL1 hΩb 2 (dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas
      hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      (ρ m))) atTop (𝓝 wLim)) :
    let hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E :=
      hI₀_lb.mono fun _ h ↦ hcI.le.trans h
    ∃ (hwLim_adm : IsSimplexAdmissible wLim),
      (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wLim i)) ∧
      IsCriticalPointVariationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
        hg_nonneg hg_bdd hσ α β f hf_bdd yLim
        (boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible) := by
  have := isFiniteMeasure_domainMeasure hΩb
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  let ySeq := dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀
  let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
  have hwk_adm : ∀ k, IsSimplexAdmissible (wSeq k) :=
    dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
      hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm
  have hwkL1_adm : ∀ k, IsSimplexAdmissible (matLpToL1 hΩb 2 (wSeq k)) := fun k ↦
    (isSimplexAdmissible_matLpToL1_iff hΩb 2 (wSeq k)).mpr (hwk_adm k)
  have hwLim_adm : IsSimplexAdmissible wLim :=
    isSimplexAdmissible_of_tendsto_L1 hw_tend fun m ↦ hwkL1_adm (ρ m)
  let wLim2 : MaterialDistributionLp Ω 2 Nmat := boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible
  have hwLim2_adm : IsSimplexAdmissible wLim2 :=
    (isSimplexAdmissible_boxAdmissibleToLp_iff hΩb 2 hwLim_adm.isBoxAdmissible).mpr hwLim_adm
  have hρ_tend_L2 : Tendsto (fun m ↦ wSeq (ρ m)) atTop (𝓝 wLim2) := by
    have ht := tendsto_Lq_of_tendsto_L1_of_isBoxAdmissible hΩb 2 (by norm_num)
      (fun m ↦ (hwkL1_adm (ρ m)).isBoxAdmissible) hwLim_adm.isBoxAdmissible hw_tend
    refine ht.congr fun m ↦ ?_
    exact boxAdmissibleToLp_matLpToL1_eq hΩb 2 (wSeq (ρ m)) (hwkL1_adm (ρ m)).isBoxAdmissible
  have hdiff_L2 : ∀ i : Fin Nmat, Tendsto (fun k : ℕ ↦ wSeq (k + 1) i - wSeq k i) atTop (𝓝 0) :=
    tendsto_wSeq_diff_L2_zero hΩb hdisj hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω (fun k ↦ (hω_bounds k).2) y₀ hw₀_adm hw₀_bv
      hcurv
  let σ_shift : ℕ → ℕ := fun m ↦ ρ (m + 1) - 1
  have hσ_succ (m : ℕ) : σ_shift m + 1 = ρ (m + 1) := by
    have hpos : 0 < ρ (m + 1) := lt_of_le_of_lt (Nat.zero_le _) (hρ_mono (Nat.zero_lt_succ m))
    exact Nat.sub_add_cancel hpos
  have hσ_top : Tendsto σ_shift atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp (hρ_mono.tendsto_atTop) (N + 1)
    refine ⟨M, fun m hm ↦ ?_⟩
    have hm1 := hM (m + 1) (by omega)
    dsimp only [σ_shift]; omega
  have hdiff_sub : Tendsto (fun m ↦ wSeq (ρ (m + 1)) - wSeq (σ_shift m)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    simp only [Pi.sub_apply, Pi.zero_apply, ← hσ_succ]
    exact (hdiff_L2 i).comp hσ_top
  have hpred_L2 : Tendsto (fun m ↦ wSeq (σ_shift m)) atTop (𝓝 wLim2) := by
    have h1 : Tendsto (fun m ↦ wSeq (ρ (m + 1))) atTop (𝓝 wLim2) :=
      hρ_tend_L2.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_sub_cancel, sub_zero] using h1.sub hdiff_sub
  have hy_opt_tend : Tendsto (fun m ↦ ySeq (ρ (m + 1))) atTop
      (𝓝 (optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas hg_nonneg
        hσ f wLim2)) := by
    have hcon := tendsto_optimalPhotonCount_L1 hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
      hg_meas hg_nonneg hg_bdd hσ f (fun m ↦ (hwk_adm (σ_shift m)).isNonnegMaterial)
      hwLim2_adm.isNonnegMaterial hpred_L2
    refine hcon.congr fun m ↦ ?_
    rw [← hσ_succ m]
    dsimp only [ySeq, wSeq]
    rw [dampedEMYSeq_succ]
  have hy_eq : yLim = optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
      hg_nonneg hσ f wLim2 :=
    tendsto_nhds_unique (hy_tend.comp (tendsto_add_atTop_nat 1)) hy_opt_tend
  -- Construct the limit subgradient `pLim` via `\eqref{eqn:ocRearranged}` and prove `pSeq → pLim`.
  let pSeq : ℕ → MaterialDistributionLp Ω 2 Nmat := fun m ↦
    emStepSubgrad hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε (hω (σ_shift m + 1)) (wSeq (σ_shift m))
  let domOne : Lp ℝ 2 (domainMeasure Ω) :=
    (MeasureTheory.memLp_const (μ := domainMeasure Ω) (p := 2) (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let pLim : MaterialDistributionLp Ω 2 Nmat := fun i ↦
    (1 / α) •
        (divXRayDual hΩb hdisj 2
            (weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
              hg_nonneg hg_bdd 2 wLim2 i) -
          divXRayDual hΩb hdisj 2
            (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
              hg_nonneg hg_bdd hσ f hf_bdd 2 wLim2 i)) +
      (β / α) • (wLim2 i - (Nmat : ℝ)⁻¹ • domOne)
  have hp_subgrad (m : ℕ) : IsSubgradientR1L2 hΩb (wSeq (ρ (m + 1))) (pSeq m) := by
    rw [← hσ_succ m]
    dsimp only [wSeq, pSeq]
    rw [dampedEMWSeq_succ]
    exact isSubgradientR1L2_emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
      hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε (hω (σ_shift m + 1)) _
  obtain ⟨Cbp, hCbp_nn, hCbp⟩ := exists_upper_bound_backprojWeightedY hΩb hdisj Emin Emax I₀
    hI₀_meas hI₀_nn hI₀_int g hg_meas hg_nonneg hg_bdd hσ f hf_bdd
  have hp_tend : Tendsto pSeq atTop (𝓝 pLim) := by
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let Ik (m : ℕ) := weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
      hI₀_int hg_meas hg_nonneg hg_bdd 2 (wSeq (σ_shift m)) i
    let Yk (m : ℕ) := weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
      hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd 2 (wSeq (σ_shift m)) i
    let Ilim := weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
      hg_meas hg_nonneg hg_bdd 2 wLim2 i
    let Ylim := weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
      hg_meas hg_nonneg hg_bdd hσ f hf_bdd 2 wLim2 i
    let Ak (m : ℕ) := divXRayDual hΩb hdisj 2 (Ik m)
    let Bk (m : ℕ) := divXRayDual hΩb hdisj 2 (Yk m)
    let Alim := divXRayDual hΩb hdisj 2 Ilim
    let Blim := divXRayDual hΩb hdisj 2 Ylim
    let K : ℝ := Cbp / (α * ω_lo * ε)
    have hK_nn : 0 ≤ K := by positivity
    have hI_tend : Tendsto Ik atTop (𝓝 Ilim) :=
      tendsto_weightedExpectedIntensityLp_Lq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
        hg_meas hg_nonneg hg_bdd (fun m ↦ (hwk_adm (σ_shift m)).isNonnegMaterial)
        hwLim2_adm.isNonnegMaterial hpred_L2 i
    have hY_tend : Tendsto Yk atTop (𝓝 Ylim) :=
      tendsto_weightedOptimalPhotonCountLp_Lq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
        hg_meas hg_nonneg hg_bdd hσ f hf_bdd (by norm_num)
        (fun m ↦ (hwk_adm (σ_shift m)).isNonnegMaterial) hwLim2_adm.isNonnegMaterial hpred_L2 i
    have hA_tend : Tendsto (fun m ↦ ‖Ak m - Alim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (((divXRayDual hΩb hdisj 2).continuous.tendsto Ilim).comp hI_tend)
    have hB_tend : Tendsto (fun m ↦ ‖Bk m - Blim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (((divXRayDual hΩb hdisj 2).continuous.tendsto Ylim).comp hY_tend)
    have hd_tend : Tendsto (fun m ↦ ‖wSeq (σ_shift m + 1) i - wSeq (σ_shift m) i‖) atTop (𝓝 0) := by
      have hc : Tendsto (fun m ↦ wSeq (σ_shift m + 1) i - wSeq (σ_shift m) i) atTop (𝓝 0) :=
        (hdiff_L2 i).comp hσ_top
      simpa only [norm_zero] using hc.norm
    have hw_pred_i : Tendsto (fun m ↦ ‖wSeq (σ_shift m) i - wLim2 i‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((tendsto_pi_nhds.mp hpred_L2) i)
    have hrhs_tend : Tendsto (fun m ↦
        ‖K • (wSeq (σ_shift m + 1) i - wSeq (σ_shift m) i)‖ +
          ‖(1 / α) • (Ak m - Alim)‖ + ‖(1 / α) • (Bk m - Blim)‖ +
          ‖(β / α) • (wSeq (σ_shift m) i - wLim2 i)‖) atTop (𝓝 0) := by
      simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK_nn,
        abs_of_pos (one_div_pos.mpr hα), abs_of_nonneg (div_nonneg hβ hα.le)]
      simpa only [mul_zero, add_zero] using
        (((hd_tend.const_mul K).add (hA_tend.const_mul (1 / α))).add
          (hB_tend.const_mul (1 / α))).add (hw_pred_i.const_mul (β / α))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    refine norm_le_sum_four_of_ae_abs_le _ _ _ _ _ ?_
    have hc1 : (domOne : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
        fun _ ↦ (1 : ℝ) :=
      MemLp.coeFn_toLp (MeasureTheory.memLp_const (μ := domainMeasure Ω) (p := 2) (1 : ℝ))
    have hA_ae : (Ak m : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
        backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
          hg_bdd (wSeq (σ_shift m)) i := by
      rw [backprojWeightedI_def]
      exact divXRayDual_congr_exp hΩb hdisj <|
        (coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd 2 (hwk_adm (σ_shift m)).isNonnegMaterial i).trans
        (coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd ⊤ (hwk_adm (σ_shift m)).isNonnegMaterial i).symm
    have hB_ae : (Bk m : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
        backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
          hg_bdd hσ f hf_bdd (wSeq (σ_shift m)) i := by
      rw [backprojWeightedY_def]
      exact divXRayDual_congr_exp hΩb hdisj <|
        (coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd 2
          (hwk_adm (σ_shift m)).isNonnegMaterial i).trans
        (coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd ⊤
          (hwk_adm (σ_shift m)).isNonnegMaterial i).symm
    have hB_bd : ∀ᵐ z ∂domainMeasure Ω, 0 ≤ Bk m z ∧ Bk m z ≤ Cbp := by
      filter_upwards [hB_ae, hCbp (wSeq (σ_shift m)) (hwk_adm (σ_shift m)).isNonnegMaterial i]
        with z hz hbd
      rw [hz, backprojWeightedY_def]; exact hbd
    filter_upwards [coeFn_emStepSubgrad_rearranged hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int
        hg_meas hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε
        (hω (σ_shift m + 1)) (hwk_adm (σ_shift m)).isBoxAdmissible i,
      Lp.coeFn_sub (pSeq m i) (pLim i),
      Lp.coeFn_add ((1 / α) • (Alim - Blim))
        ((β / α) • (wLim2 i - (Nmat : ℝ)⁻¹ • domOne)),
      Lp.coeFn_smul (1 / α) (Alim - Blim), Lp.coeFn_sub Alim Blim,
      Lp.coeFn_smul (β / α) (wLim2 i - (Nmat : ℝ)⁻¹ • domOne),
      Lp.coeFn_sub (wLim2 i) ((Nmat : ℝ)⁻¹ • domOne),
      Lp.coeFn_smul ((Nmat : ℝ)⁻¹) domOne, hc1,
      Lp.coeFn_smul K (wSeq (σ_shift m + 1) i - wSeq (σ_shift m) i),
      Lp.coeFn_sub (wSeq (σ_shift m + 1) i) (wSeq (σ_shift m) i),
      Lp.coeFn_smul (1 / α) (Ak m - Alim), Lp.coeFn_sub (Ak m) Alim,
      Lp.coeFn_smul (1 / α) (Bk m - Blim), Lp.coeFn_sub (Bk m) Blim,
      Lp.coeFn_smul (β / α) (wSeq (σ_shift m) i - wLim2 i),
      Lp.coeFn_sub (wSeq (σ_shift m) i) (wLim2 i),
      hA_ae, hB_ae, hB_bd, (isBoxAdmissible_def _).mp (hwk_adm (σ_shift m)).isBoxAdmissible i]
      with z hre hp_sub hp_lim hsm1 hAB_lim hsm2 hw_lim hsmN hc1_z hsK hdw hsA hdA hsB hdB
        hs_w hd_w hAz hBz ⟨hB0, hBC⟩ hbox
    have hpLim_z :
        pLim i z = (1 / α) * (Alim z - Blim z) + (β / α) * (wLim2 i z - (Nmat : ℝ)⁻¹) := by
      change ((1 / α) • (Alim - Blim) +
        (β / α) • (wLim2 i - (Nmat : ℝ)⁻¹ • domOne)) z = _
      rw [hp_lim, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hAB_lim, Pi.sub_apply, hsm2,
        Pi.smul_apply, smul_eq_mul, hw_lim, Pi.sub_apply, hsmN, Pi.smul_apply, smul_eq_mul, hc1_z,
        mul_one]
    have hre_z : pSeq m i z = -(Bk m z * (wSeq (σ_shift m + 1) i z - wSeq (σ_shift m) i z) /
        (α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε))) +
        (1 / α) * (Ak m z - Bk m z) + (β / α) * (wSeq (σ_shift m) i z - (Nmat : ℝ)⁻¹) := by
      dsimp only [pSeq] at hre ⊢
      rw [hre, hAz, hBz]
      dsimp only [wSeq]
      rw [dampedEMWSeq_succ]
    have hdiff_eq : (pSeq m i - pLim i) z =
        -(Bk m z * (wSeq (σ_shift m + 1) i z - wSeq (σ_shift m) i z) /
          (α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε))) +
          (1 / α) * (Ak m z - Alim z) - (1 / α) * (Bk m z - Blim z) +
          (β / α) * (wSeq (σ_shift m) i z - wLim2 i z) := by
      rw [hp_sub, Pi.sub_apply, hre_z, hpLim_z]; ring
    have hden_ge : α * ω_lo * ε ≤ α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hω_bounds (σ_shift m)).1 hα.le)
        (by linarith [hbox.1]) hε.le (mul_nonneg hα.le (hω (σ_shift m + 1)).le)
    have hden_pos : 0 < α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε) :=
      lt_of_lt_of_le (by positivity) hden_ge
    have hterm1 : |-(Bk m z * (wSeq (σ_shift m + 1) i z - wSeq (σ_shift m) i z) /
        (α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε)))| ≤
        |(K • (wSeq (σ_shift m + 1) i - wSeq (σ_shift m) i)) z| := by
      rw [abs_neg, abs_div, abs_mul, abs_of_nonneg hB0, abs_of_pos hden_pos, hsK, Pi.smul_apply,
        smul_eq_mul, hdw, Pi.sub_apply, abs_mul, abs_of_nonneg hK_nn]
      rw [show Bk m z * |wSeq (σ_shift m + 1) i z - wSeq (σ_shift m) i z| /
          (α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε)) =
        (Bk m z / (α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε))) *
          |wSeq (σ_shift m + 1) i z - wSeq (σ_shift m) i z| by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ hCbp_nn hBC (by positivity) hden_ge) (abs_nonneg _)
    have hterm2 : |(1 / α) * (Ak m z - Alim z)| = |((1 / α) • (Ak m - Alim)) z| := by
      rw [hsA, Pi.smul_apply, smul_eq_mul, hdA, Pi.sub_apply]
    have hterm3 : |(1 / α) * (Bk m z - Blim z)| = |((1 / α) • (Bk m - Blim)) z| := by
      rw [hsB, Pi.smul_apply, smul_eq_mul, hdB, Pi.sub_apply]
    have hterm4 : |(β / α) * (wSeq (σ_shift m) i z - wLim2 i z)| =
        |((β / α) • (wSeq (σ_shift m) i - wLim2 i)) z| := by
      rw [hs_w, Pi.smul_apply, smul_eq_mul, hd_w, Pi.sub_apply]
    calc |(pSeq m i - pLim i) z|
        ≤ |-(Bk m z * (wSeq (σ_shift m + 1) i z - wSeq (σ_shift m) i z) /
            (α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε))) +
            (1 / α) * (Ak m z - Alim z) - (1 / α) * (Bk m z - Blim z)| +
            |(β / α) * (wSeq (σ_shift m) i z - wLim2 i z)| := by
          rw [hdiff_eq]; exact abs_add_le _ _
      _ ≤ |-(Bk m z * (wSeq (σ_shift m + 1) i z - wSeq (σ_shift m) i z) /
            (α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε))) +
            (1 / α) * (Ak m z - Alim z)| + |(1 / α) * (Bk m z - Blim z)| +
            |(β / α) * (wSeq (σ_shift m) i z - wLim2 i z)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (|-(Bk m z * (wSeq (σ_shift m + 1) i z - wSeq (σ_shift m) i z) /
            (α * ω (σ_shift m + 1) * (wSeq (σ_shift m) i z + ε)))| +
            |(1 / α) * (Ak m z - Alim z)|) + |(1 / α) * (Bk m z - Blim z)| +
            |(β / α) * (wSeq (σ_shift m) i z - wLim2 i z)| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ |(K • (wSeq (σ_shift m + 1) i - wSeq (σ_shift m) i)) z| +
            |((1 / α) • (Ak m - Alim)) z| + |((1 / α) • (Bk m - Blim)) z| +
            |((β / α) • (wSeq (σ_shift m) i - wLim2 i)) z| := by
          rw [hterm2, hterm3, hterm4]; linarith [hterm1]
  have hpLim_subgrad : IsSubgradientR1L2 hΩb wLim2 pLim :=
    isSubgradientR1L2_of_tendsto_L2 hΩb
      (hρ_tend_L2.comp (tendsto_add_atTop_nat 1)) hp_tend hp_subgrad
  have hwLim_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wLim i) := fun i ↦ by
    have hw2_bv :=
      ((regR1L2_lt_top_iff hΩb wLim2).mp ((isSubgradientR1L2_iff hΩb).mp hpLim_subgrad).1).2 i
    have hae := coeFn_boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible i
    rw [TauCeti.memBV_iff, TauCeti.totalVariationOn_congr_ae hae] at hw2_bv
    exact TauCeti.memBV_iff.mpr ⟨L1.integrable_coeFn (wLim i), hw2_bv.2⟩
  refine ⟨hwLim_adm, hwLim_bv, hy_eq, pLim, hpLim_subgrad, fun i ↦ ?_⟩
  have hA_lim_ae :
      (divXRayDual hΩb hdisj 2
          (weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
            hg_nonneg hg_bdd 2 wLim2 i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
        backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
          hg_bdd wLim2 i := by
    rw [backprojWeightedI_def]
    exact divXRayDual_congr_exp hΩb hdisj <|
      (coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
        hI₀_int hg_meas hg_nonneg hg_bdd 2 hwLim2_adm.isNonnegMaterial i).trans
      (coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
        hI₀_int hg_meas hg_nonneg hg_bdd ⊤ hwLim2_adm.isNonnegMaterial i).symm
  have hB_lim_ae :
      (divXRayDual hΩb hdisj 2
          (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
            hg_nonneg hg_bdd hσ f hf_bdd 2 wLim2 i) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
        backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
          hg_bdd hσ f hf_bdd wLim2 i := by
    rw [backprojWeightedY_def]
    exact divXRayDual_congr_exp hΩb hdisj <|
      (coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
        hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd 2 hwLim2_adm.isNonnegMaterial i).trans
      (coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
        hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd ⊤ hwLim2_adm.isNonnegMaterial i).symm
  let Alim (i : Fin Nmat) := divXRayDual hΩb hdisj 2
    (weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
      hg_nonneg hg_bdd 2 wLim2 i)
  let Blim (i : Fin Nmat) := divXRayDual hΩb hdisj 2
    (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
      hg_nonneg hg_bdd hσ f hf_bdd 2 wLim2 i)
  have hc1 : (domOne : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω] fun _ ↦ (1 : ℝ) :=
    MemLp.coeFn_toLp (MeasureTheory.memLp_const (μ := domainMeasure Ω) (p := 2) (1 : ℝ))
  filter_upwards [
    Lp.coeFn_add ((1 / α) • (Alim i - Blim i)) ((β / α) • (wLim2 i - (Nmat : ℝ)⁻¹ • domOne)),
    Lp.coeFn_smul (1 / α) (Alim i - Blim i), Lp.coeFn_sub (Alim i) (Blim i),
    Lp.coeFn_smul (β / α) (wLim2 i - (Nmat : ℝ)⁻¹ • domOne),
    Lp.coeFn_sub (wLim2 i) ((Nmat : ℝ)⁻¹ • domOne),
    Lp.coeFn_smul ((Nmat : ℝ)⁻¹) domOne, hc1,
    hA_lim_ae, hB_lim_ae] with z hpadd hsm1 hAB hsm2 hwsub hsmN hc1_z hAz hBz
  have hp_z : pLim i z =
      (1 / α) * (backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
          hg_nonneg hg_bdd wLim2 i z -
        backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
          hg_bdd hσ f hf_bdd wLim2 i z) +
      (β / α) * (wLim2 i z - (Nmat : ℝ)⁻¹) := by
    change ((1 / α) • (Alim i - Blim i) + (β / α) • (wLim2 i - (Nmat : ℝ)⁻¹ • domOne)) z = _
    rw [hpadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hAB, Pi.sub_apply, hAz, hBz,
      hsm2, Pi.smul_apply, smul_eq_mul, hwsub, Pi.sub_apply, hsmN, Pi.smul_apply, smul_eq_mul,
      hc1_z, mul_one]
  rw [hp_z]; field_simp [hα.ne']; ring

/-- **Theorem 3.8 (, full statement)**: under boundedness and uniform
positivity assumptions, for any sequence `{y^k, w^k}` generated by Algorithm 1 with damping
parameters bounded in `[ω_lo, ω_hi]` (`ω_lo > 0`) satisfying Proposition 3.3's curvature condition:
1. every subsequence contains a further subsequence converging strongly in
   $L^1([E_{\min}, E_{\max}] \times \Sigma) \times (L^q(\Omega))^{N_{\mathrm{mat}}}$
   simultaneously for **every** finite $1 \le q < \infty$ to a critical point of $F$;
2. **every** limit point of the sequence (in $L^1 \times (L^q)^{N_{\mathrm{mat}}}$ for any
   $1 \le q < \infty$) is simplex-admissible, lies in $(\mathrm{BV}(\Omega))^{N_{\mathrm{mat}}}$,
   and satisfies `IsCriticalPointVariationalEnergy`. -/
theorem dampedEM_subseq_converges_and_critical {Emin Emax : ℝ} {I₀ : ℝ → ℝ}
    {g : Fin Nmat → ℝ → ℝ}
    (hI₀_meas : Measurable I₀) (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
    (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)
    {σ α β ε η ω_lo ω_hi : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hη0 : 0 < η)
    (hω_lo : 0 < ω_lo)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (hω_bounds : ∀ k, ω_lo ≤ ω (k + 1) ∧ ω (k + 1) ≤ ω_hi)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {w₀ : MaterialDistributionLp Ω 2 Nmat}
    (hw₀_adm : IsSimplexAdmissible w₀)
    (hw₀_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w₀ i))
    (hcurv : ∀ k : ℕ,
      let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
        hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
        (wSeq k)
      curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) (wSeq k) (wSeq (k + 1)) ≤
        ((1 - η) / ω (k + 1)) * descentTermA b ε (wSeq k) (wSeq (k + 1))) :
    let hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E :=
      hI₀_lb.mono fun _ h ↦ hcI.le.trans h
    let ySeq := dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀
    let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
    have hwk_box : ∀ k, IsBoxAdmissible (matLpToL1 hΩb 2 (wSeq k)) := fun k ↦
      ((isSimplexAdmissible_matLpToL1_iff hΩb 2 (wSeq k)).mpr
        (dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
          hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm k)
        ).isBoxAdmissible
    (∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (θ : ℕ → ℕ) (yLim : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
        (wLim : MaterialDistributionLp Ω 1 Nmat) (hwLim_adm : IsSimplexAdmissible wLim),
        StrictMono θ ∧
        (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wLim i)) ∧
        Tendsto (fun m ↦ ySeq (ψ (θ m))) atTop (𝓝 yLim) ∧
        Tendsto (fun m ↦ matLpToL1 hΩb 2 (wSeq (ψ (θ m)))) atTop (𝓝 wLim) ∧
        (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ⊤ →
          Tendsto (fun m ↦ boxAdmissibleToLp hΩb q (hwk_box (ψ (θ m)))) atTop
            (𝓝 (boxAdmissibleToLp hΩb q hwLim_adm.isBoxAdmissible))) ∧
        IsCriticalPointVariationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
          hg_nonneg hg_bdd hσ α β f hf_bdd yLim
          (boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible)) ∧
    (∀ (ρ : ℕ → ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)], StrictMono ρ →
      ∀ (yLim : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
        (wLim_q : MaterialDistributionLp Ω q Nmat),
        Tendsto (fun m ↦ ySeq (ρ m)) atTop (𝓝 yLim) →
        Tendsto (fun m ↦ boxAdmissibleToLp hΩb q (hwk_box (ρ m))) atTop (𝓝 wLim_q) →
        ∃ (hwLim_adm : IsSimplexAdmissible (matLpToL1 hΩb q wLim_q)),
          (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wLim_q i)) ∧
          IsCriticalPointVariationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g
            hg_meas hg_nonneg hg_bdd hσ α β f hf_bdd yLim
            (boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible)) := by
  have := isFiniteMeasure_domainMeasure hΩb
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  let ySeq := dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀
  let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
  have hwk_adm : ∀ k, IsSimplexAdmissible (wSeq k) :=
    dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
      hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm
  have hwk_box : ∀ k, IsBoxAdmissible (matLpToL1 hΩb 2 (wSeq k)) := fun k ↦
    ((isSimplexAdmissible_matLpToL1_iff hΩb 2 (wSeq k)).mpr (hwk_adm k)).isBoxAdmissible
  obtain ⟨hstep, _⟩ := monotone_descent_iterates hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
    hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω y₀ hw₀_adm hw₀_bv
    hcurv
  -- Uniform total variation bound for all `k : ℕ`.
  have hr1_0 : regR1 (matLpToL1 hΩb 2 w₀) < ⊤ :=
    (regR1_lt_top_iff _).mpr ⟨(isSimplexAdmissible_matLpToL1_iff hΩb 2 w₀).mpr hw₀_adm,
      fun i ↦ (memBV_matLpToL1_iff hΩb w₀ i).mpr (hw₀_bv i)⟩
  let F1 : ℝ := (variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq 1)
    (matLpToL1 hΩb 2 (wSeq 1))).toReal
  let L : ℝ := -(β / 2) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ
  let B_tv : ℝ := max (regR1 (matLpToL1 hΩb 2 w₀)).toReal ((F1 - L) / α)
  let M_tv : ℝ≥0 := Real.toNNReal B_tv
  have htv_bound (k : ℕ) (i : Fin Nmat) :
      TauCeti.totalVariationOn volume Ω (matLpToL1 hΩb 2 (wSeq k) i) ≤ M_tv := by
    cases k with
    | zero =>
      have hbv0 := ((regR1_lt_top_iff _).mp hr1_0).2 i
      have hsingle : (TauCeti.totalVariationOn volume Ω (matLpToL1 hΩb 2 w₀ i)).toReal ≤ B_tv := by
        calc (TauCeti.totalVariationOn volume Ω (matLpToL1 hΩb 2 w₀ i)).toReal
            ≤ ∑ j : Fin Nmat, (TauCeti.totalVariationOn volume Ω (matLpToL1 hΩb 2 w₀ j)).toReal :=
              Finset.single_le_sum (f := fun j : Fin Nmat ↦
                (TauCeti.totalVariationOn volume Ω (matLpToL1 hΩb 2 w₀ j)).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)
          _ = (regR1 (matLpToL1 hΩb 2 w₀)).toReal := (toReal_regR1_eq hr1_0.ne).symm
          _ ≤ B_tv := le_max_left _ _
      dsimp only [wSeq]
      rw [dampedEMWSeq_zero, ← ENNReal.ofReal_toReal hbv0.totalVariationOn_lt_top.ne,
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hsingle.trans (Real.le_coe_toNNReal B_tv))
    | succ k' =>
      have hF_le : variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k' + 1))
          (matLpToL1 hΩb 2 (wSeq (k' + 1))) ≤
          variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq 1)
            (matLpToL1 hΩb 2 (wSeq 1)) := by
        have hanti := (monotone_descent_iterates hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
          hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω y₀ hw₀_adm
          hw₀_bv hcurv).2
        exact hanti (Nat.succ_le_succ (Nat.zero_le k'))
      have hFk_lt : variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k' + 1))
          (matLpToL1 hΩb 2 (wSeq (k' + 1))) < ⊤ := (hstep k').1
      have hwL1_adm := (isSimplexAdmissible_matLpToL1_iff hΩb 2 (wSeq (k' + 1))).mpr
        (hwk_adm (k' + 1))
      have hwL1_bv := ((variationalEnergy_lt_top_iff hΩb hdisj Emin Emax I₀ g σ hα β f _ _).mp
        hFk_lt).2.2
      have hr1_k : regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1))) < ⊤ :=
        (regR1_lt_top_iff _).mpr ⟨hwL1_adm, hwL1_bv⟩
      have hF1_lt : variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq 1)
          (matLpToL1 hΩb 2 (wSeq 1)) < ⊤ := (hstep 0).1
      have hr1_le : (regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1)))).toReal ≤ (F1 - L) / α := by
        have hL_le : L ≤ β * regR2 (matLpToL1 hΩb 2 (wSeq (k' + 1))) := by
          dsimp only [L]
          linarith [mul_le_mul_of_nonneg_left
            (regR2_bounds_of_isSimplexAdmissible hΩb hwL1_adm).1 hβ]
        have hstep_r : ((α * (regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1)))).toReal + L : ℝ) : EReal) ≤
            (F1 : EReal) := by
          have h1 : ((α * (regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1)))).toReal + L : ℝ) : EReal) ≤
              variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k' + 1))
                (matLpToL1 hΩb 2 (wSeq (k' + 1))) := by
            rw [variationalEnergy_def, regAlphaBeta_def]
            have hreg_le : ((α * (regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1)))).toReal + L : ℝ) :
                EReal) ≤ ((α : ℝ) : EReal) * regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1))) +
                  ((β * regR2 (matLpToL1 hΩb 2 (wSeq (k' + 1))) : ℝ) : EReal) := by
              have hreg_eq : ((α : ℝ) : EReal) * regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1))) =
                  ((α * (regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1)))).toReal : ℝ) : EReal) := by
                conv_lhs => rw [← EReal.coe_toReal hr1_k.ne (regR1_ne_bot _)]
                rw [← EReal.coe_mul]
              rw [hreg_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
              linarith
            simpa only [zero_add] using add_le_add (EReal.coe_ennreal_nonneg _) hreg_le
          have hF1_eq : (F1 : EReal) = variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq 1)
              (matLpToL1 hΩb 2 (wSeq 1)) :=
            EReal.coe_toReal hF1_lt.ne
              (variationalEnergy_ne_bot hΩb hdisj Emin Emax I₀ g σ hα.le β f _ _)
          exact h1.trans (hF_le.trans_eq hF1_eq.symm)
        rw [le_div_iff₀ hα]; linarith [EReal.coe_le_coe_iff.mp hstep_r]
      have hsingle : (TauCeti.totalVariationOn volume Ω
          (matLpToL1 hΩb 2 (wSeq (k' + 1)) i)).toReal ≤ B_tv := by
        calc (TauCeti.totalVariationOn volume Ω (matLpToL1 hΩb 2 (wSeq (k' + 1)) i)).toReal
            ≤ ∑ j : Fin Nmat, (TauCeti.totalVariationOn volume Ω
                (matLpToL1 hΩb 2 (wSeq (k' + 1)) j)).toReal :=
              Finset.single_le_sum (f := fun j : Fin Nmat ↦
                (TauCeti.totalVariationOn volume Ω (matLpToL1 hΩb 2 (wSeq (k' + 1)) j)).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)
          _ = (regR1 (matLpToL1 hΩb 2 (wSeq (k' + 1)))).toReal := (toReal_regR1_eq hr1_k.ne).symm
          _ ≤ (F1 - L) / α := hr1_le
          _ ≤ B_tv := le_max_right _ _
      rw [← ENNReal.ofReal_toReal (hwL1_bv i).totalVariationOn_lt_top.ne,
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hsingle.trans (Real.le_coe_toNNReal B_tv))
  constructor
  · intro ψ hψ
    obtain ⟨wLim, hwLim_box, θ₀, hwLim_bv_orig, _, hθ₀_mono, hL1_tend, hLq_tend⟩ :=
      exists_subseq_tendsto_Lq_of_boxAdmissible_totalVariationOn_le hΩb
        (fun m ↦ hwk_box (ψ (m + 1))) (fun m i ↦ htv_bound (ψ (m + 1)) i)
    let θ : ℕ → ℕ := fun m ↦ θ₀ m + 1
    have hθ_mono : StrictMono θ := fun a b hab ↦ Nat.succ_lt_succ (hθ₀_mono hab)
    let ρ : ℕ → ℕ := ψ ∘ θ
    have hρ_mono : StrictMono ρ := hψ.comp hθ_mono
    have hw_L1 : Tendsto (fun m ↦ matLpToL1 hΩb 2 (wSeq (ρ m))) atTop (𝓝 wLim) := hL1_tend
    have hwLim_adm : IsSimplexAdmissible wLim :=
      isSimplexAdmissible_of_tendsto_L1 hw_L1 fun m ↦
        (isSimplexAdmissible_matLpToL1_iff hΩb 2 (wSeq (ρ m))).mpr (hwk_adm (ρ m))
    let wLim2 : MaterialDistributionLp Ω 2 Nmat :=
      boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible
    have hwLim2_adm : IsSimplexAdmissible wLim2 :=
      (isSimplexAdmissible_boxAdmissibleToLp_iff hΩb 2 hwLim_adm.isBoxAdmissible).mpr hwLim_adm
    have hρ_L2 : Tendsto (fun m ↦ wSeq (ρ m)) atTop (𝓝 wLim2) := by
      have h2 := hLq_tend 2 (by norm_num)
      exact h2.congr fun m ↦ boxAdmissibleToLp_matLpToL1_eq hΩb 2 (wSeq (ρ m)) (hwk_box (ρ m))
    have hdiff_L2 : ∀ i : Fin Nmat, Tendsto (fun k : ℕ ↦ wSeq (k + 1) i - wSeq k i) atTop (𝓝 0) :=
      tendsto_wSeq_diff_L2_zero hΩb hdisj hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
        hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω (fun k ↦ (hω_bounds k).2) y₀ hw₀_adm
        hw₀_bv hcurv
    let σ_shift : ℕ → ℕ := fun m ↦ ρ m - 1
    have hσ_succ (m : ℕ) : σ_shift m + 1 = ρ m := by
      have hpos : 0 < ρ m := lt_of_le_of_lt (Nat.zero_le _) (hψ (Nat.zero_lt_succ (θ₀ m)))
      exact Nat.sub_add_cancel hpos
    have hσ_top : Tendsto σ_shift atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hρ_mono.tendsto_atTop (N + 1)
      refine ⟨M, fun m hm ↦ ?_⟩
      have h1 := hM m hm
      dsimp only [σ_shift]; omega
    have hdiff_sub : Tendsto (fun m ↦ wSeq (ρ m) - wSeq (σ_shift m)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i
      simp only [Pi.sub_apply, Pi.zero_apply, ← hσ_succ]
      exact (hdiff_L2 i).comp hσ_top
    have hpred_L2 : Tendsto (fun m ↦ wSeq (σ_shift m)) atTop (𝓝 wLim2) := by
      simpa only [sub_sub_cancel, sub_zero] using hρ_L2.sub hdiff_sub
    let yLim := optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
      hg_nonneg hσ f wLim2
    have hy_L1 : Tendsto (fun m ↦ ySeq (ρ m)) atTop (𝓝 yLim) := by
      have hcon := tendsto_optimalPhotonCount_L1 hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
        hg_meas hg_nonneg hg_bdd hσ f (fun m ↦ (hwk_adm (σ_shift m)).isNonnegMaterial)
        hwLim2_adm.isNonnegMaterial hpred_L2
      refine hcon.congr fun m ↦ ?_
      rw [← hσ_succ m]
      dsimp only [ySeq, wSeq]
      rw [dampedEMYSeq_succ]
    obtain ⟨_, _, hcrit⟩ := dampedEM_limit_isCritical hΩb hdisj hI₀_meas hI₀_int hg_meas
      hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 hω_lo f hf_bdd ω hω hω_bounds
      y₀ hw₀_adm hw₀_bv hcurv hρ_mono hy_L1 hw_L1
    exact ⟨θ, yLim, wLim, hwLim_adm, hθ_mono, hwLim_bv_orig, hy_L1, hw_L1, hLq_tend, hcrit⟩
  · intro ρ q _ hρ_mono yLim wLim_q hy_tend hwq_tend
    have hw_L1 : Tendsto (fun m ↦ matLpToL1 hΩb 2 (wSeq (ρ m))) atTop
        (𝓝 (matLpToL1 hΩb q wLim_q)) := by
      have ht := (continuous_matLpToL1 hΩb q (Nmat := Nmat)).continuousAt.tendsto.comp hwq_tend
      exact ht.congr fun m ↦ matLpToL1_boxAdmissibleToLp_eq hΩb q (hwk_box (ρ m))
    obtain ⟨hwLim_adm, hwLim_bv, hcrit⟩ := dampedEM_limit_isCritical hΩb hdisj hI₀_meas hI₀_int
      hg_meas hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 hω_lo f hf_bdd ω hω
      hω_bounds y₀ hw₀_adm hw₀_bv hcurv hρ_mono hy_tend hw_L1
    exact ⟨hwLim_adm, fun i ↦ (memBV_matLpToL1_iff hΩb wLim_q i).mp (hwLim_bv i), hcrit⟩

/-- **Theorem 3.8 with Lemma 3.4 & Remark 3.7 (constant uniform feasible damping)**: when $\Omega$
is nonempty and bounded, $I_0 \ge c_I > 0$ is integrable, $g_i \ge 0$ are essentially bounded and
linearly independent as Lebesgue functions on $[E_{\min}, E_{\max}]$, and $f \in L^\infty(\Sigma)$,
there exists a constant damping $\omega_* \in (0, 1)$ for which Algorithm 1 satisfies monotone
energy descent, summability/vanishing of $A_k^\varepsilon$, subsequential strong convergence in
$L^1 \times (L^q)^{N_{\mathrm{mat}}}$ ($1 \le q < \infty$), and criticality of every limit point.
-/
theorem dampedEM_constant_damping_converges
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {Emin Emax : ℝ} {I₀ : ℝ → ℝ}
    (hI₀_meas : Measurable I₀) (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
    {g : Fin Nmat → ℝ → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    (hg_indep : ∀ v : Fin Nmat → ℝ,
      (∀ᵐ E ∂energyMeasure Emin Emax, ∑ i : Fin Nmat, v i * g i E = 0) → v = 0)
    {σ α β ε η : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {w₀ : MaterialDistributionLp Ω 2 Nmat}
    (hw₀_adm : IsSimplexAdmissible w₀)
    (hw₀_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w₀ i)) :
    let hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E :=
      hI₀_lb.mono fun _ h ↦ hcI.le.trans h
    have hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax := by
      intro i
      obtain ⟨C, hC⟩ := hg_bdd i
      have hg_int : Integrable (g i) (energyMeasure Emin Emax) :=
        (integrable_const (max C 0)).mono' (hg_meas i).aestronglyMeasurable
          ((hg_nonneg i).mp (hC.mono fun _ hle h0 ↦ by
            rw [Real.norm_of_nonneg h0]; exact hle.trans (le_max_left _ _)))
      refine lt_of_le_of_ne (integral_nonneg_of_ae (hg_nonneg i)) fun hzero ↦ ?_
      have hzero_ae : g i =ᵐ[energyMeasure Emin Emax] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hg_nonneg i) hg_int).mp hzero.symm
      have hv0 := hg_indep (Pi.single i (1 : ℝ)) <| hzero_ae.mono fun E hE ↦ by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
        simp [hE]
      have h1 := congrFun hv0 i
      simp at h1
    (attenuationGramMatrix Emin Emax I₀ g).PosDef ∧
    ∃ (ωStar : ℝ) (hωStar0 : 0 < ωStar), ωStar < 1 ∧
      let ω : ℕ → ℝ := fun _ ↦ ωStar
      let hω : ∀ k, 0 < ω k := fun _ ↦ hωStar0
      let ySeq := dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
        hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀
      let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
        hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      have hwk_box : ∀ k, IsBoxAdmissible (matLpToL1 hΩb 2 (wSeq k)) := fun k ↦
        ((isSimplexAdmissible_matLpToL1_iff hΩb 2 (wSeq k)).mpr
          (dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
            hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm k)
          ).isBoxAdmissible
      Antitone (fun k : ℕ ↦
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq k) (matLpToL1 hΩb 2 (wSeq k))) ∧
      Tendsto (fun k : ℕ ↦
        descentTermA
          (backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
            hg_bdd hσ f hf_bdd (wSeq k))
          ε (wSeq k) (wSeq (k + 1))) atTop (𝓝 0) ∧
      (∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ (θ : ℕ → ℕ) (yLim : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
          (wLim : MaterialDistributionLp Ω 1 Nmat) (hwLim_adm : IsSimplexAdmissible wLim),
          StrictMono θ ∧
          (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wLim i)) ∧
          Tendsto (fun m ↦ ySeq (ψ (θ m))) atTop (𝓝 yLim) ∧
          Tendsto (fun m ↦ matLpToL1 hΩb 2 (wSeq (ψ (θ m)))) atTop (𝓝 wLim) ∧
          (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ⊤ →
            Tendsto (fun m ↦ boxAdmissibleToLp hΩb q (hwk_box (ψ (θ m)))) atTop
              (𝓝 (boxAdmissibleToLp hΩb q hwLim_adm.isBoxAdmissible))) ∧
          IsCriticalPointVariationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g
            hg_meas hg_nonneg hg_bdd hσ α β f hf_bdd yLim
            (boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible)) ∧
      (∀ (ρ : ℕ → ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)], StrictMono ρ →
        ∀ (yLim : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
          (wLim_q : MaterialDistributionLp Ω q Nmat),
          Tendsto (fun m ↦ ySeq (ρ m)) atTop (𝓝 yLim) →
          Tendsto (fun m ↦ boxAdmissibleToLp hΩb q (hwk_box (ρ m))) atTop (𝓝 wLim_q) →
          ∃ (hwLim_adm : IsSimplexAdmissible (matLpToL1 hΩb q wLim_q)),
            (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wLim_q i)) ∧
            IsCriticalPointVariationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g
              hg_meas hg_nonneg hg_bdd hσ α β f hf_bdd yLim
              (boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible)) := by
  intro hI₀_nn hg_int_pos
  have hI₀_pos : ∀ᵐ E ∂energyMeasure Emin Emax, 0 < I₀ E :=
    hI₀_lb.mono fun _ h ↦ hcI.trans_le h
  have hg_abs_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C := fun i ↦
    let ⟨C, hC⟩ := hg_bdd i
    ⟨C, (hg_nonneg i).mp (hC.mono fun _ hle h0 ↦ by rwa [abs_of_nonneg h0])⟩
  have hG : (attenuationGramMatrix Emin Emax I₀ g).PosDef :=
    posDef_attenuationGramMatrix Emin Emax hI₀_int hI₀_pos hg_meas hg_abs_bdd hg_indep
  obtain ⟨ωStar, hωStar0, hωStar1, hcurv_all⟩ := exists_uniform_feasible_damping hΩb hdisj hΩ
    Emin Emax I₀ hI₀_meas hI₀_int hcI hI₀_lb g hg_meas hg_nonneg hg_bdd hg_int_pos hσ f hf_bdd hG
    hε hη0 hη1
  let ω : ℕ → ℝ := fun _ ↦ ωStar
  have hω : ∀ k, 0 < ω k := fun _ ↦ hωStar0
  have hω_bounds : ∀ k, ωStar ≤ ω (k + 1) ∧ ω (k + 1) ≤ ωStar := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hcurv : ∀ k : ℕ,
      let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
        hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
        hg_bdd hσ f hf_bdd (wSeq k)
      curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) (wSeq k) (wSeq (k + 1)) ≤
        ((1 - η) / ω (k + 1)) * descentTermA b ε (wSeq k) (wSeq (k + 1)) := fun k ↦
    hcurv_all ωStar hωStar0 le_rfl _ _
      (dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
        hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm k).isBoxAdmissible
  refine ⟨hG, ωStar, hωStar0, hωStar1, ?_⟩
  have hmono := (monotone_descent_iterates hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
    hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω y₀ hw₀_adm hw₀_bv
    hcurv).2
  have htendA := tendsto_descentTermA_zero hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
    hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω
    (fun k ↦ (hω_bounds k).2) y₀ hw₀_adm hw₀_bv hcurv
  have hconv := dampedEM_subseq_converges_and_critical hΩb hdisj hI₀_meas hI₀_int hg_meas hg_nonneg
    hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 hωStar0 f hf_bdd ω hω hω_bounds y₀ hw₀_adm
    hw₀_bv hcurv
  exact ⟨hmono, htendA, hconv.1, hconv.2⟩

end Convergence

/-! ### 2. Concrete 2D Circular CT Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete 2D circular CT joint non-vacuity witness on the unit disk $\Omega = B(0, 1)$ with
source trajectory `circularSourceCurve2D 2`, energy window $[0, 1]$, two linearly independent
attenuation curves $g_0(E) = 1$ and $g_1(E) = \mathbf{1}_{[0, 1/2]}(E) +
2\mathbf{1}_{(1/2, 1]}(E)$, $I_0 \equiv 1$, $f \equiv 0$, $y_0 \equiv 0$, pure-material
initialization $\boldsymbol{w}_0 = \boldsymbol{e}_0$, $\sigma = \alpha = \beta = \varepsilon = 1$,
and $\eta = 1/2$: jointly inhabits `posDef_attenuationGramMatrix`,
`exists_uniform_feasible_damping`, `monotone_descent_iterates`, and
`dampedEM_subseq_converges_and_critical`. -/
theorem circularCT2D_joint_convergence_witness :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, isOpen_ball⟩
    let ξ : Set (EuclideanSpace ℝ (Fin 2)) := circularSourceCurve2D 2
    have _ : IsSmoothSourceCurve ξ := isSmoothSourceCurve_circularSourceCurve2D (by norm_num)
    have _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
    let hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
    let hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      disjoint_circularSourceCurve2D_ball zero_lt_one (by norm_num)
    let I₀ : ℝ → ℝ := fun _ ↦ 1
    let g : Fin 2 → ℝ → ℝ := fun i E ↦ if i.val = 0 then 1 else if E ≤ 1 / 2 then 1 else 2
    have hI₀_meas : Measurable I₀ := measurable_const
    have hI₀_int : Integrable I₀ (energyMeasure 0 1) := integrable_const 1
    have hI₀_nn : ∀ᵐ E ∂energyMeasure 0 1, 0 ≤ I₀ E := Eventually.of_forall fun _ ↦ zero_le_one
    have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
      fin_cases i
      · exact measurable_const
      · change Measurable fun E : ℝ ↦ if E ≤ 1 / 2 then (1 : ℝ) else 2
        exact Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
    have hg_nn : ∀ i, ∀ᵐ E ∂energyMeasure 0 1, 0 ≤ g i E := fun _ ↦
      Eventually.of_forall fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num
    have hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure 0 1, g i E ≤ C := fun _ ↦
      ⟨2, Eventually.of_forall fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num⟩
    have hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure 0 1 := by
      intro i
      have hint : Integrable (g i) (energyMeasure 0 1) :=
        (integrable_const 2).mono' (hg_meas i).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by
            dsimp only [g]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      have hge1 : ∀ᵐ E ∂energyMeasure 0 1, (1 : ℝ) ≤ g i E :=
        Eventually.of_forall fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num
      have hpos_m : 0 < (energyMeasure 0 1).real Set.univ := by
        rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
        norm_num
      exact lt_of_lt_of_le
        (by rw [integral_const, smul_eq_mul, mul_one]; exact hpos_m)
        (integral_mono_ae (integrable_const 1) hint hge1)
    let f : Lp ℝ 2 (rayMeasure Ω ξ) := 0
    have hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf :=
      ⟨0, (Lp.coeFn_zero ℝ 2 (rayMeasure Ω ξ)).mono fun _ hr ↦ by
        dsimp only [f]; rw [hr]; simp⟩
    (attenuationGramMatrix 0 1 I₀ g).PosDef ∧
    ∃ (ωStar : ℝ) (hωStar0 : 0 < ωStar), ωStar < 1 ∧
      let ω : ℕ → ℝ := fun _ ↦ ωStar
      let hω : ∀ k, 0 < ω k := fun _ ↦ hωStar0
      let y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1) := 0
      let w₀ : MaterialDistributionLp Ω 2 2 := pureMaterialLp hΩb 2 0
      let ySeq := dampedEMYSeq hΩb hdisj 0 1 I₀ g hI₀_meas hI₀_int hg_meas hg_nn hg_bdd
        zero_lt_one (Eventually.of_forall fun _ ↦ le_rfl) hg_int_pos one_pos f hf_bdd one_pos 1
        one_pos ω hω y₀ w₀
      let wSeq := dampedEMWSeq hΩb hdisj 0 1 I₀ g hI₀_meas hI₀_int hg_meas hg_nn hg_bdd
        zero_lt_one (Eventually.of_forall fun _ ↦ le_rfl) hg_int_pos one_pos f hf_bdd one_pos 1
        one_pos ω hω w₀
      Antitone (fun k : ℕ ↦
        variationalEnergy hΩb hdisj 0 1 I₀ g 1 1 1 f (ySeq k) (matLpToL1 hΩb 2 (wSeq k))) ∧
      ∃ (θ : ℕ → ℕ) (yLim : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1))
        (wLim : MaterialDistributionLp Ω 1 2) (hwLim_adm : IsSimplexAdmissible wLim),
        StrictMono θ ∧
        (∀ i : Fin 2, TauCeti.MemBV volume Ω (wLim i)) ∧
        Tendsto (fun m ↦ ySeq (θ m)) atTop (𝓝 yLim) ∧
        Tendsto (fun m ↦ matLpToL1 hΩb 2 (wSeq (θ m))) atTop (𝓝 wLim) ∧
        IsCriticalPointVariationalEnergy hΩb hdisj 0 1 I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
          hg_nn hg_bdd one_pos 1 1 f hf_bdd yLim
          (boxAdmissibleToLp hΩb 2 hwLim_adm.isBoxAdmissible) := by
  intro Ω ξ hξ h22 hΩb hdisj I₀ g hI₀_meas hI₀_int hI₀_nn hg_meas hg_nn hg_bdd hg_int_pos
    f hf_bdd
  have hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hI₀_lb : ∀ᵐ E ∂energyMeasure 0 1, (1 : ℝ) ≤ I₀ E := Eventually.of_forall fun _ ↦ le_rfl
  have hg_indep : ∀ v : Fin 2 → ℝ,
      (∀ᵐ E ∂energyMeasure 0 1, ∑ i : Fin 2, v i * g i E = 0) → v = 0 := by
    intro v hv
    have hS1_pos : (energyMeasure 0 1) (Set.Icc (0 : ℝ) (1 / 2)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
      norm_num
    have hS2_pos : (energyMeasure 0 1) (Set.Ioc (1 / 2 : ℝ) 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left
          (by norm_num))),
        Real.volume_Ioc]
      norm_num
    obtain ⟨E₁, hE₁, hval₁⟩ : ∃ E ∈ Set.Icc (0 : ℝ) (1 / 2), ∑ i : Fin 2, v i * g i E = 0 := by
      by_contra h
      push Not at h
      exact hS1_pos (measure_mono_null (fun _ hE ↦ h _ hE) (ae_iff.mp hv))
    obtain ⟨E₂, hE₂, hval₂⟩ : ∃ E ∈ Set.Ioc (1 / 2 : ℝ) 1, ∑ i : Fin 2, v i * g i E = 0 := by
      by_contra h
      push Not at h
      exact hS2_pos (measure_mono_null (fun _ hE ↦ h _ hE) (ae_iff.mp hv))
    rw [Fin.sum_univ_two] at hval₁ hval₂
    have heq1 : v 0 + v 1 = 0 := by
      dsimp only [g] at hval₁
      simp only [Fin.val_zero, Fin.val_one, hE₁.2, ↓reduceIte, one_ne_zero] at hval₁
      linarith
    have heq2 : v 0 + 2 * v 1 = 0 := by
      have hnot : ¬(E₂ ≤ 1 / 2) := not_le.mpr hE₂.1
      dsimp only [g] at hval₂
      simp only [Fin.val_zero, Fin.val_one, hnot, ↓reduceIte, one_ne_zero] at hval₂
      linarith
    funext i; fin_cases i <;> simp <;> linarith
  have := isFiniteMeasure_domainMeasure hΩb
  obtain ⟨hG, ωStar, hωStar0, hωStar1, hanti, _, hsub, _⟩ :=
    dampedEM_constant_damping_converges hΩb hdisj hΩ hI₀_meas hI₀_int zero_lt_one hI₀_lb
      hg_meas hg_nn hg_bdd hg_indep one_pos one_pos zero_le_one one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) f hf_bdd 0
      (isSimplexAdmissible_pureMaterial hΩb 2 0)
      (fun i ↦ TauCeti.memBV_iff.mpr ⟨(integrable_const _).congr
        (coeFn_pureMaterialLp hΩb 2 0 i).symm,
        by rw [totalVariationOn_pureMaterialLp hΩb 2 0 i]; exact ENNReal.zero_lt_top⟩)
  obtain ⟨θ, yLim, wLim, hwLim_adm, hθ_mono, hwLim_bv, hy_tend, hw_tend, _, hcrit⟩ :=
    hsub id strictMono_id
  refine ⟨hG, ωStar, hωStar0, hωStar1, hanti, θ, yLim, wLim, hwLim_adm, hθ_mono, hwLim_bv,
    hy_tend, hw_tend, hcrit⟩

/-- Concrete 2D circular CT counterexample on the unit disk $\Omega = B(0, 1)$ with source curve
`circularSourceCurve2D 2`, energy window $[0, 1]$, attenuation curves $g_0(E) = 1$ and
$g_1(E) = \mathbf{1}_{[0, 1/2]}(E) + 2\mathbf{1}_{(1/2, 1]}(E)$, parameters
$\alpha = \beta = \sigma = \varepsilon = 1$, $\eta = 1/2$, $f \equiv 0$, $y_0 \equiv 0$,
$\boldsymbol{w}_0 = \boldsymbol{e}_0$, and positive constant $I_0 \equiv c$: all constant
uniform-damping convergence hypotheses hold, yet every iterate $k \in \mathbb{N}$ strictly
violates the unscaled/squared coercivity lower bound
$\sum_{i=0}^{1} \mathrm{TV}(w_i^k) - \frac{1}{2}\mathcal{L}^2(\Omega)(1 - 1/2)^2 \le
F(y^k, \boldsymbol{w}^k)$. -/
theorem not_paper_coercivity_bound_circularCT2D :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, isOpen_ball⟩
    let ξ : Set (EuclideanSpace ℝ (Fin 2)) := circularSourceCurve2D 2
    have _ : IsSmoothSourceCurve ξ := isSmoothSourceCurve_circularSourceCurve2D (by norm_num)
    have _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
    let hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
    let hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      disjoint_circularSourceCurve2D_ball zero_lt_one (by norm_num)
    let c : ℝ :=
      (domainMeasure Ω).real Set.univ / (16 * ((rayMeasure Ω ξ).real Set.univ + 1))
    let I₀ : ℝ → ℝ := fun _ ↦ c
    let g : Fin 2 → ℝ → ℝ := fun i E ↦ if i.val = 0 then 1 else if E ≤ 1 / 2 then 1 else 2
    have hc_pos : 0 < c := by
      have _ : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩb
      have hne0 : (domainMeasure Ω) Set.univ ≠ 0 := by
        rw [Measure.restrict_apply_univ]
        exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      exact div_pos (ENNReal.toReal_pos hne0 (measure_ne_top (domainMeasure Ω) Set.univ))
        (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one))
    have hI₀_meas : Measurable I₀ := measurable_const
    have hI₀_int : Integrable I₀ (energyMeasure 0 1) := integrable_const c
    have hI₀_nn : ∀ᵐ E ∂energyMeasure 0 1, 0 ≤ I₀ E := Eventually.of_forall fun _ ↦ hc_pos.le
    have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
      fin_cases i
      · exact measurable_const
      · change Measurable fun E : ℝ ↦ if E ≤ 1 / 2 then (1 : ℝ) else 2
        exact Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
    have hg_nn : ∀ i, ∀ᵐ E ∂energyMeasure 0 1, 0 ≤ g i E := fun _ ↦
      Eventually.of_forall fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num
    have hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure 0 1, g i E ≤ C := fun _ ↦
      ⟨2, Eventually.of_forall fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num⟩
    have hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure 0 1 := fun i ↦ by
      have hint : Integrable (g i) (energyMeasure 0 1) :=
        (integrable_const 2).mono' (hg_meas i).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by
            dsimp only [g]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      have hge1 : ∀ᵐ E ∂energyMeasure 0 1, (1 : ℝ) ≤ g i E :=
        Eventually.of_forall fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num
      have hpos_m : 0 < (energyMeasure 0 1).real Set.univ := by
        rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
      exact lt_of_lt_of_le (by rw [integral_const, smul_eq_mul, mul_one]; exact hpos_m)
        (integral_mono_ae (integrable_const 1) hint hge1)
    let f : Lp ℝ 2 (rayMeasure Ω ξ) := 0
    have hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf :=
      ⟨0, (Lp.coeFn_zero ℝ 2 (rayMeasure Ω ξ)).mono fun _ hr ↦ by dsimp only [f]; rw [hr]; simp⟩
    (attenuationGramMatrix 0 1 I₀ g).PosDef ∧
    ∃ (ωStar : ℝ) (hωStar0 : 0 < ωStar), ωStar < 1 ∧
      let ω : ℕ → ℝ := fun _ ↦ ωStar
      let hω : ∀ k, 0 < ω k := fun _ ↦ hωStar0
      let y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1) := 0
      let w₀ : MaterialDistributionLp Ω 2 2 := pureMaterialLp hΩb 2 0
      let ySeq := dampedEMYSeq hΩb hdisj 0 1 I₀ g hI₀_meas hI₀_int hg_meas hg_nn hg_bdd
        hc_pos (Eventually.of_forall fun _ ↦ le_rfl) hg_int_pos one_pos f hf_bdd one_pos 1
        one_pos ω hω y₀ w₀
      let wSeq := dampedEMWSeq hΩb hdisj 0 1 I₀ g hI₀_meas hI₀_int hg_meas hg_nn hg_bdd
        hc_pos (Eventually.of_forall fun _ ↦ le_rfl) hg_int_pos one_pos f hf_bdd one_pos 1
        one_pos ω hω w₀
      Antitone (fun k : ℕ ↦
        variationalEnergy hΩb hdisj 0 1 I₀ g 1 1 1 f (ySeq k) (matLpToL1 hΩb 2 (wSeq k))) ∧
      ∀ k : ℕ,
        variationalEnergy hΩb hdisj 0 1 I₀ g 1 1 1 f (ySeq k) (matLpToL1 hΩb 2 (wSeq k)) <
          ((∑ i : Fin 2, (TauCeti.totalVariationOn volume Ω
            (matLpToL1 hΩb 2 (wSeq k) i : EuclideanSpace ℝ (Fin 2) → ℝ)).toReal -
              (1 / 2 : ℝ) * (domainMeasure Ω).real Set.univ * (1 - 1 / (2 : ℝ)) ^ 2 : ℝ) :
            EReal) := by
  intro Ω ξ hξ h22 hΩb hdisj c I₀ g hc_pos hI₀_meas hI₀_int hI₀_nn hg_meas hg_nn hg_bdd
    hg_int_pos f hf_bdd
  have hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hI₀_lb : ∀ᵐ E ∂energyMeasure 0 1, c ≤ I₀ E := Eventually.of_forall fun _ ↦ le_rfl
  have hg_indep : ∀ v : Fin 2 → ℝ,
      (∀ᵐ E ∂energyMeasure 0 1, ∑ i : Fin 2, v i * g i E = 0) → v = 0 := by
    intro v hv
    have hS1_pos : (energyMeasure 0 1) (Set.Icc (0 : ℝ) (1 / 2)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
      norm_num
    have hS2_pos : (energyMeasure 0 1) (Set.Ioc (1 / 2 : ℝ) 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left
          (by norm_num))), Real.volume_Ioc]
      norm_num
    obtain ⟨E₁, hE₁, hval₁⟩ : ∃ E ∈ Set.Icc (0 : ℝ) (1 / 2), ∑ i : Fin 2, v i * g i E = 0 := by
      by_contra h; push Not at h
      exact hS1_pos (measure_mono_null (fun _ hE ↦ h _ hE) (ae_iff.mp hv))
    obtain ⟨E₂, hE₂, hval₂⟩ : ∃ E ∈ Set.Ioc (1 / 2 : ℝ) 1, ∑ i : Fin 2, v i * g i E = 0 := by
      by_contra h; push Not at h
      exact hS2_pos (measure_mono_null (fun _ hE ↦ h _ hE) (ae_iff.mp hv))
    rw [Fin.sum_univ_two] at hval₁ hval₂
    have heq1 : v 0 + v 1 = 0 := by
      dsimp only [g] at hval₁
      simp only [Fin.val_zero, Fin.val_one, hE₁.2, ↓reduceIte, one_ne_zero] at hval₁
      linarith
    have heq2 : v 0 + 2 * v 1 = 0 := by
      have hnot : ¬(E₂ ≤ 1 / 2) := not_le.mpr hE₂.1
      dsimp only [g] at hval₂
      simp only [Fin.val_zero, Fin.val_one, hnot, ↓reduceIte, one_ne_zero] at hval₂
      linarith
    funext i; fin_cases i <;> simp <;> linarith
  have := isFiniteMeasure_domainMeasure hΩb
  have := isFiniteMeasure_rayMeasure Ω ξ
  obtain ⟨hG, ωStar, hωStar0, hωStar1, hanti, _⟩ :=
    dampedEM_constant_damping_converges hΩb hdisj hΩ hI₀_meas hI₀_int hc_pos hI₀_lb
      hg_meas hg_nn hg_bdd hg_indep one_pos one_pos zero_le_one one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) f hf_bdd 0
      (isSimplexAdmissible_pureMaterial hΩb 2 0)
      (fun i ↦ TauCeti.memBV_iff.mpr ⟨(integrable_const _).congr
        (coeFn_pureMaterialLp hΩb 2 0 i).symm,
        by rw [totalVariationOn_pureMaterialLp hΩb 2 0 i]; exact ENNReal.zero_lt_top⟩)
  refine ⟨hG, ωStar, hωStar0, hωStar1, hanti, fun k ↦ ?_⟩
  let ω : ℕ → ℝ := fun _ ↦ ωStar
  let hω : ∀ k, 0 < ω k := fun _ ↦ hωStar0
  let y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1) := 0
  let w₀ : MaterialDistributionLp Ω 2 2 := pureMaterialLp hΩb 2 0
  let w₀1 : MaterialDistributionLp Ω 1 2 := pureMaterialLp hΩb 1 0
  have hw₀_eq : matLpToL1 hΩb 2 w₀ = w₀1 := by
    funext i; ext1
    exact (coeFn_matLpToL1 hΩb 2 w₀ i).trans
      ((coeFn_pureMaterialLp hΩb 2 0 i).trans (coeFn_pureMaterialLp hΩb 1 0 i).symm)
  have hE0_ae : energyIntegralLp 0 1 y₀ =ᵐ[rayMeasure Ω ξ] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (MeasureTheory.QuasiMeasurePreserving.ae
      Measure.measurePreserving_swap.quasiMeasurePreserving
      (Lp.coeFn_zero ℝ 1 (energyRayMeasure Ω ξ 0 1)))] with r hr
    rw [energyIntegralLp_def, integral_congr_ae (hr.mono fun _ h ↦ by simpa [y₀] using h),
      integral_zero]; rfl
  have hl2_zero :
      ∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp 0 1 y₀ r) ^ 2) ∂rayMeasure Ω ξ = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (rayMeasure Ω ξ), hE0_ae] with r hf0 hE0
    change ENNReal.ofReal ((f r - energyIntegralLp 0 1 y₀ r) ^ 2) = 0
    dsimp only [f]
    rw [hf0, hE0]
    simp
  have hD_nn : ∀ i : Fin 2, ∀ᵐ r ∂rayMeasure Ω ξ, 0 ≤ divXRay hΩb hdisj 1 (w₀1 i) r := fun i ↦
    divXRay_nonneg hΩb hdisj (w₀1 i)
      ((isNonnegMaterial_def w₀1).mp (isSimplexAdmissible_pureMaterial hΩb 1 0).isNonnegMaterial i)
  have hD_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ 0 1,
      ∀ i : Fin 2, 0 ≤ divXRay hΩb hdisj 1 (w₀1 i) Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (eventually_all.mpr hD_nn)
  have hkl_le :
      ∫⁻ Er, klDivReal (y₀ Er) (expectedIntensityRaw hΩb hdisj I₀ g w₀1 Er)
        ∂energyRayMeasure Ω ξ 0 1 ≤ ENNReal.ofReal c * energyRayMeasure Ω ξ 0 1 Set.univ := by
    calc ∫⁻ Er, klDivReal (y₀ Er) (expectedIntensityRaw hΩb hdisj I₀ g w₀1 Er)
          ∂energyRayMeasure Ω ξ 0 1
        ≤ ∫⁻ _Er, ENNReal.ofReal c ∂energyRayMeasure Ω ξ 0 1 := by
          refine lintegral_mono_ae ?_
          filter_upwards [Lp.coeFn_zero ℝ 1 (energyRayMeasure Ω ξ 0 1), hD_snd,
            expectedIntensityRaw_nonneg_ae hΩb hdisj 0 1 I₀ hI₀_nn g w₀1]
            with Er hy0 hDr hInn
          rw [hy0, Pi.zero_apply, klDivReal_zero_left hInn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [expectedIntensityRaw_def]
          have hsum_nn : 0 ≤ ∑ i : Fin 2, g i Er.1 * divXRay hΩb hdisj 1 (w₀1 i) Er.2 :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (by dsimp only [g]; split_ifs <;> norm_num)
              (hDr i)
          exact (mul_le_of_le_one_right hc_pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            hsum_nn))).trans_eq rfl
      _ = ENNReal.ofReal c * energyRayMeasure Ω ξ 0 1 Set.univ := by rw [lintegral_const]
  have hprod_meas : energyRayMeasure Ω ξ 0 1 Set.univ = rayMeasure Ω ξ Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod,
      show energyMeasure 0 1 Set.univ = 1 by
        rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num, one_mul]
  have hdata_le :
      dataFidelity hΩb hdisj 0 1 I₀ g 1 f y₀ w₀1 ≤
        ENNReal.ofReal (c * (rayMeasure Ω ξ).real Set.univ) := by
    rw [dataFidelity_def, hl2_zero, mul_zero, zero_add]
    refine hkl_le.trans_eq ?_
    rw [hprod_meas, Measure.real, ENNReal.ofReal_mul hc_pos.le,
      ENNReal.ofReal_toReal (measure_ne_top (rayMeasure Ω ξ) Set.univ)]
  let mΩ : ℝ := (domainMeasure Ω).real Set.univ
  have hmΩ : 0 < mΩ := by
    have hden : 0 < 16 * ((rayMeasure Ω ξ).real Set.univ + 1) :=
      mul_pos (by norm_num) (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
    exact (div_pos_iff_of_pos_right hden).mp hc_pos
  have hcm_lt : c * (rayMeasure Ω ξ).real Set.univ < mΩ / 8 := by
    have hmRay : 0 ≤ (rayMeasure Ω ξ).real Set.univ := ENNReal.toReal_nonneg
    have hfrac : (rayMeasure Ω ξ).real Set.univ / ((rayMeasure Ω ξ).real Set.univ + 1) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    calc c * (rayMeasure Ω ξ).real Set.univ
        = (mΩ / 16) * ((rayMeasure Ω ξ).real Set.univ / ((rayMeasure Ω ξ).real Set.univ + 1)) := by
          have hne : (rayMeasure Ω ξ).real Set.univ + 1 ≠ 0 := by positivity
          dsimp only [c, mΩ]; field_simp [hne]
      _ < (mΩ / 16) * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
      _ < mΩ / 8 := by linarith
  have hF0_lt :
      variationalEnergy hΩb hdisj 0 1 I₀ g 1 1 1 f y₀ (matLpToL1 hΩb 2 w₀) <
        ((-(1 / 8 : ℝ) * mΩ : ℝ) : EReal) := by
    rw [hw₀_eq, variationalEnergy_def, regAlphaBeta_pureMaterialLp hΩb 1 1 0]
    have hdata_er : (dataFidelity hΩb hdisj 0 1 I₀ g 1 f y₀ w₀1 : EReal) ≤
        ((c * (rayMeasure Ω ξ).real Set.univ : ℝ) : EReal) := by
      refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdata_le).trans_eq ?_
      rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hc_pos.le measureReal_nonneg)]
    have hsum_er :
        (dataFidelity hΩb hdisj 0 1 I₀ g 1 f y₀ w₀1 : EReal) +
          ((1 * (-(1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹) * mΩ) : ℝ) : EReal) ≤
        ((c * (rayMeasure Ω ξ).real Set.univ +
          1 * (-(1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹) * mΩ) : ℝ) : EReal) := by
      simpa only [EReal.coe_add] using add_le_add hdata_er le_rfl
    refine hsum_er.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    linarith
  have hFk_lt :
      variationalEnergy hΩb hdisj 0 1 I₀ g 1 1 1 f
        (dampedEMYSeq hΩb hdisj 0 1 I₀ g hI₀_meas hI₀_int hg_meas hg_nn hg_bdd hc_pos
          (Eventually.of_forall fun _ ↦ le_rfl) hg_int_pos one_pos f hf_bdd one_pos 1 one_pos ω
          hω y₀ w₀ k)
        (matLpToL1 hΩb 2 (dampedEMWSeq hΩb hdisj 0 1 I₀ g hI₀_meas hI₀_int hg_meas hg_nn hg_bdd
          hc_pos (Eventually.of_forall fun _ ↦ le_rfl) hg_int_pos one_pos f hf_bdd one_pos 1
          one_pos ω hω w₀ k)) < ((-(1 / 8 : ℝ) * mΩ : ℝ) : EReal) :=
    (hanti (Nat.zero_le k)).trans_lt
      (by simpa only [dampedEMYSeq_zero, dampedEMWSeq_zero] using hF0_lt)
  have hTV_nn : 0 ≤ ∑ i : Fin 2, (TauCeti.totalVariationOn volume Ω
      (matLpToL1 hΩb 2 (dampedEMWSeq hΩb hdisj 0 1 I₀ g hI₀_meas hI₀_int hg_meas hg_nn hg_bdd
        hc_pos (Eventually.of_forall fun _ ↦ le_rfl) hg_int_pos one_pos f hf_bdd one_pos 1 one_pos
        ω hω w₀ k) i : EuclideanSpace ℝ (Fin 2) → ℝ)).toReal :=
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hrhs_ge : ((-(1 / 8 : ℝ) * mΩ : ℝ) : EReal) ≤
      ((∑ i : Fin 2, (TauCeti.totalVariationOn volume Ω
        (matLpToL1 hΩb 2 (dampedEMWSeq hΩb hdisj 0 1 I₀ g hI₀_meas hI₀_int hg_meas hg_nn hg_bdd
          hc_pos (Eventually.of_forall fun _ ↦ le_rfl) hg_int_pos one_pos f hf_bdd one_pos 1
          one_pos ω hω w₀ k) i : EuclideanSpace ℝ (Fin 2) → ℝ)).toReal -
            (1 / 2 : ℝ) * mΩ * (1 - 1 / (2 : ℝ)) ^ 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith)
  exact hFk_lt.trans_le hrhs_ge

end NonVacuityWitness

end Papers.arxiv_2206_02908
