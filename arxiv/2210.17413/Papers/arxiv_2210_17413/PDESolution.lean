module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.PrincipalValue

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Hadamard

/-!
# Differentiation Under Principal Value, Change of Variable, and PDE Solvability

Formalizes the remainder of Section 3 and the
smooth PDE solvability results of M. N. Demchenko, *Asymptotic properties of
solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `hasFDerivAt_pvIntegral`, `contDiff_pvIntegral`: differentiation under the Cauchy principal
  value.
- `pvIntegral1D_comp_monotone`: 1D Cauchy principal value change of variable.
- `paperInvFourierTransform_paperFourierTransform`: spacetime Fourier inversion with the
  paper's Lorentzian phase convention.
- `contDiff_homogeneousSolution`, `ultrahyperbolicOp_homogeneousSolution`: smoothness and
  $(\Delta_t - \Delta_x + m^2) u^a = 0$ for $a \in \mathcal{S}(\Sigma_m)$.
- `contDiff_particularSolution`, `ultrahyperbolicOp_particularSolution`: smoothness and
  $(\Delta_t - \Delta_x + m^2) u^f = f$ for $f \in \mathcal{S}(\mathbb{R}^{d+n})$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`):
  - `\label{ddvp}`: `hasFDerivAt_pvIntegral`, `contDiff_pvIntegral`
  - `\label{vp-change-var}`: `pvIntegral1D_comp_monotone`
  - `\label{eqn}`: `ultrahyperbolicOp_homogeneousSolution`, `ultrahyperbolicOp_particularSolution`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform InnerProductSpace Laplacian RealInnerProductSpace
open scoped SchwartzMap

section DifferentiationUnderPV

variable {Λ E' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- Product-weight bound for any Schwartz function `F : 𝓢(E' × ℝ, ℂ)`:
`‖F q‖ ≤ |F|_{k, d'+3} * (1 + ‖q.1‖)^{-(d'+1)} * (1 + ‖q.2‖)^{-2}`. -/
lemma norm_le_prod_weight (F : 𝓢(E' × ℝ, ℂ)) (k : ℕ) (q : E' × ℝ) :
    ‖F q‖ ≤ schwartzFunctional k (Module.finrank ℝ E' + 3) F *
      (1 + ‖q.1‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ)) *
      (1 + ‖q.2‖) ^ (-2 : ℝ) := by
  set p := Module.finrank ℝ E' + 1
  have hsf := schwartzFunctional_nonneg k (p + 2) F
  have hF : ‖F q‖ ≤ schwartzFunctional k (p + 2) F * (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) := by
    rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
      Real.rpow_natCast]
    exact norm_apply_le_schwartzFunctional F k (p + 2) q
  have hprod : (1 + ‖q.1‖) ^ (p : ℝ) * (1 + ‖q.2‖) ^ (2 : ℝ) ≤
      (1 + ‖q‖) ^ ((p + 2 : ℕ) : ℝ) := by
    have h1q : 1 + ‖q.1‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_left _ _
    have h2q : 1 + ‖q.2‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_right _ _
    calc (1 + ‖q.1‖) ^ (p : ℝ) * (1 + ‖q.2‖) ^ (2 : ℝ)
        ≤ (1 + ‖q‖) ^ (p : ℝ) * (1 + ‖q‖) ^ (2 : ℝ) := by gcongr
      _ = (1 + ‖q‖) ^ ((p : ℝ) + (2 : ℝ)) := (Real.rpow_add (by positivity) _ _).symm
      _ = (1 + ‖q‖) ^ ((p + 2 : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hinv : (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) ≤
      (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity), ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    exact hprod
  calc ‖F q‖ ≤ schwartzFunctional k (p + 2) F * (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) := hF
    _ ≤ schwartzFunctional k (p + 2) F *
          ((1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) := by gcongr
    _ = schwartzFunctional k (p + 2) F * (1 + ‖q.1‖) ^ (-(p : ℝ)) *
          (1 + ‖q.2‖) ^ (-2 : ℝ) := by ring

private lemma integrableOn_inv_snd_mul_of_bdd (g : E' × ℝ → ℂ)
    (hg_meas : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ q : E' × ℝ, ‖g q‖ ≤ C * (1 + ‖q.1‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ)) *
      (1 + ‖q.2‖) ^ (-2 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * g q) {q : E' × ℝ | ε < |q.2|} volume := by
  set p := Module.finrank ℝ E' + 1
  have hm : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
  have hint_prod : Integrable (fun q : E' × ℝ ↦
      C * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) volume := by
    have h1 : Integrable (fun x' : E' ↦ C * (1 + ‖x'‖) ^ (-(p : ℝ))) volume :=
      (integrable_one_add_norm_rpow_neg E').const_mul C
    have h2 : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
      simpa using integrable_one_add_norm_rpow_neg ℝ
    exact h1.mul_prod h2
  have hg_int : Integrable g volume := hint_prod.mono' hg_meas (ae_of_all _ hC)
  refine hg_int.integrableOn.bdd_mul (c := ε⁻¹) ?_ ?_
  · exact (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hm] with q hq
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ hε hq.le

private lemma schwartzFunctional_mono_p {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (F : 𝓢(E, ℂ)) :
    schwartzFunctional k p₁ F ≤ schwartzFunctional k p₂ F := by
  refine ciSup_le fun j ↦ ciSup_le fun x ↦ ?_
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  calc (1 + ‖x‖) ^ p₁ * ‖iteratedFDeriv ℝ j.1 F x‖
      ≤ (1 + ‖x‖) ^ p₂ * ‖iteratedFDeriv ℝ j.1 F x‖ := by gcongr
    _ ≤ schwartzFunctional k p₂ F :=
        norm_iteratedFDeriv_le_schwartzFunctional F (Nat.le_of_lt_succ j.2) p₂ x

/-- First-order differentiation under the Cauchy principal value: if
$\lambda \mapsto F(\lambda) \in \mathcal{S}(E' \times \mathbb{R}, \mathbb{C})$ is Fréchet
differentiable on $B_r(\lambda_0)$ with derivative $DF(\lambda)(q) \in \mathcal{L}(\Lambda,
\mathbb{C})$ represented in each direction $v \in \Lambda$ by $DF_{\mathcal{S}}(\lambda, v)$
whose weighted $C^1$ seminorm $|DF_{\mathcal{S}}(\lambda, v)|_{1, \dim E' + 3}$ is bounded by
$B \|v\|$, then
$\lambda \mapsto \mathrm{v.p.}\int_{E' \times \mathbb{R}} \frac{1}{y} F(\lambda)(x', y)\,dx'\,dy$
is differentiable at $\lambda_0$ with directional derivatives
$v \mapsto \mathrm{v.p.}\int_{E' \times \mathbb{R}} \frac{1}{y}
DF_{\mathcal{S}}(\lambda_0, v)(x', y)\,dx'\,dy$. -/
theorem hasFDerivAt_pvIntegral (F : Λ → 𝓢(E' × ℝ, ℂ))
    (DF : Λ → E' × ℝ → (Λ →L[ℝ] ℂ)) (DF_schwartz : Λ → Λ → 𝓢(E' × ℝ, ℂ))
    {lam₀ : Λ} {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (hderiv : ∀ lam ∈ ball lam₀ r, ∀ q : E' × ℝ,
      HasFDerivAt (fun x : Λ ↦ F x q) (DF lam q) lam)
    (hDF_eq : ∀ lam ∈ ball lam₀ r, ∀ v : Λ, ∀ q : E' × ℝ, DF_schwartz lam v q = DF lam q v)
    (hbdd_DF : ∀ lam ∈ ball lam₀ r, ∀ v : Λ,
      schwartzFunctional 1 (Module.finrank ℝ E' + 3) (DF_schwartz lam v) ≤ B * ‖v‖) :
    ∃ L : Λ →L[ℝ] ℂ,
      HasFDerivAt (fun lam : Λ ↦ pvIntegral (F lam)) L lam₀ ∧
      ∀ v : Λ, L v = pvIntegral (DF_schwartz lam₀ v) := by
  classical
  set p := Module.finrank ℝ E' + 1
  set I_x' := ∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))
  set I_y := ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)
  have hIx_nn : 0 ≤ I_x' := integral_nonneg fun _ ↦ by positivity
  have hIy_nn : 0 ≤ I_y := integral_nonneg fun _ ↦ by positivity
  set C_unif := 2 * I_x' + I_x' * I_y
  set C_conv := 2 * I_x'
  have hCu_nn : 0 ≤ C_unif := by positivity
  have hCc_nn : 0 ≤ C_conv := by positivity
  have htrunc_add : ∀ {ε : ℝ} {lam : Λ}, 0 < ε → lam ∈ ball lam₀ r → ∀ v₁ v₂ : Λ,
      pvTruncated (DF_schwartz lam (v₁ + v₂)) ε =
        pvTruncated (DF_schwartz lam v₁) ε + pvTruncated (DF_schwartz lam v₂) ε := by
    intro ε lam hε hlam v₁ v₂
    have heq : ∀ q : E' × ℝ,
        ((q.2 : ℂ))⁻¹ * DF_schwartz lam (v₁ + v₂) q =
          ((q.2 : ℂ))⁻¹ * DF_schwartz lam v₁ q + ((q.2 : ℂ))⁻¹ * DF_schwartz lam v₂ q := fun q ↦ by
      rw [hDF_eq lam hlam (v₁ + v₂) q, map_add, hDF_eq lam hlam v₁ q, hDF_eq lam hlam v₂ q]
      ring
    have h1 := integrableOn_inv_snd_mul_of_bdd (DF_schwartz lam v₁)
      (DF_schwartz lam v₁).continuous.aestronglyMeasurable
      (fun q ↦ norm_le_prod_weight (DF_schwartz lam v₁) 1 q) hε
    have h2 := integrableOn_inv_snd_mul_of_bdd (DF_schwartz lam v₂)
      (DF_schwartz lam v₂).continuous.aestronglyMeasurable
      (fun q ↦ norm_le_prod_weight (DF_schwartz lam v₂) 1 q) hε
    simp only [pvTruncated_def, heq]
    exact integral_add h1 h2
  have htrunc_smul : ∀ {ε : ℝ} {lam : Λ}, 0 < ε → lam ∈ ball lam₀ r → ∀ (c : ℝ) (v : Λ),
      pvTruncated (DF_schwartz lam (c • v)) ε = c • pvTruncated (DF_schwartz lam v) ε := by
    intro ε lam hε hlam c v
    have heq : ∀ q : E' × ℝ,
        ((q.2 : ℂ))⁻¹ * DF_schwartz lam (c • v) q =
          (c : ℂ) * (((q.2 : ℂ))⁻¹ * DF_schwartz lam v q) := fun q ↦ by
      rw [hDF_eq lam hlam (c • v) q, map_smul, hDF_eq lam hlam v q, Complex.real_smul]
      ring
    simp only [pvTruncated_def, heq, integral_const_mul, Complex.real_smul]
  let derivTrunc : ℝ → Λ → (Λ →L[ℝ] ℂ) := fun ε lam ↦
    if h : 0 < ε ∧ ε ≤ 1 ∧ lam ∈ ball lam₀ r then
      LinearMap.mkContinuous
        { toFun := fun v ↦ pvTruncated (DF_schwartz lam v) ε
          map_add' := fun v₁ v₂ ↦ htrunc_add h.1 h.2.2 v₁ v₂
          map_smul' := fun c v ↦ by simpa using htrunc_smul h.1 h.2.2 c v }
        (C_unif * B) fun v ↦ by
          calc ‖pvTruncated (DF_schwartz lam v) ε‖
              ≤ C_unif * schwartzFunctional 1 (p + 2) (DF_schwartz lam v) :=
                norm_pvTruncated_le (DF_schwartz lam v) h.1 h.2.1
            _ ≤ C_unif * (B * ‖v‖) := by gcongr; exact hbdd_DF lam h.2.2 v
            _ = C_unif * B * ‖v‖ := by ring
    else 0
  let derivLim : Λ → (Λ →L[ℝ] ℂ) := fun lam ↦
    if hlam : lam ∈ ball lam₀ r then
      LinearMap.mkContinuous
        { toFun := fun v ↦ pvIntegral (DF_schwartz lam v)
          map_add' := fun v₁ v₂ ↦ by
            refine tendsto_nhds_unique (tendsto_pvTruncated (DF_schwartz lam (v₁ + v₂))) ?_
            refine ((tendsto_pvTruncated (DF_schwartz lam v₁)).add
              (tendsto_pvTruncated (DF_schwartz lam v₂))).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            exact (htrunc_add hε hlam v₁ v₂).symm
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply]
            refine tendsto_nhds_unique (tendsto_pvTruncated (DF_schwartz lam (c • v))) ?_
            refine ((tendsto_pvTruncated (DF_schwartz lam v)).const_smul c).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            exact (htrunc_smul hε hlam c v).symm }
        (C_unif * B) fun v ↦ by
          calc ‖pvIntegral (DF_schwartz lam v)‖
              ≤ C_unif * schwartzFunctional 1 (p + 2) (DF_schwartz lam v) :=
                norm_pvIntegral_le (DF_schwartz lam v)
            _ ≤ C_unif * (B * ‖v‖) := by gcongr; exact hbdd_DF lam hlam v
            _ = C_unif * B * ‖v‖ := by ring
    else 0
  have hderivTrunc_apply : ∀ {ε : ℝ} {lam : Λ}, 0 < ε → ε ≤ 1 → lam ∈ ball lam₀ r →
      ∀ v : Λ, derivTrunc ε lam v = pvTruncated (DF_schwartz lam v) ε := by
    intro ε lam hε0 hε1 hlam v
    dsimp only [derivTrunc]
    split_ifs with h
    · rfl
    · exact absurd ⟨hε0, hε1, hlam⟩ h
  have hderivLim_apply : ∀ {lam : Λ}, lam ∈ ball lam₀ r →
      ∀ v : Λ, derivLim lam v = pvIntegral (DF_schwartz lam v) := by
    intro lam hlam v
    dsimp only [derivLim]
    split_ifs
    rfl
  have htrunc_fderiv : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ lam ∈ ball lam₀ r,
      HasFDerivAt (fun x : Λ ↦ pvTruncated (F x) ε) (derivTrunc ε lam) lam := by
    intro ε hε0 hε1 lam hlam
    have hmeas : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
    set μ := volume.restrict {q : E' × ℝ | ε < |q.2|}
    let bound : E' × ℝ → ℝ := fun q ↦
      ε⁻¹ * B * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)
    have hbound_int : Integrable bound μ := by
      have h1 : Integrable (fun x' : E' ↦ (ε⁻¹ * B) * (1 + ‖x'‖) ^ (-(p : ℝ))) volume :=
        (integrable_one_add_norm_rpow_neg E').const_mul (ε⁻¹ * B)
      have h2 : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
        simpa using integrable_one_add_norm_rpow_neg ℝ
      exact (h1.mul_prod h2).integrableOn
    have hF_meas : ∀ᶠ x in 𝓝 lam, AEStronglyMeasurable
        (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * F x q) μ := by
      filter_upwards with x
      have hmeas_inv : AEStronglyMeasurable (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹) μ :=
        (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable
      exact hmeas_inv.mul (F x).continuous.aestronglyMeasurable
    have hF_int : Integrable (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * F lam q) μ :=
      integrableOn_inv_snd_mul_of_bdd (F lam) (F lam).continuous.aestronglyMeasurable
        (fun q ↦ norm_le_prod_weight (F lam) 1 q) hε0
    have hDF_meas : AEStronglyMeasurable
        (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ • DF lam q) μ := by
      let b := Module.finBasis ℝ Λ
      have hrep : (fun q : E' × ℝ ↦ DF lam q) =
          fun q : E' × ℝ ↦
            ∑ i, (b.coord i).toContinuousLinearMap.smulRight (DF_schwartz lam (b i) q) := by
        ext q v
        rw [FunLike.coe_sum]
        simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          LinearMap.coe_toContinuousLinearMap', b.coord_apply, hDF_eq lam hlam]
        conv_lhs => rw [← b.sum_repr v]
        simp only [map_sum, map_smul]
      have hcont_DF : Continuous (fun q : E' × ℝ ↦ DF lam q) := by
        rw [hrep]
        fun_prop
      have hmeas_inv : AEStronglyMeasurable (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹) μ :=
        (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable
      exact hmeas_inv.smul hcont_DF.aestronglyMeasurable
    have h_bound : ∀ᵐ q ∂μ, ∀ x ∈ ball lam₀ r,
        ‖((q.2 : ℂ))⁻¹ • DF x q‖ ≤ bound q := by
      filter_upwards [ae_restrict_mem hmeas] with q hq x hx
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hinv : |q.2|⁻¹ ≤ ε⁻¹ := inv_anti₀ hε0 hq.le
      have hDF_op : ‖DF x q‖ ≤ B * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [← hDF_eq x hx v q]
        calc ‖DF_schwartz x v q‖
            ≤ schwartzFunctional 1 (p + 2) (DF_schwartz x v) *
                (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) :=
              norm_le_prod_weight (DF_schwartz x v) 1 q
          _ ≤ (B * ‖v‖) * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) := by
              have hsf := hbdd_DF x hx v
              gcongr
          _ = B * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) * ‖v‖ := by ring
      calc |q.2|⁻¹ * ‖DF x q‖
          ≤ ε⁻¹ * (B * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) := by gcongr
        _ = bound q := by dsimp [bound]; ring
    have h_diff : ∀ᵐ q ∂μ, ∀ x ∈ ball lam₀ r,
        HasFDerivAt (fun y : Λ ↦ ((q.2 : ℂ))⁻¹ * F y q) (((q.2 : ℂ))⁻¹ • DF x q) x := by
      filter_upwards with q x hx
      exact (hderiv x hx q).const_smul ((q.2 : ℂ))⁻¹
    have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (isOpen_ball.mem_nhds hlam) hF_meas hF_int hDF_meas h_bound hbound_int h_diff
    refine hmain.congr_fderiv ?_
    ext v
    rw [hderivTrunc_apply hε0 hε1 hlam v, pvTruncated_def, ContinuousLinearMap.integral_apply]
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hDF_eq lam hlam v]
      rfl
    · refine hbound_int.mono' hDF_meas ?_
      filter_upwards [ae_restrict_mem hmeas] with q hq
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hinv : |q.2|⁻¹ ≤ ε⁻¹ := inv_anti₀ hε0 hq.le
      have hDF_op : ‖DF lam q‖ ≤ B * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        rw [← hDF_eq lam hlam w q]
        calc ‖DF_schwartz lam w q‖
            ≤ schwartzFunctional 1 (p + 2) (DF_schwartz lam w) *
                (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) :=
              norm_le_prod_weight (DF_schwartz lam w) 1 q
          _ ≤ (B * ‖w‖) * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) := by
              have hsf := hbdd_DF lam hlam w
              gcongr
          _ = B * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) * ‖w‖ := by ring
      calc |q.2|⁻¹ * ‖DF lam q‖
          ≤ ε⁻¹ * (B * (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) := by gcongr
        _ = bound q := by dsimp [bound]; ring
  have hunif : TendstoUniformlyOn derivTrunc derivLim (𝓝[>] (0 : ℝ)) (ball lam₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    set K := C_conv * B + 1
    have hK : 0 < K := by positivity
    have hrad : (0 : ℝ) < min 1 (δ / (2 * K)) := lt_min zero_lt_one (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hrad] with ε hε lam hlam
    have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
    rw [dist_comm, dist_eq_norm]
    have hCcB_eps : 0 ≤ C_conv * B * ε := mul_nonneg (mul_nonneg hCc_nn hB.le) hε.1.le
    have hop_le : ‖derivTrunc ε lam - derivLim lam‖ ≤ C_conv * B * ε := by
      refine ContinuousLinearMap.opNorm_le_bound _ hCcB_eps fun v ↦ ?_
      rw [sub_apply, hderivTrunc_apply hε.1 hε1 hlam v, hderivLim_apply hlam v]
      have hsf_le : schwartzFunctional 1 p (DF_schwartz lam v) ≤ B * ‖v‖ :=
        (schwartzFunctional_mono_p 1 (by omega : p ≤ p + 2) (DF_schwartz lam v)).trans
          (hbdd_DF lam hlam v)
      have hCc_eps : 0 ≤ C_conv * ε := mul_nonneg hCc_nn hε.1.le
      calc ‖pvTruncated (DF_schwartz lam v) ε - pvIntegral (DF_schwartz lam v)‖
          ≤ C_conv * ε * schwartzFunctional 1 p (DF_schwartz lam v) :=
            norm_pvTruncated_sub_pvIntegral_le (DF_schwartz lam v) hε.1
        _ ≤ C_conv * ε * (B * ‖v‖) := by gcongr
        _ = C_conv * B * ε * ‖v‖ := by ring
    calc ‖derivTrunc ε lam - derivLim lam‖
        ≤ C_conv * B * ε := hop_le
      _ ≤ ε * K := by dsimp only [K]; nlinarith [hε.1]
      _ < δ := by
          have hlt : ε < δ / (2 * K) := hε.2.trans_le (min_le_right _ _)
          calc ε * K < (δ / (2 * K)) * K := by gcongr
            _ = δ / 2 := by field_simp [hK.ne']
            _ < δ := by linarith
  let g : ℝ → Λ → ℂ := fun ε lam ↦ if 0 < ε ∧ ε ≤ 1 then pvTruncated (F lam) ε else 0
  refine ⟨derivLim lam₀, ?_, fun v ↦ hderivLim_apply (mem_ball_self hr) v⟩
  refine hasFDerivAt_of_tendstoUniformlyOn (f := g) isOpen_ball hunif
    (fun ε lam hlam ↦ ?_)
    (fun lam _ ↦ (tendsto_pvTruncated (F lam)).congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      dsimp only [g]
      simp [hε.1, hε.2.le]))
    (mem_ball_self hr)
  by_cases hε : 0 < ε ∧ ε ≤ 1
  · have hfn : g ε = fun x ↦ pvTruncated (F x) ε := by
      ext x; dsimp only [g]; simp [hε]
    rw [hfn]
    exact htrunc_fderiv hε.1 hε.2 lam hlam
  · have hfn : g ε = 0 := by
      ext x; dsimp only [g]; simp [hε]
    have hd_eq : derivTrunc ε lam = 0 := by
      dsimp only [derivTrunc]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1⟩ hε
      · rfl
    rw [hfn, hd_eq]
    exact hasFDerivAt_const 0 lam

omit [FiniteDimensional ℝ Λ] in
private lemma iteratedFDeriv_apply_const :
    ∀ (k : ℕ) {g : Λ → (Λ →L[ℝ] ℂ)}, ContDiff ℝ ∞ g → ∀ (w : Λ) (x : Λ) (v : Fin k → Λ),
      iteratedFDeriv ℝ k (fun y ↦ g y w) x v = iteratedFDeriv ℝ k g x v w
  | 0, _, _, _, _, _ => rfl
  | k + 1, g, hg, w, x, v => by
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
      let ffd : Λ → (Λ →L[ℝ] (Λ →L[ℝ] ℂ)) := fderiv ℝ g
      let compW : (Λ →L[ℝ] (Λ →L[ℝ] ℂ)) →L[ℝ] (Λ →L[ℝ] ℂ) :=
        ContinuousLinearMap.compL ℝ Λ (Λ →L[ℝ] ℂ) ℂ (ContinuousLinearMap.apply ℝ ℂ w)
      have hfd : fderiv ℝ (fun y ↦ g y w) = ⇑compW ∘ ffd := by
        ext y z
        change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ w) ∘ g) y z = _
        have hd := (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp y
          (hg.differentiable (by decide) y).hasFDerivAt
        rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        rfl
      rw [hfd, ContinuousLinearMap.iteratedFDeriv_comp_left compW
        ((hg.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt) (by simp)]
      rfl

private lemma contDiff_nat_pvIntegral : ∀ (N : ℕ) (F : Λ → 𝓢(E' × ℝ, ℂ))
    (DF : ∀ k : ℕ, Λ → (Fin k → Λ) → 𝓢(E' × ℝ, ℂ))
    (B : ℕ → ℝ) (_hB : ∀ k, 0 < B k)
    (_hdiff : ∀ k : ℕ, ∀ q : E' × ℝ,
      ContDiff ℝ ∞ (fun x : Λ ↦ iteratedFDeriv ℝ k (fun y : Λ ↦ F y q) x))
    (_hDF_eq : ∀ k : ℕ, ∀ (lam : Λ) (v : Fin k → Λ) (q : E' × ℝ),
      DF k lam v q = iteratedFDeriv ℝ k (fun y : Λ ↦ F y q) lam v)
    (_hbdd : ∀ k : ℕ, ∀ (lam : Λ) (v : Fin k → Λ),
      schwartzFunctional 1 (Module.finrank ℝ E' + 3) (DF k lam v) ≤ B k * ∏ i, ‖v i‖),
    ContDiff ℝ N (fun lam : Λ ↦ pvIntegral (F lam))
  | 0, F, DF, B, hB, hdiff, hDF_eq, hbdd => by
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from Nat.cast_zero, contDiff_zero]
    refine Differentiable.continuous (𝕜 := ℝ) fun lam₀ ↦ ?_
    let ev0 : (Λ [×0]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (ι := Fin 0) (fun _ : Fin 0 ↦ Λ) ℂ (0 : Fin 0 → Λ)
    have h0_fn : ∀ q : E' × ℝ, ContDiff ℝ ∞ (fun x : Λ ↦ F x q) := fun q ↦ by
      have heq : (fun x : Λ ↦ F x q) =
          fun x : Λ ↦ ev0 (iteratedFDeriv ℝ 0 (fun y : Λ ↦ F y q) x) := by
        ext x
        dsimp [ev0]
      rw [heq]
      exact ev0.contDiff.comp (hdiff 0 q)
    obtain ⟨L, hL, _⟩ := hasFDerivAt_pvIntegral F
      (fun lam q ↦ fderiv ℝ (fun x : Λ ↦ F x q) lam)
      (fun lam v ↦ DF 1 lam ![v]) zero_lt_one (hB 1)
      (fun lam _ q ↦ ((h0_fn q).differentiable (by decide) lam).hasFDerivAt)
      (fun lam _ v q ↦ by
        rw [hDF_eq 1 lam ![v] q, iteratedFDeriv_one_apply]
        rfl)
      (fun lam _ v ↦ by simpa using hbdd 1 lam ![v])
    exact hL.differentiableAt
  | N + 1, F, DF, B, hB, hdiff, hDF_eq, hbdd => by
    let ev0 : (Λ [×0]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (ι := Fin 0) (fun _ : Fin 0 ↦ Λ) ℂ (0 : Fin 0 → Λ)
    have h0_fn : ∀ q : E' × ℝ, ContDiff ℝ ∞ (fun x : Λ ↦ F x q) := fun q ↦ by
      have heq : (fun x : Λ ↦ F x q) =
          fun x : Λ ↦ ev0 (iteratedFDeriv ℝ 0 (fun y : Λ ↦ F y q) x) := by
        ext x
        dsimp [ev0]
      rw [heq]
      exact ev0.contDiff.comp (hdiff 0 q)
    have hstep : ∀ lam₀ : Λ,
        ∃ L : Λ →L[ℝ] ℂ, HasFDerivAt (fun lam : Λ ↦ pvIntegral (F lam)) L lam₀ ∧
          ∀ v : Λ, L v = pvIntegral (DF 1 lam₀ ![v]) := fun lam₀ ↦
      hasFDerivAt_pvIntegral F
        (fun lam q ↦ fderiv ℝ (fun x : Λ ↦ F x q) lam)
        (fun lam v ↦ DF 1 lam ![v]) zero_lt_one (hB 1)
        (fun lam _ q ↦ ((h0_fn q).differentiable (by decide) lam).hasFDerivAt)
        (fun lam _ v q ↦ by
          rw [hDF_eq 1 lam ![v] q, iteratedFDeriv_one_apply]
          rfl)
        (fun lam _ v ↦ by simpa using hbdd 1 lam ![v])
    have hdiff_pv : Differentiable ℝ (fun lam : Λ ↦ pvIntegral (F lam)) := fun lam₀ ↦
      (hstep lam₀).choose_spec.1.differentiableAt
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨hdiff_pv, fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
    let b := Module.finBasis ℝ Λ
    have hfderiv_eq : fderiv ℝ (fun lam : Λ ↦ pvIntegral (F lam)) =
        fun lam : Λ ↦
          ∑ i, (b.coord i).toContinuousLinearMap.smulRight (pvIntegral (DF 1 lam ![b i])) := by
      ext lam v
      obtain ⟨L, hL, hLv⟩ := hstep lam
      rw [hL.fderiv, hLv, FunLike.coe_sum]
      simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', b.coord_apply]
      let L_lin : Λ →ₗ[ℝ] ℂ :=
        { toFun := fun w ↦ pvIntegral (DF 1 lam ![w])
          map_add' := fun w₁ w₂ ↦ by
            rw [← hLv (w₁ + w₂), map_add, hLv w₁, hLv w₂]
          map_smul' := fun c w ↦ by
            rw [← hLv (c • w), map_smul, hLv w, RingHom.id_apply] }
      conv_lhs => rw [← b.sum_repr v]
      change L_lin (∑ i, b.repr v i • b i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    rw [hfderiv_eq]
    refine ContDiff.sum fun i _ ↦ ?_
    refine (ContinuousLinearMap.smulRightL ℝ Λ ℂ
      (b.coord i).toContinuousLinearMap).contDiff.comp ?_
    refine contDiff_nat_pvIntegral N
      (fun lam ↦ DF 1 lam ![b i])
      (fun k lam v ↦ DF (k + 1) lam (Fin.snoc v (b i)))
      (fun k ↦ B (k + 1) * (‖b i‖ + 1))
      (fun k ↦ by have := hB (k + 1); positivity)
      (fun k q ↦ ?_)
      (fun k lam v q ↦ ?_)
      (fun k lam v ↦ ?_)
    · let evalBi :=
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin k ↦ Λ) (Λ →L[ℝ] ℂ) ℂ
          (ContinuousLinearMap.apply ℝ ℂ (b i))).comp
        (continuousMultilinearCurryRightEquiv' ℝ k Λ ℂ).toLinearIsometry.toContinuousLinearMap
      have heq_fn : (fun x : Λ ↦ iteratedFDeriv ℝ k (fun y : Λ ↦ DF 1 y ![b i] q) x) =
          fun x : Λ ↦ evalBi (iteratedFDeriv ℝ (k + 1) (fun y : Λ ↦ F y q) x) := by
        ext x v
        have hfn_eq : (fun y : Λ ↦ DF 1 y ![b i] q) =
            fun y : Λ ↦ fderiv ℝ (fun z : Λ ↦ F z q) y (b i) := by
          ext y
          rw [hDF_eq 1 y ![b i] q, iteratedFDeriv_one_apply]
          rfl
        rw [hfn_eq, iteratedFDeriv_apply_const k
          ((h0_fn q).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)) (b i) x v]
        have hsucc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := fun y : Λ ↦ F y q) (x := x)
          (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Λ) v (b i))
        rw [Fin.snoc_last, Fin.init_snoc] at hsucc
        exact hsucc.symm
      rw [heq_fn]
      exact evalBi.contDiff.comp (hdiff (k + 1) q)
    · have hfn_eq : (fun y : Λ ↦ DF 1 y ![b i] q) =
          fun y : Λ ↦ fderiv ℝ (fun z : Λ ↦ F z q) y (b i) := by
        ext y
        rw [hDF_eq 1 y ![b i] q, iteratedFDeriv_one_apply]
        rfl
      have h1 := hDF_eq (k + 1) lam (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Λ) v (b i)) q
      rw [h1, iteratedFDeriv_succ_apply_right, hfn_eq,
        iteratedFDeriv_apply_const k
          ((h0_fn q).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)) (b i) lam v]
      rw [Fin.snoc_last, Fin.init_snoc]
    · have hsnoc : (∏ j : Fin (k + 1), ‖Fin.snoc (α := fun _ : Fin (k + 1) ↦ Λ) v (b i) j‖) =
          (∏ j : Fin k, ‖v j‖) * ‖b i‖ := by
        let w : Fin (k + 1) → Λ := Fin.snoc (α := fun _ : Fin (k + 1) ↦ Λ) v (b i)
        change (∏ j : Fin (k + 1), ‖w j‖) = (∏ j : Fin k, ‖v j‖) * ‖b i‖
        rw [Fin.prod_univ_castSucc]
        simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
      have hbd := hbdd (k + 1) lam (Fin.snoc v (b i))
      rw [hsnoc] at hbd
      have := hB (k + 1)
      have hprod : 0 ≤ ∏ j : Fin k, ‖v j‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      exact hbd.trans (by
        calc B (k + 1) * ((∏ j : Fin k, ‖v j‖) * ‖b i‖)
            ≤ B (k + 1) * ((∏ j : Fin k, ‖v j‖) * (‖b i‖ + 1)) := by
              gcongr
              linarith
          _ = (B (k + 1) * (‖b i‖ + 1)) * ∏ j : Fin k, ‖v j‖ := by ring)

/-- Higher-order smooth differentiation under the Cauchy principal value: if
$\lambda \mapsto F(\lambda) \in \mathcal{S}(E' \times \mathbb{R}, \mathbb{C})$ is $C^\infty$ with
all parameter derivatives represented in Schwartz space with locally uniform weighted $C^1$
bounds, then
$\lambda \mapsto \mathrm{v.p.}\int_{E' \times \mathbb{R}} \frac{1}{y} F(\lambda)(x', y)\,dx'\,dy$
is $C^\infty$ on $\Lambda$. -/
theorem contDiff_pvIntegral (F : Λ → 𝓢(E' × ℝ, ℂ))
    (DF : ∀ k : ℕ, Λ → (Fin k → Λ) → 𝓢(E' × ℝ, ℂ))
    (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hdiff : ∀ k : ℕ, ∀ q : E' × ℝ,
      ContDiff ℝ ∞ (fun x : Λ ↦ iteratedFDeriv ℝ k (fun y : Λ ↦ F y q) x))
    (hDF_eq : ∀ k : ℕ, ∀ (lam : Λ) (v : Fin k → Λ) (q : E' × ℝ),
      DF k lam v q = iteratedFDeriv ℝ k (fun y : Λ ↦ F y q) lam v)
    (hbdd : ∀ k : ℕ, ∀ (lam : Λ) (v : Fin k → Λ),
      schwartzFunctional 1 (Module.finrank ℝ E' + 3) (DF k lam v) ≤ B k * ∏ i, ‖v i‖) :
    ContDiff ℝ ∞ (fun lam : Λ ↦ pvIntegral (F lam)) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_nat_pvIntegral n F DF B hB hdiff hDF_eq hbdd

end DifferentiationUnderPV

end Papers.arxiv_2210_17413
