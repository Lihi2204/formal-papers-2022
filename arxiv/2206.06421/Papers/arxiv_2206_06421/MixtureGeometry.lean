module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-ge Xie, Peng Wang, "Repro Samples
   Method for Finite- and Large-Sample Inferences", arXiv:2206.06421 (v1),
   https://arxiv.org/abs/2206.06421. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06421.MixtureBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.FisherSnedecor.Cdf
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# Normal Mixture Spherical Perturbation and Rank-One BIC Bounds

Spherical correlation, perturbation, and rank-one modified-BIC bounds (Appendix I-C: Lemma 7,
Lemma 8, and Lemma 9) of Min-ge Xie and Peng Wang, *Repro Samples Method for Finite- and
Large-Sample Inferences* (`arXiv:2206.06421v1`), formalized under standard Lean axioms. Covers
`\label{lem::angle}`, and `\label{lem:bound_single_ustar}` (see
`Papers/arxiv_2206_06421/README.md` (`## Formalization Notes`)).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2206_06421
open MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Matrix ENNReal Topology
local notation:max "Euc(" n ")" => EuclideanSpace ℝ (Fin n)
local notation:max "stdG(" n ")" => stdGaussian (EuclideanSpace ℝ (Fin n))
local notation:max "ibeta" => regularizedIncompleteBeta
local notation:max "MA(" n ", " τ ")" => MembershipAssignment n τ
private theorem norm_sq_proj_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (K : Submodule ℝ E) (x : E) : ‖x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 +
  ‖Kᗮ.starProjection x‖ ^ 2 := by
  conv_lhs => rw [← K.starProjection_add_starProjection_orthogonal x]
  rw [norm_add_sq_real, (Submodule.mem_orthogonal K _).mp (Submodule.starProjection_apply_mem Kᗮ x)
    _ (Submodule.starProjection_apply_mem K x)]; ring
private theorem nontrivial_euc {n : ℕ} (hn : 1 ≤ n) : Nontrivial Euc(n) :=
  (Module.finrank_pos_iff (R := ℝ)).mp (by rw [finrank_euclideanSpace_fin]; omega)
private theorem half_n_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ((n - 1 : ℝ)) / 2 :=
  div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))) two_pos
section Correlations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Squared cosine similarity `⟪v₁, v₂⟫² / (‖v₁‖² ‖v₂‖²)` on a real inner product space. -/
def sqCos (v₁ v₂ : E) : ℝ := ⟪v₁, v₂⟫ ^ 2 / (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2)
/-- Signed cosine similarity `⟪v₁, v₂⟫ / (‖v₁‖ ‖v₂‖)` on a real inner product space. -/
def signedCos (v₁ v₂ : E) : ℝ := ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖)
/-- Symmetry of squared cosine similarity. -/
theorem sqCos_comm (v₁ v₂ : E) : sqCos v₁ v₂ = sqCos v₂ v₁ := by
  simp only [sqCos, real_inner_comm v₁ v₂, mul_comm (‖v₁‖ ^ 2)]
@[simp] theorem sqCos_neg_right (v₁ v₂ : E) : sqCos v₁ (-v₂) = sqCos v₁ v₂ := by simp [sqCos]
@[simp] theorem sqCos_smul_left {c : ℝ} (hc : c ≠ 0) (v₁ v₂ : E) : sqCos (c • v₁) v₂ = sqCos v₁ v₂
  := by
  simp only [sqCos, real_inner_smul_left, norm_smul, Real.norm_eq_abs]
  rw [mul_pow, mul_pow, sq_abs, mul_assoc (c ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
private theorem norm_sq_proj_span (u w : E) : ‖(ℝ ∙ u).starProjection w‖ ^
  2 = sqCos u w * ‖w‖ ^ 2 := by
  have hproj : (ℝ ∙ u).starProjection w = (⟪u, w⟫ / ‖u‖ ^ 2) • u := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self u)) ((Submodule.mem_orthogonal _ _).mpr fun z hz ↦ ?_)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz; rcases eq_or_ne u 0 with rfl | hu; · simp
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), sub_self, mul_zero]
  rcases eq_or_ne u 0 with rfl | hu; · rw [hproj]; simp [sqCos]
  rcases eq_or_ne w 0 with rfl | hw; · simp [sqCos]
  rw [hproj, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sqCos]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hw]
private theorem norm_sq_orth_span [FiniteDimensional ℝ E] (u w : E) : ‖(ℝ ∙ u)ᗮ.starProjection w‖ ^
  2 = (1 - sqCos u w) * ‖w‖ ^ 2 := by linarith [norm_sq_proj_add (ℝ ∙ u) w, norm_sq_proj_span u w]
end Correlations
/-- Squared cosine between residual projections onto `M.clusterSpanᗮ`. -/
def subspaceSqCos {n τ : ℕ} (M : MA(n, τ)) (v₁ v₂ : Euc(n)) : ℝ := sqCos (M.residProj v₁)
  (M.residProj v₂)
/-- Residual norm ratio `‖(I - H_M) u‖ / ‖u‖`. -/
def residNormRatio {n τ : ℕ} (M : MA(n, τ)) (u : Euc(n)) : ℝ := ‖M.residProj u‖ / ‖u‖
/-- Repaired spherical perturbation threshold `(1 - d / √γ) γ₁ - d / √γ` with chord `d`. -/
def perturbedThreshold (γ γ₁ : ℝ) : ℝ :=
  let d := sqrt (2 - 2 * sqrt (1 - γ ^ 2)); (1 - d / sqrt γ) * γ₁ - d / sqrt γ
/-- Rank-one modified-BIC comparison event where candidate `M` beats true `M₀` along `u_star`. -/
def rankOneBeats {n τ₀ τ : ℕ} (M₀ : MA(n, τ₀)) (M : MA(n, τ)) (lam : ℝ) (y u_star : Euc(n)) : Prop
  := ‖(M.clusterSpan ⊔ ℝ ∙ u_star)ᗮ.starProjection y‖ ^ 2 - exp (2 * lam * ((τ₀ : ℝ) - τ) * log n /
  n) * ‖(M₀.clusterSpan ⊔ ℝ ∙ u_star)ᗮ.starProjection y‖ ^ 2 + (1 - exp (2 * lam * ((τ₀ : ℝ) - τ) *
  log n / n)) < 0
@[simp] theorem subspaceSqCos_neg_left {n τ : ℕ} (M : MA(n, τ)) (v₁ v₂ : Euc(n)) :
    subspaceSqCos M (-v₁) v₂ = subspaceSqCos M v₁ v₂ := by simp [subspaceSqCos, sqCos]
private theorem meas_sqCos {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f g : Ω →
  E} (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω ↦ sqCos (f ω) (g ω)) :=
  ((continuous_inner.measurable.comp (hf.prodMk hg)).pow_const 2).div
  (((continuous_norm.measurable.comp hf).pow_const 2).mul ((continuous_norm.measurable.comp
  hg).pow_const 2))
private theorem norm_sq_orth_clusterSpan_sup {n τ : ℕ} (M : MA(n, τ)) (u x : Euc(n)) :
  ‖(M.clusterSpan ⊔ ℝ ∙ u)ᗮ.starProjection x‖ ^ 2 = (1 - subspaceSqCos M u x) * ‖M.residProj x‖ ^ 2
  := by
  set w := M.residProj u; set r := M.residProj x
  rw [Submodule.norm_sq_starProjection_orthogonal_sup_span_singleton M.clusterSpan u x]
  change ‖r‖ ^ 2 - ‖(ℝ ∙ w).starProjection x‖ ^ 2 = _
  have horth_uw : ⟪M.hatProj x, w⟫ = 0 := (Submodule.mem_orthogonal M.clusterSpan w).mp
    (Submodule.starProjection_apply_mem M.clusterSpanᗮ u) _ (Submodule.starProjection_apply_mem
    M.clusterSpan x)
  have hhat0 : (ℝ ∙ w).starProjection (M.hatProj x) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) ((Submodule.mem_orthogonal _ _).mpr
      fun z hz ↦ by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz; rw [sub_zero,
        real_inner_smul_left, real_inner_comm, horth_uw, mul_zero])
  rw [show (ℝ ∙ w).starProjection x = (ℝ ∙ w).starProjection r by
      conv_lhs => rw [← M.hatProj_add_residProj x, map_add, hhat0, zero_add],
    norm_sq_proj_span w r, subspaceSqCos]; ring
private theorem stdG_ae_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] : ∀ᵐ u ∂(stdGaussian
  E), u ≠ 0 := by
  rw [ae_iff, show {u : E | ¬ u ≠ 0} = {0} by ext; simp, stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_eq_zero.mpr (measure_singleton (0 : E)), lintegral_zero_measure]
/-- Disproof of the printed signed-cosine inequality on `EuclideanSpace ℝ (Fin 3)` (`γ = 1`). -/
theorem lemma7_printed_unsquared_counterexample :
    let E₃ := Euc(3); let M₀ : MA(3, 1) := ⟨fun _ ↦ 0, fun k ↦ ⟨0, Subsingleton.elim _ k⟩⟩
    let σ₀ : Fin 1 → ℝ := fun _ ↦ 1; let μ := (stdG(3)).prod (stdG(3))
    μ.real {p : E₃ × E₃ | signedCos (M₀.mixtureNoiseVec σ₀ p.1) p.2 > 1 - (1 : ℝ) ^ 2} ≤ 1 / 2 ∧ ¬
      (μ.real {p : E₃ × E₃ | signedCos (M₀.mixtureNoiseVec σ₀ p.1) p.2 > 1 - (1 : ℝ) ^ 2} > (1 : ℝ)
      ^ (3 - 2) * arcsin 1 / (3 - 1 : ℝ)) := by
  intro E₃ M₀ σ₀ μ; let _ : IsProbabilityMeasure μ := inferInstance
  set A := {p : E₃ × E₃ | 0 < ⟪p.1, p.2⟫}
  have hsub : {p : E₃ × E₃ | signedCos (M₀.mixtureNoiseVec σ₀ p.1) p.2 > 1 - (1 : ℝ) ^ 2} ⊆ A :=
    fun ⟨u, v⟩ h ↦ by
      simp only [A, mem_ofPred_eq, σ₀, MembershipAssignment.mixtureNoiseVec_const, one_smul,
        one_pow, sub_self, signedCos, gt_iff_lt] at h ⊢; by_contra hle
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by positivity))) h
  have hAm : MeasurableSet A := measurableSet_lt measurable_const continuous_inner.measurable
  set T : E₃ × E₃ → E₃ × E₃ := Prod.map id ⇑(LinearIsometryEquiv.neg ℝ : E₃ ≃ₗᵢ[ℝ] E₃)
  have hTA : μ.real (T ⁻¹' A) = μ.real A := by
    rw [measureReal_def, ← Measure.map_apply (by fun_prop) hAm, show μ.map T = μ by
      dsimp only [μ, T]; rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),
        Measure.map_id, stdGaussian_map (LinearIsometryEquiv.neg ℝ)], ← measureReal_def]
  have hdisj : Disjoint A (T ⁻¹' A) := disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ by
    change 0 < ⟪u, v⟫ at h1; change 0 < ⟪u, -v⟫ at h2; rw [inner_neg_right] at h2; linarith
  have hle_half : μ.real {p : E₃ × E₃ | signedCos (M₀.mixtureNoiseVec σ₀ p.1) p.2 > 1 - (1 : ℝ) ^
    2} ≤ 1 / 2 := (measureReal_mono hsub).trans <| by
    linarith [hTA, measureReal_union (μ := μ) hdisj (hAm.preimage (by fun_prop))
      (measure_ne_top μ _) (measure_ne_top μ _),
      (measureReal_mono (subset_univ (A ∪ T ⁻¹' A))).trans_eq (probReal_univ (μ := μ))]
  rw [arcsin_one]; refine ⟨hle_half, ?_⟩; norm_num at hle_half ⊢; linarith [pi_gt_three]
private theorem ibeta_sin_sq {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ π / 2) : ibeta
  ((m : ℝ) / 2) (1 / 2) (sin θ ^ 2) = (2 * ∫ s in (0 : ℝ)..θ, sin s ^ (m - 1)) / beta ((m : ℝ) / 2)
  (1 / 2) := by
  have ha : 0 < (m : ℝ) / 2 := (by positivity); have hb : (0 : ℝ) < 1 / 2 := (by norm_num)
  let B := beta ((m : ℝ) / 2) (1 / 2); let f := fun s : ℝ ↦ 2 * sin s ^ (m - 1) / B
  let F := fun s : ℝ ↦ ibeta ((m : ℝ) / 2) (1 / 2) (sin s ^ 2)
  have hrp {x a : ℝ} (hx : 0 < x) : (x ^ 2) ^ (a - 1) * x = x ^ (2 * a - 1) :=
    (by rw [← rpow_two, ← rpow_mul hx.le, ← rpow_add_one hx.ne']; congr 1; ring)
  have hF_deriv : ∀ s ∈ Ioo 0 θ, HasDerivAt F (f s) s := fun s hs ↦ by
    have hsin : 0 < sin s := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, hθ₁, pi_pos])
    have hcos : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], hs.2.trans_le hθ₁⟩
    have h1 := hasDerivAt_regularizedIncompleteBeta ha hb (sq_pos_of_pos hsin)
      (by nlinarith [sin_sq_add_cos_sq s, sq_pos_of_pos hcos])
    have h2 : HasDerivAt (fun u : ℝ ↦ sin u ^ 2) (2 * sin s * cos s) s := by
      simpa [Function.comp_def, mul_assoc] using (by simpa using hasDerivAt_pow 2 (sin s) :
        HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * sin s) (sin s)).comp s (hasDerivAt_sin s)
    refine (h1.comp s h2).congr_deriv ?_; dsimp [f]
    rw [show 1 - sin s ^ 2 = cos s ^ 2 by linarith [sin_sq_add_cos_sq s],
      show ((sin s ^ 2) ^ ((m : ℝ) / 2 - 1) * (cos s ^ 2) ^ ((1 : ℝ) / 2 - 1) / B) * (2 * sin s *
        cos s) = 2 * (((sin s ^ 2) ^ ((m : ℝ) / 2 - 1) * sin s) *
          ((cos s ^ 2) ^ ((1 : ℝ) / 2 - 1) * cos s)) / B by ring,
      hrp hsin, hrp hcos, show 2 * ((1 : ℝ) / 2) - 1 = 0 by norm_num, rpow_zero, mul_one,
      show 2 * ((m : ℝ) / 2) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm]; ring, rpow_natCast]
  have hftc : (∫ y in (0 : ℝ)..θ, f y) = F θ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ₀
      ((continuous_regularizedIncompleteBeta ha.ne' (1 / 2)).comp
        (continuous_sin.pow 2)).continuousOn
      hF_deriv (Continuous.intervalIntegrable (by fun_prop) 0 θ)
  rw [show F 0 = 0 by dsimp [F]; rw [sin_zero, zero_pow two_ne_zero]; exact
    regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' (1 / 2) le_rfl, sub_zero] at hftc
  change F θ = _; rw [← hftc]; dsimp only [f, B]; simp only [div_eq_mul_inv,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
private theorem beta_half_sin_pow {m : ℕ} (hm : 1 ≤ m) : beta ((m : ℝ) / 2) (1 / 2) = 2 * ∫ s in (0
  : ℝ)..(π / 2), sin s ^ (m - 1) := by
  have ha : 0 < (m : ℝ) / 2 := (by positivity); have h := ibeta_sin_sq hm (by positivity) le_rfl
  rw [sin_pi_div_two, one_pow, regularizedIncompleteBeta_eq_one_of_one_le ha.le (by norm_num)
    le_rfl] at h; linarith [(div_eq_iff (beta_pos ha (by norm_num)).ne').mp h.symm]
private theorem integral_pow_pred {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) : (∫ s in (0 : ℝ)..θ, s ^ (m - 1)) =
  θ ^ m / m := by
  rw [integral_pow, zero_pow (by omega), sub_zero, Nat.sub_add_cancel hm,
    show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub hm]; ring]
private theorem ibeta_sin_sq_le_pow {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : ibeta
  ((m : ℝ) / 2) (1 / 2) (sin θ ^ 2) ≤ θ ^ m := by
  let B := beta ((m : ℝ) / 2) (1 / 2); have hB : 0 < B := beta_pos (by positivity) (by norm_num)
  rw [ibeta_sin_sq hm hθ.1.le hθ.2.le]
  have hmono := intervalIntegral.integral_mono_on hθ.1.le ((continuous_sin.pow (m -
    1)).intervalIntegrable (μ := volume) 0 θ) ((continuous_pow (m - 1)).intervalIntegrable (μ :=
    volume) 0 θ) fun s hs ↦ pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hs.1
      (by linarith [hs.2, hθ.2, pi_pos])) (sin_le hs.1) (m - 1)
  rw [integral_pow_pred hm θ] at hmono
  have hden_ge : 2 / (m : ℝ) ≤ B := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt (fun u : ℝ ↦ sin u ^ m / (m : ℝ)) (sin s ^
      (m - 1) * cos s) s := fun s _ ↦ (((hasDerivAt_sin s).pow m).div_const (m : ℝ)).congr_deriv
        (by field_simp [(by positivity : (m : ℝ) ≠ 0)])
    have hle : (∫ s in (0 : ℝ)..(π / 2), sin s ^ (m - 1) * cos s) ≤ ∫ s in (0 : ℝ)..(π / 2), sin s
      ^ (m - 1) := intervalIntegral.integral_mono_on (by positivity)
        (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
        (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)) fun s hs ↦ mul_le_of_le_one_right
          (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, pi_pos])) _)
          (cos_le_one s)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)),
      sin_pi_div_two, sin_zero, one_pow, zero_pow (by omega), zero_div, sub_zero] at hle
    linarith [beta_half_sin_pow hm, mul_le_mul_of_nonneg_left hle two_pos.le,
      show 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) by ring]
  have hm_pos : (0 : ℝ) < m := (by positivity); have hθ_pos : 0 < θ ^ m := pow_pos hθ.1 m
  exact (div_le_div_of_nonneg_right (by rwa [mul_div_assoc, mul_le_mul_iff_right₀ two_pos] :
      2 * (∫ s in (0 : ℝ)..θ, sin s ^ (m - 1)) ≤ 2 * θ ^ m / m) hB.le).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq
      (by field_simp [hm_pos.ne']))
private theorem ibeta_sq_gt_arcsin {m : ℕ} (hm : 2 ≤ m) {γ : ℝ} (hγ : γ ∈ Ioc 0 1) : γ ^ (m - 1) *
  arcsin γ / m < ibeta ((m : ℝ) / 2) (1 / 2) (γ ^ 2) := by
  have hγ₀ := hγ.1; set θ := arcsin γ; have hθ₀ := arcsin_pos.mpr hγ₀
  have hθ₁ := (arcsin_mem_Icc γ).2; have hsinθ : sin θ = γ := sin_arcsin (by linarith) hγ.2
  rw [← hsinθ, ibeta_sin_sq (by omega) hθ₀.le hθ₁, hsinθ]
  let B := beta ((m : ℝ) / 2) (1 / 2); have hB : 0 < B := beta_pos (by positivity) (by norm_num)
  have hsin_gt : ∀ {s : ℝ}, s ∈ Ioo 0 θ → γ / θ * s < sin s := fun {s} hs ↦ by
    have hconc := strictConcaveOn_sin_Icc.2 (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 π)
      (⟨hθ₀.le, by linarith [pi_pos]⟩ : θ ∈ Icc 0 π) (ne_of_lt hθ₀)
      (by rw [sub_pos, div_lt_one hθ₀]; exact hs.2) (div_pos hs.1 hθ₀) (by ring)
    simp only [sin_zero, hsinθ, smul_eq_mul, mul_zero, zero_add] at hconc
    rwa [div_mul_cancel₀ s hθ₀.ne', show s / θ * γ = γ / θ * s by ring] at hconc
  have hlt : (∫ s in (0 : ℝ)..θ, (γ / θ * s) ^ (m - 1)) < ∫ s in (0 : ℝ)..θ, sin s ^ (m - 1) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hθ₀ (by fun_prop)
      (by fun_prop) (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · rw [div_mul_cancel₀ _ hθ₀.ne', hsinθ]
        · exact pow_le_pow_left₀ (mul_nonneg (by positivity) hs.1.le)
            (hsin_gt ⟨hs.1, hs_lt⟩).le (m - 1))
      ⟨θ / 2, ⟨by positivity, by linarith⟩, pow_lt_pow_left₀
        (hsin_gt ⟨by positivity, by linarith⟩) (by positivity) (by omega)⟩
  simp_rw [mul_pow] at hlt
  rw [intervalIntegral.integral_const_mul, integral_pow_pred (by omega) θ, div_pow,
    show θ ^ m = θ ^ (m - 1) * θ by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
    show (γ ^ (m - 1) / θ ^ (m - 1)) * (θ ^ (m - 1) * θ / m) = γ ^ (m - 1) * θ / m by
      rw [div_mul_div_comm, show γ ^ (m - 1) * (θ ^ (m - 1) * θ) = θ ^ (m - 1) * (γ ^ (m - 1) * θ)
        by ring, mul_div_mul_left _ _ (pow_ne_zero _ hθ₀.ne')]] at hlt
  have hden_le : B ≤ 2 := by
    have hle := intervalIntegral.integral_mono_on (by positivity)
      ((continuous_sin.pow (m - 1)).intervalIntegrable (μ := volume) 0 (π / 2))
      (continuous_sin.intervalIntegrable (μ := volume) 0 (π / 2)) fun s hs ↦ by
        simpa using pow_le_pow_of_le_one (sin_nonneg_of_nonneg_of_le_pi hs.1
          (by linarith [hs.2, pi_pos])) (sin_le_one s) (by omega : 1 ≤ m - 1)
    simp only [Pi.pow_apply] at hle; rw [integral_sin, cos_zero, cos_pi_div_two] at hle
    linarith [beta_half_sin_pow (by omega : 1 ≤ m)]
  exact (show γ ^ (m - 1) * θ / m = (2 * γ ^ (m - 1) * θ / m) / 2 by ring).trans_le
    (div_le_div_of_nonneg_left (by positivity) hB hden_le) |>.trans_lt (div_lt_div_of_pos_right
      (by linarith [mul_lt_mul_of_pos_left hlt two_pos,
        show 2 * (γ ^ (m - 1) * θ / m) = 2 * γ ^ (m - 1) * θ / m by ring]) hB)
private theorem hasLaw_sqCos_stdG {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] (hd : 2 ≤
  Module.finrank ℝ F) {w : F} (hw : w ≠ 0) : HasLaw (fun u : F ↦ sqCos w u) (betaMeasure (1 / 2)
  (((Module.finrank ℝ F : ℝ) - 1) / 2)) (stdGaussian F) := by
  have _ : Nontrivial F := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  let v : F := ‖w‖⁻¹ • w; have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hw
  let e : sphere (0 : F) 1 := ⟨v, by simp [hv_norm]⟩
  have hlaw := ((⟨aemeasurable_id, Measure.map_id⟩ : HasLaw (id : F → F) (stdGaussian F)
    (stdGaussian F)).sphereDirection_stdGaussian e).sq_inner_uniformSphereMeasure hd v
  rw [hv_norm, one_pow, show (fun x : ℝ ↦ (1 : ℝ) * x) = id from funext one_mul,
    Measure.map_id] at hlaw
  refine ⟨(meas_sqCos (f := fun _ : F ↦ w) (g := fun u ↦ u) measurable_const
    measurable_id).aemeasurable, (Measure.map_congr (g := fun u : F ↦ sqCos w u) ?_).symm.trans
    hlaw.map_eq⟩; filter_upwards [stdG_ae_ne_zero (E := F)] with u hu
  rw [id_eq, coe_sphereDirection_of_ne_zero e hu, NormedSpace.normalize]
  simp only [v, real_inner_smul_left, real_inner_smul_right, sqCos]
  field_simp [norm_ne_zero_iff.mpr hw, norm_ne_zero_iff.mpr hu]
private theorem submodule_sqCos_gt {n : ℕ} (K : Submodule ℝ Euc(n))
    (hnt : 2 ≤ n - Module.finrank ℝ K) {v : Euc(n)} (hv : Kᗮ.starProjection v ≠ 0) {γ₁ : ℝ}
    (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) :
    1 - 2 * (arccos γ₁) ^ (n - Module.finrank ℝ K - 1) <
      (stdG(n)).real {u | sqCos (Kᗮ.starProjection u) (Kᗮ.starProjection v) < γ₁ ^ 2} := by
  let W := Kᗮ
  let w₀ : W := ⟨Kᗮ.starProjection v, Submodule.starProjection_apply_mem W v⟩
  have hU : HasLaw (id : Euc(n) → Euc(n)) stdG(n) stdG(n) := ⟨aemeasurable_id, Measure.map_id⟩
  have hfin_W : Module.finrank ℝ ↥W = n - Module.finrank ℝ K := by
    have h := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h; dsimp only [W]; omega
  set m : ℕ := n - Module.finrank ℝ K - 1
  have hm : 1 ≤ m := by omega
  have hlaw_W := hasLaw_sqCos_stdG (F := W) (by rw [hfin_W]; omega)
    (fun h ↦ hv (congrArg Subtype.val h))
  rw [show ((Module.finrank ℝ W : ℝ) - 1) / 2 = (m : ℝ) / 2 by
    rw [hfin_W, show n - Module.finrank ℝ K = m + 1 by omega]; push_cast; ring] at hlaw_W
  have hfun_eq : (fun u : Euc(n) ↦ sqCos w₀ (W.orthogonalProjectionOnto (id u))) =
      fun u ↦ sqCos (Kᗮ.starProjection u) (Kᗮ.starProjection v) := funext fun u ↦ by
    rw [sqCos_comm (Kᗮ.starProjection u)]; simp only [sqCos, id_eq, Submodule.coe_inner]
    rw [← Submodule.norm_coe w₀, ← Submodule.norm_coe (W.orthogonalProjectionOnto u)]; rfl
  have hlaw_sub : HasLaw (fun u : Euc(n) ↦ sqCos (Kᗮ.starProjection u) (Kᗮ.starProjection v))
      (betaMeasure (1 / 2) ((m : ℝ) / 2)) stdG(n) :=
    hfun_eq ▸ hlaw_W.fun_comp (hU.orthogonalProjectionOnto_stdGaussian W)
  rw [show {u : Euc(n) | sqCos (Kᗮ.starProjection u) (Kᗮ.starProjection v) < γ₁ ^ 2} =
      {u | 1 - γ₁ ^ 2 < 1 - sqCos (Kᗮ.starProjection u) (Kᗮ.starProjection v)}
      by ext; simp only [mem_ofPred_eq]; constructor <;> intro <;> linarith,
    hlaw_sub.one_sub_betaMeasure.measureReal_eq (p := fun y : ℝ ↦ 1 - γ₁ ^ 2 < y) measurableSet_Ioi,
    show {y : ℝ | 1 - γ₁ ^ 2 < y} = Ioi (1 - γ₁ ^ 2) from rfl,
    measureReal_Ioi_betaMeasure (by positivity) (by norm_num)]
  set θ : ℝ := arccos γ₁; have hθ_pos : 0 < θ := arccos_pos.mpr hγ₁.2
  rw [← show sin θ ^ 2 = 1 - γ₁ ^ 2 by rw [sin_arccos, sq_sqrt (by nlinarith [hγ₁.1, hγ₁.2])]]
  linarith [ibeta_sin_sq_le_pow hm ⟨hθ_pos, arccos_lt_pi_div_two.mpr hγ₁.1⟩, pow_pos hθ_pos m]
/-- Repaired first angle bound under `U ~ N(0, I_n)` (`2 ≤ n - τ`, `M.residProj v ≠ 0`). -/
theorem lemma7_subspaceSqCos_gt {n τ : ℕ} (hnt : 2 ≤ n - τ) (M : MA(n, τ)) {v : Euc(n)} (hv :
  M.residProj v ≠ 0) {γ₁ : ℝ} (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) : 1 - 2 * (arccos γ₁) ^ (n - τ - 1) <
  (stdG(n)).real {u | subspaceSqCos M u v < γ₁ ^ 2} := by
  have h := submodule_sqCos_gt M.clusterSpan (by rw [M.finrank_clusterSpan]; exact hnt) hv hγ₁
  rw [M.finrank_clusterSpan] at h
  exact h
private theorem hasLaw_prod_sqCos {n τ₀ : ℕ} (hn : 2 ≤ n) (M₀ : MA(n, τ₀)) {σ₀ : Fin τ₀ → ℝ} (hσ₀ :
  ∀ k, 0 < σ₀ k) : HasLaw (fun p : Euc(n) × Euc(n) ↦ (p.1, sqCos (M₀.mixtureNoiseVec σ₀ p.1) p.2))
  ((stdG(n)).prod (betaMeasure (1 / 2) (((n - 1 : ℝ)) / 2))) ((stdG(n)).prod stdG(n)) := by
  have _ := nontrivial_euc (n := n) (by omega); have hb_pos := half_n_sub_one_pos hn
  set ν := betaMeasure (1 / 2) (((n - 1 : ℝ)) / 2)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta (by norm_num) hb_pos
  set Φ : Euc(n) × Euc(n) → Euc(n) × ℝ := fun p ↦ (p.1, sqCos (M₀.mixtureNoiseVec σ₀ p.1) p.2)
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk (meas_sqCos ((M₀.continuous_mixtureNoiseVec
    σ₀).measurable.comp measurable_fst) measurable_snd)
  refine ⟨hΦ_meas.aemeasurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hΦ_meas (hs.prod ht), Measure.prod_apply (hΦ_meas (hs.prod ht)),
    lintegral_congr_ae (g := s.indicator fun _ ↦ ν t) ?_, lintegral_indicator hs, lintegral_const,
    Measure.restrict_apply_univ, mul_comm]
  filter_upwards [stdG_ae_ne_zero (E := Euc(n))] with u hu; by_cases hus : u ∈ s
  · have hmap := (hasLaw_sqCos_stdG (F := Euc(n)) (by rw [finrank_euclideanSpace_fin]; omega)
      (M₀.mixtureNoiseVec_ne_zero hσ₀ hu)).map_eq
    rw [finrank_euclideanSpace_fin] at hmap; rw [show Prod.mk u ⁻¹' (Φ ⁻¹' (s ×ˢ t)) =
        (fun u' : Euc(n) ↦ sqCos (M₀.mixtureNoiseVec σ₀ u) u') ⁻¹' t by ext; simp [Φ, hus],
      ← Measure.map_apply (meas_sqCos (f := fun _ : Euc(n) ↦ M₀.mixtureNoiseVec σ₀ u) (g := fun u'
        ↦ u') measurable_const measurable_id) ht, hmap, indicator_of_mem hus]
  · rw [show Prod.mk u ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ by ext; simp [Φ, hus], measure_empty,
      indicator_of_notMem hus]
private theorem ibeta_one_sub_sq_lt {n : ℕ} (hn : 3 ≤ n) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) : ibeta
  (1 / 2) (((n - 1 : ℝ)) / 2) (1 - γ ^ 2) < 1 - γ ^ (n - 2) * arcsin γ / (n - 1 : ℝ) := by
  set m : ℕ := n - 1; have hm0 : 0 < m := by omega
  have hm_cast : (n - 1 : ℝ) = (m : ℝ) := (by rw [show n = m + 1 by omega]; push_cast; ring)
  rw [hm_cast, regularizedIncompleteBeta_symm (by norm_num) (by positivity : 0 < (m : ℝ) / 2),
    show 1 - (1 - γ ^ 2) = γ ^ 2 by ring, show n - 2 = m - 1 by omega]
  linarith [ibeta_sq_gt_arcsin (by omega : 2 ≤ m) hγ]
/-- Repaired second angle bound on `N(0, I_n) ⊗ N(0, I_n)` (`3 ≤ n`, `0 < σ₀ k`, `γ ∈ (0, 1]`). -/
theorem lemma7_sqCos_gt {n τ₀ : ℕ} (hn : 3 ≤ n) (M₀ : MA(n, τ₀)) {σ₀ : Fin τ₀ → ℝ} (hσ₀ : ∀ k, 0 <
  σ₀ k) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) : γ ^ (n - 2) * arcsin γ / (n - 1 : ℝ) < ((stdG(n)).prod
  stdG(n)).real {p | sqCos (M₀.mixtureNoiseVec σ₀ p.1) p.2 > 1 - γ ^ 2} := by
  have hpair := hasLaw_prod_sqCos (by omega) M₀ hσ₀
  have hb := half_n_sub_one_pos (n := n) (by omega)
  let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) hb
  have hlaw_snd := (measurePreserving_snd (μ := stdG(n)) (ν := betaMeasure (1 / 2) (((n - 1 : ℝ)) /
    2))).hasLaw.fun_comp hpair
  rw [hlaw_snd.measureReal_eq (p := fun y : ℝ ↦ y > 1 - γ ^ 2) measurableSet_Ioi, show {y : ℝ | y >
    1 - γ ^ 2} = Ioi (1 - γ ^ 2) from rfl,
    measureReal_Ioi_betaMeasure (by norm_num) hb]; linarith [ibeta_one_sub_sq_lt hn hγ]
/-- Independence of `subspaceSqCos M U v` and `sqCos (M₀.mixtureNoiseVec σ₀ U) U*` (`2 ≤ n`). -/
theorem lemma7_indepFun {n τ τ₀ : ℕ} (hn : 2 ≤ n) (M : MA(n, τ)) (M₀ : MA(n, τ₀)) {σ₀ : Fin τ₀ → ℝ}
  (hσ₀ : ∀ k, 0 < σ₀ k) (v : Euc(n)) : IndepFun (fun p ↦ subspaceSqCos M p.1 v) (fun p ↦ sqCos
  (M₀.mixtureNoiseVec σ₀ p.1) p.2) ((stdG(n)).prod stdG(n)) := by
  have hpair := hasLaw_prod_sqCos hn M₀ hσ₀; have hb_pos := half_n_sub_one_pos hn
  let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) hb_pos
  have hindep_fst := (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw
    (measurePreserving_snd.hasLaw.fun_comp hpair)).mpr hpair
  have hsub_meas : Measurable (fun u : Euc(n) ↦ subspaceSqCos M u v) := meas_sqCos (f := fun u :
    Euc(n) ↦ M.residProj u) (g := fun _ ↦ M.residProj v) M.residProj.continuous.measurable
    measurable_const
  simpa only [Function.comp_def, id_eq] using hindep_fst.comp hsub_meas measurable_id
/-- Counterexample on `EuclideanSpace ℝ (Fin 6)` to the printed threshold (`γ = 1 / 100`). -/
theorem lemma8_printed_counterexample : ∃ (M : MA(6, 2)) (v u us : Euc(6)),
      let γ : ℝ := 1 / 100; let γ₁ : ℝ := 1 / 2
      let γt₁ : ℝ := (1 - sqrt γ) * γ₁ - sqrt (2 - 2 * sqrt (1 - γ ^ 2))
      M.residProj v ≠ 0 ∧ u ≠ 0 ∧ us ≠ 0 ∧ residNormRatio M u > sqrt γ ∧
      subspaceSqCos M u v < γt₁ ^ 2 ∧ sqCos u us > 1 - γ ^ 2 ∧ subspaceSqCos M us v > γ₁ ^ 2 := by
  let M : MA(6, 2) := ⟨fun i ↦ if i.val = 0 then 0 else 1,
    fun k ↦ by fin_cases k; exacts [⟨⟨0, by omega⟩, by simp⟩, ⟨⟨1, by omega⟩, by simp⟩]⟩
  let v : Euc(6) := WithLp.toLp 2 ![0, 1, -1, 0, 0, 0]
  let u : Euc(6) := WithLp.toLp 2 ![1000, 32, -32, 66, -66, 0]
  let us : Euc(6) := WithLp.toLp 2 ![1000, 39, -39, 66, -66, 0]
  have nsq (x : Euc(6)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]
  have ip6 (x y : Euc(6)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x
    5 * y 5 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_six, RCLike.inner_apply, conj_trivial]; ring
  have hsplit (x : Euc(6)) (hx : x 1 + x 2 + x 3 + x 4 + x 5 = 0) : M.residProj x = WithLp.toLp 2
    ![0, x 1, x 2, x 3, x 4, x 5] := by
    set r : Euc(6) := WithLp.toLp 2 ![0, x 1, x 2, x 3, x 4, x 5]
    rw [show x = M.expandClusterVec ![x 0, 0] + r by ext i; fin_cases i <;> simp [M, r],
      map_add, M.residProj_expandClusterVec, zero_add]
    refine Submodule.starProjection_eq_self_iff.mpr ((Submodule.mem_orthogonal _ _).mpr fun w hw ↦
      ?_); obtain ⟨c, rfl⟩ := (M.mem_clusterSpan_exists w).mp hw
    rw [ip6]; simp only [M, r, MembershipAssignment.expandClusterVec_apply, Fin.isValue,
      Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero]
    change c 0 * 0 + c 1 * x 1 + c 1 * x 2 + c 1 * x 3 + c 1 * x 4 + c 1 * x 5 = 0
    linear_combination c 1 * hx
  have hv_r : M.residProj v = v := (by simpa [v] using hsplit v (by norm_num [v]))
  have hu_r := hsplit u (by norm_num [u]); have hus_r := hsplit us (by norm_num [us])
  have hsg : sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hnu : ‖u‖ ^ 2 = 1010760 := (by rw [nsq]; norm_num [u])
  have hnu_r : ‖M.residProj u‖ ^ 2 = 10760 := (by rw [hu_r, nsq]; norm_num [u])
  have hnv_r : ‖M.residProj v‖ ^ 2 = 2 := (by rw [hv_r, nsq]; norm_num [v])
  refine ⟨M, v, u, us,
    fun h0 ↦ by have := congrArg (· 1) (hv_r.symm.trans h0); norm_num [v] at this,
    fun h0 ↦ by have := congrArg (· 0) h0; norm_num [u] at this,
    fun h0 ↦ by have := congrArg (· 0) h0; norm_num [us] at this, ?_, ?_, ?_, ?_⟩
  · rw [residNormRatio, gt_iff_lt, hsg, div_lt_div_iff₀ (by norm_num)
      (lt_of_le_of_ne (norm_nonneg u) fun h0 ↦ by rw [← h0] at hnu; norm_num at hnu)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by nlinarith : (1 * ‖u‖) ^ 2 < (‖M.residProj u‖ * 10) ^ 2)
  · have hsqrt1 : (99994 / 100000 : ℝ) < sqrt (1 - (1 / 100 : ℝ) ^ 2) :=
      (sqrt_sq (by norm_num : (0 : ℝ) ≤ 99994 / 100000)) ▸ sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hd_lt : sqrt (2 - 2 * sqrt (1 - (1 / 100 : ℝ) ^ 2)) < 11 / 1000 :=
      (sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 1000)) ▸ sqrt_lt_sqrt
        (by linarith [sqrt_le_one.mpr (by norm_num : 1 - (1 / 100 : ℝ) ^ 2 ≤ 1)]) (by linarith)
    have h439 : (439 / 1000 : ℝ) < (1 - sqrt (1 / 100 : ℝ)) * (1 / 2 : ℝ) - sqrt (2 - 2 * sqrt (1 -
      (1 / 100 : ℝ) ^ 2)) := by
      rw [hsg]; linarith [hd_lt, show (1 - (1 / 10 : ℝ)) * (1 / 2 : ℝ) = 9 / 20 by norm_num]
    rw [subspaceSqCos, sqCos, show ⟪M.residProj u, M.residProj v⟫ = 64 by
      rw [hu_r, hv_r, ip6]; norm_num [u, v], hnu_r, hnv_r]
    exact lt_trans (by norm_num : (64 : ℝ) ^ 2 / (10760 * 2) < (439 / 1000 : ℝ) ^ 2)
      (pow_lt_pow_left₀ h439 (by norm_num) two_ne_zero)
  · rw [sqCos, show ⟪u, us⟫ = 1011208 by rw [ip6]; norm_num [u, us], hnu,
      show ‖us‖ ^ 2 = 1011754 by rw [nsq]; norm_num [us]]; norm_num
  · rw [subspaceSqCos, sqCos, show ⟪M.residProj us, M.residProj v⟫ = 78 by
      rw [hus_r, hv_r, ip6]; norm_num [us, v],
      show ‖M.residProj us‖ ^ 2 = 11754 by rw [hus_r, nsq]; norm_num [us], hnv_r]; norm_num
/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing heteroscedastic `σ₀` breaks
squared-cosine transfer from `W` to `u`. -/
theorem lemma8_heteroscedastic_cos_counterexample :
    let M₀ : MA(2, 2) := ⟨id, fun k ↦ ⟨k, rfl⟩⟩
    let σ₀ : Fin 2 → ℝ := ![1, 2]
    let u : Euc(2) := WithLp.toLp 2 ![1, 1]
    let us : Euc(2) := WithLp.toLp 2 ![1, 2]
    let γ : ℝ := 1 / 100
    u ≠ 0 ∧ us ≠ 0 ∧ 1 - γ ^ 2 < sqCos (M₀.mixtureNoiseVec σ₀ u) us ∧
      sqCos u us < 1 - ((2 / 1) * γ) ^ 2 := by
  intro M₀ σ₀ u us γ
  have nsq (x : Euc(2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have ip2 (x y : Euc(2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
  have hW : M₀.mixtureNoiseVec σ₀ u = us := by
    ext i; fin_cases i <;> simp [M₀, σ₀, u, us]
  refine ⟨fun h0 ↦ by have := congrArg (· 0) h0; norm_num [u] at this,
    fun h0 ↦ by have := congrArg (· 0) h0; norm_num [us] at this, ?_, ?_⟩
  · rw [hW, sqCos, real_inner_self_eq_norm_sq, show ‖us‖ ^ 2 = 5 by rw [nsq]; norm_num [us]]
    norm_num [γ]
  · rw [sqCos, show ⟪u, us⟫ = 3 by rw [ip2]; norm_num [u, us],
      show ‖u‖ ^ 2 = 2 by rw [nsq]; norm_num [u],
      show ‖us‖ ^ 2 = 5 by rw [nsq]; norm_num [us]]
    norm_num [γ]
/-- Repaired spherical perturbation transfer bound from `u` to `us` via `perturbedThreshold`. -/
theorem lemma8_subspaceSqCos_perturbation {n τ : ℕ} (M : MA(n, τ)) {v u us : Euc(n)} (hv :
  M.residProj v ≠ 0) (hu : u ≠ 0) (hus : us ≠ 0) {γt γ₁ : ℝ} (hγ₀ : 0 < γt) (hγ₁_le : γt ≤ 1)
  (hγ₁_nn : 0 ≤ γ₁) (hγt₁ : 0 ≤ perturbedThreshold γt γ₁) (hg : sqrt γt < residNormRatio M u) (hsub
  : subspaceSqCos M u v < (perturbedThreshold γt γ₁) ^ 2) (hcos : 1 - γt ^ 2 < sqCos u us) :
  subspaceSqCos M us v < γ₁ ^ 2 := by
  wlog hinner_nn : 0 ≤ ⟪u, us⟫ generalizing us
  · simpa [subspaceSqCos_neg_left] using this (neg_ne_zero.mpr hus)
      (by simpa [sqCos_neg_right] using hcos) (by rw [inner_neg_right]; linarith)
  let r := residNormRatio M; let d : ℝ := sqrt (2 - 2 * sqrt (1 - γt ^ 2))
  let sγ := sqrt γt; let γt₁ := perturbedThreshold γt γ₁; have hsγ : 0 < sγ := sqrt_pos.mpr hγ₀
  let eu : Euc(n) := ‖u‖⁻¹ • u; let eu' : Euc(n) := ‖us‖⁻¹ • us
  have heu : ‖eu‖ = 1 := norm_smul_inv_norm hu; have heu' : ‖eu'‖ = 1 := norm_smul_inv_norm hus
  have hdot_nn : 0 ≤ ⟪eu, eu'⟫ := by
    simp only [eu, eu', real_inner_smul_left, real_inner_smul_right]; positivity
  have hdot_gt : sqrt (1 - γt ^ 2) < ⟪eu, eu'⟫ := by
    have hsq_eq : ⟪eu, eu'⟫ ^ 2 = sqCos u us := by
      simp only [eu, eu', real_inner_smul_left, real_inner_smul_right, sqCos]
      field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hus]
    rw [← sqrt_sq hdot_nn]; exact sqrt_lt_sqrt (by nlinarith) (hsq_eq.symm ▸ hcos)
  have hdiff_lt : ‖eu' - eu‖ < d := (sqrt_sq (norm_nonneg (eu' - eu))) ▸ sqrt_lt_sqrt (sq_nonneg _)
    (by rw [norm_sub_sq_real, heu, heu', real_inner_comm eu eu']; linarith)
  have hgu : r u - d < r us := by
    have hlip : ‖M.residProj eu - M.residProj eu'‖ ≤ ‖eu' - eu‖ := by
      rw [← map_sub, ← neg_sub eu' eu, map_neg, norm_neg]; exact M.norm_residProj_le (eu' - eu)
    have hgu_eq (x : Euc(n)) : ‖M.residProj (‖x‖⁻¹ • x)‖ = r x := by
      simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, r, residNormRatio,
        inv_mul_eq_div]
    linarith [norm_sub_norm_le (M.residProj eu) (M.residProj eu'), hgu_eq u, hgu_eq us]
  have hd_lt_sγ : d < sγ := (div_lt_one hsγ).mp <| not_le.mp fun hge ↦ by
    linarith [show perturbedThreshold γt γ₁ < 0 by dsimp [perturbedThreshold]; nlinarith]
  have hgu' : 0 < r us := (by change sγ < r u at hg; linarith)
  let w : Euc(n) := ‖M.residProj v‖⁻¹ • M.residProj v; have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
  have hsq_unit {x : Euc(n)} (hrx : 0 < r x) : (|⟪‖x‖⁻¹ • x, w⟫| / r x) ^ 2 = subspaceSqCos M x v
    := by
    have hx0 : ‖x‖ ≠ 0 := fun h ↦ by simp [r, residNormRatio, h] at hrx
    have hrx0 : ‖M.residProj x‖ ≠ 0 := fun h ↦ by simp [r, residNormRatio, h] at hrx
    have horth : ⟪M.hatProj (‖x‖⁻¹ • x), w⟫ = 0 := (Submodule.mem_orthogonal M.clusterSpan w).mp
      (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem M.clusterSpanᗮ v)) _
      (Submodule.starProjection_apply_mem M.clusterSpan _)
    rw [show ⟪‖x‖⁻¹ • x, w⟫ = ⟪M.residProj (‖x‖⁻¹ • x), w⟫ by
      conv_lhs => rw [← M.hatProj_add_residProj (‖x‖⁻¹ • x), inner_add_left, horth, zero_add],
      div_pow, sq_abs]
    simp only [w, map_smul, real_inner_smul_left, real_inner_smul_right, subspaceSqCos, sqCos, r,
      residNormRatio]; field_simp [hx0, hrx0, norm_ne_zero_iff.mpr hv]
  have hau : |⟪eu, w⟫| < r u * γt₁ := ((div_lt_iff₀ (hsγ.trans hg)).mp (lt_of_pow_lt_pow_left₀ 2
    hγt₁ ((hsq_unit (hsγ.trans hg)).symm ▸ hsub))).trans_eq (mul_comm _ _)
  have hau' : |⟪eu', w⟫| < r u * γt₁ + d := by
    have htri : |⟪eu', w⟫| ≤ |⟪eu, w⟫| + |⟪eu' - eu, w⟫| :=
      (show ⟪eu', w⟫ = ⟪eu, w⟫ + ⟪eu' - eu, w⟫ by rw [inner_sub_left]; ring) ▸ abs_add_le _ _
    linarith [show |⟪eu' - eu, w⟫| ≤ ‖eu' - eu‖ by
      simpa [hw] using abs_real_inner_le_norm (eu' - eu) w]
  have hratio_lt : |⟪eu', w⟫| / r us < γ₁ := by
    rw [div_lt_iff₀ hgu']; have hge_d : d ≤ d / sγ * r u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsγ]
      exact mul_le_mul_of_nonneg_left hg.le (sqrt_nonneg _)
    nlinarith [show r u * γt₁ + d = r u * γ₁ - (d / sγ * r u) * γ₁ - (d / sγ * r u - d) by
      dsimp [γt₁, perturbedThreshold, d, sγ]; ring, mul_le_mul_of_nonneg_right hge_d hγ₁_nn,
      mul_le_mul_of_nonneg_right hgu.le hγ₁_nn]
  exact (hsq_unit hgu') ▸ pow_lt_pow_left₀ hratio_lt (div_nonneg (abs_nonneg _) hgu'.le) two_ne_zero
/-- Counterexample to the printed Beta lower bound at `n = 8, τ = 3` and both MGF steps at
`σ_min = 1, σ_max = 2`. -/
theorem lemma9_beta_step_counterexample :
    beta ((8 - 3 : ℝ) / 2) ((3 : ℝ) / 2) < (((8 - 3 : ℝ) / 2) ^ (-(3 : ℝ) / 2)) ∧
      1 < 2 * (1 / (3 * (1 : ℝ))) * (2 : ℝ) ^ 2 ∧
      1 < 2 * (1 / (3 * (1 : ℝ) ^ 2)) * (2 : ℝ) ^ 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [show (8 - 3 : ℝ) / 2 = 3 / 2 + 1 by norm_num,
    beta_add_one_left (by norm_num) (by norm_num), beta_three_halves_three_halves]
  refine lt_of_pow_lt_pow_left₀ 2 (rpow_pos_of_pos (by norm_num) _).le ?_
  rw [← rpow_natCast ((3 / 2 + 1 : ℝ) ^ (-(3 : ℝ) / 2)) 2,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2 + 1),
    show -(3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = (-3 : ℤ) by norm_num, rpow_intCast]
  norm_num; nlinarith [pi_lt_four, pi_pos]
private theorem noise_norm_sq_tail {n τ₀ : ℕ} (M₀ : MA(n, τ₀)) {σ₀ : Fin τ₀ → ℝ} {σ_max : ℝ}
  (hσ₀_pos : ∀ k, 0 < σ₀ k) (hσ₀_le : ∀ k, σ₀ k ≤ σ_max) (hσmax_pos : 0 < σ_max) (c : ℝ) :
  (stdG(n)).real {u | c < ‖M₀.mixtureNoiseVec σ₀ u‖ ^ 2} ≤ (2 / 3 : ℝ) ^ (-(n : ℝ) / 2) * exp (-c /
  (6 * σ_max ^ 2)) := by
  have hU : HasLaw (id : Euc(n) → Euc(n)) stdG(n) stdG(n) := ⟨aemeasurable_id, Measure.map_id⟩
  have hq := hU.measureReal_quad_proj_diff_add_inner_lt_le_stdGaussian (R := (⊥ : Submodule ℝ
    Euc(n))) (K := ⊤) (K₀ := ⊥) bot_le le_rfl (zero_mem _)
    hσmax_pos (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) c
  have hdim : Module.finrank ℝ ↥((⊤ : Submodule ℝ Euc(n)) ⊓ (⊥ : Submodule ℝ Euc(n))ᗮ) = n := by
    have h := (⊥ : Submodule ℝ Euc(n)).finrank_add_finrank_orthogonal
    rw [finrank_bot, zero_add, finrank_euclideanSpace_fin] at h; rwa [top_inf_eq]
  refine (measureReal_mono fun u hu ↦ ?_).trans (hq.trans_eq ?_)
  · have hle := pow_le_pow_left₀ (norm_nonneg _) (M₀.norm_mixtureNoiseVec_bounds σ₀ le_rfl (fun k ↦
      (hσ₀_pos k).le) hσ₀_le u).2 2
    rw [mul_pow] at hle
    simp only [mem_ofPred_eq, norm_zero, zero_pow two_ne_zero, id_eq, inner_zero_right, mul_zero,
      zero_add, Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_top : u ∈ ⊤),
      Submodule.eq_starProjection_of_mem_orthogonal (zero_mem (⊥ : Submodule ℝ Euc(n))) (by simp)]
    linarith [show c < ‖M₀.mixtureNoiseVec σ₀ u‖ ^ 2 from hu]
  · rw [hdim, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]; congr 2; ring
private theorem submodule_residNormRatio_tail {n : ℕ} (K : Submodule ℝ Euc(n))
    (hK_pos : 0 < Module.finrank ℝ K) (hnt : 4 < n - Module.finrank ℝ K) {γt : ℝ}
    (hγ₀ : 0 < γt) (hγ₁ : γt < 1) :
    (stdG(n)).real {u : Euc(n) | ‖Kᗮ.starProjection u‖ / ‖u‖ ≤ sqrt γt} ≤
      (2 / ((Module.finrank ℝ K : ℝ) *
        beta (((n - Module.finrank ℝ K : ℕ) : ℝ) / 2) ((Module.finrank ℝ K : ℝ) / 2))) *
        γt ^ ((((n - Module.finrank ℝ K : ℕ) : ℝ) / 2) - 1) := by
  set τ : ℕ := Module.finrank ℝ K
  let V₁ : Submodule ℝ Euc(n) := ⊥; let V₂ : Submodule ℝ Euc(n) := Kᗮ
  have hd₁ : Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ) = n - τ := by
    rw [show V₂ ⊓ V₁ᗮ = V₂ by simp [V₁]]
    have h := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h
    dsimp only [V₂, τ]; omega
  have hd₂ : Module.finrank ℝ ↥(V₂ᗮ) = τ := by
    rw [show V₂ᗮ = K from Submodule.orthogonal_orthogonal K]
  have hU : HasLaw (id : Euc(n) → Euc(n)) stdG(n) stdG(n) := ⟨aemeasurable_id, Measure.map_id⟩
  have hF := hU.fisherSnedecor_starProjection_ratio (V₁ := V₁) (V₂ := V₂)
    (by rw [hd₁]; dsimp only [τ]; omega) (by rw [hd₂]; exact hK_pos)
  rw [hd₁, hd₂] at hF; set d₁ : ℝ := ((n - τ : ℕ) : ℝ); set d₂ : ℝ := (τ : ℝ)
  have hd1_pos : 0 < d₁ := Nat.cast_pos.mpr (by dsimp only [τ]; omega)
  have hd2_pos : 0 < d₂ := Nat.cast_pos.mpr hK_pos
  set x : ℝ := (γt / d₁) / ((1 - γt) / d₂)
  have hx_pos : 0 < x := div_pos (div_pos hγ₀ hd1_pos) (div_pos (by linarith) hd2_pos)
  have hsub : {u : Euc(n) | ‖Kᗮ.starProjection u‖ / ‖u‖ ≤ sqrt γt} ⊆
      {u : Euc(n) | (‖(V₂ ⊓ V₁ᗮ).starProjection (id u)‖ ^ 2 / d₁) /
        (‖V₂ᗮ.starProjection (id u)‖ ^ 2 / d₂) ≤ x} := fun u hu ↦ by
    simp only [mem_ofPred_eq, show V₂ ⊓ V₁ᗮ = Kᗮ by simp [V₁, V₂],
      show V₂ᗮ = K from Submodule.orthogonal_orthogonal K, id_eq] at hu ⊢
    rcases eq_or_ne (K.starProjection u) 0 with h0 | hne; · simp [h0, hx_pos.le]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu0 ↦ hne (by simp [hu0])
    have hhat_pos : 0 < ‖K.starProjection u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ((div_le_iff₀ hu_pos).mp hu) 2
    rw [mul_pow, sq_sqrt hγ₀.le, norm_sq_proj_add K u] at hsq
    dsimp only [x]; rw [div_le_div_iff₀ (div_pos hhat_pos hd2_pos) (div_pos (by linarith) hd2_pos)]
    field_simp [hd1_pos.ne', hd2_pos.ne']; linarith
  let _ := isProbabilityMeasure_fisherSnedecorMeasure hd1_pos hd2_pos
  refine (measureReal_mono hsub).trans ?_
  rw [hF.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, show {y : ℝ | y ≤ x} = Iic x
    from rfl, ← cdf_eq_real, cdf_fisherSnedecorMeasure_eq hd1_pos
      hd2_pos, ite_eq_right (not_le_of_gt hx_pos), show d₁ * x / (d₂ + d₁ * x) = γt by
        dsimp [x]; field_simp [hd1_pos.ne', hd2_pos.ne', (by linarith : 1 - γt ≠ 0)]; ring]
  set a : ℝ := d₁ / 2; set b : ℝ := d₂ / 2
  have ha : 2 < a := by
    have : (4 : ℝ) < (n - τ : ℕ) := by dsimp only [τ]; exact_mod_cast hnt
    dsimp [a, d₁]; linarith
  have ha0 : 0 < a := (by linarith); have hb : 0 < b := (by dsimp [b]; positivity)
  have hb_pos : 0 < beta a b := beta_pos ha0 hb
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha0 hb ⟨hγ₀.le, hγ₁.le⟩]
  have hmono := intervalIntegral.integral_mono_on hγ₀.le (intervalIntegrable_rpow_mul_one_sub_rpow
    ha0 hb ⟨le_rfl, zero_le_one⟩ ⟨hγ₀.le, hγ₁.le⟩) ((intervalIntegrable_rpow_mul_one_sub_rpow
    one_pos hb ⟨le_rfl, zero_le_one⟩ ⟨hγ₀.le, hγ₁.le⟩).const_mul (γt ^ (a - 1))) fun t ht ↦ by
    rw [sub_self, rpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow ht.1 ht.2 (by linarith))
      (rpow_nonneg (by linarith [ht.2, hγ₁]) _)
  rw [intervalIntegral.integral_const_mul] at hmono
  have htail_le : (∫ t in (0 : ℝ)..γt, t ^ ((1 : ℝ) - 1) * (1 - t) ^ (b - 1)) ≤ 1 / b := by
    have h1 := regularizedIncompleteBeta_le_one 1 b γt
    rwa [regularizedIncompleteBeta_def_of_mem_Icc one_pos hb ⟨hγ₀.le, hγ₁.le⟩, beta_one_left hb,
      div_le_one (div_pos one_pos hb)] at h1
  refine (div_le_div_of_nonneg_right (hmono.trans (mul_le_mul_of_nonneg_left htail_le
    (by positivity))) hb_pos.le).trans_eq ?_
  rw [show 1 / b = 2 / d₂ by dsimp [b]; ring, mul_div_assoc, div_div]; ring
private theorem proj_sup_sq_le {n : ℕ} (K : Submodule ℝ Euc(n)) {us w : Euc(n)} {γ : ℝ} (hcos : 1 -
  γ ^ 2 < sqCos w us) : ‖(K ⊔ ℝ ∙ us)ᗮ.starProjection w‖ ^ 2 ≤ (γ * ‖w‖) ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_orthogonal_sup_le K us
    w) 2; rw [norm_sq_orth_span us w, sqCos_comm us w] at h1
  rw [mul_pow]; exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
private theorem proj_sup_data_sq_le {n τ₀ : ℕ} (M₀ : MA(n, τ₀)) (μ₀ σ₀ : Fin τ₀ → ℝ) {u us :
  Euc(n)} {γ : ℝ} (hcos : 1 - γ ^ 2 < sqCos (M₀.mixtureNoiseVec σ₀ u) us) : ‖(M₀.clusterSpan ⊔ ℝ ∙
  us)ᗮ.starProjection (M₀.mixtureDataVec μ₀ σ₀ u)‖ ^ 2 ≤ (γ * ‖M₀.mixtureNoiseVec σ₀ u‖) ^ 2 := by
  rw [M₀.mixtureDataVec_eq_add, map_add, Submodule.starProjection_orthogonal_apply_eq_zero
    (Submodule.mem_sup_left (M₀.expandClusterVec_mem_clusterSpan μ₀)), zero_add]
  exact proj_sup_sq_le M₀.clusterSpan hcos
private theorem overfit_norm_sq_gt {n τ₀ τ : ℕ} (hτ : τ₀ < τ) (hn2 : 2 ≤ n) (M₀ : MA(n, τ₀)) (M :
  MA(n, τ)) (μ₀ σ₀ : Fin τ₀ → ℝ) {γ lam : ℝ} (hγ_pos : 0 < γ) (hlam_lo : γ ^ (3 / 2 : ℝ) / (log n /
  n) ≤ lam) {u us : Euc(n)} (hcos : 1 - γ ^ 2 < sqCos (M₀.mixtureNoiseVec σ₀ u) us) (hbeat :
  rankOneBeats M₀ M lam (M₀.mixtureDataVec μ₀ σ₀ u) us) : 2 * ((τ : ℝ) - τ₀) / sqrt γ <
  ‖M₀.mixtureNoiseVec σ₀ u‖ ^ 2 := by
  let W := M₀.mixtureNoiseVec σ₀ u; let ef : ℝ := exp (2 * lam * ((τ₀ : ℝ) - τ) * log n / n)
  have hef : 0 < ef := exp_pos _; have hlogn : 0 < log n := log_pos (by exact_mod_cast hn2)
  have hτ_diff : (0 : ℝ) < (τ : ℝ) - τ₀ := sub_pos.mpr (by exact_mod_cast hτ)
  have h0 := proj_sup_data_sq_le M₀ μ₀ σ₀ hcos; rw [mul_pow] at h0
  have h1_lt : 1 - ef < ef * (γ ^ 2 * ‖W‖ ^ 2) := by
    dsimp [rankOneBeats] at hbeat; linarith [sq_nonneg ‖(M.clusterSpan ⊔ ℝ ∙ us)ᗮ.starProjection
      (M₀.mixtureDataVec μ₀ σ₀ u)‖, mul_le_mul_of_nonneg_left h0 hef.le]
  have hratio_ge : 2 * lam * ((τ : ℝ) - τ₀) * log n / n ≤ (1 - ef) / ef := by
    rw [sub_div, div_self hef.ne', one_div, ← exp_neg,
      show -(2 * lam * ((τ₀ : ℝ) - τ) * log n / n) = 2 * lam * ((τ : ℝ) - τ₀) * log n / n by ring]
    linarith [add_one_le_exp (2 * lam * ((τ : ℝ) - τ₀) * log n / n)]
  have hlam_mul : γ ^ (3 / 2 : ℝ) ≤ lam * (log n / n) :=
    (div_le_iff₀ (div_pos hlogn (by positivity))).mp hlam_lo
  have hnum_ge : 2 * ((τ : ℝ) - τ₀) * γ ^ (3 / 2 : ℝ) ≤ 2 * lam * ((τ : ℝ) - τ₀) * log n / n := by
    linarith [mul_le_mul_of_nonneg_left hlam_mul (mul_nonneg two_pos.le hτ_diff.le),
      show 2 * ((τ : ℝ) - τ₀) * (lam * (log n / n)) = 2 * lam * ((τ : ℝ) - τ₀) * log n / n by ring]
  have hdiv_ge := div_le_div_of_nonneg_right (hnum_ge.trans hratio_ge) (sq_nonneg γ)
  rw [div_div] at hdiv_ge; have hpow : γ ^ (3 / 2 : ℝ) / γ ^ 2 = 1 / sqrt γ := by
    rw [sqrt_eq_rpow, ← rpow_natCast γ 2, ← rpow_sub hγ_pos, one_div, ← rpow_neg hγ_pos.le]
    congr 1; norm_num
  exact ((show 2 * ((τ : ℝ) - τ₀) / sqrt γ = 2 * ((τ : ℝ) - τ₀) * γ ^ (3 / 2 : ℝ) / γ ^ 2 by
      symm; rw [mul_div_assoc, hpow, mul_one_div]).trans_le hdiv_ge).trans_lt
    ((div_lt_iff₀ (mul_pos hef (sq_pos_of_pos hγ_pos))).mpr (by linarith))
private theorem underfit_norm_gt {n τ₀ τ : ℕ} (hτ_pos : 0 < τ) (hτ : τ ≤ τ₀) (hn2 : 2 ≤ n) (M₀ :
  MA(n, τ₀)) (M : MA(n, τ)) (μ₀ σ₀ : Fin τ₀ → ℝ) {Cm γ γ₁ lam : ℝ} (hC_pos : 0 < Cm) (hC_le : Cm ≤
  ‖M.residProj (M₀.expandClusterVec μ₀)‖) (hγ_pos : 0 < γ) (hγ₁_nn : 0 ≤ γ₁) (hγ₁_lt : γ₁ < 1)
  (hlam_hi : lam ≤ log (Cm ^ 2 * (1 - γ₁ ^ 2) / 2 + 1) / (2 * τ₀ * log n / n)) (hlam_nn : 0 ≤ lam)
  {u us : Euc(n)} (hcos : 1 - γ ^ 2 < sqCos (M₀.mixtureNoiseVec σ₀ u) us) (hsub : subspaceSqCos M
  us (M₀.expandClusterVec μ₀) < γ₁ ^ 2) (hbeat : rankOneBeats M₀ M lam (M₀.mixtureDataVec μ₀ σ₀ u)
  us) : Cm * (1 - γ₁ ^ 2) / (8 * (Cm ^ 2 * (1 - γ₁ ^ 2) / 2 + 1) * γ) < ‖M₀.mixtureNoiseVec σ₀ u‖
  := by
  let W := M₀.mixtureNoiseVec σ₀ u; let μv := M₀.expandClusterVec μ₀
  let y := M₀.mixtureDataVec μ₀ σ₀ u; let P_M := (M.clusterSpan ⊔ ℝ ∙ us)ᗮ.starProjection
  let P_0 := (M₀.clusterSpan ⊔ ℝ ∙ us)ᗮ.starProjection; let s₁ : ℝ := 1 - γ₁ ^ 2
  let ef : ℝ := exp (2 * lam * ((τ₀ : ℝ) - τ) * log n / n); let B₀ : ℝ := Cm ^ 2 * s₁ / 2 + 1
  have h1s : 0 < s₁ := sub_pos.mpr (by nlinarith); have h1s_le : s₁ ≤ 1 := by dsimp [s₁]; nlinarith
  have hB0_ge1 : 1 ≤ B₀ := (by dsimp [B₀]; linarith [show 0 ≤ Cm ^ 2 * s₁ / 2 by positivity])
  have he_le : ef ≤ B₀ := by
    have hτ₀_pos : 0 < τ₀ := (by omega); have hlogn : 0 < log n := log_pos (by exact_mod_cast hn2)
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (τ₀ : ℝ) * log n / n)).mp hlam_hi
    have hsub_le : (τ₀ : ℝ) - τ ≤ (τ₀ : ℝ) := (by linarith [Nat.cast_nonneg (α := ℝ) τ])
    have harg_le := ((show 2 * lam * ((τ₀ : ℝ) - τ) * log n / n =
        (2 * lam * log n / n) * ((τ₀ : ℝ) - τ) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring))).trans h1
    exact (exp_le_exp.mpr harg_le).trans_eq (exp_log (by dsimp [s₁] at h1s; positivity))
  have hsig_lb : s₁ * ‖M.residProj μv‖ ^ 2 ≤ ‖P_M μv‖ ^ 2 := by
    rw [norm_sq_orth_clusterSpan_sup]; dsimp [s₁]; nlinarith [sq_nonneg ‖M.residProj μv‖]
  have hPM_W : ‖P_M W‖ ≤ γ * ‖W‖ := nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hγ_pos.le
    (norm_nonneg W)) (by rw [← sq, ← sq]; exact proj_sup_sq_le M.clusterSpan hcos)
  have hexp : ‖P_M y‖ ^ 2 = ‖P_M μv‖ ^ 2 + 2 * ⟪P_M μv, P_M W⟫ + ‖P_M W‖ ^ 2 :=
    (by dsimp [y]; rw [M₀.mixtureDataVec_eq_add, map_add, norm_add_sq_real])
  have hcross : -(2 * γ * ‖W‖ * ‖M.residProj μv‖) ≤ 2 * ⟪P_M μv, P_M W⟫ := by
    have hle_μ : ‖P_M μv‖ ≤ ‖M.residProj μv‖ := Submodule.norm_starProjection_le_of_le
      (Submodule.orthogonal_le (le_sup_left : M.clusterSpan ≤ M.clusterSpan ⊔ ℝ ∙ us)) μv
    linarith [(abs_le.mp (abs_real_inner_le_norm (P_M μv) (P_M W))).1,
      mul_le_mul hle_μ hPM_W (norm_nonneg _) (norm_nonneg _)]
  set C : ℝ := ‖M.residProj μv‖; set x : ℝ := γ * ‖W‖
  have hquad : s₁ * C ^ 2 / 2 < B₀ * x ^ 2 + 2 * C * x := by
    have heP0 := (mul_le_mul_of_nonneg_left (proj_sup_data_sq_le M₀ μ₀ σ₀ hcos) (exp_nonneg
      _)).trans (mul_le_mul_of_nonneg_right he_le (sq_nonneg x))
    change ‖P_M y‖ ^ 2 - ef * ‖P_0 y‖ ^ 2 + (1 - ef) < 0 at hbeat; rw [hexp] at hbeat
    nlinarith [sq_nonneg ‖P_M W‖, pow_le_pow_left₀ hC_pos.le hC_le 2, show ef ≤
      Cm ^ 2 * s₁ / 2 + 1 from he_le]
  by_contra hle; push Not at hle; have hB0_pos : 0 < B₀ := (by linarith); have hx_nn : 0 ≤ x :=
    by positivity
  have hBx : 8 * B₀ * x ≤ C * s₁ := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 8 * B₀ * γ)).mp hle
    linarith [mul_le_mul_of_nonneg_right hC_le h1s.le,
      show 8 * B₀ * x = ‖W‖ * (8 * B₀ * γ) by dsimp [x]; ring]
  have hx1 : 8 * x ≤ C * s₁ := (by linarith [mul_le_mul_of_nonneg_right hB0_ge1 hx_nn])
  have hx2 : 8 * x ≤ C := (by linarith [mul_le_of_le_one_right (hC_pos.le.trans hC_le) h1s_le])
  have hC_pos' : 0 < C := lt_of_lt_of_le hC_pos hC_le
  nlinarith [mul_le_mul hBx hx2 (by positivity) (mul_nonneg hC_pos'.le h1s.le),
    mul_le_mul_of_nonneg_left hx1 hC_pos'.le, mul_pos h1s (sq_pos_of_pos hC_pos')]
private theorem sqCos_le_stdG {n : ℕ} (hn : 3 ≤ n) {w : Euc(n)} (hw : w ≠ 0) {γ : ℝ} (hγ : γ ∈ Ioc
  (0 : ℝ) 1) : (stdG(n)).real {u' | sqCos w u' ≤ 1 - γ ^ 2} ≤ 1 - γ ^ (n - 2) * arcsin γ / (n - 1 :
  ℝ) := by
  have hb := half_n_sub_one_pos (n := n) (by omega)
  have hlaw := hasLaw_sqCos_stdG (F := Euc(n)) (by rw [finrank_euclideanSpace_fin]; omega) hw
  rw [finrank_euclideanSpace_fin] at hlaw; rw [measureReal_le_of_hasLaw_betaMeasure (by norm_num) hb
    hlaw]; exact (ibeta_one_sub_sq_lt hn hγ).le
private def noiseLinearEquiv {n τ₀ : ℕ} (M₀ : MA(n, τ₀)) {σ₀ : Fin τ₀ → ℝ}
    (hσ₀ : ∀ k, σ₀ k ≠ 0) : Euc(n) ≃ₗ[ℝ] Euc(n) where
  toFun := M₀.mixtureNoiseVec σ₀
  invFun := M₀.mixtureNoiseVec (fun k ↦ (σ₀ k)⁻¹)
  left_inv x := by
    ext i
    simp only [MembershipAssignment.mixtureNoiseVec_apply]
    exact inv_mul_cancel_left₀ (hσ₀ (M₀.assign i)) (x i)
  right_inv x := by
    ext i
    simp only [MembershipAssignment.mixtureNoiseVec_apply]
    exact mul_inv_cancel_left₀ (hσ₀ (M₀.assign i)) (x i)
  map_add' x y := by
    ext i
    simp only [MembershipAssignment.mixtureNoiseVec_apply, PiLp.add_apply, mul_add]
  map_smul' r x := by
    ext i
    simp only [MembershipAssignment.mixtureNoiseVec_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
private theorem inner_mixtureNoiseVec_right {n τ₀ : ℕ} (M₀ : MA(n, τ₀)) (σ₀ : Fin τ₀ → ℝ)
    (x y : Euc(n)) : ⟪M₀.mixtureNoiseVec σ₀ x, y⟫ = ⟪x, M₀.mixtureNoiseVec σ₀ y⟫ := by
  simp only [PiLp.inner_apply, MembershipAssignment.mixtureNoiseVec_apply, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
private theorem submodule_proj_lb {n τ₀ τ : ℕ} (M₀ : MA(n, τ₀)) (M : MA(n, τ))
    {σ₀ : Fin τ₀ → ℝ} {σ_min σ_max : ℝ} (hσmin : 0 < σ_min)
    (hσ₀ : ∀ k, σ_min ≤ σ₀ k ∧ σ₀ k ≤ σ_max) (u : Euc(n)) :
    σ_min * ‖(M.clusterSpan.comap
      (noiseLinearEquiv M₀ (fun k ↦ (hσmin.trans_le (hσ₀ k).1).ne')).toLinearMap)ᗮ.starProjection
      u‖ ≤ ‖M.residProj (M₀.mixtureNoiseVec σ₀ u)‖ := by
  have hσ₀_pos : ∀ k, 0 < σ₀ k := fun k ↦ hσmin.trans_le (hσ₀ k).1
  let D : Euc(n) ≃ₗ[ℝ] Euc(n) := noiseLinearEquiv M₀ (fun k ↦ (hσ₀_pos k).ne')
  let K : Submodule ℝ Euc(n) := M.clusterSpan.comap D.toLinearMap
  have hhat_mem : D.symm (M.hatProj (D u)) ∈ K := by
    rw [show K = M.clusterSpan.comap D.toLinearMap from rfl, Submodule.mem_comap]
    change D (D.symm (M.hatProj (D u))) ∈ M.clusterSpan
    rw [D.apply_symm_apply]
    exact Submodule.starProjection_apply_mem M.clusterSpan (D u)
  have hsplit : u = D.symm (M.hatProj (D u)) + D.symm (M.residProj (D u)) := by
    calc
      u = D.symm (D u) := (D.symm_apply_apply u).symm
      _ = D.symm (M.hatProj (D u) + M.residProj (D u)) := by rw [M.hatProj_add_residProj (D u)]
      _ = D.symm (M.hatProj (D u)) + D.symm (M.residProj (D u)) := map_add D.symm _ _
  have hproj_eq : Kᗮ.starProjection u = Kᗮ.starProjection (D.symm (M.residProj (D u))) := by
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero hhat_mem, zero_add]
  have hnorm_le : ‖Kᗮ.starProjection u‖ ≤ ‖D.symm (M.residProj (D u))‖ :=
    hproj_eq ▸ Kᗮ.norm_starProjection_apply_le (D.symm (M.residProj (D u)))
  have hnoise_lb := (M₀.norm_mixtureNoiseVec_bounds σ₀ hσmin.le (fun k ↦ (hσ₀ k).1)
    (fun k ↦ (hσ₀ k).2) (D.symm (M.residProj (D u)))).1
  change σ_min * ‖D.symm (M.residProj (D u))‖ ≤ ‖D (D.symm (M.residProj (D u)))‖ at hnoise_lb
  rw [D.apply_symm_apply] at hnoise_lb
  exact (mul_le_mul_of_nonneg_left hnorm_le hσmin.le).trans hnoise_lb
private theorem het_residNormRatio_tail {n τ₀ τ : ℕ} (hnt₀ : 4 < n - τ₀) (hτ_pos : 0 < τ)
    (hτ : τ ≤ τ₀) (M₀ : MA(n, τ₀)) (M : MA(n, τ)) {σ₀ : Fin τ₀ → ℝ} {σ_min σ_max γ : ℝ}
    (hσmin : 0 < σ_min) (hσ₀ : ∀ k, σ_min ≤ σ₀ k ∧ σ₀ k ≤ σ_max) (hγ_pos : 0 < γ)
    (hγ_het : (σ_max / σ_min) ^ 2 * γ < 1) :
    (stdG(n)).real {u : Euc(n) | residNormRatio M (M₀.mixtureNoiseVec σ₀ u) ≤ sqrt γ} ≤
      (2 / ((τ : ℝ) * beta (((n - τ : ℕ) : ℝ) / 2) ((τ : ℝ) / 2))) *
        ((σ_max / σ_min) ^ 2 * γ) ^ ((((n - τ : ℕ) : ℝ) / 2) - 1) := by
  have hτ₀_pos : 0 < τ₀ := (M₀.assign ⟨0, by omega⟩).pos
  have hσmax_pos : 0 < σ_max :=
    hσmin.trans_le ((hσ₀ ⟨0, hτ₀_pos⟩).1.trans (hσ₀ ⟨0, hτ₀_pos⟩).2)
  have hσ₀_pos : ∀ k, 0 < σ₀ k := fun k ↦ hσmin.trans_le (hσ₀ k).1
  have hγ_het_pos : 0 < (σ_max / σ_min) ^ 2 * γ :=
    mul_pos (sq_pos_of_pos (div_pos hσmax_pos hσmin)) hγ_pos
  let D : Euc(n) ≃ₗ[ℝ] Euc(n) := noiseLinearEquiv M₀ (fun k ↦ (hσ₀_pos k).ne')
  let K : Submodule ℝ Euc(n) := M.clusterSpan.comap D.toLinearMap
  have hK_dim : Module.finrank ℝ K = τ := by
    let e : ↥M.clusterSpan ≃ₗ[ℝ] ↥K :=
      { toFun := fun x ↦ ⟨D.symm x.1, Submodule.mem_comap.mpr (by simp [x.2])⟩
        invFun := fun x ↦ ⟨D x.1, Submodule.mem_comap.mp x.2⟩
        left_inv := fun x ↦ Subtype.ext (D.apply_symm_apply x.1)
        right_inv := fun x ↦ Subtype.ext (D.symm_apply_apply x.1)
        map_add' := fun x y ↦ Subtype.ext (map_add D.symm x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul D.symm r x.1) }
    exact e.symm.finrank_eq.trans M.finrank_clusterSpan
  have hsub : {u : Euc(n) | residNormRatio M (M₀.mixtureNoiseVec σ₀ u) ≤ sqrt γ} ⊆
      {u : Euc(n) | ‖Kᗮ.starProjection u‖ / ‖u‖ ≤ sqrt ((σ_max / σ_min) ^ 2 * γ)} := by
    intro u hu
    simp only [mem_ofPred_eq, residNormRatio] at hu ⊢
    rcases eq_or_ne u 0 with rfl | hu0
    · simp only [map_zero, norm_zero, div_zero]; exact sqrt_nonneg _
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hDu_ne : D u ≠ 0 := M₀.mixtureNoiseVec_ne_zero hσ₀_pos hu0
    have hDu_pos : 0 < ‖D u‖ := norm_pos_iff.mpr hDu_ne
    have hres_le : ‖M.residProj (D u)‖ ≤ sqrt γ * ‖D u‖ := (div_le_iff₀ hDu_pos).mp hu
    have hDu_ub : ‖D u‖ ≤ σ_max * ‖u‖ :=
      (M₀.norm_mixtureNoiseVec_bounds σ₀ hσmin.le (fun k ↦ (hσ₀ k).1) (fun k ↦ (hσ₀ k).2) u).2
    have hcomb : σ_min * ‖Kᗮ.starProjection u‖ ≤ sqrt γ * (σ_max * ‖u‖) :=
      (submodule_proj_lb M₀ M hσmin hσ₀ u).trans
        (hres_le.trans (mul_le_mul_of_nonneg_left hDu_ub (sqrt_nonneg _)))
    have hdiv : ‖Kᗮ.starProjection u‖ / ‖u‖ ≤ (σ_max / σ_min) * sqrt γ := by
      rw [div_le_iff₀ hu_pos,
        show (σ_max / σ_min) * sqrt γ * ‖u‖ = sqrt γ * (σ_max * ‖u‖) / σ_min by ring,
        le_div_iff₀ hσmin]
      linarith
    have hsq_eq : (σ_max / σ_min) * sqrt γ = sqrt ((σ_max / σ_min) ^ 2 * γ) := by
      rw [sqrt_mul (sq_nonneg _), sqrt_sq (div_nonneg hσmax_pos.le hσmin.le)]
    exact hdiv.trans_eq hsq_eq
  have htail := submodule_residNormRatio_tail K (by rw [hK_dim]; exact hτ_pos)
    (by rw [hK_dim]; omega) hγ_het_pos hγ_het
  rw [hK_dim] at htail
  exact (measureReal_mono hsub).trans htail
private theorem het_subspaceSqCos_tail {n τ₀ τ : ℕ} (hnt₀ : 4 < n - τ₀) (hτ : τ ≤ τ₀)
    (M₀ : MA(n, τ₀)) (M : MA(n, τ)) {σ₀ : Fin τ₀ → ℝ} {σ_min σ_max γt₁ : ℝ}
    (hσmin : 0 < σ_min) (hσ₀ : ∀ k, σ_min ≤ σ₀ k ∧ σ₀ k ≤ σ_max) {μv : Euc(n)}
    (hres : M.residProj μv ≠ 0) (hγt₁_pos : 0 < γt₁) (hγt₁_lt : γt₁ < 1) :
    (stdG(n)).real {u : Euc(n) | γt₁ ^ 2 ≤ subspaceSqCos M (M₀.mixtureNoiseVec σ₀ u) μv} ≤
      2 * (arccos ((σ_min / σ_max) * γt₁)) ^ (n - τ - 1) := by
  have hτ₀_pos : 0 < τ₀ := (M₀.assign ⟨0, by omega⟩).pos
  have hσ_le_max : σ_min ≤ σ_max := (hσ₀ ⟨0, hτ₀_pos⟩).1.trans (hσ₀ ⟨0, hτ₀_pos⟩).2
  have hσmax_pos : 0 < σ_max := hσmin.trans_le hσ_le_max
  have hσ₀_pos : ∀ k, 0 < σ₀ k := fun k ↦ hσmin.trans_le (hσ₀ k).1
  have hσ_inv_le1 : σ_min / σ_max ≤ 1 := (div_le_one hσmax_pos).mpr hσ_le_max
  have hγs_pos : 0 < (σ_min / σ_max) * γt₁ := mul_pos (div_pos hσmin hσmax_pos) hγt₁_pos
  have hγs_lt1 : (σ_min / σ_max) * γt₁ < 1 :=
    (mul_le_of_le_one_left hγt₁_pos.le hσ_inv_le1).trans_lt hγt₁_lt
  let D : Euc(n) ≃ₗ[ℝ] Euc(n) := noiseLinearEquiv M₀ (fun k ↦ (hσ₀_pos k).ne')
  let K : Submodule ℝ Euc(n) := M.clusterSpan.comap D.toLinearMap
  have hK_dim : Module.finrank ℝ K = τ := by
    let e : ↥M.clusterSpan ≃ₗ[ℝ] ↥K :=
      { toFun := fun x ↦ ⟨D.symm x.1, Submodule.mem_comap.mpr (by simp [x.2])⟩
        invFun := fun x ↦ ⟨D x.1, Submodule.mem_comap.mp x.2⟩
        left_inv := fun x ↦ Subtype.ext (D.apply_symm_apply x.1)
        right_inv := fun x ↦ Subtype.ext (D.symm_apply_apply x.1)
        map_add' := fun x y ↦ Subtype.ext (map_add D.symm x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul D.symm r x.1) }
    exact e.symm.finrank_eq.trans M.finrank_clusterSpan
  let r : Euc(n) := M.residProj μv
  let Dr : Euc(n) := D r
  have hDr_ne : Dr ≠ 0 := M₀.mixtureNoiseVec_ne_zero hσ₀_pos hres
  have hDr_mem : Dr ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hDz : D z ∈ M.clusterSpan := Submodule.mem_comap.mp hz
    have hadj : ⟪z, D r⟫ = ⟪D z, r⟫ := (inner_mixtureNoiseVec_right M₀ σ₀ z r).symm
    change ⟪z, D r⟫ = 0
    rw [hadj]
    exact (Submodule.mem_orthogonal M.clusterSpan r).mp
      (Submodule.starProjection_apply_mem M.clusterSpanᗮ μv) (D z) hDz
  have hDr_proj : Kᗮ.starProjection Dr = Dr := Submodule.starProjection_eq_self_iff.mpr hDr_mem
  have hDr_ub : ‖Dr‖ ≤ σ_max * ‖r‖ :=
    (M₀.norm_mixtureNoiseVec_bounds σ₀ hσmin.le (fun k ↦ (hσ₀ k).1) (fun k ↦ (hσ₀ k).2) r).2
  have hinner_eq (u : Euc(n)) : ⟪M.residProj (D u), r⟫ = ⟪Kᗮ.starProjection u, Dr⟫ := by
    have horth1 : ⟪M.hatProj (D u), r⟫ = 0 :=
      (Submodule.mem_orthogonal M.clusterSpan r).mp
        (Submodule.starProjection_apply_mem M.clusterSpanᗮ μv) (M.hatProj (D u))
        (Submodule.starProjection_apply_mem M.clusterSpan (D u))
    have h1 : ⟪M.residProj (D u), r⟫ = ⟪D u, r⟫ := by
      conv_rhs => rw [← M.hatProj_add_residProj (D u), inner_add_left, horth1, zero_add]
    have h2 : ⟪D u, r⟫ = ⟪u, Dr⟫ := inner_mixtureNoiseVec_right M₀ σ₀ u r
    have horth2 : ⟪K.starProjection u, Dr⟫ = 0 :=
      (Submodule.mem_orthogonal K Dr).mp hDr_mem (K.starProjection u)
        (Submodule.starProjection_apply_mem K u)
    have h3 : ⟪u, Dr⟫ = ⟪Kᗮ.starProjection u, Dr⟫ := by
      conv_lhs => rw [← K.starProjection_add_starProjection_orthogonal u, inner_add_left,
        horth2, zero_add]
    exact h1.trans (h2.trans h3)
  have hsub : {u : Euc(n) | γt₁ ^ 2 ≤ subspaceSqCos M (M₀.mixtureNoiseVec σ₀ u) μv} ⊆
      {u : Euc(n) | ((σ_min / σ_max) * γt₁) ^ 2 ≤ sqCos (Kᗮ.starProjection u) Dr} := by
    intro u hu
    simp only [mem_ofPred_eq, subspaceSqCos] at hu ⊢
    rcases eq_or_ne (Kᗮ.starProjection u) 0 with hKu0 | hKu_ne
    · have h0 : ⟪M.residProj (D u), r⟫ = 0 := by rw [hinner_eq u, hKu0, inner_zero_left]
      have hu' : γt₁ ^ 2 ≤ sqCos (M.residProj (D u)) r := hu
      rw [sqCos, h0, zero_pow two_ne_zero, zero_div] at hu'
      exact absurd hu' (not_le_of_gt (sq_pos_of_pos hγt₁_pos))
    have hKu_pos : 0 < ‖Kᗮ.starProjection u‖ := norm_pos_iff.mpr hKu_ne
    have hDr_pos : 0 < ‖Dr‖ := norm_pos_iff.mpr hDr_ne
    have hpu_lb : σ_min * ‖Kᗮ.starProjection u‖ ≤ ‖M.residProj (D u)‖ :=
      submodule_proj_lb M₀ M hσmin hσ₀ u
    have hden_le : (σ_min / σ_max) ^ 2 * (‖Kᗮ.starProjection u‖ ^ 2 * ‖Dr‖ ^ 2) ≤
        ‖M.residProj (D u)‖ ^ 2 * ‖r‖ ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hσmax_pos)]
      have h1 : σ_min ^ 2 * ‖Kᗮ.starProjection u‖ ^ 2 ≤ ‖M.residProj (D u)‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hpu_lb 2
      have h2 : ‖Dr‖ ^ 2 ≤ σ_max ^ 2 * ‖r‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hDr_ub 2
      calc
        σ_min ^ 2 * (‖Kᗮ.starProjection u‖ ^ 2 * ‖Dr‖ ^ 2)
            = (σ_min ^ 2 * ‖Kᗮ.starProjection u‖ ^ 2) * ‖Dr‖ ^ 2 := by ring
        _ ≤ ‖M.residProj (D u)‖ ^ 2 * (σ_max ^ 2 * ‖r‖ ^ 2) :=
            mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = ‖M.residProj (D u)‖ ^ 2 * ‖r‖ ^ 2 * σ_max ^ 2 := by ring
    have hnum_le : ⟪Kᗮ.starProjection u, Dr⟫ ^ 2 / (‖M.residProj (D u)‖ ^ 2 * ‖r‖ ^ 2) ≤
        ⟪Kᗮ.starProjection u, Dr⟫ ^ 2 /
          ((σ_min / σ_max) ^ 2 * (‖Kᗮ.starProjection u‖ ^ 2 * ‖Dr‖ ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos (sq_pos_of_pos (div_pos hσmin hσmax_pos))
          (mul_pos (sq_pos_of_pos hKu_pos) (sq_pos_of_pos hDr_pos))) hden_le
    have hdiv_eq : ⟪Kᗮ.starProjection u, Dr⟫ ^ 2 /
        ((σ_min / σ_max) ^ 2 * (‖Kᗮ.starProjection u‖ ^ 2 * ‖Dr‖ ^ 2)) =
        (σ_max / σ_min) ^ 2 * sqCos (Kᗮ.starProjection u) Dr := by
      rw [sqCos]
      field_simp [hσmin.ne', hσmax_pos.ne', hKu_pos.ne', hDr_pos.ne']
    have hcos_le : γt₁ ^ 2 ≤ (σ_max / σ_min) ^ 2 * sqCos (Kᗮ.starProjection u) Dr := by
      have hu' : γt₁ ^ 2 ≤ ⟪Kᗮ.starProjection u, Dr⟫ ^ 2 / (‖M.residProj (D u)‖ ^ 2 * ‖r‖ ^ 2) := by
        change γt₁ ^ 2 ≤ sqCos (M.residProj (D u)) r at hu
        rwa [sqCos, hinner_eq u] at hu
      exact hu'.trans (hnum_le.trans_eq hdiv_eq)
    have hmul := mul_le_mul_of_nonneg_left hcos_le (sq_nonneg (σ_min / σ_max))
    have hinv : (σ_min / σ_max) ^ 2 * (σ_max / σ_min) ^ 2 = 1 := by
      field_simp [hσmin.ne', hσmax_pos.ne']
    rw [← mul_assoc, hinv, one_mul, ← mul_pow] at hmul
    exact hmul
  have hA_meas : MeasurableSet
      {u : Euc(n) | sqCos (Kᗮ.starProjection u) Dr < ((σ_min / σ_max) * γt₁) ^ 2} :=
    measurableSet_lt (meas_sqCos Kᗮ.starProjection.continuous.measurable measurable_const)
      measurable_const
  have hgt := submodule_sqCos_gt K (by rw [hK_dim]; omega) (v := Dr)
    (by rw [hDr_proj]; exact hDr_ne) ⟨hγs_pos, hγs_lt1⟩
  rw [hK_dim, hDr_proj] at hgt
  refine (measureReal_mono hsub).trans ?_
  rw [show {u : Euc(n) | ((σ_min / σ_max) * γt₁) ^ 2 ≤ sqCos (Kᗮ.starProjection u) Dr} =
      {u : Euc(n) | sqCos (Kᗮ.starProjection u) Dr < ((σ_min / σ_max) * γt₁) ^ 2}ᶜ by
    ext; simp only [mem_compl_iff, mem_ofPred_eq, not_lt],
    measureReal_compl hA_meas, probReal_univ]
  linarith
/-- Repaired multi-draw rank-one candidate miss bound for general heteroscedastic `σ₀`. -/
theorem lemma9_rankOne_candidate_miss_bound {n τ₀ N : ℕ} (hnt₀ : 4 < n - τ₀) (M₀ : MA(n, τ₀))
    (μ₀ σ₀ : Fin τ₀ → ℝ) {C_min σ_min σ_max γ γ₁ lam : ℝ} (hC_pos : 0 < C_min)
    (hσmin : 0 < σ_min) (hσ₀ : ∀ k, σ_min ≤ σ₀ k ∧ σ₀ k ≤ σ_max) (hγ_pos : 0 < γ)
    (hγ_het : (σ_max / σ_min) ^ 2 * γ < 1) (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1)
    (hγt₁ : 0 < perturbedThreshold γ γ₁) (hlam_lo : γ ^ (3 / 2 : ℝ) / (log n / n) ≤ lam)
    (hlam_hi : lam ≤ log (C_min ^ 2 * (1 - γ₁ ^ 2) / 2 + 1) / (2 * τ₀ * log n / n))
    (𝒞 : Finset (Σ τ : ℕ, MA(n, τ))) (h𝒞_le : ∀ c ∈ 𝒞, 0 < c.1 ∧ c.1 ≤ τ₀)
    (h𝒞_sig : ∀ c ∈ 𝒞, C_min ≤ ‖c.2.residProj (M₀.expandClusterVec μ₀)‖)
    (𝒟 : Finset (Σ τ : ℕ, MA(n, τ))) (h𝒟_gt : ∀ d ∈ 𝒟, τ₀ < d.1) :
    let P := (stdG(n)).prod (Measure.pi fun _ : Fin N ↦ stdG(n))
    let γ_tilde₁ := perturbedThreshold γ γ₁
    let Cu := C_min * (1 - γ₁ ^ 2) / (8 * (C_min ^ 2 * (1 - γ₁ ^ 2) / 2 + 1) * γ)
    P.real {p : Euc(n) × (Fin N → Euc(n)) | ∀ j : Fin N,
      (∃ c ∈ 𝒞, rankOneBeats M₀ c.2 lam (M₀.mixtureDataVec μ₀ σ₀ p.1) (p.2 j)) ∨
      (∃ d ∈ 𝒟, rankOneBeats M₀ d.2 lam (M₀.mixtureDataVec μ₀ σ₀ p.1) (p.2 j))} ≤
      (∑ d ∈ 𝒟, (2 / 3 : ℝ) ^ (-(n : ℝ) / 2) *
        exp (-(2 * ((d.1 : ℝ) - τ₀) / sqrt γ) / (6 * σ_max ^ 2))) +
      (𝒞.card : ℝ) * ((2 / 3 : ℝ) ^ (-(n : ℝ) / 2) * exp (-(Cu ^ 2) / (6 * σ_max ^ 2))) +
      (∑ c ∈ 𝒞, (2 / ((c.1 : ℝ) * beta (((n - c.1 : ℕ) : ℝ) / 2) ((c.1 : ℝ) / 2))) *
        ((σ_max / σ_min) ^ 2 * γ) ^ ((((n - c.1 : ℕ) : ℝ) / 2) - 1)) +
      (∑ c ∈ 𝒞, 2 * (arccos ((σ_min / σ_max) * γ_tilde₁)) ^ (n - c.1 - 1)) +
      (1 - γ ^ (n - 2) * arcsin γ / (n - 1 : ℝ)) ^ N := by
  intro P γ_tilde₁ Cu; let _ : IsProbabilityMeasure P := inferInstance
  have hn2 : 2 ≤ n := by omega
  have _ := nontrivial_euc (n := n) (by omega)
  have hτ₀_pos : 0 < τ₀ := (M₀.assign ⟨0, by omega⟩).pos
  have hσ_le_max : σ_min ≤ σ_max := (hσ₀ ⟨0, hτ₀_pos⟩).1.trans (hσ₀ ⟨0, hτ₀_pos⟩).2
  have hσmax_pos : 0 < σ_max := hσmin.trans_le hσ_le_max
  have hσ₀_pos : ∀ k, 0 < σ₀ k := fun k ↦ hσmin.trans_le (hσ₀ k).1
  have hσ_ratio_ge1 : 1 ≤ σ_max / σ_min := (one_le_div hσmin).mpr hσ_le_max
  have hγ_lt : γ < 1 := by
    have hpow : 1 ≤ (σ_max / σ_min) ^ 2 := one_le_pow₀ hσ_ratio_ge1
    calc
      γ = 1 * γ := (one_mul γ).symm
      _ ≤ (σ_max / σ_min) ^ 2 * γ := mul_le_mul_of_nonneg_right hpow hγ_pos.le
      _ < 1 := hγ_het
  have hCu_nn : 0 ≤ Cu := by dsimp [Cu]; have : 0 ≤ 1 - γ₁ ^ 2 := (by nlinarith); positivity
  have hlam_nn : 0 ≤ lam := le_trans (by positivity) hlam_lo
  have hγt_lt1 : γ_tilde₁ < 1 := by
    have := div_nonneg (sqrt_nonneg (2 - 2 * sqrt (1 - γ ^ 2))) (sqrt_pos.mpr hγ_pos).le
    dsimp [γ_tilde₁, perturbedThreshold]; nlinarith
  let μv := M₀.expandClusterVec μ₀; let w₀ := M₀.mixtureNoiseVec σ₀
  let y₀ := M₀.mixtureDataVec μ₀ σ₀; let An := {u : Euc(n) | Cu ^ 2 < ‖w₀ u‖ ^ 2}
  let Ao (d : Σ τ : ℕ, MA(n, τ)) := {u : Euc(n) | 2 * ((d.1 : ℝ) - τ₀) / sqrt γ < ‖w₀ u‖ ^ 2}
  let Ag (c : Σ τ : ℕ, MA(n, τ)) := {u : Euc(n) | residNormRatio c.2 (w₀ u) ≤ sqrt γ}
  let Aa (c : Σ τ : ℕ, MA(n, τ)) := {u : Euc(n) | γ_tilde₁ ^ 2 ≤ subspaceSqCos c.2 (w₀ u) μv}
  let Bc := {p : Euc(n) × (Fin N → Euc(n)) | ∀ j : Fin N, sqCos (w₀ p.1) (p.2 j) ≤ 1 - γ ^ 2}
  let BadU := (⋃ d ∈ 𝒟, Ao d) ∪ (⋃ _ ∈ 𝒞, An) ∪ (⋃ c ∈ 𝒞, Ag c) ∪ (⋃ c ∈ 𝒞, Aa c)
  have hzero_ae : ∀ᵐ p : Euc(n) × (Fin N → Euc(n)) ∂P, p.1 ≠ 0 ∧ ∀ j : Fin N, p.2 j ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae stdG_ae_ne_zero).and <| ae_all_iff.mpr fun j ↦
    Measure.quasiMeasurePreserving_snd.ae ((Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦
    stdG(n)) j).ae stdG_ae_ne_zero)
  have hMiss_ae : P.real {p : Euc(n) × (Fin N → Euc(n)) | ∀ j : Fin N, (∃ c ∈ 𝒞, rankOneBeats M₀
    c.2 lam (y₀ p.1) (p.2 j)) ∨ (∃ d ∈ 𝒟, rankOneBeats M₀ d.2 lam (y₀ p.1) (p.2 j))} ≤ P.real (BadU
    ×ˢ (univ : Set (Fin N → Euc(n))) ∪ Bc) := by
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hzero_ae] with ⟨u, us⟩ ⟨hu_ne, hus_ne⟩ hmiss
    simp only [mem_union, mem_prod, mem_univ, and_true]
    by_cases hcone : ∀ j : Fin N, sqCos (w₀ u) (us j) ≤ 1 - γ ^ 2; · exact Or.inr hcone
    left; push Not at hcone; obtain ⟨j, hj_cos⟩ := hcone
    rcases hmiss j with ⟨c, hc, hbeat⟩ | ⟨d, hd, hbeat⟩
    · rcases le_or_gt (residNormRatio c.2 (w₀ u)) (sqrt γ) with hg | hg
      · exact Or.inl (Or.inr (mem_biUnion hc hg))
      rcases le_or_gt (γ_tilde₁ ^ 2) (subspaceSqCos c.2 (w₀ u) μv) with hang | hang
      · exact Or.inr (mem_biUnion hc hang)
      have hw_ne : w₀ u ≠ 0 := M₀.mixtureNoiseVec_ne_zero hσ₀_pos hu_ne
      have hsub_star := lemma8_subspaceSqCos_perturbation c.2
        (norm_pos_iff.mp (hC_pos.trans_le (h𝒞_sig c hc))) hw_ne (hus_ne j) hγ_pos hγ_lt.le
        hγ₁_pos.le hγt₁.le hg hang hj_cos
      have hnorm_gt := underfit_norm_gt (h𝒞_le c hc).1 (h𝒞_le c hc).2 hn2 M₀ c.2 μ₀ σ₀ hC_pos
        (h𝒞_sig c hc) hγ_pos hγ₁_pos.le hγ₁_lt hlam_hi hlam_nn hj_cos hsub_star hbeat
      exact Or.inl (Or.inl (Or.inr (mem_biUnion hc (pow_lt_pow_left₀ hnorm_gt hCu_nn two_ne_zero))))
    · exact Or.inl (Or.inl (Or.inl (mem_biUnion hd (overfit_norm_sq_gt (h𝒟_gt d hd) hn2 M₀ d.2 μ₀
        σ₀ hγ_pos hlam_lo hj_cos hbeat))))
  refine (hMiss_ae.trans ((measureReal_union_le _ _).trans_eq
    (by simp [P, measureReal_prod_prod]; rfl))).trans (add_le_add ?_ ?_)
  · refine ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)).trans (add_le_add (add_le_add
      (add_le_add ?_ ?_) ?_) ?_)
    · exact (measureReal_biUnion_finset_le 𝒟 Ao).trans (Finset.sum_le_sum fun d _ ↦
        noise_norm_sq_tail M₀ hσ₀_pos (fun k ↦ (hσ₀ k).2) hσmax_pos _)
    · exact ((measureReal_biUnion_finset_le 𝒞 fun _ ↦ An).trans (Finset.sum_le_sum fun _ _ ↦
        noise_norm_sq_tail M₀ hσ₀_pos (fun k ↦ (hσ₀ k).2) hσmax_pos _)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
    · exact (measureReal_biUnion_finset_le 𝒞 Ag).trans (Finset.sum_le_sum fun c hc ↦
        het_residNormRatio_tail hnt₀ (h𝒞_le c hc).1 (h𝒞_le c hc).2 M₀ c.2 hσmin hσ₀
          hγ_pos hγ_het)
    · exact (measureReal_biUnion_finset_le 𝒞 Aa).trans (Finset.sum_le_sum fun c hc ↦
        het_subspaceSqCos_tail hnt₀ (h𝒞_le c hc).2 M₀ c.2 hσmin hσ₀
          (norm_pos_iff.mp (hC_pos.trans_le (h𝒞_sig c hc))) hγt₁ hγt_lt1)
  · set q : ℝ := 1 - γ ^ (n - 2) * arcsin γ / (n - 1 : ℝ)
    have hq_nn : 0 ≤ q := (regularizedIncompleteBeta_nonneg _ _ _).trans
      (ibeta_one_sub_sq_lt (by omega) ⟨hγ_pos, hγ_lt.le⟩).le
    rw [measureReal_def, Measure.prod_apply (show MeasurableSet Bc by
      rw [show Bc = ⋂ j : Fin N,
        {p : Euc(n) × (Fin N → Euc(n)) | sqCos (w₀ p.1) (p.2 j) ≤ 1 - γ ^ 2} by ext; simp [Bc]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le (meas_sqCos
        ((M₀.continuous_mixtureNoiseVec σ₀).measurable.comp measurable_fst) ((measurable_pi_apply
        j).comp measurable_snd)) measurable_const)]
    have hae_sec : ∀ᵐ u ∂stdG(n), (Measure.pi fun _ : Fin N ↦ stdG(n)) (Prod.mk u ⁻¹' Bc) ≤
      ENNReal.ofReal (q ^ N) := by
      filter_upwards [stdG_ae_ne_zero (E := Euc(n))] with u hu
      have hsl := sqCos_le_stdG (by omega)
        (M₀.mixtureNoiseVec_ne_zero hσ₀_pos hu) ⟨hγ_pos, hγ_lt.le⟩
      rw [show Prod.mk u ⁻¹' Bc =
          univ.pi (fun _ : Fin N ↦ {u' : Euc(n) | sqCos (w₀ u) u' ≤ 1 - γ ^ 2}) by ext; simp [Bc],
        Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow hq_nn]
      exact pow_le_pow_left' ((ENNReal.ofReal_toReal (measure_ne_top stdG(n) _)) ▸
        ENNReal.ofReal_le_ofReal hsl) N
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((lintegral_mono_ae hae_sec).trans_eq (by rw [lintegral_const, measure_univ, mul_one])))
      |>.trans_eq (ENNReal.toReal_ofReal (pow_nonneg hq_nn N))

end Papers.arxiv_2206_06421
end
