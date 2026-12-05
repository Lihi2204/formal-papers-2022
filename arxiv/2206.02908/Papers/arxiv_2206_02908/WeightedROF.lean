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

public import Papers.arxiv_2206_02908.SimplexRegularizer

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted Rudin--Osher--Fatemi Subproblem on the Probability Simplex

This module formalizes in Lean with standard Lean axioms the weighted Rudin--Osher--Fatemi (ROF)
convex minimization subproblem on the probability simplex and its $L^2$-subdifferential optimality
condition from Sections 3.1 and 3.6 of Georgios Papanikos and Benedikt Wirth, *"A non-convex
variational model for joint polyenergetic CT reconstruction, sensor denoising and material
decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.regR1L2`: $R_1$ lifted to $(L^2(\Omega))^{N_{\mathrm{mat}}}$ via
  `matLpToL1`, with finiteness (`regR1L2_lt_top_iff`), vanishing on pure-material fields
  (`regR1L2_pureMaterialLp`), sequential $L^2$-lower semicontinuity
  (`regR1L2_le_liminf_of_tendsto_L2`), and convexity (`convex_epigraph_regR1L2`,
  `regR1L2_smul_add_le`, `toReal_regR1L2_smul_add_le`).
* `Papers.arxiv_2206_02908.weightedL2Quad`: weighted $L^2$ fidelity
  $\frac{1}{2} \sum_i \int_\Omega r_i (w_i - v_i)^2 \,\mathrm{d}\mathcal{L}^n$, nonnegativity,
  continuity (`continuous_weightedL2Quad`), midpoint identity (`weightedL2Quad_midpoint_identity`),
  and convex-combination expansion (`weightedL2Quad_convex_comb_sub`).
* `Papers.arxiv_2206_02908.weightedROFObj`: composite ROF objective
  $\boldsymbol{w} \mapsto \frac{1}{2} \sum_i \int_\Omega r_i (w_i - v_i)^2
  \,\mathrm{d}\mathcal{L}^n + R_1(\boldsymbol{w})$.
* `Papers.arxiv_2206_02908.IsSubgradientR1L2`,
  `Papers.arxiv_2206_02908.isSubgradientR1L2_of_tendsto_L2`: $L^2$-subdifferential predicate
  $\boldsymbol{p} \in \partial R_1(\boldsymbol{w})$ and its sequential demiclosedness in
  $(L^2(\Omega))^{N_{\mathrm{mat}}}$.
* `Papers.arxiv_2206_02908.existsUnique_minimizer_weightedROFObj`,
  `Papers.arxiv_2206_02908.weightedROFMinimizer`,
  `Papers.arxiv_2206_02908.weightedROFSubgrad`,
  `Papers.arxiv_2206_02908.isSubgradientR1L2_weightedROFMinimizer`: unique solvability under
  uniformly positive weights $r_i \ge r_{\min} > 0$, $\mathrm{BV}(\Omega)$ and simplex regularity,
  and first-order optimality $r_i (v_i - w_i^*) \in (\partial R_1(\boldsymbol{w}^*))_i$.

## Source correspondence

* Section 3.1 (weighted ROF subproblem ): `weightedL2Quad`, `weightedROFObj`,
  `existsUnique_minimizer_weightedROFObj`, `weightedROFMinimizer`.
* Section 3.6 (optimality condition  and Step 3 limit criticality):
  `IsSubgradientR1L2`, `weightedROFSubgrad`, `isSubgradientR1L2_weightedROFMinimizer`,
  `isSubgradientR1L2_of_tendsto_L2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2206_02908

variable {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}

/-! ### 1. Simplex-Constrained Total-Variation Regularizer on $(L^2(\Omega))^{N_{\mathrm{mat}}}$ -/

section RegR1L2

variable (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))

/-- Simplex-constrained total-variation regularizer $R_1$ lifted to
$(L^2(\Omega))^{N_{\mathrm{mat}}}$ via `matLpToL1`. -/
def regR1L2 (w : MaterialDistributionLp Ω 2 Nmat) : EReal :=
  regR1 (matLpToL1 hΩb 2 w)

/-- Unfolded definition of `regR1L2`. -/
theorem regR1L2_def (w : MaterialDistributionLp Ω 2 Nmat) :
    regR1L2 hΩb w = regR1 (matLpToL1 hΩb 2 w) := by rw [regR1L2]

/-- `regR1L2` is always nonnegative. -/
theorem regR1L2_nonneg (w : MaterialDistributionLp Ω 2 Nmat) : 0 ≤ regR1L2 hΩb w :=
  regR1_nonneg (matLpToL1 hΩb 2 w)

/-- `regR1L2` never takes the value `⊥`. -/
theorem regR1L2_ne_bot (w : MaterialDistributionLp Ω 2 Nmat) : regR1L2 hΩb w ≠ ⊥ :=
  regR1_ne_bot (matLpToL1 hΩb 2 w)

/-- Finiteness characterization of `regR1L2`: `regR1L2 hΩb w < ⊤` iff `w` is simplex-admissible
and each component belongs to $\mathrm{BV}(\Omega)$. -/
theorem regR1L2_lt_top_iff (w : MaterialDistributionLp Ω 2 Nmat) :
    regR1L2 hΩb w < ⊤ ↔
      IsSimplexAdmissible w ∧ ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w i) := by
  rw [regR1L2_def, regR1_lt_top_iff, isSimplexAdmissible_matLpToL1_iff hΩb 2 w]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hae := coeFn_matLpToL1 hΩb 2 w i
  rw [TauCeti.memBV_iff, TauCeti.memBV_iff, TauCeti.totalVariationOn_congr_ae hae]
  exact and_congr_left fun _ ↦ integrable_congr hae

/-- `regR1L2` vanishes on every pure-material constant distribution. -/
theorem regR1L2_pureMaterialLp (j : Fin Nmat) : regR1L2 hΩb (pureMaterialLp hΩb 2 j) = 0 := by
  have heq : matLpToL1 hΩb 2 (pureMaterialLp hΩb 2 j) = pureMaterialLp hΩb 1 j := by
    funext i; ext1
    exact (coeFn_matLpToL1 hΩb 2 (pureMaterialLp hΩb 2 j) i).trans <|
      (coeFn_pureMaterialLp hΩb 2 j i).trans (coeFn_pureMaterialLp hΩb 1 j i).symm
  rw [regR1L2_def, heq, regR1_pureMaterialLp]

/-- Sequential $(L^2(\Omega))^{N_{\mathrm{mat}}}$-lower semicontinuity of `regR1L2`. -/
theorem regR1L2_le_liminf_of_tendsto_L2
    {wk : ℕ → MaterialDistributionLp Ω 2 Nmat} {w : MaterialDistributionLp Ω 2 Nmat}
    (htend : Tendsto wk atTop (𝓝 w)) :
    regR1L2 hΩb w ≤ liminf (fun k ↦ regR1L2 hΩb (wk k)) atTop :=
  regR1_le_liminf_of_tendsto_L1 ((continuous_matLpToL1 hΩb 2).continuousAt.tendsto.comp htend)

private lemma matLpToL1_smul_add (a b : ℝ) (u v : MaterialDistributionLp Ω 2 Nmat) :
    matLpToL1 hΩb 2 (a • u + b • v) = a • matLpToL1 hΩb 2 u + b • matLpToL1 hΩb 2 v := by
  funext i; simp [matLpToL1_def, map_add, map_smul]

/-- Convexity of the real epigraph of `regR1L2`. -/
theorem convex_epigraph_regR1L2 :
    Convex ℝ {p : MaterialDistributionLp Ω 2 Nmat × ℝ | regR1L2 hΩb p.1 ≤ p.2} := by
  rintro ⟨u, r₁⟩ hr₁ ⟨v, r₂⟩ hr₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hr₁ hr₂ ⊢
  rw [regR1L2_def, matLpToL1_smul_add]
  exact convex_epigraph_regR1 (n := n) (Nmat := Nmat) (Ω := Ω)
    (x := (matLpToL1 hΩb 2 u, r₁)) hr₁ (y := (matLpToL1 hΩb 2 v, r₂)) hr₂ ha hb hab

private lemma regR1L2_smul_add_le_coe {u v : MaterialDistributionLp Ω 2 Nmat}
    (hu : regR1L2 hΩb u < ⊤) (hv : regR1L2 hΩb v < ⊤) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    regR1L2 hΩb ((1 - t) • u + t • v) ≤
      (((1 - t) * (regR1L2 hΩb u).toReal + t * (regR1L2 hΩb v).toReal : ℝ) : EReal) :=
  convex_epigraph_regR1L2 hΩb
    (x := (u, (regR1L2 hΩb u).toReal)) (by simp [EReal.coe_toReal hu.ne (regR1L2_ne_bot hΩb u)])
    (y := (v, (regR1L2 hΩb v).toReal)) (by simp [EReal.coe_toReal hv.ne (regR1L2_ne_bot hΩb v)])
    (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Convexity inequality for `regR1L2` on finite-value arguments. -/
theorem regR1L2_smul_add_le {u v : MaterialDistributionLp Ω 2 Nmat}
    (hu : regR1L2 hΩb u < ⊤) (hv : regR1L2 hΩb v < ⊤) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    regR1L2 hΩb ((1 - t) • u + t • v) ≤
      ((1 - t : ℝ) : EReal) * regR1L2 hΩb u + ((t : ℝ) : EReal) * regR1L2 hΩb v := by
  rw [← EReal.coe_toReal hu.ne (regR1L2_ne_bot hΩb u),
    ← EReal.coe_toReal hv.ne (regR1L2_ne_bot hΩb v),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  exact regR1L2_smul_add_le_coe hΩb hu hv ht

/-- Real-valued convexity inequality for `(regR1L2 hΩb ·).toReal` on finite-value arguments. -/
theorem toReal_regR1L2_smul_add_le {u v : MaterialDistributionLp Ω 2 Nmat}
    (hu : regR1L2 hΩb u < ⊤) (hv : regR1L2 hΩb v < ⊤) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (regR1L2 hΩb ((1 - t) • u + t • v)).toReal ≤
      (1 - t) * (regR1L2 hΩb u).toReal + t * (regR1L2 hΩb v).toReal := by
  have hle := regR1L2_smul_add_le_coe hΩb hu hv ht
  have hlt : regR1L2 hΩb ((1 - t) • u + t • v) < ⊤ := hle.trans_lt (EReal.coe_lt_top _)
  rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hlt.ne (regR1L2_ne_bot hΩb _)]

end RegR1L2

/-! ### 2. Weighted $L^2$ Quadratic Term -/

section WeightedL2Quad

section MulLinftyL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma ae_norm_mul_le_norm_mul (r : Lp ℝ ⊤ μ) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, ‖r x * f x‖ ≤ ‖‖r‖ * f x‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (r : α → ℝ)) (μ := μ)] with x hx
  have htop : eLpNormEssSup (r : α → ℝ) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable r)]; exact Lp.eLpNorm_ne_top r
  have hr : ‖r x‖ ≤ ‖r‖ := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable r)]
    simpa only [toReal_eNorm] using ENNReal.toReal_mono htop hx
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg r)]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

private lemma memLp_mul_lpTop_L2 (r : Lp ℝ ⊤ μ) (f : Lp ℝ 2 μ) :
    MemLp (fun x ↦ r x * f x) 2 μ :=
  ((Lp.memLp f).const_mul ‖r‖).mono
    ((Lp.aestronglyMeasurable r).mul (Lp.aestronglyMeasurable f)) (ae_norm_mul_le_norm_mul r f)

private def mulLinftyL2 (r : Lp ℝ ⊤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun f := (memLp_mul_lpTop_L2 r f).toLp _
      map_add' f g := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_lpTop_L2 r (f + g)),
          Lp.coeFn_add ((memLp_mul_lpTop_L2 r f).toLp _) ((memLp_mul_lpTop_L2 r g).toLp _),
          MemLp.coeFn_toLp (memLp_mul_lpTop_L2 r f), MemLp.coeFn_toLp (memLp_mul_lpTop_L2 r g),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5; rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' c f := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_lpTop_L2 r (c • f)),
          Lp.coeFn_smul c ((memLp_mul_lpTop_L2 r f).toLp _),
          MemLp.coeFn_toLp (memLp_mul_lpTop_L2 r f), Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    ‖r‖ fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp _ (memLp_mul_lpTop_L2 r f), Lp.norm_def]
      have hmono := eLpNorm_mono_ae ((Lp.aestronglyMeasurable r).mul (Lp.aestronglyMeasurable f))
        (ae_norm_mul_le_norm_mul r f) (p := 2)
      have hsmul : eLpNorm (fun x ↦ ‖r‖ * f x) 2 μ =
          ENNReal.ofReal ‖r‖ * eLpNorm (f : α → ℝ) 2 μ := by
        simpa [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg r)]
          using eLpNorm_const_smul (‖r‖ : ℝ) (f : α → ℝ) (p := 2) (μ := μ)
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) (hmono.trans_eq hsmul)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg r)] at hto

private lemma coeFn_mulLinftyL2 (r : Lp ℝ ⊤ μ) (f : Lp ℝ 2 μ) :
    (mulLinftyL2 r f : α → ℝ) =ᵐ[μ] fun x ↦ r x * f x :=
  MemLp.coeFn_toLp (memLp_mul_lpTop_L2 r f)

private lemma inner_mulLinftyL2 (r : Lp ℝ ⊤ μ) (f g : Lp ℝ 2 μ) :
    ⟪mulLinftyL2 r f, g⟫ = ∫ x, r x * f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae <| (coeFn_mulLinftyL2 r f).mono fun x hx ↦ ?_
  simp [hx, RCLike.inner_apply]; ring

private lemma inner_mulLinftyL2_self (r : Lp ℝ ⊤ μ) (f : Lp ℝ 2 μ) :
    ⟪mulLinftyL2 r f, f⟫ = ∫ x, r x * (f x) ^ 2 ∂μ := by
  rw [inner_mulLinftyL2]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma inner_mulLinftyL2_comm (r : Lp ℝ ⊤ μ) (f g : Lp ℝ 2 μ) :
    ⟪mulLinftyL2 r f, g⟫ = ⟪mulLinftyL2 r g, f⟫ := by
  rw [inner_mulLinftyL2, inner_mulLinftyL2]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma integrable_mul_lpTop_sub_sq (r : Lp ℝ ⊤ μ) (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ r x * (f x - g x) ^ 2) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (mulLinftyL2 r (f - g)) (f - g)).congr ?_
  filter_upwards [coeFn_mulLinftyL2 r (f - g), Lp.coeFn_sub f g] with x h1 h2
  simp only [Pi.sub_apply] at h2; rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring

end MulLinftyL2

/-- Weighted $L^2$ quadratic fidelity term
$\frac{1}{2} \sum_{i=1}^{N_{\mathrm{mat}}} \int_\Omega r_i(z) (w_i(z) - v_i(z))^2
\,\mathrm{d}\mathcal{L}^n(z)$. -/
def weightedL2Quad (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v w : MaterialDistributionLp Ω 2 Nmat) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin Nmat, ∫ z, r i z * (w i z - v i z) ^ 2 ∂domainMeasure Ω

/-- Unfolded definition of `weightedL2Quad`. -/
theorem weightedL2Quad_def (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v w : MaterialDistributionLp Ω 2 Nmat) :
    weightedL2Quad r v w =
      (1 / 2 : ℝ) * ∑ i : Fin Nmat, ∫ z, r i z * (w i z - v i z) ^ 2 ∂domainMeasure Ω := by
  rw [weightedL2Quad]

private lemma sum_integral_sub_sq_eq_inner (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (u v : MaterialDistributionLp Ω 2 Nmat) :
    (∑ i : Fin Nmat, ∫ z, r i z * (u i z - v i z) ^ 2 ∂domainMeasure Ω) =
      ∑ i : Fin Nmat, ⟪mulLinftyL2 (r i) (u i - v i), u i - v i⟫ :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_mulLinftyL2_self]
    refine integral_congr_ae <| (Lp.coeFn_sub (u i) (v i)).mono fun z hz ↦ ?_
    simp only [Pi.sub_apply] at hz; dsimp only; rw [hz]

private lemma weightedL2Quad_eq_inner (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v w : MaterialDistributionLp Ω 2 Nmat) :
    weightedL2Quad r v w =
      (1 / 2 : ℝ) * ∑ i : Fin Nmat, ⟪mulLinftyL2 (r i) (w i - v i), w i - v i⟫ := by
  rw [weightedL2Quad_def, sum_integral_sub_sq_eq_inner]

/-- Nonnegativity of `weightedL2Quad` when every weight $r_i$ is nonnegative a.e. on $\Omega$. -/
theorem weightedL2Quad_nonneg {r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)}
    (hr : ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ r i z)
    (v w : MaterialDistributionLp Ω 2 Nmat) : 0 ≤ weightedL2Quad r v w := by
  rw [weightedL2Quad_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    integral_nonneg_of_ae ((hr i).mono fun z hz ↦ mul_nonneg hz (sq_nonneg _)))

/-- Continuity of `weightedL2Quad r v` on $(L^2(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem continuous_weightedL2Quad (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v : MaterialDistributionLp Ω 2 Nmat) : Continuous (weightedL2Quad r v) := by
  rw [show weightedL2Quad r v = fun w ↦
      (1 / 2 : ℝ) * ∑ i : Fin Nmat, ⟪mulLinftyL2 (r i) (w i - v i), w i - v i⟫ from
    funext fun w ↦ weightedL2Quad_eq_inner r v w]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  have hsub : Continuous (fun w : MaterialDistributionLp Ω 2 Nmat ↦ w i - v i) :=
    (continuous_apply i).sub continuous_const
  exact ((mulLinftyL2 (r i)).continuous.comp hsub).inner hsub

/-- Exact midpoint parallelogram identity for `weightedL2Quad`. -/
theorem weightedL2Quad_midpoint_identity (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v u w : MaterialDistributionLp Ω 2 Nmat) :
    weightedL2Quad r v ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) =
      (1 / 2 : ℝ) * weightedL2Quad r v u + (1 / 2 : ℝ) * weightedL2Quad r v w -
        (1 / 8 : ℝ) * ∑ i : Fin Nmat, ∫ z, r i z * (w i z - u i z) ^ 2 ∂domainMeasure Ω := by
  rw [weightedL2Quad_eq_inner, weightedL2Quad_eq_inner, weightedL2Quad_eq_inner,
    sum_integral_sub_sq_eq_inner]
  have hterm (i : Fin Nmat) :
      ⟪mulLinftyL2 (r i) (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) i - v i),
          ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) i - v i⟫ =
        (1 / 2 : ℝ) * ⟪mulLinftyL2 (r i) (u i - v i), u i - v i⟫ +
          (1 / 2 : ℝ) * ⟪mulLinftyL2 (r i) (w i - v i), w i - v i⟫ -
          (1 / 4 : ℝ) * ⟪mulLinftyL2 (r i) (w i - u i), w i - u i⟫ := by
    have h1 : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) i - v i =
        (1 / 2 : ℝ) • (u i - v i) + (1 / 2 : ℝ) • (w i - v i) := by
      simp only [Pi.add_apply, Pi.smul_apply]; module
    rw [h1, show w i - u i = (w i - v i) - (u i - v i) by abel]
    generalize u i - v i = a; generalize w i - v i = b
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [inner_mulLinftyL2_comm (r i) b a]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Exact quadratic expansion of `weightedL2Quad r v` along a line segment
$(1 - t)\boldsymbol{u} + t\boldsymbol{z}$. -/
theorem weightedL2Quad_convex_comb_sub (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v u z : MaterialDistributionLp Ω 2 Nmat) (t : ℝ) :
    weightedL2Quad r v ((1 - t) • u + t • z) - weightedL2Quad r v u =
      t * (∑ i : Fin Nmat,
        ∫ x, r i x * (u i x - v i x) * (z i x - u i x) ∂domainMeasure Ω) +
      (t ^ 2 / 2) * (∑ i : Fin Nmat,
        ∫ x, r i x * (z i x - u i x) ^ 2 ∂domainMeasure Ω) := by
  rw [weightedL2Quad_eq_inner, weightedL2Quad_eq_inner, sum_integral_sub_sq_eq_inner]
  have hlin : ∑ i : Fin Nmat,
        ∫ x, r i x * (u i x - v i x) * (z i x - u i x) ∂domainMeasure Ω =
      ∑ i : Fin Nmat, ⟪mulLinftyL2 (r i) (u i - v i), z i - u i⟫ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_mulLinftyL2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u i) (v i), Lp.coeFn_sub (z i) (u i)] with x h1 h2
      simp only [Pi.sub_apply] at h1 h2; rw [h1, h2]
  rw [hlin]
  have hterm (i : Fin Nmat) :
      ⟪mulLinftyL2 (r i) (((1 - t) • u + t • z) i - v i),
          ((1 - t) • u + t • z) i - v i⟫ =
        ⟪mulLinftyL2 (r i) (u i - v i), u i - v i⟫ +
          2 * t * ⟪mulLinftyL2 (r i) (u i - v i), z i - u i⟫ +
          t ^ 2 * ⟪mulLinftyL2 (r i) (z i - u i), z i - u i⟫ := by
    have h1 : ((1 - t) • u + t • z) i - v i = (u i - v i) + t • (z i - u i) := by
      simp only [Pi.add_apply, Pi.smul_apply]; module
    rw [h1]; generalize u i - v i = a; generalize z i - u i = d
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [inner_mulLinftyL2_comm (r i) d a]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end WeightedL2Quad

/-! ### 3. Weighted ROF Objective -/

section WeightedROFObj

variable (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))

/-- Weighted Rudin--Osher--Fatemi objective on $(L^2(\Omega))^{N_{\mathrm{mat}}}$:
$\boldsymbol{w} \mapsto \frac{1}{2} \sum_i \int_\Omega r_i (w_i - v_i)^2 \,\mathrm{d}\mathcal{L}^n
+ R_1(\boldsymbol{w})$. -/
def weightedROFObj (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v w : MaterialDistributionLp Ω 2 Nmat) : EReal :=
  ((weightedL2Quad r v w : ℝ) : EReal) + regR1L2 hΩb w

/-- Unfolded definition of `weightedROFObj`. -/
theorem weightedROFObj_def (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v w : MaterialDistributionLp Ω 2 Nmat) :
    weightedROFObj hΩb r v w =
      ((weightedL2Quad r v w : ℝ) : EReal) + regR1L2 hΩb w := by rw [weightedROFObj]

/-- Nonnegativity of `weightedROFObj` when every weight $r_i$ is nonnegative a.e. on $\Omega$. -/
theorem weightedROFObj_nonneg {r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)}
    (hr : ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ r i z)
    (v w : MaterialDistributionLp Ω 2 Nmat) : 0 ≤ weightedROFObj hΩb r v w :=
  add_nonneg (EReal.coe_nonneg.mpr (weightedL2Quad_nonneg hr v w)) (regR1L2_nonneg hΩb w)

/-- `weightedROFObj` never takes the value `⊥`. -/
theorem weightedROFObj_ne_bot (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v w : MaterialDistributionLp Ω 2 Nmat) : weightedROFObj hΩb r v w ≠ ⊥ := by
  rw [weightedROFObj_def]
  exact EReal.add_eq_bot_iff.not.mpr (not_or.mpr ⟨EReal.coe_ne_bot _, regR1L2_ne_bot hΩb w⟩)

/-- `weightedROFObj` is finite at every pure-material constant distribution. -/
theorem weightedROFObj_pureMaterialLp_lt_top (r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (v : MaterialDistributionLp Ω 2 Nmat) (j : Fin Nmat) :
    weightedROFObj hΩb r v (pureMaterialLp hΩb 2 j) < ⊤ := by
  rw [weightedROFObj_def, regR1L2_pureMaterialLp, add_zero]; exact EReal.coe_lt_top _

private lemma regR1L2_lt_top_of_weightedROFObj_lt_top
    {r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)} {v w : MaterialDistributionLp Ω 2 Nmat}
    (hlt : weightedROFObj hΩb r v w < ⊤) : regR1L2 hΩb w < ⊤ := by
  by_contra htop
  rw [weightedROFObj_def, top_le_iff.mp (le_of_not_gt htop),
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hlt
  exact (lt_irrefl (⊤ : EReal)) hlt

private lemma toReal_weightedROFObj {r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)}
    {v w : MaterialDistributionLp Ω 2 Nmat} (hw : regR1L2 hΩb w < ⊤) :
    weightedROFObj hΩb r v w =
      ((weightedL2Quad r v w + (regR1L2 hΩb w).toReal : ℝ) : EReal) := by
  rw [weightedROFObj_def, EReal.coe_add, EReal.coe_toReal hw.ne (regR1L2_ne_bot hΩb w)]

end WeightedROFObj

/-! ### 4. $L^2$-Subdifferential Predicate and Sequential Demiclosedness -/

section Subdifferential

/-- $L^2$-subdifferential predicate $\boldsymbol{p} \in \partial R_1(\boldsymbol{w})$ on
$(L^2(\Omega))^{N_{\mathrm{mat}}}$: $R_1(\boldsymbol{w}) < \infty$ and
$R_1(\boldsymbol{w}) + \sum_i \int_\Omega p_i (z_i - w_i) \,\mathrm{d}\mathcal{L}^n \le
R_1(\boldsymbol{z})$ for all $\boldsymbol{z} \in (L^2(\Omega))^{N_{\mathrm{mat}}}$. -/
def IsSubgradientR1L2 (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w p : MaterialDistributionLp Ω 2 Nmat) : Prop :=
  regR1L2 hΩb w < ⊤ ∧
    ∀ z : MaterialDistributionLp Ω 2 Nmat,
      regR1L2 hΩb w +
        ((∑ i : Fin Nmat, ∫ x, p i x * (z i x - w i x) ∂domainMeasure Ω : ℝ) : EReal) ≤
        regR1L2 hΩb z

/-- Unfolded definition of `IsSubgradientR1L2`. -/
theorem isSubgradientR1L2_def (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w p : MaterialDistributionLp Ω 2 Nmat) :
    IsSubgradientR1L2 hΩb w p ↔
      regR1L2 hΩb w < ⊤ ∧
        ∀ z : MaterialDistributionLp Ω 2 Nmat,
          regR1L2 hΩb w +
            ((∑ i : Fin Nmat, ∫ x, p i x * (z i x - w i x) ∂domainMeasure Ω : ℝ) : EReal) ≤
            regR1L2 hΩb z := Iff.rfl

/-- Simp characterization of `IsSubgradientR1L2`. -/
@[simp, grind =]
theorem isSubgradientR1L2_iff (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w p : MaterialDistributionLp Ω 2 Nmat} :
    IsSubgradientR1L2 hΩb w p ↔
      regR1L2 hΩb w < ⊤ ∧
        ∀ z : MaterialDistributionLp Ω 2 Nmat,
          regR1L2 hΩb w +
            ((∑ i : Fin Nmat, ∫ x, p i x * (z i x - w i x) ∂domainMeasure Ω : ℝ) : EReal) ≤
            regR1L2 hΩb z := Iff.rfl

private lemma pairing_eq_sum_inner (p z w : MaterialDistributionLp Ω 2 Nmat) :
    (∑ i : Fin Nmat, ∫ x, p i x * (z i x - w i x) ∂domainMeasure Ω) =
      ∑ i : Fin Nmat, ⟪p i, z i - w i⟫ :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae <| (Lp.coeFn_sub (z i) (w i)).mono fun x hx ↦ ?_
    simp only [Pi.sub_apply] at hx; dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Sequential demiclosedness of $\partial R_1$ in $(L^2(\Omega))^{N_{\mathrm{mat}}}$: if
$\boldsymbol{w}_k \to \boldsymbol{w}$ and $\boldsymbol{p}_k \to \boldsymbol{p}$ strongly with
$\boldsymbol{p}_k \in \partial R_1(\boldsymbol{w}_k)$, then
$\boldsymbol{p} \in \partial R_1(\boldsymbol{w})$. -/
theorem isSubgradientR1L2_of_tendsto_L2 [NeZero Nmat]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {wk pk : ℕ → MaterialDistributionLp Ω 2 Nmat} {w p : MaterialDistributionLp Ω 2 Nmat}
    (hw : Tendsto wk atTop (𝓝 w)) (hp : Tendsto pk atTop (𝓝 p))
    (hsub : ∀ k, IsSubgradientR1L2 hΩb (wk k) (pk k)) :
    IsSubgradientR1L2 hΩb w p := by
  have hbound : ∀ z : MaterialDistributionLp Ω 2 Nmat, regR1L2 hΩb z < ⊤ →
      regR1L2 hΩb w ≤
        (((regR1L2 hΩb z).toReal -
          ∑ i : Fin Nmat, ∫ x, p i x * (z i x - w i x) ∂domainMeasure Ω : ℝ) : EReal) := by
    intro z hz_lt
    have hz_eq := EReal.coe_toReal hz_lt.ne (regR1L2_ne_bot hΩb z)
    have hle_k : ∀ k, regR1L2 hΩb (wk k) ≤
        (((regR1L2 hΩb z).toReal -
          ∑ i : Fin Nmat, ∫ x, pk k i x * (z i x - wk k i x) ∂domainMeasure Ω : ℝ) : EReal) := by
      intro k
      have hk := (hsub k).2 z
      have hwk_eq := EReal.coe_toReal (hsub k).1.ne (regR1L2_ne_bot hΩb (wk k))
      rw [← hwk_eq, ← hz_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
      rw [← hwk_eq, EReal.coe_le_coe_iff]; linarith
    have htend_pair : Tendsto
        (fun k ↦ ∑ i : Fin Nmat, ∫ x, pk k i x * (z i x - wk k i x) ∂domainMeasure Ω) atTop
        (𝓝 (∑ i : Fin Nmat, ∫ x, p i x * (z i x - w i x) ∂domainMeasure Ω)) := by
      simp_rw [pairing_eq_sum_inner]
      exact tendsto_finsetSum Finset.univ fun i _ ↦
        ((tendsto_pi_nhds.mp hp) i).inner (tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hw) i))
    have htend_rhs :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (regR1L2 hΩb z).toReal)).sub htend_pair)
    calc regR1L2 hΩb w
        ≤ liminf (fun k ↦ regR1L2 hΩb (wk k)) atTop := regR1L2_le_liminf_of_tendsto_L2 hΩb hw
      _ ≤ liminf (fun k ↦ (((regR1L2 hΩb z).toReal -
            ∑ i : Fin Nmat, ∫ x, pk k i x * (z i x - wk k i x) ∂domainMeasure Ω : ℝ) : EReal))
            atTop := liminf_le_liminf (Eventually.of_forall hle_k)
      _ = _ := htend_rhs.liminf_eq
  have hw_lt : regR1L2 hΩb w < ⊤ :=
    (hbound (pureMaterialLp hΩb 2 ⟨0, NeZero.pos Nmat⟩)
      (by rw [regR1L2_pureMaterialLp]; exact EReal.coe_lt_top 0)).trans_lt (EReal.coe_lt_top _)
  refine ⟨hw_lt, fun z ↦ ?_⟩
  rcases eq_or_ne (regR1L2 hΩb z) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · have hle := hbound z hne.lt_top
    have hw_eq := EReal.coe_toReal hw_lt.ne (regR1L2_ne_bot hΩb w)
    have hz_eq := EReal.coe_toReal hne (regR1L2_ne_bot hΩb z)
    rw [← hw_eq, EReal.coe_le_coe_iff] at hle
    rw [← hw_eq, ← hz_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

end Subdifferential

/-! ### 5. Unique Solvability and First-Order Optimality Condition -/

section ExistenceUniquenessOptimality

/-- First-order $L^2$-subdifferential optimality condition for any finite-energy minimizer of
`weightedROFObj`: every $L^2$ representative `p` of $r_i (v_i - w_i^*)$ lies in
$\partial R_1(\boldsymbol{w}^*)$. -/
theorem isSubgradientR1L2_of_isMinimizer_weightedROFObj
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)} {v wStar p : MaterialDistributionLp Ω 2 Nmat}
    (hlt : weightedROFObj hΩb r v wStar < ⊤)
    (hmin : ∀ w : MaterialDistributionLp Ω 2 Nmat,
      weightedROFObj hΩb r v wStar ≤ weightedROFObj hΩb r v w)
    (hp : ∀ i : Fin Nmat, (p i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun x ↦ r i x * (v i x - wStar i x)) :
    IsSubgradientR1L2 hΩb wStar p := by
  have hw_r1 := regR1L2_lt_top_of_weightedROFObj_lt_top hΩb hlt
  refine ⟨hw_r1, fun z ↦ ?_⟩
  rcases eq_or_ne (regR1L2 hΩb z) ⊤ with htop | hne
  · rw [htop]; exact le_top
  have hz_r1 : regR1L2 hΩb z < ⊤ := hne.lt_top
  set A : ℝ := ∑ i : Fin Nmat,
    ∫ x, r i x * (wStar i x - v i x) * (z i x - wStar i x) ∂domainMeasure Ω
  set B : ℝ := ∑ i : Fin Nmat, ∫ x, r i x * (z i x - wStar i x) ^ 2 ∂domainMeasure Ω
  have hp_eq : (∑ i : Fin Nmat, ∫ x, p i x * (z i x - wStar i x) ∂domainMeasure Ω) = -A := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_neg]
    exact integral_congr_ae <| (hp i).mono fun x hx ↦ by dsimp only; rw [hx]; ring
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (regR1L2 hΩb wStar).toReal - A - (regR1L2 hΩb z).toReal ≤ (t / 2) * B := by
    intro t ht0 ht1
    let wt : MaterialDistributionLp Ω 2 Nmat := (1 - t) • wStar + t • z
    have hwt_r1 : regR1L2 hΩb wt < ⊤ :=
      (regR1L2_smul_add_le_coe hΩb hw_r1 hz_r1 ⟨ht0.le, ht1⟩).trans_lt (EReal.coe_lt_top _)
    have hconv := toReal_regR1L2_smul_add_le hΩb hw_r1 hz_r1 ⟨ht0.le, ht1⟩
    have hle_wt := hmin wt
    rw [toReal_weightedROFObj hΩb hw_r1, toReal_weightedROFObj hΩb hwt_r1,
      EReal.coe_le_coe_iff] at hle_wt
    have hquad := weightedL2Quad_convex_comb_sub r v wStar z t
    have hmul : 0 ≤ t * (A + (regR1L2 hΩb z).toReal - (regR1L2 hΩb wStar).toReal +
        (t / 2) * B) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right hmul ht0]
  have hreal : (regR1L2 hΩb wStar).toReal + (-A) ≤ (regR1L2 hΩb z).toReal := by
    by_contra hgt; push Not at hgt
    set D : ℝ := (regR1L2 hΩb wStar).toReal - A - (regR1L2 hΩb z).toReal
    have hD : 0 < D := by simp only [D]; linarith
    by_cases hB : B ≤ 0
    · linarith [hstep 1 zero_lt_one le_rfl]
    · push Not at hB
      have h1 := hstep (min 1 (D / B)) (lt_min zero_lt_one (div_pos hD hB)) (min_le_left _ _)
      have h2 : (min 1 (D / B) / 2) * B ≤ D / 2 :=
        calc (min 1 (D / B) / 2) * B ≤ ((D / B) / 2) * B := by
              nlinarith [min_le_right (1 : ℝ) (D / B)]
          _ = D / 2 := by field_simp [hB.ne']
      linarith
  rw [hp_eq, ← EReal.coe_toReal hw_r1.ne (regR1L2_ne_bot hΩb wStar),
    ← EReal.coe_toReal hz_r1.ne (regR1L2_ne_bot hΩb z), ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal

/-- Uniqueness of finite-energy minimizers of `weightedROFObj` under a uniform positive lower
bound on the weights $r_i$. -/
theorem eq_of_isMinimizer_weightedROFObj
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)} {rmin : ℝ} (hrmin : 0 < rmin)
    (hr : ∀ i : Fin Nmat, ∀ᵐ x ∂domainMeasure Ω, rmin ≤ r i x)
    {v u w : MaterialDistributionLp Ω 2 Nmat}
    (hu_lt : weightedROFObj hΩb r v u < ⊤)
    (hu_min : ∀ z : MaterialDistributionLp Ω 2 Nmat,
      weightedROFObj hΩb r v u ≤ weightedROFObj hΩb r v z)
    (hw_min : ∀ z : MaterialDistributionLp Ω 2 Nmat,
      weightedROFObj hΩb r v w ≤ weightedROFObj hΩb r v z) : u = w := by
  have heq_obj : weightedROFObj hΩb r v u = weightedROFObj hΩb r v w :=
    le_antisymm (hu_min w) (hw_min u)
  have hu_r1 := regR1L2_lt_top_of_weightedROFObj_lt_top hΩb hu_lt
  have hw_r1 := regR1L2_lt_top_of_weightedROFObj_lt_top hΩb (heq_obj ▸ hu_lt)
  let mid : MaterialDistributionLp Ω 2 Nmat := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w
  have hmid_eq : mid = (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • w := by simp only [mid]; norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid_r1 : regR1L2 hΩb mid < ⊤ :=
    hmid_eq ▸ (regR1L2_smul_add_le_coe hΩb hu_r1 hw_r1 hhalf).trans_lt (EReal.coe_lt_top _)
  have hmid_conv : (regR1L2 hΩb mid).toReal ≤
      (1 / 2 : ℝ) * (regR1L2 hΩb u).toReal + (1 / 2 : ℝ) * (regR1L2 hΩb w).toReal := by
    have h := toReal_regR1L2_smul_add_le hΩb hu_r1 hw_r1 hhalf; rw [← hmid_eq] at h; linarith
  rw [toReal_weightedROFObj hΩb hu_r1, toReal_weightedROFObj hΩb hw_r1,
    EReal.coe_eq_coe_iff] at heq_obj
  have hle_mid := hu_min mid
  rw [toReal_weightedROFObj hΩb hu_r1, toReal_weightedROFObj hΩb hmid_r1,
    EReal.coe_le_coe_iff] at hle_mid
  have hquad : weightedL2Quad r v mid = _ := weightedL2Quad_midpoint_identity r v u w
  have hterm_nn (i : Fin Nmat) : 0 ≤ ∫ z, r i z * (w i z - u i z) ^ 2 ∂domainMeasure Ω :=
    integral_nonneg_of_ae <| (hr i).mono fun z hz ↦ mul_nonneg (hrmin.le.trans hz) (sq_nonneg _)
  have hsum_eq : ∑ i : Fin Nmat, ∫ z, r i z * (w i z - u i z) ^ 2 ∂domainMeasure Ω = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hterm_nn i)
  funext i; ext1
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm_nn j)).mp hsum_eq i
    (Finset.mem_univ i)
  have hae_zero : (fun z ↦ r i z * (w i z - u i z) ^ 2) =ᵐ[domainMeasure Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((hr i).mono fun z hz ↦ mul_nonneg (hrmin.le.trans hz) (sq_nonneg _))
      (integrable_mul_lpTop_sub_sq (r i) (w i) (u i))).mp hzero
  filter_upwards [hae_zero, hr i] with z hz hr_z
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hz).resolve_left (hrmin.trans_le hr_z).ne'))).symm

/-- Unique solvability, regularity, and first-order $L^2$-subdifferential optimality condition for
the weighted Rudin--Osher--Fatemi subproblem on the probability simplex. -/
theorem existsUnique_minimizer_weightedROFObj [NeZero Nmat]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)} {rmin : ℝ} (hrmin : 0 < rmin)
    (hr : ∀ i : Fin Nmat, ∀ᵐ x ∂domainMeasure Ω, rmin ≤ r i x)
    (v : MaterialDistributionLp Ω 2 Nmat) :
    ∃! wStar : MaterialDistributionLp Ω 2 Nmat,
      weightedROFObj hΩb r v wStar < ⊤ ∧
        (∀ w : MaterialDistributionLp Ω 2 Nmat,
          weightedROFObj hΩb r v wStar ≤ weightedROFObj hΩb r v w) ∧
        IsSimplexAdmissible wStar ∧
        (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wStar i)) ∧
        ∀ p : MaterialDistributionLp Ω 2 Nmat,
          (∀ i : Fin Nmat, (p i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
            fun x ↦ r i x * (v i x - wStar i x)) →
          IsSubgradientR1L2 hΩb wStar p := by
  have hr0 : ∀ i : Fin Nmat, ∀ᵐ x ∂domainMeasure Ω, 0 ≤ r i x :=
    fun i ↦ (hr i).mono fun _ hx ↦ hrmin.le.trans hx
  let m : EReal := ⨅ w : MaterialDistributionLp Ω 2 Nmat, weightedROFObj hΩb r v w
  have hm_nonneg : 0 ≤ m := le_iInf fun w ↦ weightedROFObj_nonneg hΩb hr0 v w
  have hm_lt_top : m < ⊤ :=
    (iInf_le _ (pureMaterialLp hΩb 2 ⟨0, NeZero.pos Nmat⟩)).trans_lt
      (weightedROFObj_pureMaterialLp_lt_top hΩb r v ⟨0, NeZero.pos Nmat⟩)
  have hm_eq := EReal.coe_toReal hm_lt_top.ne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hm_nonneg)
  have hex : ∀ k : ℕ, ∃ w : MaterialDistributionLp Ω 2 Nmat,
      weightedROFObj hΩb r v w < (((m.toReal + 1 / ((k : ℝ) + 1)) : ℝ) : EReal) := fun k ↦
    iInf_lt_iff.mp <| calc m = (m.toReal : EReal) := hm_eq.symm
      _ < _ := by
          rw [EReal.coe_lt_coe_iff]
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
  choose wk hwk_lt using hex
  let M : ℝ≥0 := ⟨m.toReal + 1, by linarith [EReal.toReal_nonneg hm_nonneg]⟩
  let uk : ℕ → MaterialDistributionLp Ω 1 Nmat := fun k ↦ matLpToL1 hΩb 2 (wk k)
  have hwk_reg_le : ∀ k, regR1 (uk k) ≤ ((M : ℝ) : EReal) := by
    intro k
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc regR1 (uk k) = (0 : EReal) + regR1L2 hΩb (wk k) := by rw [zero_add, regR1L2_def]
      _ ≤ ((weightedL2Quad r v (wk k) : ℝ) : EReal) + regR1L2 hΩb (wk k) :=
          add_le_add (EReal.coe_nonneg.mpr (weightedL2Quad_nonneg hr0 v (wk k))) le_rfl
      _ = weightedROFObj hΩb r v (wk k) := (weightedROFObj_def hΩb r v (wk k)).symm
      _ ≤ ((M : ℝ) : EReal) :=
          (hwk_lt k).le.trans (EReal.coe_le_coe_iff.mpr (by change _ ≤ m.toReal + 1; linarith))
  have huk_box : ∀ k, IsBoxAdmissible (uk k) := fun k ↦
    ((regR1_lt_top_iff (uk k)).mp
      ((hwk_reg_le k).trans_lt (EReal.coe_lt_top _))).1.isBoxAdmissible
  have huk_tv : ∀ k (i : Fin Nmat), TauCeti.totalVariationOn volume Ω (uk k i) ≤ M := by
    intro k i
    have hlt_k : regR1 (uk k) < ⊤ := (hwk_reg_le k).trans_lt (EReal.coe_lt_top _)
    have hbv_i : TauCeti.MemBV volume Ω (uk k i) := ((regR1_lt_top_iff (uk k)).mp hlt_k).2 i
    have hto_reg : (regR1 (uk k)).toReal ≤ (M : ℝ) := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hlt_k.ne (regR1_ne_bot (uk k))]
      exact hwk_reg_le k
    have hto_i : (TauCeti.totalVariationOn volume Ω (uk k i)).toReal ≤ (M : ℝ) :=
      (Finset.single_le_sum (f := fun j ↦ (TauCeti.totalVariationOn volume Ω (uk k j)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans <|
        (toReal_regR1_eq hlt_k.ne).symm.trans_le hto_reg
    rw [← ENNReal.ofReal_toReal hbv_i.totalVariationOn_lt_top.ne]
    exact (ENNReal.ofReal_le_ofReal hto_i).trans_eq (ENNReal.ofReal_coe_nnreal (p := M))
  obtain ⟨uStar, huStar, φ, _, _, hφ_mono, _, hφ_Lq⟩ :=
    exists_subseq_tendsto_Lq_of_boxAdmissible_totalVariationOn_le hΩb huk_box huk_tv
  let wStar : MaterialDistributionLp Ω 2 Nmat := boxAdmissibleToLp hΩb 2 huStar
  have hbox_eq : ∀ k, boxAdmissibleToLp hΩb 2 (huk_box k) = wk k := fun k ↦ by
    funext i; ext1
    exact (coeFn_boxAdmissibleToLp hΩb 2 (huk_box k) i).trans (coeFn_matLpToL1 hΩb 2 (wk k) i)
  have hφ_L2 : Tendsto (fun j ↦ wk (φ j)) atTop (𝓝 wStar) := by
    simpa only [hbox_eq] using hφ_Lq 2 (by norm_num)
  have htend_quad := continuous_coe_real_ereal.continuousAt.tendsto.comp
    ((continuous_weightedL2Quad r v).continuousAt.tendsto.comp hφ_L2)
  have htend_ub : Tendsto
      (fun j ↦ (((m.toReal + 1 / ((φ j : ℝ) + 1)) : ℝ) : EReal)) atTop (𝓝 m) := by
    have hinv : Tendsto (fun j ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, hm_eq, add_zero] using
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := m.toReal)).add hinv)
  have hwStar_le_m : weightedROFObj hΩb r v wStar ≤ m :=
    calc weightedROFObj hΩb r v wStar
        = ((weightedL2Quad r v wStar : ℝ) : EReal) + regR1L2 hΩb wStar :=
          weightedROFObj_def hΩb r v wStar
      _ ≤ liminf (fun j ↦ ((weightedL2Quad r v (wk (φ j)) : ℝ) : EReal)) atTop +
            liminf (fun j ↦ regR1L2 hΩb (wk (φ j))) atTop :=
          add_le_add htend_quad.liminf_eq.symm.le (regR1L2_le_liminf_of_tendsto_L2 hΩb hφ_L2)
      _ ≤ liminf (fun j ↦ weightedROFObj hΩb r v (wk (φ j))) atTop := by
          simp_rw [weightedROFObj_def]; exact EReal.le_liminf_add
      _ ≤ liminf (fun j ↦ (((m.toReal + 1 / ((φ j : ℝ) + 1)) : ℝ) : EReal)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun j ↦ (hwk_lt (φ j)).le)
      _ = m := htend_ub.liminf_eq
  have hwStar_lt : weightedROFObj hΩb r v wStar < ⊤ := hwStar_le_m.trans_lt hm_lt_top
  have hwStar_min : ∀ w : MaterialDistributionLp Ω 2 Nmat,
      weightedROFObj hΩb r v wStar ≤ weightedROFObj hΩb r v w :=
    fun w ↦ hwStar_le_m.trans (iInf_le _ w)
  obtain ⟨hwStar_adm, hwStar_bv⟩ :=
    (regR1L2_lt_top_iff hΩb wStar).mp (regR1L2_lt_top_of_weightedROFObj_lt_top hΩb hwStar_lt)
  refine ⟨wStar, ⟨hwStar_lt, hwStar_min, hwStar_adm, hwStar_bv,
      fun p hp ↦ isSubgradientR1L2_of_isMinimizer_weightedROFObj hΩb hwStar_lt hwStar_min hp⟩, ?_⟩
  rintro w' ⟨hw'_lt, hw'_min, _, _, _⟩
  exact eq_of_isMinimizer_weightedROFObj hΩb hrmin hr hw'_lt hw'_min hwStar_min

end ExistenceUniquenessOptimality

/-! ### 6. Canonical Weighted ROF Minimizer and Subgradient API -/

section MinimizerAPI

variable [NeZero Nmat] (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  {r : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)} {rmin : ℝ} (hrmin : 0 < rmin)
  (hr : ∀ i : Fin Nmat, ∀ᵐ x ∂domainMeasure Ω, rmin ≤ r i x)

/-- Canonical unique minimizer of the weighted ROF subproblem on $(L^2(\Omega))^{N_{\mathrm{mat}}}$
under uniformly positive weights $r_i \ge r_{\min} > 0$. -/
def weightedROFMinimizer (v : MaterialDistributionLp Ω 2 Nmat) :
    MaterialDistributionLp Ω 2 Nmat :=
  (existsUnique_minimizer_weightedROFObj hΩb hrmin hr v).choose

/-- The weighted ROF objective is finite at `weightedROFMinimizer`. -/
theorem weightedROFMinimizer_lt_top (v : MaterialDistributionLp Ω 2 Nmat) :
    weightedROFObj hΩb r v (weightedROFMinimizer hΩb hrmin hr v) < ⊤ :=
  (existsUnique_minimizer_weightedROFObj hΩb hrmin hr v).choose_spec.1.1

/-- Optimality of `weightedROFMinimizer` over $(L^2(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem weightedROFMinimizer_le (v w : MaterialDistributionLp Ω 2 Nmat) :
    weightedROFObj hΩb r v (weightedROFMinimizer hΩb hrmin hr v) ≤ weightedROFObj hΩb r v w :=
  (existsUnique_minimizer_weightedROFObj hΩb hrmin hr v).choose_spec.1.2.1 w

/-- Every minimizer of `weightedROFObj` equals `weightedROFMinimizer`. -/
theorem weightedROFMinimizer_unique {v w' : MaterialDistributionLp Ω 2 Nmat}
    (hw' : ∀ w : MaterialDistributionLp Ω 2 Nmat,
      weightedROFObj hΩb r v w' ≤ weightedROFObj hΩb r v w) :
    w' = weightedROFMinimizer hΩb hrmin hr v :=
  (eq_of_isMinimizer_weightedROFObj hΩb hrmin hr
    (weightedROFMinimizer_lt_top hΩb hrmin hr v)
    (weightedROFMinimizer_le hΩb hrmin hr v) hw').symm

/-- `weightedROFMinimizer` is probability-simplex admissible a.e. on $\Omega$. -/
theorem weightedROFMinimizer_isSimplexAdmissible (v : MaterialDistributionLp Ω 2 Nmat) :
    IsSimplexAdmissible (weightedROFMinimizer hΩb hrmin hr v) :=
  (existsUnique_minimizer_weightedROFObj hΩb hrmin hr v).choose_spec.1.2.2.1

/-- Every component of `weightedROFMinimizer` belongs to $\mathrm{BV}(\Omega)$. -/
theorem weightedROFMinimizer_memBV (v : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat) :
    TauCeti.MemBV volume Ω (weightedROFMinimizer hΩb hrmin hr v i) :=
  (existsUnique_minimizer_weightedROFObj hΩb hrmin hr v).choose_spec.1.2.2.2.1 i

/-- Every $L^2$ representative `p` of $r_i (v_i - w_i^*)$ is an $L^2$-subgradient of `regR1L2` at
`weightedROFMinimizer`. -/
theorem weightedROFMinimizer_subgrad {v p : MaterialDistributionLp Ω 2 Nmat}
    (hp : ∀ i : Fin Nmat, (p i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun x ↦ r i x * (v i x - weightedROFMinimizer hΩb hrmin hr v i x)) :
    IsSubgradientR1L2 hΩb (weightedROFMinimizer hΩb hrmin hr v) p :=
  (existsUnique_minimizer_weightedROFObj hΩb hrmin hr v).choose_spec.1.2.2.2.2 p hp

/-- Canonical $L^2$-subgradient $p_i = r_i (v_i - w_i^*) \in (\partial R_1(\boldsymbol{w}^*))_i$
associated with `weightedROFMinimizer`. -/
def weightedROFSubgrad (v : MaterialDistributionLp Ω 2 Nmat) :
    MaterialDistributionLp Ω 2 Nmat :=
  fun i ↦ mulLinftyL2 (r i) (v i - weightedROFMinimizer hΩb hrmin hr v i)

/-- Almost-everywhere formula for `weightedROFSubgrad`. -/
theorem coeFn_weightedROFSubgrad (v : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat) :
    (weightedROFSubgrad hΩb hrmin hr v i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun x ↦ r i x * (v i x - weightedROFMinimizer hΩb hrmin hr v i x) := by
  rw [weightedROFSubgrad]
  filter_upwards [coeFn_mulLinftyL2 (r i) (v i - weightedROFMinimizer hΩb hrmin hr v i),
    Lp.coeFn_sub (v i) (weightedROFMinimizer hΩb hrmin hr v i)] with x h1 h2
  simp only [Pi.sub_apply] at h2; rw [h1, h2]

/-- The canonical subgradient `weightedROFSubgrad` belongs to $\partial R_1$ at
`weightedROFMinimizer`. -/
theorem isSubgradientR1L2_weightedROFMinimizer (v : MaterialDistributionLp Ω 2 Nmat) :
    IsSubgradientR1L2 hΩb (weightedROFMinimizer hΩb hrmin hr v)
      (weightedROFSubgrad hΩb hrmin hr v) :=
  weightedROFMinimizer_subgrad hΩb hrmin hr (coeFn_weightedROFSubgrad hΩb hrmin hr v)

end MinimizerAPI

end Papers.arxiv_2206_02908
