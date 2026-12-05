module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Aragon, Julian Fernandez Bonder,
   Diana Rubio, "Effective numerical computation of $p(x)-$Laplace equations in 2D",
   arXiv:2204.08054v1, https://arxiv.org/abs/2204.08054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08054.GlowinskiConvergence
public import Papers.arxiv_2204_08054.NumericalExamples

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Constant Convergence Witness and `r > 0`, `η₁ ∉ L²` Counterexample

Companion module to `Papers.arxiv_2204_08054.GlowinskiConvergence` providing:

* `Papers.arxiv_2204_08054.witness_glowinski_convergence_nonconst`: non-constant variable-exponent
  joint satisfiability witness for `glowinski_convergence` on `witnessBall` with `witnessExp`.
* `Papers.arxiv_2204_08054.erratum_glowinski_eta_not_l2_counterexample`: explicit compiling
  counterexample showing that even for bounded open `Ω = (-1, 1)² ⊂ B(0, 2)`, constant `p ≡ 4`,
  strictly positive penalty `r = 1 > 0`, `f = 0`, and saddle point `(0, 0, 0)` with `η* = 0 ∈ L²`,
  choosing `η₁(x) = (0, |x₀|⁻¹/²) ∈ (L^{4/3}(Ω))² \ (L²(Ω))²` yields a valid sequence in
  `IsVariationalDecompSeq` (`u_k = 0`) for which `η_k ∉ (L²(Ω))²` for all `k ≥ 1`, refuting
  Theorem 4.3 when $L^2$ regularity of $\eta_1$ is omitted.

## Main declarations

* `Papers.arxiv_2204_08054.witness_glowinski_convergence_nonconst`.
* `Papers.arxiv_2204_08054.erratum_glowinski_eta_not_l2_counterexample`.

## Source correspondence

* Section 4.2, Theorem 4.3 (, lines 332–340 of `aragon-bonder-rubio.tex`,
  `arXiv:2204.08054v1`).

## Formalization Notes

* Section 4.2 (lines 332–340 of `aragon-bonder-rubio.tex`, `arXiv:2204.08054v1`): in addition to
  positive `r > 0`, bounded `Ω`, and `p_+ < ∞`, convergence and `L²`-boundedness of `(η_k)` in
  Theorem 4.3 require `η₁, η* ∈ (L²(Ω))^N`, not merely `(L^{p'(x)}(Ω))^N` from lines 287 and 307
  (`erratum_glowinski_eta_not_l2_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.VariableLebesgue Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2204_08054

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev e2 (i : Fin 2) : R2 := EuclideanSpace.basisFun (Fin 2) ℝ i

section NonConstWitness

private lemma witnessBall_lt_top' : volume (witnessBall : Set R2) < ⊤ := by
  simpa [witnessBall] using (measure_ball_lt_top : volume (Metric.ball (0 : R2) 1) < ⊤)

private lemma witnessBall_subset_ball_one : (witnessBall : Set R2) ⊆ Metric.ball 0 1 := Subset.rfl

private lemma w1px0_value_sub_ae'' {p : R2 → ℝ} {Ω : Opens R2} [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set R2) < ⊤} (a b : W1px0 p Ω hΩ) :
    W1px0.value (a - b) =ᵐ[volume.restrict Ω] fun x ↦ W1px0.value a x - W1px0.value b x :=
  TauCeti.W1p.value_sub_ae a.1.1 b.1.1

private lemma w1px0_gradient_add_ae'' {p : R2 → ℝ} {Ω : Opens R2} [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set R2) < ⊤} (a b : W1px0 p Ω hΩ) :
    W1px0.gradient (a + b) =ᵐ[volume.restrict Ω]
      fun x ↦ W1px0.gradient a x + W1px0.gradient b x := by
  rw [W1px0.gradient_def, W1px0.gradient_def]
  change (TauCeti.W1p.gradient (a.1.1 + b.1.1) : _ → _) =ᵐ[volume.restrict Ω] _
  rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _

private lemma w1px0_gradient_sub_ae'' {p : R2 → ℝ} {Ω : Opens R2} [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set R2) < ⊤} (a b : W1px0 p Ω hΩ) :
    W1px0.gradient (a - b) =ᵐ[volume.restrict Ω]
      fun x ↦ W1px0.gradient a x - W1px0.gradient b x := by
  rw [W1px0.gradient_def, W1px0.gradient_def]
  change (TauCeti.W1p.gradient (a.1.1 - b.1.1) : _ → _) =ᵐ[volume.restrict Ω] _
  rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _

private lemma w1px0_gradient_smul_ae'' {p : R2 → ℝ} {Ω : Opens R2} [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set R2) < ⊤} (c : ℝ) (a : W1px0 p Ω hΩ) :
    W1px0.gradient (c • a) =ᵐ[volume.restrict Ω] fun x ↦ c • W1px0.gradient a x := by
  rw [W1px0.gradient_def]
  change (TauCeti.W1p.gradient (c • a.1.1) : _ → _) =ᵐ[volume.restrict Ω] _
  rw [← TauCeti.W1p.gradientL_apply (c • a.1.1), map_smul, TauCeti.W1p.gradientL_apply a.1.1]
  exact Lp.coeFn_smul c _

private lemma w1px0_gradient_zero_ae'' {p : R2 → ℝ} {Ω : Opens R2} [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set R2) < ⊤} : W1px0.gradient (0 : W1px0 p Ω hΩ) =ᵐ[volume.restrict Ω] 0 := by
  change (TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 1) : _ → _) =ᵐ[volume.restrict Ω] 0
  rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero _ _ _

/-- **Non-constant variable-exponent witness for `glowinski_convergence`**: on `witnessBall` with
smooth non-constant `witnessExp` (`2 < p(x) ≤ 3`), nonzero `(f, uStar, νStar, ηStar)` (`ηStar ∈
L²`) form a stationary `IsVariationalDecompSeq` / `IsSaddlePoint` satisfying the convergence
conclusions of `glowinski_convergence` at `r = 1`. -/
theorem witness_glowinski_convergence_nonconst :
    ∃ (hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
      (_ : Fact (MemP1 witnessExp)) (_ : Fact (MemP1 (conjExponent witnessExp)))
      (_ : MemP witnessExp) (hp2 : 2 ≤ expInfUniv witnessExp)
      (f : VarLpVec (conjExponent witnessExp) (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) ℝ)
      (uStar : W1px0 witnessExp witnessBall hΩ)
      (νStar : VarLpVec witnessExp
        (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2)))
      (ηStar : VarLpVec (conjExponent witnessExp)
        (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2))),
      f ≠ 0 ∧ uStar ≠ 0 ∧ νStar ≠ 0 ∧ ηStar ≠ 0 ∧
      IsSaddlePoint witnessExp witnessBall hΩ f 1 uStar νStar ηStar ∧
      IsVariationalDecompSeq witnessExp witnessBall hΩ f 1
        (fun _ ↦ uStar) (fun _ ↦ νStar) (fun _ ↦ ηStar) ∧
      MemLp (ηStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict witnessBall) ∧
      Tendsto (fun _ : ℕ ↦ W1px0.toH10L hp2 uStar) atTop (𝓝 (W1px0.toH10L hp2 uStar)) := by
  obtain ⟨hΩ, hF1, hF2, f, uStar, νStar, ηStar, hf, hu, hν, hη, _, hsad, _, hη_mem2⟩ :=
    witness_exists_nonzero_saddle_memLp_two
  have hp := witnessExp_memP.1; have hp2 := witnessExp_memP.2
  have hsad1 := hsad 1 zero_le_one
  let μB := volume.restrict (witnessBall : Set R2)
  have hseq : IsVariationalDecompSeq witnessExp witnessBall hΩ f 1
      (fun _ ↦ uStar) (fun _ ↦ νStar) (fun _ ↦ ηStar) := by
    rw [isVariationalDecompSeq_def]; intro _ _; refine ⟨fun v ↦ by
      have hae1 : (fun x ↦ f x * (W1px0.value uStar x - W1px0.value v x)) =ᵐ[μB]
          fun x ↦ -(f x * W1px0.value (v - uStar) x) :=
        (w1px0_value_sub_ae'' v uStar).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]; ring
      have hae2 : (fun x ↦ ⟪ηStar x + (1 : ℝ) • (W1px0.gradient uStar x - νStar x),
          W1px0.gradient v x - W1px0.gradient uStar x⟫_ℝ) =ᵐ[μB]
          fun x ↦ ⟪ηStar x, W1px0.gradient (v - uStar) x⟫_ℝ := by
        filter_upwards [hsad1.nu_ae_eq_gradient hp zero_le_one,
          w1px0_gradient_sub_ae'' v uStar] with x hνx hgx
        change W1px0.gradient uStar x = _ at hνx; change W1px0.gradient (v - uStar) x = _ at hgx
        rw [← hgx, hνx, sub_self, smul_zero, add_zero]
      rw [integral_congr_ae hae1, integral_neg, integral_congr_ae hae2,
        hsad1.primal_weak_eq hp zero_le_one (v - uStar), neg_add_cancel],
      fun ν' ↦ by
        have hae0 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (witnessExp x) (νStar x) - ηStar x +
            (1 : ℝ) • (νStar x - W1px0.gradient uStar x), ν' x - νStar x⟫_ℝ) =ᵐ[μB] 0 := by
          filter_upwards [hsad1.eta_ae_eq_pLaplaceVec_nu hp zero_le_one,
            hsad1.nu_ae_eq_gradient hp zero_le_one] with x hηx hνx
          change ηStar x = _ at hηx; change W1px0.gradient uStar x = _ at hνx
          dsimp; rw [hηx, hνx, sub_self, sub_self, smul_zero, add_zero, inner_zero_left]
        rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, integral_zero, le_refl],
      by
        filter_upwards [hsad1.nu_ae_eq_gradient hp zero_le_one] with x hνx
        change W1px0.gradient uStar x = _ at hνx; rw [hνx, sub_self, smul_zero, add_zero]⟩
  have hconv := glowinski_convergence hp hp2 witnessBall_subset_ball_one zero_lt_one
    hsad1 hseq hη_mem2 hη_mem2
  exact ⟨hΩ, hF1, hF2, hp, hp2, f, uStar, νStar, ηStar, hf, hu, hν, hη, hsad1, hseq, hη_mem2,
    hconv.1⟩

end NonConstWitness

section EtaNotL2Counterexample

private def prodToR2MeasEquiv : ℝ × ℝ ≃ᵐ R2 :=
  (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodToR2MeasEquiv_apply (z : ℝ × ℝ) : prodToR2MeasEquiv z = !₂[z.1, z.2] := by
  ext i; fin_cases i <;> rfl

private lemma prodToR2MeasEquiv_eq_smul (z : ℝ × ℝ) :
    prodToR2MeasEquiv z = z.1 • e2 0 + z.2 • e2 1 := by
  ext i; fin_cases i <;> simp [prodToR2MeasEquiv_apply, e2]

private lemma volumePreserving_prodToR2 : MeasurePreserving prodToR2MeasEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

private lemma prodToR2MeasEquiv_preimage_ex4Domain :
    prodToR2MeasEquiv ⁻¹' (ex4Domain : Set R2) = Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  ext z; simp [prodToR2MeasEquiv_apply]

private lemma integrableOn_Ioo_of_rpow_four_thirds {g : ℝ → ℝ} (hgm : Measurable g)
    (hg43 : IntegrableOn (fun t ↦ |g t| ^ (4 / 3 : ℝ)) (Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn g (Ioo (-1 : ℝ) 1) volume := by
  have hfin : IntegrableOn (fun t ↦ 1 + |g t| ^ (4 / 3 : ℝ)) (Ioo (-1 : ℝ) 1) volume :=
    (integrableOn_const (by simp : volume (Ioo (-1 : ℝ) 1) ≠ ⊤) (by simp)).add hg43
  refine hfin.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases le_or_gt |g t| 1 with hle | hgt
  · linarith [Real.rpow_nonneg (abs_nonneg (g t)) (4 / 3 : ℝ)]
  · calc |g t| = |g t| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |g t| ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num : (1 : ℝ) ≤ 4 / 3)
      _ ≤ 1 + |g t| ^ (4 / 3 : ℝ) := le_add_of_nonneg_left zero_le_one

private lemma memVarLpVec_conjFour_of_firstCoord {g : ℝ → ℝ} (hgm : Measurable g)
    (hg43 : IntegrableOn (fun t ↦ |g t| ^ (4 / 3 : ℝ)) (Ioo (-1 : ℝ) 1) volume) :
    MemVarLpVec (conjExponent (fun _ : R2 ↦ (4 : ℝ))) (ex4Domain : Set R2)
      (fun x ↦ !₂[(0 : ℝ), g (x 0)]) := by
  have hmeas : Measurable (fun x : R2 ↦ !₂[(0 : ℝ), g (x 0)]) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const
        · exact hgm.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable)
  refine ⟨hmeas.aestronglyMeasurable, 1, one_pos, ?_⟩
  have hcongr : varVecModular (conjExponent (fun _ : R2 ↦ (4 : ℝ))) (ex4Domain : Set R2)
      (fun x ↦ (1 : ℝ)⁻¹ • !₂[(0 : ℝ), g (x 0)]) =
      ∫⁻ x in (ex4Domain : Set R2), ENNReal.ofReal (|g (x 0)| ^ (4 / 3 : ℝ)) := by
    rw [varVecModular_def]; refine setLIntegral_congr_fun ex4Domain.isOpen.measurableSet ?_
    intro x _; dsimp only
    have hnorm : ‖(1 : ℝ)⁻¹ • !₂[(0 : ℝ), g (x 0)]‖ = |g (x 0)| := by
      rw [inv_one, one_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hconj : conjExponent (fun _ : R2 ↦ (4 : ℝ)) x = 4 / 3 := by
      rw [conjExponent_apply]; norm_num
    rw [hnorm, hconj, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  rw [hcongr]
  have hpres := volumePreserving_prodToR2.setLIntegral_comp_preimage_emb
    prodToR2MeasEquiv.measurableEmbedding (fun x ↦ ENNReal.ofReal (|g (x 0)| ^ (4 / 3 : ℝ)))
    (ex4Domain : Set R2)
  rw [prodToR2MeasEquiv_preimage_ex4Domain] at hpres; rw [← hpres]
  have hcomp : ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (|g ((prodToR2MeasEquiv z) 0)| ^ (4 / 3 : ℝ)) =
      ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ENNReal.ofReal (|g z.1| ^ (4 / 3 : ℝ)) :=
    setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun z _ ↦ by
      rw [prodToR2MeasEquiv_apply]; rfl
  rw [hcomp, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod (fun z : ℝ × ℝ ↦ ENNReal.ofReal (|g z.1| ^ (4 / 3 : ℝ)))
    (((continuous_abs.measurable.comp hgm).pow_const _).ennreal_ofReal.comp
      measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const' _ _ (by simp)]
  have hfin1 : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (|g t| ^ (4 / 3 : ℝ)) < ⊤ := by
    have h := hg43.2; rw [hasFiniteIntegral_iff_eNorm] at h
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t _ ↦
      by rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (g t)) _)])) h
  exact ENNReal.mul_lt_top hfin1 (by simp)

private lemma memVarLpVec_four_of_firstCoord {g : ℝ → ℝ} (hgm : Measurable g)
    (hg4 : IntegrableOn (fun t ↦ |g t| ^ (4 : ℝ)) (Ioo (-1 : ℝ) 1) volume) :
    MemVarLpVec (fun _ : R2 ↦ (4 : ℝ)) (ex4Domain : Set R2)
      (fun x ↦ !₂[(0 : ℝ), g (x 0)]) := by
  have hmeas : Measurable (fun x : R2 ↦ !₂[(0 : ℝ), g (x 0)]) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const
        · exact hgm.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable)
  refine ⟨hmeas.aestronglyMeasurable, 1, one_pos, ?_⟩
  have hcongr : varVecModular (fun _ : R2 ↦ (4 : ℝ)) (ex4Domain : Set R2)
      (fun x ↦ (1 : ℝ)⁻¹ • !₂[(0 : ℝ), g (x 0)]) =
      ∫⁻ x in (ex4Domain : Set R2), ENNReal.ofReal (|g (x 0)| ^ (4 : ℝ)) := by
    rw [varVecModular_def]; refine setLIntegral_congr_fun ex4Domain.isOpen.measurableSet ?_
    intro x _; dsimp only
    have hnorm : ‖(1 : ℝ)⁻¹ • !₂[(0 : ℝ), g (x 0)]‖ = |g (x 0)| := by
      rw [inv_one, one_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  rw [hcongr]
  have hpres := volumePreserving_prodToR2.setLIntegral_comp_preimage_emb
    prodToR2MeasEquiv.measurableEmbedding (fun x ↦ ENNReal.ofReal (|g (x 0)| ^ (4 : ℝ)))
    (ex4Domain : Set R2)
  rw [prodToR2MeasEquiv_preimage_ex4Domain] at hpres; rw [← hpres]
  have hcomp : ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (|g ((prodToR2MeasEquiv z) 0)| ^ (4 : ℝ)) =
      ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ENNReal.ofReal (|g z.1| ^ (4 : ℝ)) :=
    setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun z _ ↦ by
      rw [prodToR2MeasEquiv_apply]; rfl
  rw [hcomp, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod (fun z : ℝ × ℝ ↦ ENNReal.ofReal (|g z.1| ^ (4 : ℝ)))
    (((continuous_abs.measurable.comp hgm).pow_const (4 : ℝ)).ennreal_ofReal.comp
      measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const' _ _ (by simp)]
  have hfin1 : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (|g t| ^ (4 : ℝ)) < ⊤ := by
    have h := hg4.2; rw [hasFiniteIntegral_iff_eNorm] at h
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t _ ↦
      by rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (g t)) _)])) h
  exact ENNReal.mul_lt_top hfin1 (by simp)

private lemma measurable_scalarRoot_comp {p : ℝ} (hp : 1 < p) {g : ℝ → ℝ}
    (hgm : Measurable g) (hg0 : ∀ t, 0 ≤ g t) :
    Measurable (fun t ↦ scalarRoot p (g t)) := by
  have hm : Measurable (fun r : ℝ ↦ if 0 ≤ r then scalarRoot p r else 0) := by
    refine measurable_of_Ioi fun a ↦ ?_
    by_cases ha : a < 0
    · have heq : (fun r : ℝ ↦ if 0 ≤ r then scalarRoot p r else 0) ⁻¹' Ioi a = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun r ↦ by
          simp only [Set.mem_preimage, Set.mem_Ioi]; split_ifs
          · exact ha.trans_le (scalarRoot_nonneg _ _)
          · exact ha
      rw [heq]; exact MeasurableSet.univ
    · push Not at ha
      have heq : (fun r : ℝ ↦ if 0 ≤ r then scalarRoot p r else 0) ⁻¹' Ioi a =
          Ioi (scalarMap p a) := by
        ext r; simp only [Set.mem_preimage, Set.mem_Ioi]
        constructor
        · intro har
          have hr : 0 ≤ r := by
            by_contra hneg; rw [ite_eq_right hneg] at har; linarith
          rw [ite_eq_left hr] at har
          have hlt : scalarMap p a < scalarMap p (scalarRoot p r) :=
            strictMonoOn_scalarMap hp ha (scalarRoot_nonneg _ _) har
          rw [scalarMap_def p (scalarRoot p r), scalarRoot_spec hp hr] at hlt
          exact hlt
        · intro hgt
          rw [scalarMap_def] at hgt
          have hr : 0 ≤ r := (add_nonneg (Real.rpow_nonneg ha _) ha).trans hgt.le
          rw [ite_eq_left hr]
          by_contra hle; push Not at hle
          have h1 : scalarMap p (scalarRoot p r) ≤ scalarMap p a :=
            (strictMonoOn_scalarMap hp).monotoneOn (scalarRoot_nonneg _ _) ha hle
          rw [scalarMap_def, scalarMap_def, scalarRoot_spec hp hr] at h1
          linarith
      rw [heq]; exact measurableSet_Ioi
  have heq : (fun t ↦ scalarRoot p (g t)) =
      (fun r : ℝ ↦ if 0 ≤ r then scalarRoot p r else 0) ∘ g :=
    funext fun t ↦ (ite_eq_left (hg0 t)).symm
  rw [heq]; exact hm.comp hgm

private lemma varVecModular_le_one_of_norm_lt {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : ∀ x, 0 ≤ q x) {Ω : Set (EuclideanSpace ℝ (Fin n))} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin n) → F} {δ : ℝ}
    (hδ : 0 < δ) (hlt : varVecLpNorm q Ω f < ENNReal.ofReal δ) :
    varVecModular q Ω (fun x ↦ δ⁻¹ • f x) ≤ 1 := by
  obtain ⟨η, ⟨hη0, hηtop, hmod⟩, hηlt⟩ := sInf_lt_iff.mp hlt
  have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη0.ne' hηtop.ne
  have hη_le : η.toReal ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    ((ENNReal.ofReal_toReal hηtop.ne).symm ▸ hηlt.le)
  refine (varVecModular_mono hq fun x ↦ ?_).trans hmod
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hη_pos hη_le) (norm_nonneg _)

private lemma continuous_inner_gradient_pairing {p : R2 → ℝ} [Fact (MemP1 p)] (hp : MemP p)
    (ψ : VarLpVec (conjExponent p) (ex4Domain : Set R2) R2) :
    let L : W1px0 p ex4Domain ex4Domain_measure_lt_top →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ∫ x in ex4Domain, ⟪ψ x, W1px0.gradient v x⟫_ℝ
        map_add' := fun v w ↦ by
          have hv := integrable_inner_of_memVarLpVec hp ψ.memVarLpVec (W1px0.memVarLpVec_gradient v)
          have hw := integrable_inner_of_memVarLpVec hp ψ.memVarLpVec (W1px0.memVarLpVec_gradient w)
          rw [← integral_add hv hw]
          exact integral_congr_ae ((w1px0_gradient_add_ae'' v w).mono fun _ hx ↦ by
            dsimp at hx ⊢; rw [hx, inner_add_right])
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          exact integral_congr_ae ((w1px0_gradient_smul_ae'' c v).mono fun _ hx ↦ by
            dsimp at hx ⊢; rw [hx, inner_smul_right]) }
    Continuous L := by
  intro L
  obtain ⟨hψ_meas, a, ha, hmod_ψ⟩ := ψ.memVarLpVec
  set M := (varVecModular (conjExponent p) (ex4Domain : Set R2) (fun x ↦ a⁻¹ • ψ x)).toReal
  have hM_eq : varVecModular (conjExponent p) (ex4Domain : Set R2) (fun x ↦ a⁻¹ • ψ x) =
      ENNReal.ofReal M := (ENNReal.ofReal_toReal hmod_ψ.ne).symm
  refine (L.mkContinuous (2 * a * (M + 1)) fun v ↦ ?_).continuous
  by_cases hv : v = 0
  · subst hv
    have hL0 : L 0 = 0 := map_zero L
    rw [hL0, norm_zero, norm_zero, mul_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set δ := 2 * ‖v‖; have hδ : 0 < δ := by positivity
    have hfin_g : varVecLpNorm p (ex4Domain : Set R2) (W1px0.gradient v) < ⊤ :=
      (varVecLpNorm_lt_top_iff hp.memP1.memP0 (W1px0.memVarLpVec_gradient v).1).mpr
        (W1px0.memVarLpVec_gradient v)
    have hnorm_v : ‖v‖ = (varVecLpNorm p (ex4Domain : Set R2) (TauCeti.W1p.value v.1.1)).toReal +
        (varVecLpNorm p (ex4Domain : Set R2) (W1px0.gradient v)).toReal := rfl
    have hlt_g : varVecLpNorm p (ex4Domain : Set R2) (W1px0.gradient v) < ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal hfin_g.ne, ENNReal.ofReal_lt_ofReal_iff hδ]
      linarith [ENNReal.toReal_nonneg (a := varVecLpNorm p (ex4Domain : Set R2)
        (TauCeti.W1p.value v.1.1))]
    have hmod_v : varVecModular p (ex4Domain : Set R2) (fun x ↦ δ⁻¹ • W1px0.gradient v x) ≤ 1 :=
      varVecModular_le_one_of_norm_lt (fun x ↦ (hp.memP1.memP0.pos x).le) hδ hlt_g
    have hInt := integrable_inner_of_memVarLpVec hp ψ.memVarLpVec (W1px0.memVarLpVec_gradient v)
    have hdiv_le : ∀ {u d : ℝ≥0∞}, 1 ≤ d → u / d ≤ u := fun {u d} hd ↦ by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_right (ENNReal.inv_le_one.mpr hd) u).trans_eq (mul_one u)
    have hpt : ∀ x, ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖ₑ ≤ ENNReal.ofReal (a * δ) *
        (ENNReal.ofReal ‖a⁻¹ • ψ x‖ ^ conjExponent p x +
          ENNReal.ofReal ‖δ⁻¹ • W1px0.gradient v x‖ ^ p x) := fun x ↦ by
      have hcs : ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖ ≤
          (a * δ) * (‖a⁻¹ • ψ x‖ * ‖δ⁻¹ • W1px0.gradient v x‖) := by
        calc ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖ ≤ ‖ψ x‖ * ‖W1px0.gradient v x‖ := norm_inner_le_norm _ _
          _ = (a * δ) * ((a⁻¹ * ‖ψ x‖) * (δ⁻¹ * ‖W1px0.gradient v x‖)) := by
              field_simp [ha.ne', hδ.ne']
          _ = (a * δ) * (‖a⁻¹ • ψ x‖ * ‖δ⁻¹ • W1px0.gradient v x‖) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
                Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      have hconj : (conjExponent p x).HolderConjugate (p x) := by
        refine Real.holderConjugate_iff.mpr ⟨hp.conjExponent.one_lt x, ?_⟩
        simpa [add_comm] using one_div_add_one_div_conjExponent
          (zero_lt_one.trans (hp.one_lt x)).ne' (hp.one_lt x).ne'
      have hy' : ENNReal.ofReal ‖a⁻¹ • ψ x‖ * ENNReal.ofReal ‖δ⁻¹ • W1px0.gradient v x‖ ≤
          ENNReal.ofReal ‖a⁻¹ • ψ x‖ ^ conjExponent p x +
            ENNReal.ofReal ‖δ⁻¹ • W1px0.gradient v x‖ ^ p x :=
        (ENNReal.young_inequality _ _ hconj).trans (add_le_add
          (hdiv_le (ENNReal.one_le_ofReal.mpr (hp.conjExponent.one_lt x).le))
          (hdiv_le (ENNReal.one_le_ofReal.mpr (hp.one_lt x).le)))
      calc ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖ₑ = ENNReal.ofReal ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖ :=
            (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ((a * δ) * (‖a⁻¹ • ψ x‖ * ‖δ⁻¹ • W1px0.gradient v x‖)) :=
            ENNReal.ofReal_le_ofReal hcs
        _ = ENNReal.ofReal (a * δ) *
              (ENNReal.ofReal ‖a⁻¹ • ψ x‖ * ENNReal.ofReal ‖δ⁻¹ • W1px0.gradient v x‖) := by
            rw [ENNReal.ofReal_mul (mul_nonneg ha.le hδ.le), ENNReal.ofReal_mul (norm_nonneg _)]
        _ ≤ _ := mul_le_mul_right hy' _
    have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal ‖a⁻¹ • ψ x‖ ^ conjExponent p x)
        (volume.restrict (ex4Domain : Set R2)) :=
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hψ_meas.const_smul a⁻¹).norm.aemeasurable).pow hp.conjExponent.1.aemeasurable
    have hlint_le : ∫⁻ x in ex4Domain, ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖ₑ ≤
        ENNReal.ofReal (a * δ * (M + 1)) := by
      calc ∫⁻ x in ex4Domain, ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖ₑ
          ≤ ∫⁻ x in ex4Domain, ENNReal.ofReal (a * δ) *
              (ENNReal.ofReal ‖a⁻¹ • ψ x‖ ^ conjExponent p x +
                ENNReal.ofReal ‖δ⁻¹ • W1px0.gradient v x‖ ^ p x) := lintegral_mono hpt
        _ = ENNReal.ofReal (a * δ) *
              (varVecModular (conjExponent p) (ex4Domain : Set R2) (fun x ↦ a⁻¹ • ψ x) +
                varVecModular p (ex4Domain : Set R2) (fun x ↦ δ⁻¹ • W1px0.gradient v x)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' haemeas]; rfl
        _ ≤ ENNReal.ofReal (a * δ) * (ENNReal.ofReal M + 1) := by
            rw [hM_eq]; gcongr
        _ = ENNReal.ofReal (a * δ * (M + 1)) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
              ← ENNReal.ofReal_mul (mul_nonneg ha.le hδ.le)]
    have hnorm_le : ENNReal.ofReal ‖L v‖ ≤ ENNReal.ofReal (a * δ * (M + 1)) := by
      calc ENNReal.ofReal ‖L v‖
          ≤ ENNReal.ofReal (∫ x in ex4Domain, ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖) :=
            ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
        _ = ∫⁻ x in ex4Domain, ‖⟪ψ x, W1px0.gradient v x⟫_ℝ‖ₑ :=
            ofReal_integral_norm_eq_lintegral_eNorm hInt
        _ ≤ ENNReal.ofReal (a * δ * (M + 1)) := hlint_le
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm_le).trans_eq
      (by dsimp [δ]; ring)

private lemma inner_e2_one (w : R2) : ⟪w, e2 1⟫_ℝ = w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e2]

private lemma inner_zero_coord (b : ℝ) (w : R2) : ⟪!₂[(0 : ℝ), b], w⟫_ℝ = b * ⟪w, e2 1⟫_ℝ := by
  rw [inner_e2_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp; ring

private lemma partial1_hasDerivAt (φ : 𝓓(ex4Domain, ℝ)) (t y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (φ : R2 → ℝ) !₂[t, s])
      (⟪∇ (φ : R2 → ℝ) !₂[t, y], e2 1⟫_ℝ) y := by
  have hγ : HasDerivAt (fun s : ℝ ↦ !₂[t, (0 : ℝ)] + s • e2 1) (e2 1) y := by
    convert (hasDerivAt_const y !₂[t, (0 : ℝ)]).add ((hasDerivAt_id y).smul_const (e2 1)) using 1
    · rfl
    · simp
  have hpt : (!₂[t, (0 : ℝ)] + y • e2 1 : R2) = !₂[t, y] := by
    ext i; fin_cases i <;> simp [e2]
  have hgrad : HasFDerivAt (φ : R2 → ℝ) (innerSL ℝ (∇ (φ : R2 → ℝ) !₂[t, y]))
      (!₂[t, (0 : ℝ)] + y • e2 1) := by
    rw [hpt]
    exact hasGradientAt_iff_hasFDerivAt.mp ((φ.contDiff.differentiable (by simp) _).hasGradientAt)
  have heq : (fun s : ℝ ↦ (φ : R2 → ℝ) !₂[t, s]) =
      (φ : R2 → ℝ) ∘ (fun s : ℝ ↦ !₂[t, (0 : ℝ)] + s • e2 1) := by
    ext s; congr 1; ext i; fin_cases i <;> simp [e2]
  rw [heq]
  simpa only [innerSL_apply_apply] using hgrad.comp_hasDerivAt y hγ

private lemma integral_partial1_eq_zero (φ : 𝓓(ex4Domain, ℝ)) (x₀ : ℝ) :
    ∫ y in Ioo (-1 : ℝ) 1, ⟪∇ (φ : R2 → ℝ) !₂[x₀, y], e2 1⟫_ℝ = 0 := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun y : ℝ ↦ ⟪∇ (φ : R2 → ℝ) !₂[x₀, y], e2 1⟫_ℝ) := by
    have hgrad_c : Continuous (fun y : ℝ ↦ ∇ (φ : R2 → ℝ) (!₂[x₀, (0 : ℝ)] + y • e2 1)) :=
      (InnerProductSpace.toDual ℝ R2).symm.continuous.comp
        ((φ.contDiff.continuous_fderiv (by simp)).comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    simpa only [show ∀ y : ℝ, (!₂[x₀, (0 : ℝ)] + y • e2 1 : R2) = !₂[x₀, y] from fun y ↦ by
      ext i; fin_cases i <;> simp [e2]] using hgrad_c.inner continuous_const
  have hint : IntervalIntegrable (fun y : ℝ ↦ ⟪∇ (φ : R2 → ℝ) !₂[x₀, y], e2 1⟫_ℝ) volume (-1) 1 :=
    hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ partial1_hasDerivAt φ x₀ y) hint]
  have h1 : (φ : R2 → ℝ) !₂[x₀, 1] = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ by
    have hm := (mem_ex4Domain_iff.mp (φ.tsupport_subset ht)).2.2
    simp at hm
  have hm1 : (φ : R2 → ℝ) !₂[x₀, -1] = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ by
    have hm := (mem_ex4Domain_iff.mp (φ.tsupport_subset ht)).2.1
    simp at hm
  rw [h1, hm1, sub_self]

private lemma integral_firstCoord_inner_gradient_eq_zero
    {p : R2 → ℝ} [Fact (MemP1 p)] (hp : MemP p) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg43 : IntegrableOn (fun t ↦ |g t| ^ (4 / 3 : ℝ)) (Ioo (-1 : ℝ) 1) volume)
    (ψ : VarLpVec (conjExponent p) (ex4Domain : Set R2) R2)
    (hψ : (ψ : R2 → R2) =ᵐ[volume.restrict ex4Domain] fun x ↦ !₂[(0 : ℝ), g (x 0)])
    (v : W1px0 p ex4Domain ex4Domain_measure_lt_top) :
    ∫ x in ex4Domain, ⟪ψ x, W1px0.gradient v x⟫_ℝ = 0 := by
  let L : W1px0 p ex4Domain ex4Domain_measure_lt_top →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∫ x in ex4Domain, ⟪ψ x, W1px0.gradient w x⟫_ℝ
      map_add' := fun w₁ w₂ ↦ by
        have h1 := integrable_inner_of_memVarLpVec hp ψ.memVarLpVec (W1px0.memVarLpVec_gradient w₁)
        have h2 := integrable_inner_of_memVarLpVec hp ψ.memVarLpVec (W1px0.memVarLpVec_gradient w₂)
        rw [← integral_add h1 h2]
        exact integral_congr_ae ((w1px0_gradient_add_ae'' w₁ w₂).mono fun _ hx ↦ by
          dsimp at hx ⊢; rw [hx, inner_add_right])
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((w1px0_gradient_smul_ae'' c w).mono fun _ hx ↦ by
          dsimp at hx ⊢; rw [hx, inner_smul_right]) }
  have hLcont : Continuous L := continuous_inner_gradient_pairing hp ψ
  have hs : IsClosed {w : W1px0 p ex4Domain ex4Domain_measure_lt_top | L w = 0} :=
    isClosed_eq hLcont continuous_const
  have htest : ∀ φ : 𝓓(ex4Domain, ℝ),
      L (W1px0.ofTestFunctionₗ p ex4Domain ex4Domain_measure_lt_top φ) = 0 := fun φ ↦ by
    change ∫ x in ex4Domain,
        ⟪ψ x, W1px0.gradient (W1px0.ofTestFunctionₗ p ex4Domain ex4Domain_measure_lt_top φ) x⟫_ℝ = 0
    have hae : (fun x ↦ ⟪ψ x, W1px0.gradient
        (W1px0.ofTestFunctionₗ p ex4Domain ex4Domain_measure_lt_top φ) x⟫_ℝ) =ᵐ[
        volume.restrict ex4Domain] fun x ↦ g (x 0) * ⟪∇ (φ : R2 → ℝ) x, e2 1⟫_ℝ := by
      filter_upwards [hψ, W1px0.gradient_ofTestFunctionₗ_ae (p := p)
        (hΩ := ex4Domain_measure_lt_top) φ] with x hx1 hx2
      change ψ x = _ at hx1; change W1px0.gradient _ x = _ at hx2
      rw [hx1, hx2, inner_zero_coord]
    rw [integral_congr_ae hae]
    rw [← volumePreserving_prodToR2.setIntegral_preimage_emb prodToR2MeasEquiv.measurableEmbedding
      (fun x ↦ g (x 0) * ⟪∇ (φ : R2 → ℝ) x, e2 1⟫_ℝ) (ex4Domain : Set R2)]
    rw [prodToR2MeasEquiv_preimage_ex4Domain]
    have hcont_p1 :
        Continuous (fun z : ℝ × ℝ ↦ ⟪∇ (φ : R2 → ℝ) (prodToR2MeasEquiv z), e2 1⟫_ℝ) := by
      have hgrad_c : Continuous (fun z : ℝ × ℝ ↦ ∇ (φ : R2 → ℝ) (z.1 • e2 0 + z.2 • e2 1)) :=
        (InnerProductSpace.toDual ℝ R2).symm.continuous.comp
          ((φ.contDiff.continuous_fderiv (by simp)).comp
            ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)))
      simpa only [← prodToR2MeasEquiv_eq_smul] using hgrad_c.inner continuous_const
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hcont_p1.continuousOn
    set C₀ := max C 0
    have hg1 : IntegrableOn g (Ioo (-1 : ℝ) 1) volume :=
      integrableOn_Ioo_of_rpow_four_thirds hgm hg43
    have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-1 : ℝ) 1) volume :=
      integrableOn_const (by simp : volume (Ioo (-1 : ℝ) 1) ≠ ⊤) (by simp)
    have hmaj : Integrable (fun z : ℝ × ℝ ↦ (C₀ * |g z.1|) * (1 : ℝ))
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
      (hg1.abs.const_mul C₀).mul_prod h1_int
    have hInt_prod : Integrable
        (fun z : ℝ × ℝ ↦ g ((prodToR2MeasEquiv z) 0) *
          ⟪∇ (φ : R2 → ℝ) (prodToR2MeasEquiv z), e2 1⟫_ℝ)
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
      have hmeas_g : Measurable (fun z : ℝ × ℝ ↦ g ((prodToR2MeasEquiv z) 0)) :=
        hgm.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
          prodToR2MeasEquiv.measurable)
      refine hmaj.mono' (hmeas_g.mul hcont_p1.measurable).aestronglyMeasurable ?_
      have hae_mem : ∀ᵐ z ∂(volume.restrict (Ioo (-1 : ℝ) 1)).prod
          (volume.restrict (Ioo (-1 : ℝ) 1)), z ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      refine hae_mem.mono fun z hz ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, prodToR2MeasEquiv_apply]
      have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨Ioo_subset_Icc_self hz.1,
        Ioo_subset_Icc_self hz.2⟩
      have hcb : |⟪∇ (φ : R2 → ℝ) !₂[z.1, z.2], e2 1⟫_ℝ| ≤ C₀ := by
        rw [← Real.norm_eq_abs, ← prodToR2MeasEquiv_apply]
        exact (hC z hz').trans (le_max_left C 0)
      calc |g z.1| * |⟪∇ (φ : R2 → ℝ) !₂[z.1, z.2], e2 1⟫_ℝ| ≤ |g z.1| * C₀ :=
            mul_le_mul_of_nonneg_left hcb (abs_nonneg _)
        _ = (C₀ * |g z.1|) * 1 := by ring
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hInt_prod]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x₀ ↦ ?_)
    have hcon : (fun x₁ : ℝ ↦ g ((prodToR2MeasEquiv (x₀, x₁)) 0) *
        ⟪∇ (φ : R2 → ℝ) (prodToR2MeasEquiv (x₀, x₁)), e2 1⟫_ℝ) =
        fun x₁ : ℝ ↦ g x₀ * ⟪∇ (φ : R2 → ℝ) !₂[x₀, x₁], e2 1⟫_ℝ := funext fun x₁ ↦ by
      rw [prodToR2MeasEquiv_apply]; rfl
    dsimp only; rw [hcon, integral_const_mul, integral_partial1_eq_zero, mul_zero]; rfl
  have hsub : Set.range (W1px0.ofTestFunctionₗ p ex4Domain ex4Domain_measure_lt_top) ⊆
      {w : W1px0 p ex4Domain ex4Domain_measure_lt_top | L w = 0} := by
    rintro _ ⟨φ, rfl⟩; exact htest φ
  have hcl := closure_minimal hsub hs
  rw [(W1px0.denseRange_ofTestFunctionₗ (p := p) (Ω := ex4Domain)
    (hΩ := ex4Domain_measure_lt_top)).closure_eq] at hcl
  exact hcl (Set.mem_univ v)

private noncomputable def singularProfile (t : ℝ) : ℝ := |t| ^ (-(1 / 2 : ℝ))

private lemma measurable_singularProfile : Measurable singularProfile :=
  continuous_abs.measurable.pow_const _

private lemma singularProfile_nonneg (t : ℝ) : 0 ≤ singularProfile t :=
  Real.rpow_nonneg (abs_nonneg t) _

private lemma singularProfile_rpow_four_thirds (t : ℝ) :
    |singularProfile t| ^ (4 / 3 : ℝ) = |t| ^ (-(2 / 3 : ℝ)) := by
  rw [singularProfile, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
    ← Real.rpow_mul (abs_nonneg t)]
  congr 1; norm_num

private lemma integrableOn_singularProfile_four_thirds :
    IntegrableOn (fun t ↦ |singularProfile t| ^ (4 / 3 : ℝ)) (Ioo (-1 : ℝ) 1) volume := by
  simp_rw [singularProfile_rpow_four_thirds]
  have h01 : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 / 3 : ℝ))) (Ioc 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : -(1 : ℝ) < -(2 / 3))).1
  have hpos : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(2 / 3 : ℝ))) (Ioo 0 1) volume :=
    (h01.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioo
  have hneg : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(2 / 3 : ℝ))) (Ioo (-1 : ℝ) 0) volume := by
    have hpres : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hcomp := (hpres.integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h01
    have hneg_pre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioc (0 : ℝ) 1 = Ico (-1 : ℝ) 0 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hneg_pre] at hcomp
    exact (hcomp.mono_set Ioo_subset_Ico_self).congr_fun
      (fun t ht ↦ by rw [abs_of_neg ht.2]; rfl) measurableSet_Ioo
  have h0 : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(2 / 3 : ℝ))) ({0} : Set ℝ) volume :=
    integrableOn_singleton (by simp) (by simp)
  have hun : (Ioo (-1 : ℝ) 0 ∪ ({0} : Set ℝ)) ∪ Ioo 0 1 = Ioo (-1 : ℝ) 1 := by
    ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨h1, _⟩ | rfl) | ⟨_, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩; rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hgt, h2⟩
  rw [← hun]; exact (hneg.union h0).union hpos

private lemma not_memLp_two_singularProfile_coord :
    ¬ MemLp (fun x : R2 ↦ !₂[(0 : ℝ), singularProfile (x 0)]) 2 (volume.restrict ex4Domain) := by
  intro hmem
  have he : eLpNorm (fun x : R2 ↦ !₂[(0 : ℝ), singularProfile (x 0)]) 2
      (volume.restrict ex4Domain) ^ (2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg zero_le_two hmem.eLpNorm_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hmem.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at he
  have hcongr : ∫⁻ x in (ex4Domain : Set R2), ‖!₂[(0 : ℝ), singularProfile (x 0)]‖ₑ ^ (2 : ℝ) =
      ∫⁻ x in (ex4Domain : Set R2), ENNReal.ofReal (singularProfile (x 0) ^ 2) := by
    refine setLIntegral_congr_fun ex4Domain.isOpen.measurableSet fun x _ ↦ ?_
    have hnorm : ‖!₂[(0 : ℝ), singularProfile (x 0)]‖ = singularProfile (x 0) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, abs_of_nonneg (singularProfile_nonneg _),
        Real.sqrt_sq (singularProfile_nonneg _)]
    rw [← ofReal_norm, hnorm, ENNReal.ofReal_rpow_of_nonneg (singularProfile_nonneg _) zero_le_two,
      Real.rpow_two]
  rw [hcongr] at he
  have hpres := volumePreserving_prodToR2.setLIntegral_comp_preimage_emb
    prodToR2MeasEquiv.measurableEmbedding (fun x ↦ ENNReal.ofReal (singularProfile (x 0) ^ 2))
    (ex4Domain : Set R2)
  rw [prodToR2MeasEquiv_preimage_ex4Domain] at hpres
  rw [← hpres] at he
  have hcomp : ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (singularProfile ((prodToR2MeasEquiv z) 0) ^ 2) =
      ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ENNReal.ofReal (singularProfile z.1 ^ 2) :=
    setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun z _ ↦ by
      rw [prodToR2MeasEquiv_apply]; rfl
  have hm_prod : AEMeasurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (singularProfile z.1 ^ 2))
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    ((measurable_singularProfile.comp measurable_fst).pow_const (2 : ℕ)).ennreal_ofReal.aemeasurable
  rw [hcomp, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm_prod] at he
  simp only [lintegral_const, Measure.restrict_apply_univ] at he
  rw [lintegral_mul_const' _ _ (by simp)] at he
  set J := ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (singularProfile t ^ 2)
  have hJ : J < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at he
    have hvol : (0 : ℝ≥0∞) < volume (Ioo (-1 : ℝ) 1) := by simp [Real.volume_Ioo]
    rw [ENNReal.top_mul hvol.ne'] at he; exact lt_irrefl ⊤ he
  obtain ⟨N, hN⟩ := exists_nat_gt J.toReal
  have hJN : J < ENNReal.ofReal N := by
    rw [← ENNReal.ofReal_toReal hJ.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (by
      by_contra h0; push Not at h0; have : N = 0 := by omega
      subst this; simp at hN; linarith [ENNReal.toReal_nonneg (a := J)]))).mpr hN
  set ε : ℝ := (1 / 2 : ℝ) * Real.exp (-(N : ℝ) - 1)
  have hε0 : 0 < ε := by positivity
  have hε_half : ε < 1 / 2 := by
    have hexp : Real.exp (-(N : ℝ) - 1) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
    exact mul_lt_of_lt_one_right (by positivity) hexp
  have hsub : Ioc ε (1 / 2 : ℝ) ⊆ Ioo (-1 : ℝ) 1 :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hEq : ∫⁻ t in Ioc ε (1 / 2 : ℝ), ENNReal.ofReal (singularProfile t ^ 2) =
      ∫⁻ t in Ioc ε (1 / 2 : ℝ), ENNReal.ofReal t⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := hε0.trans ht.1
    rw [singularProfile, abs_of_pos ht_pos, ← Real.rpow_two, ← Real.rpow_mul ht_pos.le,
      show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num, Real.rpow_neg_one]
  have hInv : ∫⁻ t in Ioc ε (1 / 2 : ℝ), ENNReal.ofReal t⁻¹ = ENNReal.ofReal ((N : ℝ) + 1) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc ε (1 / 2 : ℝ)) :=
      continuousOn_inv₀.mono fun t ht h0 ↦ by subst h0; linarith [ht.1]
    have hInt : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc ε (1 / 2 : ℝ)) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnonneg : ∀ᵐ t ∂volume.restrict (Ioc ε (1 / 2 : ℝ)), 0 ≤ t⁻¹ :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (inv_pos.mpr (hε0.trans ht.1)).le
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg,
      ← intervalIntegral.integral_of_le hε_half.le,
      integral_inv (by rintro ⟨h1, _⟩; linarith [lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)] :
        (0 : ℝ) ∉ Set.uIcc ε (1 / 2))]
    congr 1
    rw [show ε = (1 / 2 : ℝ) * Real.exp (-(N : ℝ) - 1) from rfl,
      show (1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.exp (-(N : ℝ) - 1)) = Real.exp ((N : ℝ) + 1) by
        rw [show -(N : ℝ) - 1 = -((N : ℝ) + 1) by ring, Real.exp_neg]; field_simp,
      Real.log_exp]
  have hle_J : ENNReal.ofReal ((N : ℝ) + 1) ≤ J :=
    hInv ▸ hEq ▸ lintegral_mono_set hsub
  have hlt : ENNReal.ofReal ((N : ℝ) + 1) < ENNReal.ofReal N := hle_J.trans_lt hJN
  rw [ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (by
    by_contra h0; push Not at h0; have : N = 0 := by omega
    subst this; simp at hN; linarith [ENNReal.toReal_nonneg (a := J)]))] at hlt
  linarith

private noncomputable def seqF : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, t => singularProfile t
  | n + 2, t => seqF (n + 1) t - scalarRoot 4 (seqF (n + 1) t)

private noncomputable def seqG (n : ℕ) (t : ℝ) : ℝ := scalarRoot 4 (seqF n t)

private lemma seqF_nonneg : ∀ (n : ℕ) (t : ℝ), 0 ≤ seqF n t
  | 0, _ => le_rfl
  | 1, t => singularProfile_nonneg t
  | n + 2, t => sub_nonneg.mpr (scalarRoot_le (by norm_num) (seqF_nonneg (n + 1) t))

private lemma seqF_succ_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    seqF (n + 1) t = seqF n t - seqG n t := by
  rcases n with _ | m
  · omega
  · rfl

private lemma seqF_le_singularProfile : ∀ (n : ℕ) (t : ℝ), seqF n t ≤ singularProfile t
  | 0, t => singularProfile_nonneg t
  | 1, _ => le_rfl
  | n + 2, t => (sub_le_self _ (scalarRoot_nonneg _ _)).trans (seqF_le_singularProfile (n + 1) t)

private lemma seqG_nonneg (n : ℕ) (t : ℝ) : 0 ≤ seqG n t := scalarRoot_nonneg _ _

private lemma seqG_le_seqF (n : ℕ) (t : ℝ) : seqG n t ≤ seqF n t :=
  scalarRoot_le (by norm_num) (seqF_nonneg n t)

private lemma seqG_pow_four_le (n : ℕ) (t : ℝ) :
    seqG n t ^ (4 : ℝ) ≤ singularProfile t ^ (4 / 3 : ℝ) := by
  have hspec : seqG n t ^ (3 : ℝ) + seqG n t = seqF n t := by
    dsimp only [seqG]
    simpa [show (4 : ℝ) - 1 = 3 by norm_num] using
      scalarRoot_spec (by norm_num : (1 : ℝ) < 4) (seqF_nonneg n t)
  have hle : seqG n t ^ (3 : ℝ) ≤ singularProfile t :=
    (le_add_of_nonneg_right (seqG_nonneg n t)).trans
      (hspec.le.trans (seqF_le_singularProfile n t))
  calc seqG n t ^ (4 : ℝ) = (seqG n t ^ (3 : ℝ)) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_mul (seqG_nonneg n t)]; congr 1; norm_num
    _ ≤ singularProfile t ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (seqG_nonneg n t) _) hle (by norm_num)

private lemma measurable_seqF : ∀ n : ℕ, Measurable (seqF n)
  | 0 => measurable_const
  | 1 => measurable_singularProfile
  | n + 2 =>
      (measurable_seqF (n + 1)).sub
        (measurable_scalarRoot_comp (by norm_num) (measurable_seqF (n + 1)) (seqF_nonneg _))

private lemma measurable_seqG (n : ℕ) : Measurable (seqG n) :=
  measurable_scalarRoot_comp (by norm_num) (measurable_seqF n) (seqF_nonneg n)

private lemma integrableOn_seqF_four_thirds (n : ℕ) :
    IntegrableOn (fun t ↦ |seqF n t| ^ (4 / 3 : ℝ)) (Ioo (-1 : ℝ) 1) volume := by
  refine integrableOn_singularProfile_four_thirds.mono'
    ((continuous_abs.measurable.comp (measurable_seqF n)).pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (seqF_nonneg n t),
    abs_of_nonneg (singularProfile_nonneg t)]
  exact Real.rpow_le_rpow (seqF_nonneg n t) (seqF_le_singularProfile n t) (by norm_num)

private lemma integrableOn_seqG_four (n : ℕ) :
    IntegrableOn (fun t ↦ |seqG n t| ^ (4 : ℝ)) (Ioo (-1 : ℝ) 1) volume := by
  refine integrableOn_singularProfile_four_thirds.mono'
    ((continuous_abs.measurable.comp (measurable_seqG n)).pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (seqG_nonneg n t),
    abs_of_nonneg (singularProfile_nonneg t)]
  exact seqG_pow_four_le n t

/-- Counterexample showing that `η₁ ∈ (L²(Ω))²` cannot be omitted from the convergence of the
decomposition–coordination algorithm: even when `p ≡ 4 ≥ 2`, `ex4Domain ⊆ ball 0 2`, `r = 1 > 0`,
`f = 0`, and the saddle point `(0, 0, 0)` satisfies `η* = 0 ∈ L²`, choosing
`η₁(x) = (0, |x₀|⁻¹/²) ∈ (L^{4/3}(Ω))² \ (L²(Ω))²` produces a valid sequence in
`IsVariationalDecompSeq` (`u k = 0`) with `η k ∉ (L²(Ω))²` for all `k ≥ 1`, so `(η k)` fails
both `L²` membership and `L²`-boundedness. -/
theorem erratum_glowinski_eta_not_l2_counterexample :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (4 : ℝ)
    ∃ (hΩ : volume (ex4Domain : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
      (_ : Fact (MemP1 p)) (_ : Fact (MemP1 (conjExponent p)))
      (_ : MemP p) (_ : 2 ≤ expInfUniv p)
      (u : ℕ → W1px0 p ex4Domain hΩ)
      (ν : ℕ → VarLpVec p (ex4Domain : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2)))
      (η : ℕ → VarLpVec (conjExponent p) (ex4Domain : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2))),
      (ex4Domain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 2 ∧
      (0 : ℝ) < 1 ∧
      IsSaddlePoint p ex4Domain hΩ 0 1 (0 : W1px0 p ex4Domain hΩ) 0 0 ∧
      IsVariationalDecompSeq p ex4Domain hΩ 0 1 u ν η ∧
      MemLp ((0 : VarLpVec (conjExponent p) (ex4Domain : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict ex4Domain) ∧
      (∀ k : ℕ, 1 ≤ k →
        ¬ MemLp (η k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
          (volume.restrict ex4Domain)) ∧
      ¬ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        MemLp (η k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
          (volume.restrict ex4Domain) ∧
        eLpNorm (η k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
          (volume.restrict ex4Domain) ≤ ENNReal.ofReal C := by
  let p : R2 → ℝ := fun _ ↦ (4 : ℝ)
  have hp : MemP p := ⟨measurable_const, by simp [p],
    ⟨4, Set.forall_mem_range.mpr fun _ ↦ le_rfl⟩⟩
  have hp2 : 2 ≤ expInfUniv p := by simp [p]; norm_num
  have hF1 : Fact (MemP1 p) := ⟨hp.memP1⟩
  have hF2 : Fact (MemP1 (conjExponent p)) := ⟨hp.conjExponent.memP1⟩
  let hΩ := ex4Domain_measure_lt_top
  let μ := volume.restrict (ex4Domain : Set R2)
  have hmin0 : IsPrimalMin p ex4Domain hΩ 0 (0 : W1px0 p ex4Domain hΩ) :=
    (isPrimalMin_iff_weakEq hp).mpr fun v ↦ by
      rw [integral_congr_ae (show (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x)
            (W1px0.gradient (0 : W1px0 p ex4Domain hΩ) x), W1px0.gradient v x⟫_ℝ) =ᵐ[μ] 0 from
          (w1px0_gradient_zero_ae'' (p := p) (Ω := ex4Domain) (hΩ := hΩ)).mono fun _ hx ↦ by
            dsimp at hx ⊢; rw [hx, TauCeti.PDE.pLaplaceVec_zero, inner_zero_left]),
        integral_congr_ae (show (fun x ↦ (0 : VarLpVec (conjExponent p)
            (ex4Domain : Set R2) ℝ) x * W1px0.value v x) =ᵐ[μ] 0 from
          VarLpVec.coeFn_zero.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, zero_mul])]
  have hsaddle0 : IsSaddlePoint p ex4Domain hΩ 0 1 (0 : W1px0 p ex4Domain hΩ) 0 0 :=
    isSaddlePoint_backward hp zero_le_one hmin0 (by
      filter_upwards [w1px0_gradient_zero_ae'' (p := p) (Ω := ex4Domain) (hΩ := hΩ),
        VarLpVec.coeFn_zero (q := p) (Ω := (ex4Domain : Set R2)) (F := R2)] with x h1 h2
      have h1' : W1px0.gradient (0 : W1px0 p ex4Domain hΩ) x = 0 := h1
      have h2' : (0 : VarLpVec p (ex4Domain : Set R2) R2) x = 0 := h2; rw [h1', h2']) (by
      filter_upwards [w1px0_gradient_zero_ae'' (p := p) (Ω := ex4Domain) (hΩ := hΩ),
        VarLpVec.coeFn_zero (q := conjExponent p) (Ω := (ex4Domain : Set R2)) (F := R2)] with
        x h1 h2
      have h1' : W1px0.gradient (0 : W1px0 p ex4Domain hΩ) x = 0 := h1
      have h2' : (0 : VarLpVec (conjExponent p) (ex4Domain : Set R2) R2) x = 0 := h2
      rw [h2', h1', TauCeti.PDE.pLaplaceVec_zero])
  let u : ℕ → W1px0 p ex4Domain hΩ := fun _ ↦ 0
  let ν : ℕ → VarLpVec p (ex4Domain : Set R2) R2 := fun n ↦
    if n = 0 then 0
    else VarLpVec.mk (fun x ↦ !₂[(0 : ℝ), seqG n (x 0)])
      (memVarLpVec_four_of_firstCoord (measurable_seqG n) (integrableOn_seqG_four n))
  let η : ℕ → VarLpVec (conjExponent p) (ex4Domain : Set R2) R2 := fun n ↦
    VarLpVec.mk (fun x ↦ !₂[(0 : ℝ), seqF n (x 0)])
      (memVarLpVec_conjFour_of_firstCoord (measurable_seqF n) (integrableOn_seqF_four_thirds n))
  have hν_ae : ∀ n, (ν n : R2 → R2) =ᵐ[μ]
      fun x ↦ !₂[(0 : ℝ), if n = 0 then 0 else seqG n (x 0)] := fun n ↦ by
    by_cases hn : n = 0
    · simp only [ν, hn, ↓reduceIte]
      exact VarLpVec.coeFn_zero.trans (Eventually.of_forall fun _ ↦ by ext i; fin_cases i <;> rfl)
    · simp only [ν, hn, ↓reduceIte]; exact VarLpVec.coeFn_mk _ _
  have hη_ae : ∀ n, (η n : R2 → R2) =ᵐ[μ] fun x ↦ !₂[(0 : ℝ), seqF n (x 0)] :=
    fun n ↦ VarLpVec.coeFn_mk _ _
  have hseq : IsVariationalDecompSeq p ex4Domain hΩ 0 1 u ν η := by
    rw [isVariationalDecompSeq_def]; intro n hn; refine ⟨fun v ↦ ?_, fun ν' ↦ ?_, ?_⟩
    · let g_a : ℝ → ℝ := fun t ↦ seqF n t - if n - 1 = 0 then 0 else seqG (n - 1) t
      have hg_m : Measurable g_a := (measurable_seqF n).sub (by
        by_cases h0 : n - 1 = 0
        · simp [h0]
        · simpa [h0] using measurable_seqG (n - 1))
      have hg43 : IntegrableOn (fun t ↦ |g_a t| ^ (4 / 3 : ℝ)) (Ioo (-1 : ℝ) 1) volume := by
        refine (integrableOn_singularProfile_four_thirds.const_mul
            ((2 : ℝ) ^ (4 / 3 : ℝ))).mono'
          ((continuous_abs.measurable.comp hg_m).pow_const _).aestronglyMeasurable
          (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h2s : |g_a t| ≤ 2 * singularProfile t := by
          have hb1 : |seqF n t| ≤ singularProfile t := by
            rw [abs_of_nonneg (seqF_nonneg n t)]; exact seqF_le_singularProfile n t
          have hb2 : |if n - 1 = 0 then (0 : ℝ) else seqG (n - 1) t| ≤ singularProfile t := by
            split_ifs with h0
            · rw [abs_zero]; exact singularProfile_nonneg t
            · rw [abs_of_nonneg (seqG_nonneg _ _)]
              exact (seqG_le_seqF _ _).trans (seqF_le_singularProfile _ _)
          exact (abs_sub _ _).trans (by linarith)
        calc |g_a t| ^ (4 / 3 : ℝ) ≤ (2 * singularProfile t) ^ (4 / 3 : ℝ) :=
              Real.rpow_le_rpow (abs_nonneg _) h2s (by norm_num)
          _ = (2 : ℝ) ^ (4 / 3 : ℝ) * |singularProfile t| ^ (4 / 3 : ℝ) := by
              rw [Real.mul_rpow zero_le_two (singularProfile_nonneg t),
                abs_of_nonneg (singularProfile_nonneg t)]
      let ψ : VarLpVec (conjExponent p) (ex4Domain : Set R2) R2 :=
        VarLpVec.mk (fun x ↦ !₂[(0 : ℝ), g_a (x 0)]) (memVarLpVec_conjFour_of_firstCoord hg_m hg43)
      have hae0 : (fun x ↦ (0 : VarLpVec (conjExponent p) (ex4Domain : Set R2) ℝ) x *
          (W1px0.value (u n) x - W1px0.value v x)) =ᵐ[μ] 0 :=
        VarLpVec.coeFn_zero.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, zero_mul]
      have hae1 : (fun x ↦ ⟪η n x + (1 : ℝ) • (W1px0.gradient (u n) x - ν (n - 1) x),
          W1px0.gradient v x - W1px0.gradient (u n) x⟫_ℝ) =ᵐ[μ]
          fun x ↦ ⟪ψ x, W1px0.gradient v x⟫_ℝ := by
        filter_upwards [hη_ae n, hν_ae (n - 1), VarLpVec.coeFn_mk (fun x ↦ !₂[(0 : ℝ), g_a (x 0)])
            (memVarLpVec_conjFour_of_firstCoord hg_m hg43),
            w1px0_gradient_zero_ae'' (p := p) (Ω := ex4Domain) (hΩ := hΩ)] with x hxη hxν hxψ hxg0
        change W1px0.gradient (0 : W1px0 p ex4Domain hΩ) x = 0 at hxg0
        change ψ x = _ at hxψ
        dsimp [u]; rw [hxg0, zero_sub, one_smul, sub_zero, hxη, hxν, hxψ]
        congr 1; ext i; fin_cases i <;> simp [g_a, sub_eq_add_neg]
      rw [integral_congr_ae hae0, integral_congr_ae hae1]
      simp only [Pi.zero_apply, integral_zero, zero_add]
      rw [integral_firstCoord_inner_gradient_eq_zero hp hg_m hg43 ψ (VarLpVec.coeFn_mk _ _) v]
    · have hn0 : n ≠ 0 := by omega
      have hae0 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (ν n x) - η n x +
          (1 : ℝ) • (ν n x - W1px0.gradient (u n) x), ν' x - ν n x⟫_ℝ) =ᵐ[μ] 0 := by
        filter_upwards [hν_ae n, hη_ae n,
          w1px0_gradient_zero_ae'' (p := p) (Ω := ex4Domain) (hΩ := hΩ)] with x hxν hxη hxg0
        change W1px0.gradient (0 : W1px0 p ex4Domain hΩ) x = 0 at hxg0
        dsimp [u] at hxν hxη ⊢
        rw [hxν, hxη, hxg0]; simp only [hn0, ↓reduceIte, sub_zero, one_smul]
        set s := seqG n (x 0)
        have hs0 : 0 ≤ s := seqG_nonneg n (x 0)
        have hnorm : ‖!₂[(0 : ℝ), s]‖ = s := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, abs_of_nonneg hs0, Real.sqrt_sq hs0]
        have hspec : s ^ (3 : ℝ) + s = seqF n (x 0) := by
          dsimp only [s, seqG]
          simpa [show (4 : ℝ) - 1 = 3 by norm_num] using
            scalarRoot_spec (by norm_num : (1 : ℝ) < 4) (seqF_nonneg n (x 0))
        have hvec : TauCeti.PDE.pLaplaceVec (p x) !₂[(0 : ℝ), s] + !₂[(0 : ℝ), s] =
            !₂[(0 : ℝ), seqF n (x 0)] := by
          rw [TauCeti.PDE.pLaplaceVec_def, show p x = 4 from rfl, hnorm]
          ext i; fin_cases i
          · simp
          · simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change s ^ (4 - 2 : ℝ) * s + s = seqF n (x 0)
            rw [← hspec, show (4 : ℝ) - 2 = (2 : ℕ) by norm_num, Real.rpow_natCast,
              show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            ring
        rw [show TauCeti.PDE.pLaplaceVec (p x) !₂[(0 : ℝ), s] - !₂[(0 : ℝ), seqF n (x 0)] +
            !₂[(0 : ℝ), s] =
            (TauCeti.PDE.pLaplaceVec (p x) !₂[(0 : ℝ), s] + !₂[(0 : ℝ), s]) -
              !₂[(0 : ℝ), seqF n (x 0)] by abel, hvec, sub_self, inner_zero_left]
      rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, integral_zero, le_refl]
    · have hn0 : n ≠ 0 := by omega
      filter_upwards [hη_ae (n + 1), hη_ae n, hν_ae n,
        w1px0_gradient_zero_ae'' (p := p) (Ω := ex4Domain) (hΩ := hΩ)] with x hxS hxη hxν hxg0
      change W1px0.gradient (0 : W1px0 p ex4Domain hΩ) x = 0 at hxg0
      dsimp [u] at hxS hxη hxν ⊢
      rw [hxS, hxη, hxν, hxg0, seqF_succ_eq hn]
      simp only [hn0, ↓reduceIte, zero_sub, one_smul]
      ext i; fin_cases i <;> simp [sub_eq_add_neg]
  have hη_not_l2 : ∀ k : ℕ, 1 ≤ k → ¬ MemLp (η k : R2 → R2) 2 μ := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      intro hmem
      exact not_memLp_two_singularProfile_coord (hmem.ae_eq (hη_ae 1))
    | succ m hm ih =>
      intro hmem_succ
      have hν_mem2 : MemLp (ν m : R2 → R2) 2 μ :=
        memLp_two_of_memVarLpVec hp hp2 hΩ (ν m).memVarLpVec
      have hae_m : (η m : R2 → R2) =ᵐ[μ] fun x ↦ η (m + 1) x + ν m x := by
        filter_upwards [hseq.step_c hm,
          w1px0_gradient_zero_ae'' (p := p) (Ω := ex4Domain) (hΩ := hΩ)] with x hstep hxg0
        change W1px0.gradient (0 : W1px0 p ex4Domain hΩ) x = 0 at hxg0
        dsimp [u] at hstep; rw [hstep, hxg0, zero_sub, one_smul]; abel
      exact ih ((hmem_succ.add hν_mem2).ae_eq hae_m.symm)
  have hηStar_mem2 : MemLp ((0 : VarLpVec (conjExponent p) (ex4Domain : Set R2) R2) : R2 → R2)
      2 μ := (MemLp.zero (α := R2) (p := 2) (μ := μ) : MemLp (0 : R2 → R2) 2 _).ae_eq
      VarLpVec.coeFn_zero.symm
  refine ⟨hΩ, hF1, hF2, hp, hp2, u, ν, η, ex4Domain_subset_ball_two, zero_lt_one,
    hsaddle0, hseq, hηStar_mem2, hη_not_l2, fun ⟨C, hC⟩ ↦ hη_not_l2 1 le_rfl (hC 1 le_rfl).1⟩

end EtaNotL2Counterexample

end Papers.arxiv_2204_08054
