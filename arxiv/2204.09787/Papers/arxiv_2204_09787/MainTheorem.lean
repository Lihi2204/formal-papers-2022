module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.StateError
public import Papers.arxiv_2204_09787.Concentration
public import Papers.arxiv_2204_09787.ConcreteRun

import Papers.arxiv_2204_09787.RegretTransform
import Papers.arxiv_2204_09787.Telescope
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statistical Guarantee and Main Sample-Efficiency Theorem (`Lemma \ref{lemma-acc}`,
`Theorem \ref{mainthm}`)

This module combines the high-probability $L^1$ concentration event (`Concentration.lean`),
the value difference decomposition (`Bellman.lean`), the state-error bounds and tower property
(`StateError.lean`), the regret transformation inequality (`RegretTransform.lean`), and the
error-telescoping lemma (`Telescope.lean`) to prove `Lemma \ref{lemma-acc}` (`body.tex:590-600`,
`appendix.tex:970-1067`) and `Theorem \ref{mainthm}` (`body.tex:539-550`,
`appendix.tex:836-870`) from Cai, Yang, and Wang (`arXiv:2204.09787v1`), together with an
unconditional non-degenerate joint-hypothesis witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.betaThreshold`: confidence-level threshold
  $d_{\rm o}^{3/2}(\gamma + 1) / \alpha \cdot \sqrt{8 \log(2 K H |\mathcal{A}|^2 / \delta)}$
  (`\eqref{beta-cond}`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_acc`: Statistical Guarantee
  (`Lemma \ref{lemma-acc}`, `body.tex:590-600`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.theorem_main`: Main Sample-Efficiency Theorem
  (`Theorem \ref{mainthm}`, `body.tex:539-550`).
* `Papers.arxiv_2204_09787.exists_nonvacuous_mainthm`: unconditional non-degenerate joint
  witness inhabiting Assumptions 1–3, Algorithm 1 (`Algorithm1Run`), `0 < δ < 1`,
  `betaThreshold ≤ β`, and the conclusion of `theorem_main`.

## Source correspondence

* `body.tex` §4.1 (`Theorem \ref{mainthm}`, `\eqref{beta-cond}`, `\eqref{929536}`), §4.2
  (`Lemma \ref{lemma-acc}`), and `appendix.tex` §D (`Proof of Theorem \ref{mainthm}`), §E.2
  (`Proof of Lemma \ref{lemma-acc}`).

## Formalization notes

None for this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09787

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal EpisodicPOMDP

namespace EpisodicPOMDP

section ThresholdAndLipschitz

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ) {ds do_ : ℕ}

/-! ### Confidence-Level Threshold and $L^1$ Lipschitz Property of $\mathbb{V}^\theta_{h, a'}$ -/

/-- Confidence-level threshold (`\eqref{beta-cond}`, `body.tex:542`):
$d_{\rm o}^{3/2} (\gamma + 1) / \alpha \cdot \sqrt{8 \log(2 K H |\mathcal{A}|^2 / \delta)}$. -/
def betaThreshold [Fintype A] [TopologicalSpace O] [OpensMeasurableSpace O]
    [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)]
    (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1)
    (A3 : M.HasRKHSKernel A1) (K : ℕ) (δ : ℝ) : ℝ :=
  ((do_ : ℝ) ^ (3 / 2 : ℝ) * (A2.γ + 1) / A3.α) *
    √(8 * Real.log (2 * (K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 / δ))

theorem betaThreshold_def [Fintype A] [TopologicalSpace O] [OpensMeasurableSpace O]
    [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)]
    (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1)
    (A3 : M.HasRKHSKernel A1) (K : ℕ) (δ : ℝ) :
    M.betaThreshold A1 A2 A3 K δ =
      ((do_ : ℝ) ^ (3 / 2 : ℝ) * (A2.γ + 1) / A3.α) *
        √(8 * Real.log (2 * (K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 / δ)) := by rfl

private lemma measurable_vOp_local {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {ρ : O × O × O → ℝ} (hρ_meas : Measurable ρ) :
    Measurable (M.vOp A2 θ h a ρ) := by
  have h1 : Measurable (fun q : ((O × O × O) × O) × O ↦
      M.bridgeKernelB A2 θ h a q.1.2 q.1.1.2.1 q.1.1.2.2 * ρ (q.1.1.1, q.1.2, q.2)) :=
    ((M.measurable_bridgeKernelB A2 θ h a).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp
        (measurable_fst.comp measurable_fst)))).mul
      (hρ_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have h2 : Measurable (fun p : (O × O × O) × O ↦ ∫ o_next,
      M.bridgeKernelB A2 θ h a p.2 p.1.2.1 p.1.2.2 * ρ (p.1.1, p.2, o_next) ∂M.μO) :=
    h1.stronglyMeasurable.integral_prod_right'.measurable
  rw [show M.vOp A2 θ h a ρ = fun x ↦ ∫ o_h, ∫ o_next,
      M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next) ∂M.μO ∂M.μO from
    funext fun x ↦ M.vOp_apply A2 θ h a ρ x]
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

private lemma vOp_sub_l1_le {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {ρ₁ ρ₂ : O × O × O → ℝ} (hρ₁_m : Measurable ρ₁) (hρ₁_i : Integrable ρ₁ M.muO3)
    (hρ₂_m : Measurable ρ₂) (hρ₂_i : Integrable ρ₂ M.muO3) :
    ∫ x, |M.vOp A2 θ h a ρ₁ x - M.vOp A2 θ h a ρ₂ x| ∂M.muO3 ≤
      A2.γ * ∫ x, |ρ₁ x - ρ₂ x| ∂M.muO3 := by
  let g : O × O × O → ℝ := fun x ↦ M.vOp A2 θ h a ρ₁ x - M.vOp A2 θ h a ρ₂ x
  let f : O × O × O → ℝ := fun x ↦ if 0 ≤ g x then 1 else -1
  have hg_m : Measurable g :=
    (M.measurable_vOp_local A2 θ h a hρ₁_m).sub (M.measurable_vOp_local A2 θ h a hρ₂_m)
  have hf_m : Measurable f :=
    Measurable.ite (measurableSet_le measurable_const hg_m) measurable_const measurable_const
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x ↦ by dsimp [f]; split_ifs <;> norm_num
  have hv₁_i : Integrable (M.vOp A2 θ h a ρ₁) M.muO3 :=
    (M.vOp_l1_norm_le A2 θ h a hρ₁_m hρ₁_i).1
  have hv₂_i : Integrable (M.vOp A2 θ h a ρ₂) M.muO3 :=
    (M.vOp_l1_norm_le A2 θ h a hρ₂_m hρ₂_i).1
  have hfv₁ : Integrable (fun x ↦ f x * M.vOp A2 θ h a ρ₁ x) M.muO3 :=
    hv₁_i.norm.mono' (hf_m.aestronglyMeasurable.mul hv₁_i.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf_bdd x))
  have hfv₂ : Integrable (fun x ↦ f x * M.vOp A2 θ h a ρ₂ x) M.muO3 :=
    hv₂_i.norm.mono' (hf_m.aestronglyMeasurable.mul hv₂_i.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf_bdd x))
  have hF_m : Measurable (M.fOp A2 θ h a f) := by
    have h1 : Measurable (fun q : ((O × O × O) × O) × O ↦
        f (q.1.1.1, q.1.2, q.2) * M.bridgeKernelB A2 θ h a q.1.1.2.1 q.1.2 q.2) :=
      (hf_m.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        ((M.measurable_bridgeKernelB A2 θ h a).comp
          ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have h2 : Measurable (fun p : (O × O × O) × O ↦ ∫ o₂,
        f (p.1.1, p.2, o₂) * M.bridgeKernelB A2 θ h a p.1.2.1 p.2 o₂ ∂M.μO) :=
      h1.stronglyMeasurable.integral_prod_right'.measurable
    rw [show M.fOp A2 θ h a f = fun x ↦ ∫ o₁, ∫ o₂,
        f (x.1, o₁, o₂) * M.bridgeKernelB A2 θ h a x.2.1 o₁ o₂ ∂M.μO ∂M.μO from
      funext fun x ↦ M.fOp_apply A2 θ h a f x]
    exact h2.stronglyMeasurable.integral_prod_right'.measurable
  have hF_bdd : ∀ x, |M.fOp A2 θ h a f x| ≤ A2.γ := fun x ↦ by
    simpa [mul_one] using M.fOp_abs_le A2 θ h a hf_m hf_bdd x
  have hFρ₁ : Integrable (fun x ↦ M.fOp A2 θ h a f x * ρ₁ x) M.muO3 :=
    (hρ₁_i.norm.const_mul A2.γ).mono' (hF_m.aestronglyMeasurable.mul hρ₁_i.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hF_bdd x) (abs_nonneg _))
  have hFρ₂ : Integrable (fun x ↦ M.fOp A2 θ h a f x * ρ₂ x) M.muO3 :=
    (hρ₂_i.norm.const_mul A2.γ).mono' (hF_m.aestronglyMeasurable.mul hρ₂_i.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hF_bdd x) (abs_nonneg _))
  have hdiff_i : Integrable (fun x ↦ M.fOp A2 θ h a f x * (ρ₁ x - ρ₂ x)) M.muO3 :=
    (hFρ₁.sub hFρ₂).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  calc ∫ x, |g x| ∂M.muO3
      = ∫ x, f x * g x ∂M.muO3 := integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp [f]; split_ifs with h0
          · rw [abs_of_nonneg h0, one_mul]
          · rw [abs_of_neg (lt_of_not_ge h0), neg_one_mul])
    _ = (∫ x, f x * M.vOp A2 θ h a ρ₁ x ∂M.muO3) - ∫ x, f x * M.vOp A2 θ h a ρ₂ x ∂M.muO3 := by
          rw [← integral_sub hfv₁ hfv₂]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [g]; ring)
    _ = (∫ x, M.fOp A2 θ h a f x * ρ₁ x ∂M.muO3) - ∫ x, M.fOp A2 θ h a f x * ρ₂ x ∂M.muO3 := by
          rw [M.integral_mul_vOp_eq_fOp A2 θ h a hf_m hf_bdd hρ₁_m hρ₁_i,
            M.integral_mul_vOp_eq_fOp A2 θ h a hf_m hf_bdd hρ₂_m hρ₂_i]
    _ = ∫ x, M.fOp A2 θ h a f x * (ρ₁ x - ρ₂ x) ∂M.muO3 := by
          rw [← integral_sub hFρ₁ hFρ₂]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ ≤ ∫ x, A2.γ * |ρ₁ x - ρ₂ x| ∂M.muO3 := by
          refine integral_mono hdiff_i ((hρ₁_i.sub hρ₂_i).abs.const_mul A2.γ) fun x ↦ ?_
          exact (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF_bdd x) (abs_nonneg _)
    _ = A2.γ * ∫ x, |ρ₁ x - ρ₂ x| ∂M.muO3 := integral_const_mul _ _

end ThresholdAndLipschitz

section MainResults

variable {S O A Θ Ω : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
  [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
  [OpensMeasurableSpace (O × O × O)] [MeasurableSpace Ω]
  (M : EpisodicPOMDP S O A Θ) {ds do_ : ℕ}

/-! ### Statistical Guarantee (`Lemma \ref{lemma-acc}`) -/

/-- Pointwise consequence of the concentration event `goodEvent run δ`
(`Lemma \ref{lemma-acc}`, `body.tex:590-600`, `appendix.tex:970-1067`):
for every $k \in [K]$ and $h \in [H]$, $\theta^* \in \Theta_k(\omega)$ and
$\mathbb{E}_{\theta^*, \overline{\pi}_k}[e^k_h(\mathbf{s}_{h-1})] \le
2 H |\mathcal{A}|^2 \gamma^2 \beta \cdot k^{-1/2}$. -/
theorem lemma_acc_on_goodEvent {A1 : M.HasLinearApprox ds do_}
    {A2 : M.HasInvertibleEmission A1} {A3 : M.HasRKHSKernel A1}
    (run : M.Algorithm1Run A1 A2 A3 Ω) {δ : ℝ}
    (hβ : M.betaThreshold A1 A2 A3 run.K δ ≤ run.β)
    {ω : Ω} (hω : ω ∈ goodEvent run δ) :
    ∀ k ∈ Finset.Icc 1 run.K,
      M.thetaStar ∈ run.confidenceSet k ω ∧
      ∀ h ∈ Finset.Icc 1 M.H,
        ∑' π' : DetPolicy O A, (run.mixingPi k ω π').toReal *
          ∫ s, M.stateMarginalDet M.thetaStar π' (h - 1) s *
            M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS ≤
          2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β *
            (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [goodEvent_def] at hω
  intro k hk
  obtain ⟨_hk1, _hkK⟩ := Finset.mem_Icc.mp hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  let rad : ℝ := ((do_ : ℝ) ^ (3 / 2 : ℝ) / A3.α) *
    √(8 * Real.log (2 * (run.K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 / δ)) *
    (k : ℝ) ^ (-(1 / 2 : ℝ))
  have hrad_nn : 0 ≤ rad := by
    dsimp [rad]
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      A3.α_pos.le) (Real.sqrt_nonneg _)) hk_nn
  have hrad_mul : (A2.γ + 1) * rad ≤ run.β * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have heq : (A2.γ + 1) * rad = M.betaThreshold A1 A2 A3 run.K δ * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [M.betaThreshold_def]; dsimp [rad]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hβ hk_nn
  have hfin : ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A,
      IsFiniteMeasure (run.empTripleMeasure k h a a' ω) := fun h _ a a' ↦ by
    rw [run.empTripleMeasure_def]
    exact isFiniteMeasure_empTripleMeasure run.sample k h a a' ω
  have hθstar : M.thetaStar ∈ run.confidenceSet k ω := by
    rw [run.confidenceSet_def, M.mem_confidenceSet_iff]
    exact (M.empiricalRisk_thetaStar_le A1 A2 A3
      (fun h a a' ↦ run.empTripleMeasure k h a a' ω) hfin (run.mixingPi k ω) hrad_nn
      (fun h hh a a' ↦ hω k hk h hh a a')).trans hrad_mul
  refine ⟨hθstar, fun h hh ↦ ?_⟩
  obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.mp hh
  by_cases h1 : h = 1
  · subst h1
    have hzero : ∑' π' : DetPolicy O A, (run.mixingPi k ω π').toReal *
        ∫ s, M.stateMarginalDet M.thetaStar π' (1 - 1) s *
          M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) 1 s ∂M.μS = 0 := by
      simp [M.stateError_one]
    rw [hzero]
    have hγ : 0 ≤ A2.γ ^ 2 := sq_nonneg _
    have hA : 0 ≤ (Fintype.card A : ℝ) ^ 2 := sq_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (Nat.cast_nonneg M.H)) hA) hγ) run.β_pos.le) hk_nn
  · have h2 : 2 ≤ h := by omega
    have hh2 : h ∈ Finset.Icc 2 M.H := Finset.mem_Icc.mpr ⟨h2, hhH⟩
    have hθstar' : M.thetaStar ∈ M.confidenceSet A1 A2 A3
        (fun h a a' ↦ empTripleMeasure run.sample k h a a' ω) run.β k := by
      simpa only [run.confidenceSet_def, run.empTripleMeasure_def] using hθstar
    have hθk : run.theta k ω ∈ run.confidenceSet k ω := by
      rw [run.confidenceSet_def]
      simpa only [run.empTripleMeasure_def] using (run.optimistic k hk ω ⟨M.thetaStar, hθstar'⟩).1
    rw [run.confidenceSet_def, M.mem_confidenceSet_iff] at hθk
    have hpair : ∀ a a' : A,
        ∫ x, |M.vOp A2 (run.theta k ω) h a' (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a') x
            - M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a' x| ∂M.muO3 ≤
          2 * run.β * (k : ℝ) ^ (-(1 / 2 : ℝ)) := fun a a' ↦ by
      let ρ := M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a'
      let ρhat := M.projDensity A1 A3 (run.empTripleMeasure k h a a' ω)
      have hρ_m : Measurable ρ := M.measurable_obsTripleMix A1 h2 hhH a a' (run.mixingPi k ω)
      have hρ_i : Integrable ρ M.muO3 := M.integrable_obsTripleMix A1 h2 hhH a a' (run.mixingPi k ω)
      have := hfin h hh2 a a'
      have hρh_m : Measurable ρhat := M.measurable_projDensity A1 A3 _
      have hρh_i : Integrable ρhat M.muO3 := by
        rw [M.muO3_def]; exact M.integrable_projDensity A1 A3 _
      have hvρ_i := (M.vOp_l1_norm_le A2 (run.theta k ω) h a' hρ_m hρ_i).1
      have hvρh_i := (M.vOp_l1_norm_le A2 (run.theta k ω) h a' hρh_m hρh_i).1
      have h1 : ∫ x, |M.vOp A2 (run.theta k ω) h a' ρ x - M.vOp A2 (run.theta k ω) h a' ρhat x|
            ∂M.muO3 ≤ A2.γ * rad :=
        (M.vOp_sub_l1_le A2 (run.theta k ω) h a' hρ_m hρ_i hρh_m hρh_i).trans <|
          mul_le_mul_of_nonneg_left (by
            simpa only [abs_sub_comm] using hω k hk h hh2 a a') A2.γ_pos.le
      have h2' : ∫ x, |M.vOp A2 (run.theta k ω) h a' ρhat x - ρhat x| ∂M.muO3 ≤
          run.β * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
        (M.l1_vOp_projDensity_sub_le_empiricalRisk A1 A2 A3
          (fun h' b b' ↦ run.empTripleMeasure k h' b b' ω) hfin (run.theta k ω) hh2 a a').trans
          hθk
      have h3 : ∫ x, |ρhat x - ρ x| ∂M.muO3 ≤ rad := hω k hk h hh2 a a'
      have hi1 : Integrable (fun x ↦
          |M.vOp A2 (run.theta k ω) h a' ρ x - M.vOp A2 (run.theta k ω) h a' ρhat x|) M.muO3 :=
        (hvρ_i.sub hvρh_i).abs
      have hi2 : Integrable (fun x ↦
          |M.vOp A2 (run.theta k ω) h a' ρhat x - ρhat x|) M.muO3 := (hvρh_i.sub hρh_i).abs
      have hi3 : Integrable (fun x ↦ |ρhat x - ρ x|) M.muO3 := (hρh_i.sub hρ_i).abs
      have hi0 : Integrable (fun x ↦
          |M.vOp A2 (run.theta k ω) h a' ρ x - ρ x|) M.muO3 := (hvρ_i.sub hρ_i).abs
      have hi12 : Integrable (fun x ↦
          |M.vOp A2 (run.theta k ω) h a' ρ x - M.vOp A2 (run.theta k ω) h a' ρhat x| +
            |M.vOp A2 (run.theta k ω) h a' ρhat x - ρhat x|) M.muO3 := hi1.add hi2
      have htri : ∫ x, |M.vOp A2 (run.theta k ω) h a' ρ x - ρ x| ∂M.muO3 ≤
          (∫ x, |M.vOp A2 (run.theta k ω) h a' ρ x - M.vOp A2 (run.theta k ω) h a' ρhat x|
            ∂M.muO3) +
          (∫ x, |M.vOp A2 (run.theta k ω) h a' ρhat x - ρhat x| ∂M.muO3) +
          (∫ x, |ρhat x - ρ x| ∂M.muO3) := by
        rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
        refine integral_mono hi0 (hi12.add hi3) fun x ↦ ?_
        dsimp only [Pi.add_apply]
        calc |M.vOp A2 (run.theta k ω) h a' ρ x - ρ x|
            = |(M.vOp A2 (run.theta k ω) h a' ρ x - M.vOp A2 (run.theta k ω) h a' ρhat x) +
                ((M.vOp A2 (run.theta k ω) h a' ρhat x - ρhat x) + (ρhat x - ρ x))| := by
              congr 1; ring
          _ ≤ |M.vOp A2 (run.theta k ω) h a' ρ x - M.vOp A2 (run.theta k ω) h a' ρhat x| +
                |(M.vOp A2 (run.theta k ω) h a' ρhat x - ρhat x) + (ρhat x - ρ x)| :=
              abs_add_le _ _
          _ ≤ |M.vOp A2 (run.theta k ω) h a' ρ x - M.vOp A2 (run.theta k ω) h a' ρhat x| +
                (|M.vOp A2 (run.theta k ω) h a' ρhat x - ρhat x| + |ρhat x - ρ x|) :=
              add_le_add le_rfl (abs_add_le _ _)
          _ = _ := by ring
      linarith
    calc ∑' π' : DetPolicy O A, (run.mixingPi k ω π').toReal *
            ∫ s, M.stateMarginalDet M.thetaStar π' (h - 1) s *
              M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS
        ≤ A2.γ ^ 2 * (M.H : ℝ) * ∑ a : A, ∑ a' : A,
            ∫ x, |M.vOp A2 (run.theta k ω) h a'
              (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a') x -
              M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a' x| ∂M.muO3 :=
          M.lemma_regret_transform A2 (run.theta k ω) (run.pi k ω) (run.mixingPi k ω) h2 hhH
      _ ≤ A2.γ ^ 2 * (M.H : ℝ) * ∑ _a : A, ∑ _a' : A, (2 * run.β * (k : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun a' _ ↦ hpair a a')
            (mul_nonneg (sq_nonneg A2.γ) (Nat.cast_nonneg M.H))
      _ = 2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β *
            (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Statistical Guarantee (`Lemma \ref{lemma-acc}`, `body.tex:590-600`,
`appendix.tex:970-1067`)**:
under Assumptions 1–3, for any $\delta > 0$ and confidence level $\beta$ satisfying
`\eqref{beta-cond}`, with probability at least $1 - \delta$, for all $(k, h) \in [K] \times [H]$,
$\theta^* \in \Theta_k$ and
$\mathbb{E}_{\theta^*, \overline{\pi}_k}[e^k_h(\mathbf{s}_{h-1})] \le
2 H |\mathcal{A}|^2 \gamma^2 \beta \cdot k^{-1/2}$. -/
theorem lemma_acc {A1 : M.HasLinearApprox ds do_}
    {A2 : M.HasInvertibleEmission A1} {A3 : M.HasRKHSKernel A1}
    (run : M.Algorithm1Run A1 A2 A3 Ω) {δ : ℝ} (hδ : 0 < δ)
    (hβ : M.betaThreshold A1 A2 A3 run.K δ ≤ run.β) :
    1 - δ ≤ run.ℙ.real {ω | ∀ k ∈ Finset.Icc 1 run.K,
      M.thetaStar ∈ run.confidenceSet k ω ∧
      ∀ h ∈ Finset.Icc 1 M.H,
        ∑' π' : DetPolicy O A, (run.mixingPi k ω π').toReal *
          ∫ s, M.stateMarginalDet M.thetaStar π' (h - 1) s *
            M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS ≤
          2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β *
            (k : ℝ) ^ (-(1 / 2 : ℝ))} :=
  (lemma_event run hδ).trans <|
    measureReal_mono (fun _ hω ↦ lemma_acc_on_goodEvent M run hβ hω) (measure_ne_top run.ℙ _)

/-! ### Main Sample-Efficiency Theorem (`Theorem \ref{mainthm}`) -/

omit [MeasurableSingletonClass A] in
private lemma mixingPi_eq_prefixMix {A1 : M.HasLinearApprox ds do_}
    {A2 : M.HasInvertibleEmission A1} {A3 : M.HasRKHSKernel A1}
    (run : M.Algorithm1Run A1 A2 A3 Ω) {k : ℕ} (hk : 0 < k) (ω : Ω) :
    run.mixingPi k ω = prefixMix (fun i ↦ run.pi i ω) k := by
  rw [run.mixingPi_of_pos hk, prefixMix_of_pos _ hk]

/-- Pointwise regret bound on the concentration event `goodEvent run δ`
(`Theorem \ref{mainthm}`, `body.tex:539-550`, `appendix.tex:836-870`). -/
theorem mainthm_on_goodEvent {A1 : M.HasLinearApprox ds do_}
    {A2 : M.HasInvertibleEmission A1} {A3 : M.HasRKHSKernel A1}
    (run : M.Algorithm1Run A1 A2 A3 Ω) {δ : ℝ}
    (hβ : M.betaThreshold A1 A2 A3 run.K δ ≤ run.β)
    {ω : Ω} (hω : ω ∈ goodEvent run δ) (πStar : DetPolicy O A) :
    (1 / (run.K : ℝ)) * ∑ k ∈ Finset.Icc 1 run.K,
        (M.totalRewardValue M.thetaStar πStar - M.totalRewardValue M.thetaStar (run.pi k ω)) ≤
      (4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          Real.log (run.K : ℝ)) / (run.K : ℝ) ^ (1 / 2 : ℝ) +
        (4 * (ds : ℝ) * A2.γ * (M.H : ℝ) ^ 2) / (run.K : ℝ) := by
  have hacc := lemma_acc_on_goodEvent M run hβ hω
  have hK_pos : (0 : ℝ) < (run.K : ℝ) := Nat.cast_pos.mpr run.K_pos
  have hK_ge1 : (1 : ℝ) ≤ (run.K : ℝ) := Nat.one_le_cast.mpr run.K_pos
  have hlogK_nn : 0 ≤ Real.log (run.K : ℝ) := Real.log_nonneg hK_ge1
  have hstep_k : ∀ k ∈ Finset.Icc 1 run.K,
      M.totalRewardValue M.thetaStar πStar - M.totalRewardValue M.thetaStar (run.pi k ω) ≤
        ∑ h ∈ Finset.Icc 1 M.H,
          ∫ s, M.stateMarginalDet M.thetaStar (run.pi k ω) (h - 1) s *
            M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS := fun k hk ↦ by
    have hθstar : M.thetaStar ∈ run.confidenceSet k ω := (hacc k hk).1
    have hθstar' : M.thetaStar ∈ M.confidenceSet A1 A2 A3
        (fun h a a' ↦ empTripleMeasure run.sample k h a a' ω) run.β k := by
      simpa only [run.confidenceSet_def, run.empTripleMeasure_def] using hθstar
    have hopt := (run.optimistic k hk ω ⟨M.thetaStar, hθstar'⟩).2 M.thetaStar hθstar' πStar
    exact (sub_le_sub_right hopt _).trans
      (M.totalRewardValue_sub_le_sum_stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω))
  have hstep_h : ∀ h ∈ Finset.Icc 1 M.H,
      ∑ k ∈ Finset.Icc 1 run.K,
          ∫ s, M.stateMarginalDet M.thetaStar (run.pi k ω) (h - 1) s *
            M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS ≤
        4 * A2.γ * (ds : ℝ) * (M.H : ℝ) +
          4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 *
            Real.log (run.K : ℝ) * (run.K : ℝ) ^ (1 / 2 : ℝ) := fun h hh ↦ by
    obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.mp hh
    have htel := M.lemma_tel_mix A1 M.thetaStar run.K_pos hh1 hhH A2.γ_pos.le
      (fun k ↦ run.pi k ω) (fun k ↦ M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h)
      (fun k _ ↦ M.measurable_stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h)
      (fun k _ s ↦ M.stateError_nonneg ..)
      (fun k _ s ↦ M.lemma_eupperbound A2 (run.theta k ω) M.thetaStar (run.pi k ω) hh1 hhH s)
    have hsup_le : Finset.sup' (Finset.Icc 1 run.K) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, run.K_pos⟩⟩
        (fun k ↦ (k : ℝ) * ∑' π' : DetPolicy O A, (prefixMix (fun i ↦ run.pi i ω) k π').toReal *
          ∫ s, M.stateMarginalDet M.thetaStar π' (h - 1) s *
            M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS) ≤
        2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β *
          (run.K : ℝ) ^ (1 / 2 : ℝ) := by
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
      have hkr_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      rw [← mixingPi_eq_prefixMix M run hk_pos ω]
      have hk_pow : (k : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) = (k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hkr_pos.le (by norm_num)]; norm_num
      have hk_le_K : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (run.K : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hkr_pos.le (Nat.cast_le.mpr hkK) (by norm_num)
      have hcoeff_nn : 0 ≤ 2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M.H))
          (sq_nonneg _)) (sq_nonneg _)) run.β_pos.le
      calc (k : ℝ) * ∑' π' : DetPolicy O A, (run.mixingPi k ω π').toReal *
              ∫ s, M.stateMarginalDet M.thetaStar π' (h - 1) s *
                M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS
          ≤ (k : ℝ) * (2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β *
              (k : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left ((hacc k hk).2 h hh) hkr_pos.le
        _ = 2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β *
              ((k : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = 2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β *
              (k : ℝ) ^ (1 / 2 : ℝ) := by rw [hk_pow]
        _ ≤ 2 * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 * A2.γ ^ 2 * run.β *
              (run.K : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hk_le_K hcoeff_nn
    exact htel.trans <| (add_le_add_right (mul_le_mul_of_nonneg_left hsup_le
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg ds)) hlogK_nn))
      (4 * A2.γ * (ds : ℝ) * (M.H : ℝ))).trans_eq (by ring)
  have hsum : ∑ k ∈ Finset.Icc 1 run.K,
        (M.totalRewardValue M.thetaStar πStar - M.totalRewardValue M.thetaStar (run.pi k ω)) ≤
      4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          Real.log (run.K : ℝ) * (run.K : ℝ) ^ (1 / 2 : ℝ) +
        4 * (ds : ℝ) * A2.γ * (M.H : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 1 run.K,
            (M.totalRewardValue M.thetaStar πStar - M.totalRewardValue M.thetaStar (run.pi k ω))
        ≤ ∑ k ∈ Finset.Icc 1 run.K, ∑ h ∈ Finset.Icc 1 M.H,
            ∫ s, M.stateMarginalDet M.thetaStar (run.pi k ω) (h - 1) s *
              M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS :=
          Finset.sum_le_sum hstep_k
      _ = ∑ h ∈ Finset.Icc 1 M.H, ∑ k ∈ Finset.Icc 1 run.K,
            ∫ s, M.stateMarginalDet M.thetaStar (run.pi k ω) (h - 1) s *
              M.stateError A2 (run.theta k ω) M.thetaStar (run.pi k ω) h s ∂M.μS :=
          Finset.sum_comm
      _ ≤ ∑ _h ∈ Finset.Icc 1 M.H,
            (4 * A2.γ * (ds : ℝ) * (M.H : ℝ) +
              4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 *
                Real.log (run.K : ℝ) * (run.K : ℝ) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum hstep_h
      _ = 4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
            Real.log (run.K : ℝ) * (run.K : ℝ) ^ (1 / 2 : ℝ) +
          4 * (ds : ℝ) * A2.γ * (M.H : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]; ring
  have hK_half : (run.K : ℝ) ^ (1 / 2 : ℝ) / (run.K : ℝ) = 1 / (run.K : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (run.K : ℝ) ^ (1 / 2 : ℝ) * (run.K : ℝ) ^ (1 / 2 : ℝ) = (run.K : ℝ) := by
      rw [← Real.rpow_add hK_pos]; norm_num
    have hne : (run.K : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
    rw [div_eq_div_iff hK_pos.ne' hne, one_mul, hsq]
  calc (1 / (run.K : ℝ)) * ∑ k ∈ Finset.Icc 1 run.K,
          (M.totalRewardValue M.thetaStar πStar - M.totalRewardValue M.thetaStar (run.pi k ω))
      ≤ (1 / (run.K : ℝ)) *
          (4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
              Real.log (run.K : ℝ) * (run.K : ℝ) ^ (1 / 2 : ℝ) +
            4 * (ds : ℝ) * A2.γ * (M.H : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          Real.log (run.K : ℝ)) * ((run.K : ℝ) ^ (1 / 2 : ℝ) / (run.K : ℝ)) +
        (4 * (ds : ℝ) * A2.γ * (M.H : ℝ) ^ 2) / (run.K : ℝ) := by ring
    _ = (4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          Real.log (run.K : ℝ)) / (run.K : ℝ) ^ (1 / 2 : ℝ) +
        (4 * (ds : ℝ) * A2.γ * (M.H : ℝ) ^ 2) / (run.K : ℝ) := by
        rw [hK_half, mul_one_div]

/-- **Main Sample-Efficiency Theorem (`Theorem \ref{mainthm}`, `body.tex:539-550`,
`appendix.tex:836-870`)**:
under Assumptions 1, 2, and 3 (`HasLinearApprox`, `HasInvertibleEmission`, `HasRKHSKernel`), for
any $\delta > 0$, if the confidence level $\beta$ in Algorithm 1 (`Algorithm1Run`) satisfies
`\eqref{beta-cond}` (`betaThreshold ≤ β`), then with probability at least $1 - \delta$, the
average suboptimality of $\{\pi_1, \dots, \pi_K\}$ against every deterministic policy $\pi^*$
satisfies
$$\frac{1}{K} \sum_{k=1}^K \bigl(J(\theta^*, \pi^*) - J(\theta^*, \pi_k)\bigr) \le
\frac{4 d_{\rm s} \gamma^2 \beta H^2 |\mathcal{A}|^2 \log K}{K^{1/2}} +
\frac{4 d_{\rm s} \gamma H^2}{K}.$$ -/
theorem theorem_main {A1 : M.HasLinearApprox ds do_}
    {A2 : M.HasInvertibleEmission A1} {A3 : M.HasRKHSKernel A1}
    (run : M.Algorithm1Run A1 A2 A3 Ω) {δ : ℝ} (hδ : 0 < δ)
    (hβ : M.betaThreshold A1 A2 A3 run.K δ ≤ run.β) :
    1 - δ ≤ run.ℙ.real {ω | ∀ πStar : DetPolicy O A,
      (1 / (run.K : ℝ)) * ∑ k ∈ Finset.Icc 1 run.K,
          (M.totalRewardValue M.thetaStar πStar - M.totalRewardValue M.thetaStar (run.pi k ω)) ≤
        (4 * (ds : ℝ) * A2.γ ^ 2 * run.β * (M.H : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
            Real.log (run.K : ℝ)) / (run.K : ℝ) ^ (1 / 2 : ℝ) +
          (4 * (ds : ℝ) * A2.γ * (M.H : ℝ) ^ 2) / (run.K : ℝ)} :=
  (lemma_event run hδ).trans <|
    measureReal_mono (fun _ hω πStar ↦ mainthm_on_goodEvent M run hβ hω πStar)
      (measure_ne_top run.ℙ _)

end MainResults

end EpisodicPOMDP

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness for `Theorem \ref{mainthm}` -/

/-- Unconditional non-degenerate joint-hypothesis witness: the two-state, two-observation,
two-action, horizon-two POMDP `concretePOMDP` (with non-uniform `3/4, 1/4` transitions and
emissions) jointly satisfies Assumptions 1–3 (`concreteAsmp1`, `concreteAsmp2`, `concreteAsmp3`),
admits a genuine stochastic `Algorithm1Run` with confidence level `β ≥ betaThreshold` at
`δ = 1 / 2` (so `1 - δ = 1 / 2 > 0`), and satisfies the conclusion of `theorem_main`. -/
theorem exists_nonvacuous_mainthm :
    concretePOMDP.emitDensity concretePOMDP.thetaStar 1 true true = 3 / 4 ∧
      concretePOMDP.transDensity concretePOMDP.thetaStar 1 true true true = 3 / 4 ∧
      ∃ (β : ℝ) (hβ_pos : 0 < β) (δ : ℝ),
        0 < δ ∧ δ < 1 ∧
        let run := concreteAlgorithm1RunWithBeta β hβ_pos
        concretePOMDP.betaThreshold concreteAsmp1 concreteAsmp2 concreteAsmp3 run.K δ ≤ run.β ∧
        1 - δ ≤ run.ℙ.real {ω | ∀ πStar : DetPolicy Bool Bool,
          (1 / (run.K : ℝ)) * ∑ k ∈ Finset.Icc 1 run.K,
              (concretePOMDP.totalRewardValue concretePOMDP.thetaStar πStar -
                concretePOMDP.totalRewardValue concretePOMDP.thetaStar (run.pi k ω)) ≤
            (4 * (2 : ℝ) * concreteAsmp2.γ ^ 2 * run.β * (concretePOMDP.H : ℝ) ^ 2 *
                (Fintype.card Bool : ℝ) ^ 2 * Real.log (run.K : ℝ)) /
                (run.K : ℝ) ^ (1 / 2 : ℝ) +
              (4 * (2 : ℝ) * concreteAsmp2.γ * (concretePOMDP.H : ℝ) ^ 2) / (run.K : ℝ)} := by
  let β : ℝ := max 1
    (concretePOMDP.betaThreshold concreteAsmp1 concreteAsmp2 concreteAsmp3 1 (1 / 2))
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨exists_concrete_algorithm1Run.1, exists_concrete_algorithm1Run.2.1,
    β, hβ_pos, 1 / 2, by norm_num, by norm_num, ?_⟩
  dsimp only
  have hβ_cond : concretePOMDP.betaThreshold concreteAsmp1 concreteAsmp2 concreteAsmp3
      (concreteAlgorithm1RunWithBeta β hβ_pos).K (1 / 2) ≤
      (concreteAlgorithm1RunWithBeta β hβ_pos).β := by
    simp only [concreteAlgorithm1RunWithBeta_K, concreteAlgorithm1RunWithBeta_β]
    exact le_max_right _ _
  exact ⟨hβ_cond, concretePOMDP.theorem_main (concreteAlgorithm1RunWithBeta β hβ_pos)
    (by norm_num) hβ_cond⟩

end Papers.arxiv_2204_09787
