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

public import Papers.arxiv_2204_09787.Model
public import Papers.arxiv_2204_09787.Bridge

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Minimax Integral Operators

This module formalizes the two-step observation density, bridge-weighted kernel
$\mathcal{B}^\theta_{h, a}$, and minimax integral operators $\mathbb{F}^\theta_{h, a}$ and
$\mathbb{V}^\theta_{h, a}$ on $\mathcal{O}^3$, together with their $L^\infty \to L^\infty$
sup-norm bound, $L^1 \to L^1$ operator-norm bound, and duality relation from Cai, Yang, and Wang
(`arXiv:2204.09787v1`). See `Papers/arxiv_2204_09787/EstEq.lean` for `esteq-lemma-g`,
`esteq-lemma`, and `vop-lemma`.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.muO3`: product reference measure
  $\mu_{\mathcal{O}}^3$ on $\mathcal{O}^3$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.twoStepObsDensity`: two-step conditional
  observation density $p_\theta(\tilde{o}_h, \tilde{o}_{h+1} \mid s, a)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.bridgeKernelB`:
  the bridge-weighted two-step transition-emission kernel $\mathcal{B}^\theta_{h, a}$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.fOp`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.vOp`: adjoint integral operators
  $\mathbb{F}^\theta_{h, a}$ and $\mathbb{V}^\theta_{h, a}$ on $\mathcal{O}^3$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.fOp_abs_le`: sup-norm bound
  $\|\mathbb{F}^\theta_{h, a}\|_{\infty \to \infty} \le \gamma$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.vOp_l1_norm_le`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.integral_mul_vOp_eq_fOp`:
  $L^1(\mu_{\mathcal{O}}^3)$ operator-norm bound and adjoint duality for
  $\mathbb{V}^\theta_{h, a}$.

## Source correspondence

* `body.tex` §3.2 (, equation `\eqref{fopdef}`).
* `appendix.tex` §C.3 (proof of `esteq-lemma-g`), §E.2 (equation `\eqref{vopdef}`), and §E.3
  (duality `\eqref{22510619}` and $L^1$ bound `\eqref{22510837}`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2204_09787

namespace EpisodicPOMDP

section MinimaxOperators

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ) {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}

/-- Product reference measure $\mu_{\mathcal{O}}^3$ on $\mathcal{O} \times \mathcal{O} \times
\mathcal{O}$. -/
def muO3 : Measure (O × O × O) := M.μO.prod (M.μO.prod M.μO)

lemma muO3_def : M.muO3 = M.μO.prod (M.μO.prod M.μO) := by rfl

scoped instance instSigmaFiniteMuO3 : SigmaFinite M.muO3 := by
  dsimp [muO3]
  infer_instance

/-- Two-step observation density conditioned on $(s, a)$:
$p_\theta(\mathbf{o}_h = \tilde{o}_h, \mathbf{o}_{h+1} = \tilde{o}_{h+1} \mid s_h = s, a_h = a)$. -/
def twoStepObsDensity (θ : Θ) (h : ℕ) (a : A) (s : S) (o₁ o₂ : O) : ℝ :=
  M.emitDensity θ h o₁ s *
    ∫ s', M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s' ∂M.μS

@[simp]
lemma twoStepObsDensity_apply (θ : Θ) (h : ℕ) (a : A) (s : S) (o₁ o₂ : O) :
    M.twoStepObsDensity θ h a s o₁ o₂ =
      M.emitDensity θ h o₁ s *
        ∫ s', M.transDensity θ h s' s a *
          M.emitDensity θ (h + 1) o₂ s' ∂M.μS := by rfl

lemma twoStepObsDensity_nonneg (θ : Θ) (h : ℕ) (a : A) (s : S) (o₁ o₂ : O) :
    0 ≤ M.twoStepObsDensity θ h a s o₁ o₂ :=
  mul_nonneg (M.emit_nonneg θ h o₁ s)
    (integral_nonneg fun s' ↦ mul_nonneg (M.trans_nonneg θ h s' s a)
      (M.emit_nonneg θ (h + 1) o₂ s'))

/-- Kernel $\mathcal{B}^\theta_{h, a}(o_h, \tilde{o}_h, \tilde{o}_{h+1})$ defined in
`b-func-def`. -/
def bridgeKernelB (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) (a : A) (o o₁ o₂ : O) : ℝ :=
  ∫ s, M.twoStepObsDensity θ h a s o₁ o₂ * A2.Z θ h s o ∂M.μS

@[simp]
lemma bridgeKernelB_apply (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) (a : A) (o o₁ o₂ : O) :
    M.bridgeKernelB A2 θ h a o o₁ o₂ =
      ∫ s, M.twoStepObsDensity θ h a s o₁ o₂ * A2.Z θ h s o ∂M.μS := by rfl

/-- Linear operator $\mathbb{F}^\theta_{h, a}$ mapping bounded functions on $\mathcal{O}^3$
by integrating the second and third coordinates against $\mathcal{B}^\theta_{h, a}$. -/
def fOp (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    (f : O × O × O → ℝ) (x : O × O × O) : ℝ :=
  ∫ o₁, ∫ o₂, f (x.1, o₁, o₂) * M.bridgeKernelB A2 θ h a x.2.1 o₁ o₂ ∂M.μO ∂M.μO

@[simp]
lemma fOp_apply (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    (f : O × O × O → ℝ) (x : O × O × O) :
    M.fOp A2 θ h a f x =
      ∫ o₁, ∫ o₂, f (x.1, o₁, o₂) * M.bridgeKernelB A2 θ h a x.2.1 o₁ o₂ ∂M.μO ∂M.μO := by rfl

/-- Formal transpose operator $\mathbb{V}^\theta_{h, a}$ on $L^1(\mathcal{O}^3)$. -/
def vOp (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    (ρ : O × O × O → ℝ) (x : O × O × O) : ℝ :=
  ∫ o_h, ∫ o_next, M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next)
    ∂M.μO ∂M.μO

@[simp]
lemma vOp_apply (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    (ρ : O × O × O → ℝ) (x : O × O × O) :
    M.vOp A2 θ h a ρ x =
      ∫ o_h, ∫ o_next, M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next)
        ∂M.μO ∂M.μO := by rfl

/-- Joint measurability of `twoStepObsDensity θ h a` in `(s, (o₁, o₂))`. -/
lemma measurable_twoStepObsDensity (θ : Θ) (h : ℕ) (a : A) :
    Measurable (fun p : S × O × O ↦ M.twoStepObsDensity θ h a p.1 p.2.1 p.2.2) := by
  have h1 : Measurable (fun p : S × O × O ↦ M.emitDensity θ h p.2.1 p.1) :=
    (M.measurable_emit θ h).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have h2_ker : Measurable (fun q : (S × O) × S ↦
      M.transDensity θ h q.2 q.1.1 a * M.emitDensity θ (h + 1) q.1.2 q.2) :=
    ((M.measurable_trans θ h a).comp
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      ((M.measurable_emit θ (h + 1)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h2_sm : Measurable (fun p : S × O ↦
      ∫ s', M.transDensity θ h s' p.1 a * M.emitDensity θ (h + 1) p.2 s' ∂M.μS) :=
    h2_ker.stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable (fun p : S × O × O ↦
      ∫ s', M.transDensity θ h s' p.1 a * M.emitDensity θ (h + 1) p.2.2 s' ∂M.μS) :=
    h2_sm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact h1.mul h2

/-- Joint measurability of `bridgeKernelB M A2 θ h a` in `(o, (o₁, o₂))`. -/
lemma measurable_bridgeKernelB (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A) :
    Measurable (fun p : O × O × O ↦ M.bridgeKernelB A2 θ h a p.1 p.2.1 p.2.2) := by
  have hk : Measurable (fun q : (O × O × O) × S ↦
      M.twoStepObsDensity θ h a q.2 q.1.2.1 q.1.2.2 * A2.Z θ h q.2 q.1.1) :=
    ((M.measurable_twoStepObsDensity θ h a).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      ((A2.measurable_Z θ h).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  exact hk.stronglyMeasurable.integral_prod_right'.measurable

/-- Tonelli integral of `twoStepObsDensity`:
$\int_{\mathcal{O}^2} p_\theta(\tilde{o}_h, \tilde{o}_{h+1} \mid s, a)\,d\mu_{\mathcal{O}}^2 =
1$. -/
lemma lintegral_twoStepObsDensity (θ : Θ) (h : ℕ) (a : A) (s : S) :
    ∫⁻ p : O × O, ENNReal.ofReal (M.twoStepObsDensity θ h a s p.1 p.2)
      ∂(M.μO.prod M.μO) = 1 := by
  have hm_prod : Measurable (fun p : O × O ↦
      ENNReal.ofReal (M.twoStepObsDensity θ h a s p.1 p.2)) :=
    ((M.measurable_twoStepObsDensity θ h a).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [MeasureTheory.lintegral_prod _ hm_prod.aemeasurable]
  have heq_o : ∀ o₁, ∫⁻ o₂ : O, ENNReal.ofReal (M.twoStepObsDensity θ h a s o₁ o₂) ∂M.μO =
      ENNReal.ofReal (M.emitDensity θ h o₁ s) := fun o₁ ↦ by
    have hpull : (fun o₂ : O ↦ ENNReal.ofReal (M.twoStepObsDensity θ h a s o₁ o₂)) =
        fun o₂ : O ↦ ENNReal.ofReal (M.emitDensity θ h o₁ s) *
          ENNReal.ofReal (∫ s', M.transDensity θ h s' s a *
            M.emitDensity θ (h + 1) o₂ s' ∂M.μS) :=
      funext fun o₂ ↦ ENNReal.ofReal_mul (M.emit_nonneg θ h o₁ s)
    have hme2 : Measurable (fun q : O × S ↦
        M.transDensity θ h q.2 s a * M.emitDensity θ (h + 1) q.1 q.2) :=
      ((M.measurable_trans θ h a).comp (measurable_snd.prodMk measurable_const)).mul
        ((M.measurable_emit θ (h + 1)).comp (measurable_fst.prodMk measurable_snd))
    have hme2_int : Measurable (fun o₂ : O ↦ ENNReal.ofReal (∫ s',
        M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s' ∂M.μS)) :=
      hme2.stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
    rw [hpull, lintegral_const_mul _ hme2_int]
    have hm_nn : Measurable (fun q : O × S ↦
        ENNReal.ofReal (M.transDensity θ h q.2 s a * M.emitDensity θ (h + 1) q.1 q.2)) :=
      hme2.ennreal_ofReal
    have h_tonelli : ∫⁻ o₂ : O, ∫⁻ s' : S,
        ENNReal.ofReal (M.transDensity θ h s' s a *
          M.emitDensity θ (h + 1) o₂ s') ∂M.μS ∂M.μO = 1 := by
      rw [← MeasureTheory.lintegral_prod _ hm_nn.aemeasurable,
        MeasureTheory.lintegral_prod_symm _ hm_nn.aemeasurable]
      have hs' : ∀ s' : S, ∫⁻ o₂ : O,
          ENNReal.ofReal (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') ∂M.μO =
          ENNReal.ofReal (M.transDensity θ h s' s a) := fun s' ↦ by
        have hpull2 : (fun o₂ : O ↦ ENNReal.ofReal (M.transDensity θ h s' s a *
            M.emitDensity θ (h + 1) o₂ s')) = fun o₂ ↦
            ENNReal.ofReal (M.transDensity θ h s' s a) *
              ENNReal.ofReal (M.emitDensity θ (h + 1) o₂ s') :=
          funext fun o₂ ↦ ENNReal.ofReal_mul (M.trans_nonneg θ h s' s a)
        have hme_o2 : Measurable (fun o₂ ↦ ENNReal.ofReal (M.emitDensity θ (h + 1) o₂ s')) :=
          ((M.measurable_emit θ (h + 1)).comp
            (measurable_id.prodMk measurable_const)).ennreal_ofReal
        rw [hpull2, lintegral_const_mul _ hme_o2]
        have he1 : ∫⁻ o₂, ENNReal.ofReal (M.emitDensity θ (h + 1) o₂ s') ∂M.μO = 1 := by
          have hint : Integrable (fun o₂ ↦ M.emitDensity θ (h + 1) o₂ s') M.μO :=
            integrable_of_integral_eq_one (M.emit_integral θ (h + 1) s')
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun o₂ ↦ M.emit_nonneg θ (h + 1) o₂ s'),
            M.emit_integral, ENNReal.ofReal_one]
        rw [he1, mul_one]
      simp_rw [hs']
      have hint_t : Integrable (fun s' ↦ M.transDensity θ h s' s a) M.μS :=
        integrable_of_integral_eq_one (M.trans_integral θ h s a)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_of_all _ fun s' ↦ M.trans_nonneg θ h s' s a), M.trans_integral, ENNReal.ofReal_one]
    have h_ae_lt : ∀ᵐ o₂ ∂M.μO, ∫⁻ s' : S,
        ENNReal.ofReal (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') ∂M.μS < ∞ := by
      refine ae_lt_top (hme2.ennreal_ofReal.lintegral_prod_right') ?_
      rw [h_tonelli]
      exact ENNReal.one_ne_top
    have h_ae_eq : (fun o₂ ↦ ENNReal.ofReal (∫ s',
        M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s' ∂M.μS)) =ᵐ[M.μO]
        fun o₂ ↦ ∫⁻ s' : S,
          ENNReal.ofReal (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') ∂M.μS := by
      filter_upwards [h_ae_lt] with o₂ ho₂
      have hint_s : Integrable (fun s' ↦ M.transDensity θ h s' s a *
          M.emitDensity θ (h + 1) o₂ s') M.μS := by
        refine ⟨(hme2.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
        simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg
          (mul_nonneg (M.trans_nonneg θ h _ s a) (M.emit_nonneg θ (h + 1) o₂ _))] using ho₂
      exact ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun s' ↦
        mul_nonneg (M.trans_nonneg θ h s' s a) (M.emit_nonneg θ (h + 1) o₂ s'))
    rw [lintegral_congr_ae h_ae_eq, h_tonelli, mul_one]
  simp_rw [heq_o]
  have hint_o1 : Integrable (fun o₁ ↦ M.emitDensity θ h o₁ s) M.μO :=
    integrable_of_integral_eq_one (M.emit_integral θ h s)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_o1
    (ae_of_all _ fun o₁ ↦ M.emit_nonneg θ h o₁ s), M.emit_integral θ h s, ENNReal.ofReal_one]

/-- Tonelli upper bound on the `lintegral` of `|bridgeKernelB M A2 θ h a o|`. -/
private lemma lintegral_abs_bridgeKernelB_le (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) (a : A) (o : O) :
    ∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ h a o p.1 p.2|
      ∂(M.μO.prod M.μO) ≤ ENNReal.ofReal A2.γ := by
  have hm_k : Measurable (fun q : (O × O) × S ↦
      M.twoStepObsDensity θ h a q.2 q.1.1 q.1.2 * |A2.Z θ h q.2 o|) :=
    ((M.measurable_twoStepObsDensity θ h a).comp (measurable_snd.prodMk measurable_fst)).mul
      (continuous_abs.measurable.comp ((A2.measurable_Z θ h).comp
        (measurable_snd.prodMk measurable_const)))
  have hton_bound : ∫⁻ q : (O × O) × S,
      ENNReal.ofReal (M.twoStepObsDensity θ h a q.2 q.1.1 q.1.2 * |A2.Z θ h q.2 o|)
      ∂((M.μO.prod M.μO).prod M.μS) ≤ ENNReal.ofReal A2.γ := by
    rw [MeasureTheory.lintegral_prod_symm _ hm_k.ennreal_ofReal.aemeasurable]
    have hs_eval : ∀ s : S, ∫⁻ p : O × O,
        ENNReal.ofReal (M.twoStepObsDensity θ h a s p.1 p.2 * |A2.Z θ h s o|) ∂(M.μO.prod M.μO) =
        ENNReal.ofReal |A2.Z θ h s o| := fun s ↦ by
      have hpull : (fun p : O × O ↦
          ENNReal.ofReal (M.twoStepObsDensity θ h a s p.1 p.2 * |A2.Z θ h s o|)) =
          fun p ↦ ENNReal.ofReal (M.twoStepObsDensity θ h a s p.1 p.2) *
            ENNReal.ofReal |A2.Z θ h s o| := funext fun p ↦
        ENNReal.ofReal_mul (M.twoStepObsDensity_nonneg θ h a s p.1 p.2)
      have hm_d : Measurable (fun p : O × O ↦
          ENNReal.ofReal (M.twoStepObsDensity θ h a s p.1 p.2)) :=
        ((M.measurable_twoStepObsDensity θ h a).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [hpull, lintegral_mul_const _ hm_d, M.lintegral_twoStepObsDensity θ h a s, one_mul]
    simp_rw [hs_eval]
    have hint_Z : Integrable (fun s ↦ |A2.Z θ h s o|) M.μS := (A2.integrable_Z_left θ h o).abs
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Z (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (A2.l1_Z_le θ h o)
  calc ∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ h a o p.1 p.2| ∂(M.μO.prod M.μO)
      ≤ ∫⁻ p : O × O, ENNReal.ofReal
          (∫ s, M.twoStepObsDensity θ h a s p.1 p.2 * |A2.Z θ h s o| ∂M.μS)
          ∂(M.μO.prod M.μO) := by
        refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
        rw [bridgeKernelB_apply]
        refine (abs_integral_le_integral_abs).trans ?_
        refine le_of_eq (integral_congr_ae (ae_of_all _ fun s ↦ ?_))
        dsimp only
        rw [abs_mul, abs_of_nonneg (M.twoStepObsDensity_nonneg θ h a s p.1 p.2)]
    _ ≤ ∫⁻ p : O × O, ∫⁻ s : S,
          ENNReal.ofReal (M.twoStepObsDensity θ h a s p.1 p.2 * |A2.Z θ h s o|) ∂M.μS
          ∂(M.μO.prod M.μO) := by
        refine lintegral_mono fun p ↦ ?_
        by_cases hint_p : Integrable
            (fun s ↦ M.twoStepObsDensity θ h a s p.1 p.2 * |A2.Z θ h s o|) M.μS
        · rw [ofReal_integral_eq_lintegral_ofReal hint_p (ae_of_all _ fun s ↦
            mul_nonneg (M.twoStepObsDensity_nonneg θ h a s p.1 p.2) (abs_nonneg _))]
        · rw [integral_undef hint_p, ENNReal.ofReal_zero]
          exact zero_le
    _ = ∫⁻ q : (O × O) × S,
          ENNReal.ofReal (M.twoStepObsDensity θ h a q.2 q.1.1 q.1.2 * |A2.Z θ h q.2 o|)
          ∂((M.μO.prod M.μO).prod M.μS) :=
        (MeasureTheory.lintegral_prod _ hm_k.ennreal_ofReal.aemeasurable).symm
    _ ≤ ENNReal.ofReal A2.γ := hton_bound

/-- $L^1(\mu_{\mathcal{O}}^2)$ bound on `bridgeKernelB M A2 θ h a o` via Tonelli:
$\int_{\mathcal{O}^2} |\mathcal{B}^\theta_{h, a}(o, o_1, o_2)|\,d\mu_{\mathcal{O}}^2 \le
\gamma$. -/
theorem l1_bridgeKernelB_le (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) (a : A) (o : O) :
    ∫ p : O × O, |M.bridgeKernelB A2 θ h a o p.1 p.2| ∂(M.μO.prod M.μO) ≤ A2.γ := by
  have hm_b : Measurable (fun p : O × O ↦ M.bridgeKernelB A2 θ h a o p.1 p.2) :=
    (M.measurable_bridgeKernelB A2 θ h a).comp (measurable_const.prodMk measurable_id)
  have hlint_b := M.lintegral_abs_bridgeKernelB_le A2 θ h a o
  have hint_b : Integrable (fun p : O × O ↦ |M.bridgeKernelB A2 θ h a o p.1 p.2|)
      (M.μO.prod M.μO) := by
    refine ⟨(continuous_abs.measurable.comp hm_b).aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ h a o p.1 p.2|
        ∂(M.μO.prod M.μO) < ∞ := lt_of_le_of_lt hlint_b ENNReal.ofReal_lt_top
    simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs, abs_abs] using hlt
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint_b (ae_of_all _ fun _ ↦ abs_nonneg _)
  rw [← h_ofReal] at hlint_b
  exact ENNReal.ofReal_le_ofReal_iff (A2.γ_pos.le) |>.mp hlint_b

/-- Integrability of `bridgeKernelB M A2 θ h a o` on `(O × O, μO × μO)`. -/
lemma integrable_bridgeKernelB (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) (a : A) (o : O) :
    Integrable (fun p : O × O ↦ M.bridgeKernelB A2 θ h a o p.1 p.2) (M.μO.prod M.μO) := by
  have hm_b : Measurable (fun p : O × O ↦ M.bridgeKernelB A2 θ h a o p.1 p.2) :=
    (M.measurable_bridgeKernelB A2 θ h a).comp (measurable_const.prodMk measurable_id)
  refine ⟨hm_b.aestronglyMeasurable, ?_⟩
  have hlt : ∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ h a o p.1 p.2|
      ∂(M.μO.prod M.μO) < ∞ :=
    lt_of_le_of_lt (M.lintegral_abs_bridgeKernelB_le A2 θ h a o) ENNReal.ofReal_lt_top
  simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using hlt

/-- Sup-norm bound $\|\mathbb{F}^\theta_{h, a}\|_{\infty \to \infty} \le \gamma$ (`esteq-lemma`,
`esteq-lemma-g`). -/
theorem fOp_abs_le (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {f : O × O × O → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B)
    (x : O × O × O) :
    |M.fOp A2 θ h a f x| ≤ A2.γ * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf_bdd x)
  have hb_int := M.integrable_bridgeKernelB A2 θ h a x.2.1
  have hm_prod : Measurable (fun p : O × O ↦
      f (x.1, p.1, p.2) * M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2) :=
    (hf_meas.comp (measurable_const.prodMk measurable_id)).mul
      ((M.measurable_bridgeKernelB A2 θ h a).comp (measurable_const.prodMk measurable_id))
  have hint_prod : Integrable (fun p : O × O ↦
      f (x.1, p.1, p.2) * M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2) (M.μO.prod M.μO) := by
    refine (hb_int.norm.const_mul B).mono' hm_prod.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _)
  rw [fOp_apply, ← integral_prod _ hint_prod]
  refine (abs_integral_le_integral_abs).trans ?_
  have hint_abs : Integrable (fun p : O × O ↦
      B * |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2|) (M.μO.prod M.μO) :=
    hb_int.abs.const_mul B
  calc ∫ p : O × O, |f (x.1, p.1, p.2) * M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2|
        ∂(M.μO.prod M.μO)
      ≤ ∫ p : O × O, B * |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2| ∂(M.μO.prod M.μO) := by
        refine integral_mono hint_prod.abs hint_abs fun p ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _)
    _ = B * ∫ p : O × O, |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2| ∂(M.μO.prod M.μO) :=
        integral_const_mul _ _
    _ ≤ B * A2.γ := mul_le_mul_of_nonneg_left (M.l1_bridgeKernelB_le A2 θ h a x.2.1) hB
    _ = A2.γ * B := mul_comm _ _

/-- $L^1(\mu_{\mathcal{O}}^3)$ operator-norm bound
$\|\mathbb{V}^\theta_{h, a}\rho\|_1 \le \gamma \|\rho\|_1$ (`vop-lemma`). -/
theorem vOp_l1_norm_le (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {ρ : O × O × O → ℝ} (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ M.muO3) :
    Integrable (M.vOp A2 θ h a ρ) M.muO3 ∧
      ∫ x, |M.vOp A2 θ h a ρ x| ∂M.muO3 ≤ A2.γ * ∫ x, |ρ x| ∂M.muO3 := by
  have hmeas_v : Measurable (M.vOp A2 θ h a ρ) := by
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
    exact h2.stronglyMeasurable.integral_prod_right'.measurable
  have hm_prod : Measurable (fun q : (O × O × O) × (O × O) ↦
      M.bridgeKernelB A2 θ h a q.2.1 q.1.2.1 q.1.2.2 * ρ (q.1.1, q.2.1, q.2.2)) :=
    ((M.measurable_bridgeKernelB A2 θ h a).comp
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))).mul
      (hρ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hm_abs : Measurable (fun q : (O × O × O) × (O × O) ↦
      ENNReal.ofReal
        |M.bridgeKernelB A2 θ h a q.2.1 q.1.2.1 q.1.2.2 * ρ (q.1.1, q.2.1, q.2.2)|) :=
    (continuous_abs.measurable.comp hm_prod).ennreal_ofReal
  have hm_abs_e : Measurable (fun r : (O × O × O) × (O × O) ↦
      ENNReal.ofReal
        |M.bridgeKernelB A2 θ h a r.1.2.1 r.2.1 r.2.2 * ρ (r.1.1, r.1.2.1, r.1.2.2)|) := by
    refine (continuous_abs.measurable.comp ?_).ennreal_ofReal
    exact ((M.measurable_bridgeKernelB A2 θ h a).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).mul
      (hρ_meas.comp measurable_fst)
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc :
        (O × (O × O)) × (O × O) ≃ᵐ O × ((O × O) × (O × O)))
      (M.muO3.prod (M.μO.prod M.μO))
      (M.μO.prod ((M.μO.prod M.μO).prod (M.μO.prod M.μO))) :=
    MeasureTheory.measurePreserving_prodAssoc M.μO (M.μO.prod M.μO) (M.μO.prod M.μO)
  have h2 : MeasurePreserving (Prod.map id Prod.swap)
      (M.μO.prod ((M.μO.prod M.μO).prod (M.μO.prod M.μO)))
      (M.μO.prod ((M.μO.prod M.μO).prod (M.μO.prod M.μO))) :=
    (MeasurePreserving.id M.μO).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc :
        (O × (O × O)) × (O × O) ≃ᵐ O × ((O × O) × (O × O))).symm
      (M.μO.prod ((M.μO.prod M.μO).prod (M.μO.prod M.μO)))
      (M.muO3.prod (M.μO.prod M.μO)) := h1.symm
  have hmp_prod : MeasurePreserving
      (fun q : (O × O × O) × (O × O) ↦ ((q.1.1, q.2.1, q.2.2), (q.1.2.1, q.1.2.2)))
      (M.muO3.prod (M.μO.prod M.μO)) (M.muO3.prod (M.μO.prod M.μO)) :=
    (h3.comp h2).comp h1
  have hton_bound : ∫⁻ q : (O × O × O) × (O × O),
      ENNReal.ofReal
        |M.bridgeKernelB A2 θ h a q.2.1 q.1.2.1 q.1.2.2 * ρ (q.1.1, q.2.1, q.2.2)|
      ∂(M.muO3.prod (M.μO.prod M.μO)) ≤ ENNReal.ofReal (A2.γ * ∫ x, |ρ x| ∂M.muO3) := by
    calc ∫⁻ q : (O × O × O) × (O × O),
          ENNReal.ofReal
            |M.bridgeKernelB A2 θ h a q.2.1 q.1.2.1 q.1.2.2 * ρ (q.1.1, q.2.1, q.2.2)|
          ∂(M.muO3.prod (M.μO.prod M.μO))
        = ∫⁻ r : (O × O × O) × (O × O),
            ENNReal.ofReal
              |M.bridgeKernelB A2 θ h a r.1.2.1 r.2.1 r.2.2 * ρ (r.1.1, r.1.2.1, r.1.2.2)|
            ∂(M.muO3.prod (M.μO.prod M.μO)) := by
          simpa only [Function.comp_def] using hmp_prod.lintegral_comp hm_abs_e
      _ = ∫⁻ x : O × O × O, ∫⁻ p : O × O,
            ENNReal.ofReal |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2 * ρ x|
            ∂(M.μO.prod M.μO) ∂M.muO3 :=
          MeasureTheory.lintegral_prod _ hm_abs_e.aemeasurable
      _ ≤ ∫⁻ x : O × O × O, ENNReal.ofReal (A2.γ * |ρ x|) ∂M.muO3 := by
          refine lintegral_mono fun x ↦ ?_
          have hpull : (fun p : O × O ↦
              ENNReal.ofReal |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2 * ρ x|) =
              fun p ↦ ENNReal.ofReal |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2| *
                ENNReal.ofReal |ρ x| := funext fun p ↦ by
            rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
          have hm_b : Measurable (fun p : O × O ↦
              ENNReal.ofReal |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2|) :=
            (continuous_abs.measurable.comp
              ((M.measurable_bridgeKernelB A2 θ h a).comp
                (measurable_const.prodMk measurable_id))).ennreal_ofReal
          rw [hpull, lintegral_mul_const _ hm_b, ENNReal.ofReal_mul A2.γ_pos.le]
          exact mul_le_mul_of_nonneg_right (M.lintegral_abs_bridgeKernelB_le A2 θ h a x.2.1)
            zero_le
      _ = ENNReal.ofReal (A2.γ * ∫ x, |ρ x| ∂M.muO3) := by
          have hint_abs : Integrable (fun x ↦ A2.γ * |ρ x|) M.muO3 :=
            hρ_int.abs.const_mul A2.γ
          rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
            (ae_of_all _ fun _ ↦ mul_nonneg A2.γ_pos.le (abs_nonneg _)),
            integral_const_mul]
  have h_inner_lint : ∫⁻ x : O × O × O, ∫⁻ p : O × O,
      ENNReal.ofReal |M.bridgeKernelB A2 θ h a p.1 x.2.1 x.2.2 * ρ (x.1, p.1, p.2)|
      ∂(M.μO.prod M.μO) ∂M.muO3 ≤ ENNReal.ofReal (A2.γ * ∫ x, |ρ x| ∂M.muO3) := by
    rw [← MeasureTheory.lintegral_prod _ hm_abs.aemeasurable]
    exact hton_bound
  have h_outer_lint : ∫⁻ x : O × O × O, ENNReal.ofReal |M.vOp A2 θ h a ρ x| ∂M.muO3 ≤
      ENNReal.ofReal (A2.γ * ∫ x, |ρ x| ∂M.muO3) := by
    refine le_trans (lintegral_mono fun x ↦ ?_) h_inner_lint
    have hm_x : Measurable (fun p : O × O ↦
        ENNReal.ofReal |M.bridgeKernelB A2 θ h a p.1 x.2.1 x.2.2 * ρ (x.1, p.1, p.2)|) :=
      hm_abs.comp (measurable_const.prodMk measurable_id)
    rw [MeasureTheory.lintegral_prod _ hm_x.aemeasurable]
    by_cases h1 : Integrable (fun o_h ↦ ∫ o_next,
        M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next) ∂M.μO) M.μO
    · have h_step1 : ENNReal.ofReal |M.vOp A2 θ h a ρ x| ≤ ∫⁻ o_h : O, ENNReal.ofReal |∫ o_next,
          M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next) ∂M.μO| ∂M.μO := by
        calc ENNReal.ofReal |M.vOp A2 θ h a ρ x|
            ≤ ENNReal.ofReal (∫ o_h, |∫ o_next,
                M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next) ∂M.μO|
                ∂M.μO) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [vOp_apply]
              exact abs_integral_le_integral_abs
          _ = ∫⁻ o_h : O, ENNReal.ofReal |∫ o_next,
                M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next) ∂M.μO|
                ∂M.μO :=
              ofReal_integral_eq_lintegral_ofReal h1.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      refine h_step1.trans (lintegral_mono fun o_h ↦ ?_)
      by_cases h2 : Integrable (fun o_next ↦
          M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next)) M.μO
      · calc ENNReal.ofReal |∫ o_next,
              M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next) ∂M.μO|
            ≤ ENNReal.ofReal (∫ o_next,
                |M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next)| ∂M.μO) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ o_next : O, ENNReal.ofReal
                |M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next)| ∂M.μO :=
              ofReal_integral_eq_lintegral_ofReal h2.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      · rw [integral_undef h2, abs_zero, ENNReal.ofReal_zero]
        exact zero_le
    · rw [vOp_apply, integral_undef h1, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hint_v : Integrable (M.vOp A2 θ h a ρ) M.muO3 := by
    refine ⟨hmeas_v.aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ x : O × O × O, ENNReal.ofReal |M.vOp A2 θ h a ρ x| ∂M.muO3 < ∞ :=
      lt_of_le_of_lt h_outer_lint ENNReal.ofReal_lt_top
    simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using hlt
  refine ⟨hint_v, ?_⟩
  have h_ofReal :=
    ofReal_integral_eq_lintegral_ofReal hint_v.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  rw [← h_ofReal] at h_outer_lint
  exact ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg A2.γ_pos.le (integral_nonneg fun _ ↦ abs_nonneg _)) |>.mp h_outer_lint

/-- Duality between $\mathbb{V}^\theta_{h, a}$ and $\mathbb{F}^\theta_{h, a}$ (`vop-lemma`,
eq. `22510619`). -/
theorem integral_mul_vOp_eq_fOp (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {f ρ : O × O × O → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B)
    (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ M.muO3) :
    ∫ x, f x * M.vOp A2 θ h a ρ x ∂M.muO3 = ∫ x, M.fOp A2 θ h a f x * ρ x ∂M.muO3 := by
  have hm_prod : Measurable (fun q : (O × O × O) × (O × O) ↦
      f q.1 * (M.bridgeKernelB A2 θ h a q.2.1 q.1.2.1 q.1.2.2 * ρ (q.1.1, q.2.1, q.2.2))) :=
    (hf_meas.comp measurable_fst).mul
      (((M.measurable_bridgeKernelB A2 θ h a).comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))).mul
        (hρ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hm_prod_e : Measurable (fun r : (O × O × O) × (O × O) ↦
      f (r.1.1, r.2.1, r.2.2) *
        (M.bridgeKernelB A2 θ h a r.1.2.1 r.2.1 r.2.2 * ρ r.1)) :=
    (hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (((M.measurable_bridgeKernelB A2 θ h a).comp
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).mul
        (hρ_meas.comp measurable_fst))
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc :
        (O × (O × O)) × (O × O) ≃ᵐ O × ((O × O) × (O × O)))
      (M.muO3.prod (M.μO.prod M.μO))
      (M.μO.prod ((M.μO.prod M.μO).prod (M.μO.prod M.μO))) :=
    MeasureTheory.measurePreserving_prodAssoc M.μO (M.μO.prod M.μO) (M.μO.prod M.μO)
  have h2 : MeasurePreserving (Prod.map id Prod.swap)
      (M.μO.prod ((M.μO.prod M.μO).prod (M.μO.prod M.μO)))
      (M.μO.prod ((M.μO.prod M.μO).prod (M.μO.prod M.μO))) :=
    (MeasurePreserving.id M.μO).prod Measure.measurePreserving_swap
  let e : ((O × O × O) × (O × O)) ≃ᵐ ((O × O × O) × (O × O)) :=
    { toFun := fun q ↦ ((q.1.1, q.2.1, q.2.2), (q.1.2.1, q.1.2.2))
      invFun := fun r ↦ ((r.1.1, r.2.1, r.2.2), (r.1.2.1, r.1.2.2))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst) }
  have hmp_prod : MeasurePreserving e
      (M.muO3.prod (M.μO.prod M.μO)) (M.muO3.prod (M.μO.prod M.μO)) :=
    (h1.symm.comp h2).comp h1
  by_cases hO : IsEmpty O
  · have : IsEmpty (O × O × O) := inferInstance
    simp [integral_of_isEmpty]
  · obtain ⟨o₀⟩ := not_isEmpty_iff.mp hO
    have hB : 0 ≤ B := (abs_nonneg _).trans (hf_bdd (o₀, o₀, o₀))
    have hint_r : Integrable (fun r : (O × O × O) × (O × O) ↦
        f (r.1.1, r.2.1, r.2.2) * (M.bridgeKernelB A2 θ h a r.1.2.1 r.2.1 r.2.2 * ρ r.1))
        (M.muO3.prod (M.μO.prod M.μO)) := by
      refine ⟨hm_prod_e.aestronglyMeasurable, ?_⟩
      have hlt : ∫⁻ r : (O × O × O) × (O × O),
          ENNReal.ofReal |f (r.1.1, r.2.1, r.2.2) *
            (M.bridgeKernelB A2 θ h a r.1.2.1 r.2.1 r.2.2 * ρ r.1)|
          ∂(M.muO3.prod (M.μO.prod M.μO)) ≤
          ENNReal.ofReal (B * A2.γ * ∫ x, |ρ x| ∂M.muO3) := by
        have hm_abs : Measurable (fun r : (O × O × O) × (O × O) ↦
            ENNReal.ofReal |f (r.1.1, r.2.1, r.2.2) *
              (M.bridgeKernelB A2 θ h a r.1.2.1 r.2.1 r.2.2 * ρ r.1)|) :=
          (continuous_abs.measurable.comp hm_prod_e).ennreal_ofReal
        rw [MeasureTheory.lintegral_prod _ hm_abs.aemeasurable]
        calc ∫⁻ x : O × O × O, ∫⁻ p : O × O, ENNReal.ofReal |f (x.1, p.1, p.2) *
                (M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2 * ρ x)| ∂(M.μO.prod M.μO) ∂M.muO3
            ≤ ∫⁻ x : O × O × O, ∫⁻ p : O × O, ENNReal.ofReal
                (B * (|M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2| * |ρ x|))
                ∂(M.μO.prod M.μO) ∂M.muO3 := by
              refine lintegral_mono fun x ↦ lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right (hf_bdd _)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ ∫⁻ x : O × O × O, ENNReal.ofReal (B * A2.γ * |ρ x|) ∂M.muO3 := by
              refine lintegral_mono fun x ↦ ?_
              have hpull : (fun p : O × O ↦
                  ENNReal.ofReal (B * (|M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2| * |ρ x|))) =
                  fun p ↦ ENNReal.ofReal |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2| *
                    ENNReal.ofReal (B * |ρ x|) := funext fun p ↦ by
                rw [show B * (|M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2| * |ρ x|) =
                    |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2| * (B * |ρ x|) by ring,
                  ENNReal.ofReal_mul (abs_nonneg _)]
              have hm_b : Measurable (fun p : O × O ↦
                  ENNReal.ofReal |M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2|) :=
                (continuous_abs.measurable.comp ((M.measurable_bridgeKernelB A2 θ h a).comp
                  (measurable_const.prodMk measurable_id))).ennreal_ofReal
              rw [hpull, lintegral_mul_const _ hm_b,
                show B * A2.γ * |ρ x| = A2.γ * (B * |ρ x|) by ring,
                ENNReal.ofReal_mul A2.γ_pos.le]
              exact mul_le_mul_of_nonneg_right (M.lintegral_abs_bridgeKernelB_le A2 θ h a x.2.1)
                zero_le
          _ = ENNReal.ofReal (B * A2.γ * ∫ x, |ρ x| ∂M.muO3) := by
              have hint_abs : Integrable (fun x ↦ B * A2.γ * |ρ x|) M.muO3 :=
                hρ_int.abs.const_mul (B * A2.γ)
              rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
                (ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg hB A2.γ_pos.le) (abs_nonneg _)),
                integral_const_mul]
      have hlt_top := lt_of_le_of_lt hlt ENNReal.ofReal_lt_top
      simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using hlt_top
    have hint_q : Integrable (fun q : (O × O × O) × (O × O) ↦
        f q.1 * (M.bridgeKernelB A2 θ h a q.2.1 q.1.2.1 q.1.2.2 * ρ (q.1.1, q.2.1, q.2.2)))
        (M.muO3.prod (M.μO.prod M.μO)) := by
      have hc := (hmp_prod.integrable_comp_emb e.measurableEmbedding).mpr hint_r
      refine hc.congr (ae_of_all _ fun q ↦ ?_)
      simp [e]
    have hLHS : ∫ x, f x * M.vOp A2 θ h a ρ x ∂M.muO3 =
        ∫ q : (O × O × O) × (O × O),
          f q.1 * (M.bridgeKernelB A2 θ h a q.2.1 q.1.2.1 q.1.2.2 * ρ (q.1.1, q.2.1, q.2.2))
          ∂(M.muO3.prod (M.μO.prod M.μO)) := by
      rw [integral_prod _ hint_q]
      refine integral_congr_ae ?_
      filter_upwards [hint_q.prod_right_ae] with x hx
      by_cases hfx : f x = 0
      · simp [hfx]
      · have hx' : Integrable (fun p : O × O ↦
            M.bridgeKernelB A2 θ h a p.1 x.2.1 x.2.2 * ρ (x.1, p.1, p.2)) (M.μO.prod M.μO) := by
          have hmul := hx.const_mul (f x)⁻¹
          refine hmul.congr (ae_of_all _ fun p ↦ ?_)
          dsimp only
          field_simp [hfx]
        rw [vOp_apply, ← integral_prod _ hx', ← integral_const_mul]
    have hRHS : ∫ x, M.fOp A2 θ h a f x * ρ x ∂M.muO3 =
        ∫ r : (O × O × O) × (O × O),
          f (r.1.1, r.2.1, r.2.2) * (M.bridgeKernelB A2 θ h a r.1.2.1 r.2.1 r.2.2 * ρ r.1)
          ∂(M.muO3.prod (M.μO.prod M.μO)) := by
      rw [integral_prod _ hint_r]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hx_int := M.integrable_bridgeKernelB A2 θ h a x.2.1
      have hfp : Integrable (fun p : O × O ↦
          f (x.1, p.1, p.2) * M.bridgeKernelB A2 θ h a x.2.1 p.1 p.2) (M.μO.prod M.μO) := by
        refine (hx_int.norm.const_mul B).mono' ?_ (ae_of_all _ fun p ↦ ?_)
        · exact ((hf_meas.comp (measurable_const.prodMk measurable_id)).mul
            ((M.measurable_bridgeKernelB A2 θ h a).comp
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _)
      dsimp only
      rw [fOp_apply, ← integral_prod _ hfp, ← integral_mul_const]
      congr 1; ext p; ring
    rw [hLHS, hRHS, ← hmp_prod.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp [e]

end MinimaxOperators

end EpisodicPOMDP

end Papers.arxiv_2204_09787
