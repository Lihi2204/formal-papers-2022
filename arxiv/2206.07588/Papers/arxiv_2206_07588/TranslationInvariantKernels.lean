module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Measures
public import Mathlib.Topology.CompactOpen

import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Translation-Invariant Characteristic Function Kernels (Example 5.2)

This module formalizes Example 5.2 of Ziegel, Ginsbourger, and Dümbgen
(arXiv:2206.07588v1):

- **Disproof of closedness in $L^2(\lambda)$**: `not_isClosed_characteristicFunctionSet`, showing
  that for every $d \ge 1$ and every full-support probability measure $\lambda$ on $\mathbb{R}^d$,
  the set $\mathcal{F}_d \subseteq L^2(\lambda; \mathbb{C})$ of characteristic functions is not
  closed in $L^2(\lambda; \mathbb{C})$.
- **Concrete compact-convergence space and Lévy homeomorphism**: `CharacteristicFunctionSpace`
  (endowed with `ContinuousMap.compactOpen`) and `characteristicFunctionSpaceHomeomorph`, proving
  $\mathcal{M}_1(\mathbb{R}^d) \simeqₜ \mathcal{F}_d$.
- **Amended Example 5.2**: `translationInvariantKernel_isIntegrallyStrictlyPosDef`, proving
  that $k(\hat{\mu}, \hat{\nu}) = \varphi(\|\hat{\mu} - \hat{\nu}\|_{L^2(\lambda)}^2)$ is
  integrally strictly positive definite with respect to $\mathcal{M}(\mathcal{F}_d)$ for every
  full-support probability measure $\lambda$ on $\mathbb{R}^d$ and $\varphi \in \Phi_\infty^+$.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2206_07588

section TranslationInvariantExamples

/-- The set $\mathcal{F}_d \subseteq L^2(\lambda; \mathbb{C})$ of characteristic functions of
probability measures on $\mathbb{R}^d$ (Bochner spectral representations of normalized continuous
translation-invariant positive definite kernels). -/
@[expose, nolint defsWithUnderscore]
noncomputable def CharacteristicFunctionSet {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam] :
    Set (Lp ℂ 2 lam) :=
  Set.range (fourierL2Embed lam)

/-- **Disproof of Example 5.2 closedness claim**: For every $d \ge 1$ and every full-support
probability measure $\lambda$ on $\mathbb{R}^d$ (including smooth-density measures such as
non-degenerate Gaussians as well as purely atomic full-support measures), the set $\mathcal{F}_d$
of characteristic functions is **not** closed in $L^2(\lambda; \mathbb{C})$. -/
theorem not_isClosed_characteristicFunctionSet {d : ℕ} [NeZero d]
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam]
    [lam.IsOpenPosMeasure] :
    ¬ IsClosed (CharacteristicFunctionSet lam) := by
  intro hclosed
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have hmap_prob (n : ℕ) :
      IsProbabilityMeasure
        ((ProbabilityTheory.gaussianReal 0 (n + 1 : ℝ≥0)).map (fun t : ℝ ↦ t • e₀)) :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun t : ℝ ↦ t • e₀).aemeasurable).mpr inferInstance
  let μn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨(ProbabilityTheory.gaussianReal 0 (n + 1 : ℝ≥0)).map (fun t : ℝ ↦ t • e₀), hmap_prob n⟩
  have hchar_μn (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
      charFun (μn n : Measure (EuclideanSpace ℝ (Fin d))) s =
        Complex.exp (-(((n : ℝ) + 1) * (s i₀) ^ 2 / 2)) := by
    rw [charFun_apply]
    change ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp ((inner ℝ x s : ℝ) * Complex.I)
      ∂((ProbabilityTheory.gaussianReal 0 (n + 1 : ℝ≥0)).map (fun t : ℝ ↦ t • e₀)) = _
    rw [integral_map (by fun_prop : Measurable fun t : ℝ ↦ t • e₀).aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((inner ℝ x s : ℝ) * Complex.I)).aestronglyMeasurable]
    have h_eq :
        (∫ t : ℝ, Complex.exp ((inner ℝ (t • e₀) s : ℝ) * Complex.I)
          ∂ProbabilityTheory.gaussianReal 0 (n + 1 : ℝ≥0)) =
          charFun (ProbabilityTheory.gaussianReal 0 (n + 1 : ℝ≥0)) (s i₀) := by
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have h_in : inner ℝ (t • e₀) s = t * s i₀ := by
        rw [inner_smul_left]
        simp [e₀, EuclideanSpace.inner_single_left]
      dsimp only
      rw [h_in]
      congr 1
      push_cast
      ring
    rw [h_eq, ProbabilityTheory.charFun_gaussianReal]
    simp [sub_eq_add_neg]
  let H0 : Set (EuclideanSpace ℝ (Fin d)) := {s | s i₀ = 0}
  have hH0_meas : MeasurableSet H0 :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀) continuous_const).measurableSet
  let gFun : EuclideanSpace ℝ (Fin d) → ℂ := fun s ↦ if s i₀ = 0 then 1 else 0
  have hg_memLp : MemLp gFun 2 lam :=
    MemLp.of_bound (Measurable.ite hH0_meas measurable_const measurable_const).aestronglyMeasurable
      1 (ae_of_all _ fun s ↦ by
        dsimp only [gFun]
        split_ifs <;> simp)
  let g : Lp ℂ 2 lam := hg_memLp.toLp gFun
  have hg_coe : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[lam] gFun := MemLp.coeFn_toLp _
  have h_tendsto : Tendsto (fun n ↦ fourierL2Embed lam (μn n)) atTop (𝓝 g) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_int_lim : Tendsto
        (fun n ↦ ∫ s : EuclideanSpace ℝ (Fin d),
          ‖charFun (μn n : Measure _) s - gFun s‖ ^ 2 ∂lam)
        atTop (𝓝 0) := by
      have h0 : (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂lam) = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
        (fun n ↦ (((continuous_charFun (μ := (μn n : Measure _))).aestronglyMeasurable.sub
          hg_memLp.aestronglyMeasurable).norm.pow 2))
        (integrable_const _)
        (fun n ↦ ae_of_all _ fun s ↦ ?_)
        (ae_of_all _ fun s ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖charFun (μn n : Measure _) s - gFun s‖ ≤ 2 := by
          have hg1 : ‖gFun s‖ ≤ 1 := by
            dsimp only [gFun]
            split_ifs <;> simp
          calc ‖charFun (μn n : Measure _) s - gFun s‖
            _ ≤ ‖charFun (μn n : Measure _) s‖ + ‖gFun s‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one s) hg1
            _ = 2 := by norm_num
        nlinarith [norm_nonneg (charFun (μn n : Measure _) s - gFun s)]
      · simp only [hchar_μn]
        by_cases hs : s i₀ = 0
        · simp [gFun, hs]
        · have hs_pos : 0 < (s i₀) ^ 2 / 2 := by positivity
          have h_exp : Tendsto
              (fun n : ℕ ↦ Real.exp (-(((n : ℝ) + 1) * ((s i₀) ^ 2 / 2)))) atTop (𝓝 0) := by
            refine Real.tendsto_exp_atBot.comp ?_
            exact Filter.tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.atTop_mul_const hs_pos
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          have h_cexp : Tendsto
              (fun n : ℕ ↦
                Complex.exp (-(((n : ℝ) + 1) * (s i₀) ^ 2 / 2))) atTop (𝓝 (0 : ℂ)) := by
            have h := (Complex.continuous_ofReal.tendsto 0).comp h_exp
            refine h.congr fun n ↦ ?_
            simp only [Function.comp_apply, Complex.ofReal_exp]
            congr 1
            push_cast
            ring
          have h_norm := h_cexp.norm.pow 2
          simpa [gFun, hs] using h_norm
    filter_upwards [Metric.tendsto_nhds.mp h_int_lim (ε ^ 2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn
    rw [dist_eq_norm]
    let df := fourierL2Embed lam (μn n) - g
    have hdiff_coe : (df : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[lam]
        fun s ↦ charFun (μn n : Measure _) s - gFun s := by
      filter_upwards [Lp.coeFn_sub (fourierL2Embed lam (μn n)) g,
        fourierL2Embed_coeFn lam (μn n), hg_coe] with s h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have h_inner_c : (inner (𝕜 := ℂ) df df : ℂ) = (‖df‖ : ℂ) ^ 2 :=
      inner_self_eq_norm_sq_to_K df
    have h_inner : ‖df‖ ^ 2 = (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam).re := by
      have hre := congr_arg Complex.re h_inner_c
      simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
      rw [← hre, L2.inner_def]
    have h_comm : Complex.reCLM (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam) =
        ∫ s, Complex.reCLM (inner (𝕜 := ℂ) (df s) (df s)) ∂lam :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner df df)).symm
    have hnorm_sq : ‖df‖ ^ 2 =
        ∫ s : EuclideanSpace ℝ (Fin d), ‖charFun (μn n : Measure _) s - gFun s‖ ^ 2 ∂lam := by
      rw [h_inner]
      change Complex.reCLM (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam) = _
      rw [h_comm]
      refine integral_congr_ae (hdiff_coe.mono fun s hs ↦ ?_)
      change (inner (𝕜 := ℂ) (df s) (df s)).re = _
      rw [hs]
      simp [sq]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hnorm_sq.trans_lt hn)
  have hg_mem : g ∈ CharacteristicFunctionSet lam :=
    hclosed.mem_of_tendsto h_tendsto (Eventually.of_forall fun n ↦ ⟨μn n, rfl⟩)
  rcases hg_mem with ⟨ν, hν_eq⟩
  have hae : charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) =ᵐ[lam] gFun := by
    filter_upwards [fourierL2Embed_coeFn lam ν, hg_coe] with s h1 h2
    rw [← h1, hν_eq, h2]
  have hU_open : IsOpen {s : EuclideanSpace ℝ (Fin d) | s i₀ ≠ 0} :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀) continuous_const).isOpen_compl
  have h_zero_on_U : ∀ s : EuclideanSpace ℝ (Fin d), s i₀ ≠ 0 →
      charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) s = 0 := by
    intro s hs
    have h_seq : ∃ seq : ℕ → EuclideanSpace ℝ (Fin d),
        Tendsto seq atTop (𝓝 s) ∧
          ∀ k, charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) (seq k) = 0 := by
      have h_ex (k : ℕ) : ∃ s' ∈ Metric.ball s (1 / ((k : ℝ) + 1)) ∩
          {s : EuclideanSpace ℝ (Fin d) | s i₀ ≠ 0},
          charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) s' = gFun s' := by
        let V := Metric.ball s (1 / ((k : ℝ) + 1)) ∩ {s : EuclideanSpace ℝ (Fin d) | s i₀ ≠ 0}
        have hV_open : IsOpen V := Metric.isOpen_ball.inter hU_open
        have hV_ne : V.Nonempty := ⟨s, Metric.mem_ball_self (by positivity), hs⟩
        have hV_pos : 0 < lam V := hV_open.measure_pos lam hV_ne
        by_contra hnone
        push Not at hnone
        have hsub : V ⊆ {s' | charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) s' ≠ gFun s'} :=
          fun s' hs' ↦ hnone s' hs'
        have hle : lam V ≤ 0 := (measure_mono hsub).trans (ae_iff.mp hae).le
        exact hV_pos.not_ge hle
      refine ⟨fun k ↦ (h_ex k).choose, ?_, fun k ↦ ?_⟩
      · rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have hmem := (h_ex k).choose_spec.1.1
        rw [Metric.mem_ball] at hmem
        have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        exact lt_trans hmem (hle.trans_lt hK)
      · have hmem := (h_ex k).choose_spec
        rw [hmem.2]
        dsimp only [gFun]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hmem.1.2
    obtain ⟨seq, hseq_lim, hseq0⟩ := h_seq
    have hcont := continuous_charFun (μ := (ν : Measure (EuclideanSpace ℝ (Fin d))))
    have h_lim : Tendsto
        (fun k ↦ charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) (seq k)) atTop
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) s)) :=
      hcont.continuousAt.tendsto.comp hseq_lim
    simp_rw [hseq0] at h_lim
    exact tendsto_nhds_unique h_lim tendsto_const_nhds
  have h_to_zero : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • e₀) atTop (𝓝 0) := by
    have h_scal : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h_scal.smul_const e₀
  have h_char_lim : Tendsto
      (fun k : ℕ ↦ charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) ((1 / ((k : ℝ) + 1)) • e₀))
      atTop (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) 0)) :=
    (continuous_charFun (μ := (ν : Measure (EuclideanSpace ℝ (Fin d))))).tendsto 0 |>.comp
      h_to_zero
  have h_zero_k : ∀ k : ℕ,
      charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) ((1 / ((k : ℝ) + 1)) • e₀) = 0 := by
    intro k
    refine h_zero_on_U _ ?_
    have hcoord : (((1 : ℝ) / ((k : ℝ) + 1)) • e₀) i₀ = 1 / ((k : ℝ) + 1) := by
      have hin : inner ℝ e₀ (((1 : ℝ) / ((k : ℝ) + 1)) • e₀) =
          (((1 : ℝ) / ((k : ℝ) + 1)) • e₀) i₀ := by
        simp [e₀, EuclideanSpace.inner_single_left]
      have hee : inner ℝ e₀ e₀ = (1 : ℝ) := by
        simp [e₀]
      rw [← hin, inner_smul_right, hee, mul_one]
    rw [hcoord]
    positivity
  simp_rw [h_zero_k] at h_char_lim
  have h0_eq_0 : charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) 0 = 0 :=
    tendsto_nhds_unique h_char_lim tendsto_const_nhds
  have h0_eq_1 : charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) 0 = 1 := by
    simp
  exact one_ne_zero (h0_eq_1.symm.trans h0_eq_0)

/-- Characteristic function $\hat{\mu}$ viewed as an element of $C(\mathbb{R}^d, \mathbb{C})$
equipped with the topology of compact convergence (compact-open topology). -/
@[expose, nolint defsWithUnderscore]
noncomputable def charFunContinuous {d : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    C(EuclideanSpace ℝ (Fin d), ℂ) :=
  ⟨charFun (μ : Measure (EuclideanSpace ℝ (Fin d))), continuous_charFun⟩

/-- The space $\mathcal{F}_d \subseteq C(\mathbb{R}^d, \mathbb{C})$ of characteristic functions of
probability measures on $\mathbb{R}^d$, carrying the concrete topology of compact convergence
(`ContinuousMap.compactOpen`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def CharacteristicFunctionSpace (d : ℕ) :
    Set C(EuclideanSpace ℝ (Fin d), ℂ) :=
  Set.range (charFunContinuous (d := d))

private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤
      2 * |a - b| := by
  have hexp (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp a, hexp b]
  have hsplit : ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I) -
      ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) =
      ((Real.cos a - Real.cos b : ℝ) : ℂ) + ((Real.sin a - Real.sin b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit]
  calc ‖((Real.cos a - Real.cos b : ℝ) : ℂ) + ((Real.sin a - Real.sin b : ℝ) : ℂ) * Complex.I‖
    _ ≤ ‖((Real.cos a - Real.cos b : ℝ) : ℂ)‖ +
        ‖((Real.sin a - Real.sin b : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.cos a - Real.cos b| + |Real.sin a - Real.sin b| := by
      rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |a - b| + |a - b| :=
      add_le_add (Real.abs_cos_sub_cos_le a b) (Real.abs_sin_sub_sin_le a b)
    _ = 2 * |a - b| := by ring

/-- Homeomorphism between $\mathcal{M}_1(\mathbb{R}^d)$ (weak convergence) and
$\mathcal{F}_d \subseteq C(\mathbb{R}^d, \mathbb{C})$ (compact convergence) via Lévy's
continuity theorem (Example 5.2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def characteristicFunctionSpaceHomeomorph (d : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ≃ₜ CharacteristicFunctionSpace d :=
  let toF : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → CharacteristicFunctionSpace d :=
    fun μ ↦ ⟨charFunContinuous μ, ⟨μ, rfl⟩⟩
  have h_inj : Function.Injective toF := by
    intro μ ν h
    have : IsFiniteMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
    have : IsFiniteMeasure (ν : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
    have hcf : charFun (μ : Measure (EuclideanSpace ℝ (Fin d))) =
        charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
      ext s
      exact congrArg (fun f : CharacteristicFunctionSpace d ↦ f.1 s) h
    exact Subtype.ext
      (Measure.ext_of_charFun
        (μ := (μ : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (ν : Measure (EuclideanSpace ℝ (Fin d)))) hcf)
  have h_surj : Function.Surjective toF := by
    rintro ⟨f, μ, rfl⟩
    exact ⟨μ, rfl⟩
  let e : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ≃ CharacteristicFunctionSpace d :=
    Equiv.ofBijective toF ⟨h_inj, h_surj⟩
  { toEquiv := e
    continuous_toFun := by
      have : PolishSpace (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) := inferInstance
      refine continuous_iff_seqContinuous.mpr fun μs μ₀ hlim ↦ ?_
      change Tendsto (fun n ↦ toF (μs n)) atTop (𝓝 (toF μ₀))
      rw [tendsto_subtype_rng]
      change Tendsto (fun n ↦ charFunContinuous (μs n)) atTop (𝓝 (charFunContinuous μ₀))
      rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
        tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h_ball_lim : Tendsto
          (fun R : ℕ ↦ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall 0 R))
          atTop (𝓝 1) := by
        have h_univ : (⋃ R : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = Set.univ := by
          ext x
          simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
          exact exists_nat_ge ‖x‖
        have h_mono : Monotone (fun R : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
          fun a b hab ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab)
        have h_lim := tendsto_measure_iUnion_atTop
          (μ := (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) h_mono
        rw [h_univ, measure_univ] at h_lim
        exact h_lim
      have h_tight0 : ∃ R : ℕ, 0 < R ∧
          (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 R)ᶜ < ε / 16 := by
        have h_real_lim : Tendsto
            (fun R : ℕ ↦ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 R))
            atTop (𝓝 1) := by
          have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h_ball_lim
          rw [ENNReal.toReal_one] at h
          exact h
        have h_compl : Tendsto
            (fun R : ℕ ↦ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 R)ᶜ)
            atTop (𝓝 0) := by
          have h_eq (R : ℕ) :
              (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 R)ᶜ =
                1 - (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 R) := by
            rw [measureReal_compl measurableSet_closedBall, probReal_univ]
          simp_rw [h_eq]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_real_lim
        obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
          (h_compl.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 16)))
        exact ⟨max R₀ 1, by omega, hR₀ _ (le_max_left _ _)⟩
      obtain ⟨R, hR_pos, hR_lt⟩ := h_tight0
      let χ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun x ↦ max 0 (min 1 (2 - ‖x‖ / (R : ℝ))), by fun_prop⟩ 1 fun x y ↦ by
            have h1 (z : EuclideanSpace ℝ (Fin d)) :
                0 ≤ max 0 (min 1 (2 - ‖z‖ / (R : ℝ))) ∧
                  max 0 (min 1 (2 - ‖z‖ / (R : ℝ))) ≤ 1 :=
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
            rw [Real.dist_eq, abs_le]
            dsimp only [ContinuousMap.coe_mk]
            constructor <;> linarith [(h1 x).1, (h1 x).2, (h1 y).1, (h1 y).2]
      let g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ := 1 - χ
      have hg_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ g x := by
        change 0 ≤ 1 - max 0 (min 1 (2 - ‖x‖ / (R : ℝ)))
        linarith [max_le zero_le_one (min_le_left (1 : ℝ) (2 - ‖x‖ / (R : ℝ)))]
      have hg_le_one (x : EuclideanSpace ℝ (Fin d)) : g x ≤ 1 := by
        change 1 - max 0 (min 1 (2 - ‖x‖ / (R : ℝ))) ≤ 1
        linarith [le_max_left (0 : ℝ) (min 1 (2 - ‖x‖ / (R : ℝ)))]
      have hg_zero_ball (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ R) : g x = 0 := by
        change 1 - max 0 (min 1 (2 - ‖x‖ / (R : ℝ))) = 0
        have hR : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
        have hdiv : ‖x‖ / (R : ℝ) ≤ 1 := (div_le_one hR).mpr hx
        have hmin : min (1 : ℝ) (2 - ‖x‖ / (R : ℝ)) = 1 := min_eq_left (by linarith)
        rw [hmin]
        simp
      have hχ_supp (x : EuclideanSpace ℝ (Fin d)) (hx : 2 * (R : ℝ) ≤ ‖x‖) : χ x = 0 := by
        change max 0 (min 1 (2 - ‖x‖ / (R : ℝ))) = 0
        have hR : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
        have hdiv : 2 ≤ ‖x‖ / (R : ℝ) := (le_div_iff₀ hR).mpr hx
        have hmin : min (1 : ℝ) (2 - ‖x‖ / (R : ℝ)) ≤ 0 := min_le_of_right_le (by linarith)
        exact max_eq_left hmin
      have hg_int0 : ∫ x, g x ∂(μ₀ : Measure _) < ε / 16 := by
        have hle : (g : EuclideanSpace ℝ (Fin d) → ℝ) ≤
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator 1 := by
          intro x
          by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
          · rw [Metric.mem_closedBall, dist_zero_right] at hx
            rw [hg_zero_ball x hx, Set.indicator_of_notMem (by simpa [dist_zero_right] using hx)]
          · rw [Set.indicator_of_mem hx, Pi.one_apply]
            exact hg_le_one x
        have h_int_le := integral_mono (g.integrable (μ₀ : Measure _))
          ((integrable_const (1 : ℝ)).indicator measurableSet_closedBall.compl) hle
        rw [integral_indicator_const 1 measurableSet_closedBall.compl, smul_eq_mul, mul_one]
          at h_int_le
        exact h_int_le.trans_lt hR_lt
      have h_g_tendsto := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
      have h_ev_g : ∀ᶠ n in atTop, ∫ x, g x ∂(μs n : Measure _) < ε / 16 :=
        h_g_tendsto.eventually (gt_mem_nhds hg_int0)
      let δ : ℝ := ε / (32 * ((R : ℝ) + 1))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover
        (fun s : EuclideanSpace ℝ (Fin d) ↦ Metric.ball s δ) (fun _ ↦ Metric.isOpen_ball)
        (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self hδ_pos⟩)
      have h_cf_lim := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlim
      have h_ev_pts : ∀ᶠ n in atTop, ∀ s ∈ t,
          ‖charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s‖ < ε / 4 := by
        rw [Filter.eventually_all_finset]
        intro s _
        simpa [dist_eq_norm] using Metric.tendsto_nhds.mp (h_cf_lim s) (ε / 4) (by positivity)
      filter_upwards [h_ev_g, h_ev_pts] with n hn_g hn_pts s hsK
      have hs_cov : s ∈ ⋃ y ∈ t, Metric.ball y δ := ht_sub hsK
      obtain ⟨s₀, hs₀t, hs_ball⟩ := Set.mem_iUnion₂.mp hs_cov
      have h_osc (p : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
          (hp : ∫ x, g x ∂(p : Measure _) < ε / 16) :
          ‖charFun (p : Measure _) s - charFun (p : Measure _) s₀‖ < 3 * ε / 8 := by
        rw [charFun_apply, charFun_apply]
        have hi (u : EuclideanSpace ℝ (Fin d)) :
            Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
              Complex.exp ((inner ℝ x u : ℝ) * Complex.I)) (p : Measure _) :=
          Integrable.of_bound (by fun_prop) 1
            (ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I])
        have h_diff_eq :
            (∫ x, Complex.exp ((inner ℝ x s : ℝ) * Complex.I) ∂(p : Measure _)) -
              (∫ x, Complex.exp ((inner ℝ x s₀ : ℝ) * Complex.I) ∂(p : Measure _)) =
              ∫ x, (Complex.exp ((inner ℝ x s : ℝ) * Complex.I) -
                Complex.exp ((inner ℝ x s₀ : ℝ) * Complex.I)) ∂(p : Measure _) :=
          (integral_sub (hi s) (hi s₀)).symm
        rw [h_diff_eq]
        have h_pt_bound (x : EuclideanSpace ℝ (Fin d)) :
            ‖Complex.exp ((inner ℝ x s : ℝ) * Complex.I) -
              Complex.exp ((inner ℝ x s₀ : ℝ) * Complex.I)‖ ≤
              4 * (R : ℝ) * dist s s₀ + 2 * g x := by
          by_cases hx : ‖x‖ < 2 * (R : ℝ)
          · have h1 := norm_cexp_ofReal_mul_I_sub_le (inner ℝ x s) (inner ℝ x s₀)
            have h2 : |inner ℝ x s - inner ℝ x s₀| ≤ 2 * (R : ℝ) * dist s s₀ := by
              rw [← inner_sub_right]
              calc |inner ℝ x (s - s₀)|
                _ ≤ ‖x‖ * ‖s - s₀‖ := abs_real_inner_le_norm _ _
                _ ≤ (2 * (R : ℝ)) * dist s s₀ := by
                  rw [dist_eq_norm]
                  exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)
            linarith [hg_nonneg x]
          · push Not at hx
            have hgx : g x = 1 := by
              change 1 - χ x = 1
              rw [hχ_supp x hx, sub_zero]
            have h_norm2 :
                ‖Complex.exp ((inner ℝ x s : ℝ) * Complex.I) -
                  Complex.exp ((inner ℝ x s₀ : ℝ) * Complex.I)‖ ≤ 2 := by
              calc _ ≤ ‖Complex.exp ((inner ℝ x s : ℝ) * Complex.I)‖ +
                  ‖Complex.exp ((inner ℝ x s₀ : ℝ) * Complex.I)‖ := norm_sub_le _ _
                _ = 1 + 1 := by
                  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
                _ = 2 := by norm_num
            rw [hgx]
            have h_prod_nonneg : 0 ≤ 4 * (R : ℝ) * dist s s₀ := by positivity
            linarith
        have h_norm_int :
            ‖∫ x, (Complex.exp ((inner ℝ x s : ℝ) * Complex.I) -
                Complex.exp ((inner ℝ x s₀ : ℝ) * Complex.I)) ∂(p : Measure _)‖ ≤
              ∫ x, (4 * (R : ℝ) * dist s s₀ + 2 * g x) ∂(p : Measure _) :=
          (norm_integral_le_integral_norm _).trans
            (integral_mono
              (Integrable.norm ((hi s).sub (hi s₀)))
              ((integrable_const (4 * (R : ℝ) * dist s s₀)).add ((g.integrable _).const_mul 2))
              h_pt_bound)
        have hp1 : (p : Measure (EuclideanSpace ℝ (Fin d))).real Set.univ = 1 := probReal_univ
        rw [integral_add (integrable_const _) ((g.integrable _).const_mul 2),
          integral_const, integral_const_mul, hp1, one_smul] at h_norm_int
        have h_dist_lt : 4 * (R : ℝ) * dist s s₀ < ε / 8 := by
          rw [Metric.mem_ball] at hs_ball
          calc 4 * (R : ℝ) * dist s s₀
            _ ≤ 4 * ((R : ℝ) + 1) * dist s s₀ := by
              have : 0 ≤ dist s s₀ := dist_nonneg
              nlinarith
            _ < 4 * ((R : ℝ) + 1) * δ := by gcongr
            _ = ε / 8 := by
              dsimp only [δ]
              field_simp
              ring
        linarith
      have h1 := h_osc (μs n) hn_g
      have h2 := hn_pts s₀ hs₀t
      have h3 := h_osc μ₀ hg_int0
      rw [dist_eq_norm]
      change ‖charFun (μ₀ : Measure _) s - charFun (μs n : Measure _) s‖ < ε
      rw [norm_sub_rev]
      calc ‖charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s‖
        _ ≤ ‖charFun (μs n : Measure _) s - charFun (μs n : Measure _) s₀‖ +
            ‖charFun (μs n : Measure _) s₀ - charFun (μ₀ : Measure _) s₀‖ +
            ‖charFun (μ₀ : Measure _) s₀ - charFun (μ₀ : Measure _) s‖ := by
          have h_id : charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s =
              ((charFun (μs n : Measure _) s - charFun (μs n : Measure _) s₀) +
              (charFun (μs n : Measure _) s₀ - charFun (μ₀ : Measure _) s₀)) +
              (charFun (μ₀ : Measure _) s₀ - charFun (μ₀ : Measure _) s) := by ring
          rw [h_id]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ < 3 * ε / 8 + ε / 4 + 3 * ε / 8 := by
          rw [norm_sub_rev (charFun (μ₀ : Measure _) s₀) (charFun (μ₀ : Measure _) s)]
          linarith
        _ = ε := by ring
    continuous_invFun := by
      have : SecondCountableTopology C(EuclideanSpace ℝ (Fin d), ℂ) := inferInstance
      have : FirstCountableTopology (CharacteristicFunctionSpace d) :=
        TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
      refine continuous_iff_seqContinuous.mpr fun f_seq f₀ hlim ↦ ?_
      rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
      intro t
      have h_coe_lim : Tendsto (fun n ↦ (f_seq n).1) atTop (𝓝 f₀.1) :=
        (continuous_subtype_val.tendsto f₀).comp hlim
      have h_pt : Tendsto (fun n ↦ (f_seq n).1 t) atTop (𝓝 (f₀.1 t)) :=
        (continuous_eval_const t).continuousAt.tendsto.comp h_coe_lim
      have h_eq (g : CharacteristicFunctionSpace d) :
          charFun ((e.symm g : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure _) t =
            g.1 t := by
        have hgp := e.apply_symm_apply g
        exact congrArg (fun x : CharacteristicFunctionSpace d ↦ x.1 t) hgp
      simpa [h_eq] using h_pt }

/-- **Example 5.2** (Amended unconditional statement, compact convergence on $\mathcal{F}_d$):
Let $\lambda$ be any probability measure on $\mathbb{R}^d$ with full support, and let
$\varphi \in \Phi_\infty^+$. Equipping $\mathcal{F}_d \subseteq C(\mathbb{R}^d, \mathbb{C})$
with the concrete topology of compact convergence (`ContinuousMap.compactOpen`), the kernel
$k(\hat{\mu}, \hat{\nu}) := \varphi(\|\hat{\mu} - \hat{\nu}\|_{L^2(\lambda)}^2)$ is integrally
strictly positive definite with respect to $\mathcal{M}(\mathcal{F}_d)$. -/
theorem translationInvariantKernel_isIntegrallyStrictlyPosDef {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure]
    [MeasurableSpace (CharacteristicFunctionSpace d)]
    [BorelSpace (CharacteristicFunctionSpace d)]
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : CharacteristicFunctionSpace d ↦
        φ (∫ s : EuclideanSpace ℝ (Fin d), ‖f.1 s - g.1 s‖ ^ 2 ∂lam))
      Set.univ := by
  have : PolishSpace (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) := inferInstance
  have : PolishSpace (CharacteristicFunctionSpace d) :=
    (characteristicFunctionSpaceHomeomorph d).symm.isClosedEmbedding.polishSpace
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 lam) := separableSpace_lp_complex_two lam
  let _ : InnerProductSpace ℝ (Lp ℂ 2 lam) := InnerProductSpace.complexToReal
  let T : CharacteristicFunctionSpace d → Lp ℂ 2 lam :=
    fun f ↦ fourierL2Embed lam ((characteristicFunctionSpaceHomeomorph d).symm f)
  have hT_cont : Continuous T :=
    (fourierL2Embed_continuous lam).comp (characteristicFunctionSpaceHomeomorph d).symm.continuous
  have hT_inj : Function.Injective T :=
    (fourierL2Embed_injective lam).comp (characteristicFunctionSpaceHomeomorph d).symm.injective
  have h_coe (f : CharacteristicFunctionSpace d) :
      (T f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[lam] f.1 := by
    have h_eq : charFun (((characteristicFunctionSpaceHomeomorph d).symm f :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure _) = f.1 := by
      have hgp := (characteristicFunctionSpaceHomeomorph d).apply_symm_apply f
      ext s
      exact congrArg (fun x : CharacteristicFunctionSpace d ↦ x.1 s) hgp
    exact (fourierL2Embed_coeFn lam _).trans (ae_of_all _ fun s ↦ congrFun h_eq s)
  have h_norm_sq (f g : CharacteristicFunctionSpace d) :
      ‖T f - T g‖ ^ 2 = ∫ s : EuclideanSpace ℝ (Fin d), ‖f.1 s - g.1 s‖ ^ 2 ∂lam := by
    let df := T f - T g
    have hdiff_coe : (df : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[lam] fun s ↦ f.1 s - g.1 s := by
      filter_upwards [Lp.coeFn_sub (T f) (T g), h_coe f, h_coe g] with s h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have h_inner_c : (inner (𝕜 := ℂ) df df : ℂ) = (‖df‖ : ℂ) ^ 2 :=
      inner_self_eq_norm_sq_to_K df
    have h_inner : ‖df‖ ^ 2 = (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam).re := by
      have hre := congr_arg Complex.re h_inner_c
      simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
      rw [← hre, L2.inner_def]
    have h_comm : Complex.reCLM (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam) =
        ∫ s, Complex.reCLM (inner (𝕜 := ℂ) (df s) (df s)) ∂lam :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner df df)).symm
    rw [h_inner]
    change Complex.reCLM (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam) = _
    rw [h_comm]
    refine integral_congr_ae (hdiff_coe.mono fun s hs ↦ ?_)
    change (inner (𝕜 := ℂ) (df s) (df s)).re = _
    rw [hs]
    simp [sq]
  have hfun : (fun f g : CharacteristicFunctionSpace d ↦
      φ (∫ s : EuclideanSpace ℝ (Fin d), ‖f.1 s - g.1 s‖ ^ 2 ∂lam)) =
      fun f g : CharacteristicFunctionSpace d ↦ φ (‖T f - T g‖ ^ 2) :=
    funext fun f ↦ funext fun g ↦ congrArg φ (h_norm_sq f g).symm
  rw [hfun]
  exact polishHilbertMapKernel_of_continuous hT_cont hT_inj hφ

/-- **Example 5.2 (Closed-$L^2$ version)**: Whenever $\mathcal{F}_d$ is closed in
$L^2(\lambda; \mathbb{C})$ (which, by `not_isClosed_characteristicFunctionSet`, fails for every
full-support probability measure $\lambda$ when $d \ge 1$, though it holds e.g. when $d = 0$ or
when $\lambda = \delta_0$), the restriction of $\tilde{k}(f, g) =
\varphi(\|f - g\|_{L^2(\lambda)}^2)$ to $\mathcal{F}_d$ is integrally strictly positive definite
with respect to $\mathcal{M}(\mathcal{F}_d)$ equipped with the $L^2(\lambda)$-norm topology. -/
theorem translationInvariantKernel_isIntegrallyStrictlyPosDef_of_isClosed {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam]
    [MeasurableSpace (CharacteristicFunctionSet lam)]
    [BorelSpace (CharacteristicFunctionSet lam)]
    (hclosed : IsClosed (CharacteristicFunctionSet lam))
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : CharacteristicFunctionSet lam ↦ φ (‖(f : Lp ℂ 2 lam) - (g : Lp ℂ 2 lam)‖ ^ 2))
      Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 lam) := separableSpace_lp_complex_two lam
  let _ : InnerProductSpace ℝ (Lp ℂ 2 lam) := InnerProductSpace.complexToReal
  have : SecondCountableTopology (Lp ℂ 2 lam) :=
    UniformSpace.secondCountable_of_separable _
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Lp ℂ 2 lam) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  have : PolishSpace (Lp ℂ 2 lam) := ⟨⟩
  have : PolishSpace (CharacteristicFunctionSet lam) := hclosed.polishSpace
  exact polishHilbertMapKernel_of_continuous continuous_subtype_val Subtype.val_injective hφ

example (d : ℕ) :
    IsClosed (CharacteristicFunctionSet (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))) := by
  let lam : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac 0
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨lam, inferInstance⟩
  have hae_zero : ∀ᵐ s ∂lam, s = 0 := by rw [ae_iff]; simp [lam]
  have hsub : CharacteristicFunctionSet lam = {fourierL2Embed lam μ₀} := by
    ext f
    simp only [CharacteristicFunctionSet, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, rfl⟩
      ext1
      filter_upwards [fourierL2Embed_coeFn lam μ, fourierL2Embed_coeFn lam μ₀, hae_zero]
        with s hs1 hs2 hs0
      subst hs0
      rw [hs1, hs2]
      simp
    · rintro rfl
      exact ⟨μ₀, rfl⟩
  rw [hsub]
  exact isClosed_singleton

end TranslationInvariantExamples

end Papers.arxiv_2206_07588
