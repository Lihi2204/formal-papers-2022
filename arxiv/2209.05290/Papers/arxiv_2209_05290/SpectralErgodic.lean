module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Aloisio, S. L. Carvalho, C. R. de
   Oliveira, E. Souza, "On spectral measures and convergence rates in von Neumann's Ergodic
   Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.UnitaryCircle
public import Mathlib.Dynamics.BirkhoffSum.Average

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spectral Measures, Pointwise Scaling Exponents, and von Neumann's Ergodic Theorem

Foundational definitions and introductory spectral-ergodic results for M. Aloisio,
S. L. de Carvalho, C. R. de Oliveira, and E. Souza, *On spectral measures and convergence rates in
von Neumann's Ergodic Theorem* (`sn-article.tex`,
`arXiv:2209.05290`), proved under standard Lean axioms.

## Main declarations

- Circle arcs, angle pullback, and scaling exponents: `halfOpenArc`, `halfOpenArc_def`,
  `mem_halfOpenArc_iff`, `halfOpenArc_eq_empty`, `halfOpenArc_eq_univ`, `halfOpenArc_pi`,
  `halfOpenArc_mono`, `measurableSet_halfOpenArc`, `one_mem_halfOpenArc`,
  `preimage_coe_spectralGapSet`, `measurable_coe_arg`, `measurableEmbedding_coe_arg`,
  `argPullbackMeasure`, `argPullbackMeasure_def`, `instIsFiniteMeasureArgPullbackMeasure`,
  `argPullbackMeasure_compl_Ioc_pi`, `restrict_Ioc_pi_argPullbackMeasure`, `argPullbackMeasure_Ioc`,
  `argPullbackMeasure_univ`, `argPullbackMeasure_real_univ`, `integrable_argPullbackMeasure_iff`,
  `integral_argPullbackMeasure`, `setIntegral_Ioc_pi_argPullbackMeasure`, `norm_exp_sub_one`,
  `norm_sq_exp_pow_sub_one_div`, `lowerPointwiseExpAtOne`, `lowerPointwiseExpAtOne_def`,
  `upperPointwiseExpAtOne`, `upperPointwiseExpAtOne_def`,
  `lowerPointwiseExpAtOne_of_eventually_pos`, `upperPointwiseExpAtOne_of_eventually_pos`,
  `lowerPointwiseExpAtOne_of_not_eventually_pos`, `upperPointwiseExpAtOne_of_not_eventually_pos`,
  `lowerPointwiseExpAtOne_le_upperPointwiseExpAtOne`, `lowerPointwiseExpAtOne_nonneg`,
  `upperPointwiseExpAtOne_nonneg`, `measure_halfOpenArc_pos_of_upperPointwiseExpAtOne_lt_top`,
  `measureReal_halfOpenArc_pos_of_upperPointwiseExpAtOne_lt_top`.
- Unitary ergodic averages, projections, reduced operator, and irregular set:
  `ergodicAvgOp`, `ergodicAvgOp_def`, `ergodicAvgOp_apply`,
  `ergodicAvgOp_apply_eq_birkhoffAverage`, `invariantProj`, `invariantProj_def`,
  `invariantProj_eq_starProjection_eqLocus`, `range_invariantProj`, `comp_invariantProj`,
  `invariantProj_comp`, `invariantProj_idem`, `invariantProj_apply_self`,
  `norm_sub_invariantProj_le`, `circleSpectralPVM_diag_sub_invariantProj_singleton_one`,
  `ergodicAvgOp_sub_invariantProj_apply`, `reducedUnitary`, `reducedUnitary_def`,
  `pow_reducedUnitary`, `one_mem_spectrum_reducedUnitary_of_accPt`, `ergodicIrregularSet`,
  `ergodicIrregularSet_def`, `mem_ergodicIrregularSet_iff`, `tendsto_ergodicAvgOp_invariantProj`,
  `norm_sq_ergodicAvgOp_sub_invariantProj`,
  `norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin`,
  `norm_ergodicAvgOp_sub_invariantProj_le_of_spectral_gap`.

## Source correspondence

Section 1 (`\label{sec1}`, lines 127–270) and Appendix A (`\label{appendix}`,
lines 602–631) of `sn-article.tex`:
- `\psi^* := P^U(\{1\})\psi` and `\label{secPU}`: `invariantProj`,
  `invariantProj_eq_starProjection_eqLocus`, `range_invariantProj`.
- `\label{eq002}` (von Neumann's Ergodic Theorem): `tendsto_ergodicAvgOp_invariantProj`.
- `\label{spectralgap}` (spectral-gap rate, lines 149–153 and Appendix A.2):
  `norm_ergodicAvgOp_sub_invariantProj_le_of_spectral_gap`.
- `\label{mainlemma}`, `\label{eq03}` (von Neumann's Lemma, lines 157–161, 358, and Appendix A.1):
  `norm_sq_ergodicAvgOp_sub_invariantProj`,
  `norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin`.
- `A_\epsilon`, `f^* \mu`, and `d_\mu^\mp(1)` (lines 171, 192–194, 346): `halfOpenArc`,
  `argPullbackMeasure`, `lowerPointwiseExpAtOne`, `upperPointwiseExpAtOne`.
- `L := U P^U(\partial\mathbb{D} \setminus \{1\})` and `\mathcal{G}(U)` (`\label{eqeqeq0101a}`,
  lines 229–239): `reducedUnitary`, `ergodicIrregularSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal Real ContinuousLinearMap

/-! ### Half-open circle arcs, angle pullback measure, and pointwise scaling exponents -/

/-- Half-open arc `A_ε = {e^{iθ} : -ε < θ ≤ ε}` on `Circle` centered at `1`. -/
noncomputable def halfOpenArc (ε : ℝ) : Set Circle := Circle.exp '' Set.Ioc (-ε) ε

/-- Definitional characterization of `halfOpenArc`. -/
theorem halfOpenArc_def (ε : ℝ) : halfOpenArc ε = Circle.exp '' Set.Ioc (-ε) ε := (rfl)

/-- For `ε ≤ π`, `z ∈ halfOpenArc ε` iff `(z : ℂ).arg ∈ (-ε, ε]`. -/
theorem mem_halfOpenArc_iff {ε : ℝ} (hε : ε ≤ Real.pi) (z : Circle) :
    z ∈ halfOpenArc ε ↔ (z : ℂ).arg ∈ Set.Ioc (-ε) ε := by
  rw [halfOpenArc_def]; refine ⟨?_, fun hz ↦ ⟨(z : ℂ).arg, hz, Circle.exp_arg z⟩⟩
  rintro ⟨θ, hθ, rfl⟩; rwa [Circle.arg_exp (by linarith [hθ.1, hθ.2]) (hθ.2.trans hε)]

/-- For `ε ≤ 0`, `halfOpenArc ε` is empty. -/
theorem halfOpenArc_eq_empty {ε : ℝ} (hε : ε ≤ 0) : halfOpenArc ε = ∅ := by
  rw [halfOpenArc_def, Set.Ioc_eq_empty (by linarith), Set.image_empty]

/-- At `ε = π`, `halfOpenArc π` covers all of `Circle`. -/
@[simp] theorem halfOpenArc_pi : halfOpenArc Real.pi = Set.univ :=
  Set.eq_univ_of_forall fun z ↦ ⟨(z : ℂ).arg, Complex.arg_mem_Ioc (z : ℂ), Circle.exp_arg z⟩

/-- Monotonicity of `halfOpenArc` in `ε`. -/
theorem halfOpenArc_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : halfOpenArc ε₁ ⊆ halfOpenArc ε₂ :=
  Set.image_mono (Set.Ioc_subset_Ioc (neg_le_neg h) h)

/-- For `π ≤ ε`, `halfOpenArc ε` equals `Set.univ`. -/
theorem halfOpenArc_eq_univ {ε : ℝ} (hε : Real.pi ≤ ε) : halfOpenArc ε = Set.univ :=
  Set.eq_univ_of_univ_subset (halfOpenArc_pi ▸ halfOpenArc_mono hε)

/-- Measurability of the principal argument `z ↦ (z : ℂ).arg` on `Circle`. -/
@[scoped fun_prop] theorem measurable_coe_arg : Measurable (fun z : Circle ↦ (z : ℂ).arg) :=
  Complex.measurable_arg.comp measurable_subtype_coe

/-- Every half-open arc `halfOpenArc ε` is Borel measurable on `Circle`. -/
theorem measurableSet_halfOpenArc (ε : ℝ) : MeasurableSet (halfOpenArc ε) := by
  rcases le_or_gt ε Real.pi with hε | hε
  · rw [show halfOpenArc ε = (fun z : Circle ↦ (z : ℂ).arg) ⁻¹' Set.Ioc (-ε) ε from
      Set.ext fun z ↦ mem_halfOpenArc_iff hε z]
    exact measurable_coe_arg measurableSet_Ioc
  · rw [halfOpenArc_eq_univ hε.le]; exact MeasurableSet.univ

/-- For `0 < ε`, `1 : Circle` lies in `halfOpenArc ε`. -/
theorem one_mem_halfOpenArc {ε : ℝ} (hε : 0 < ε) : (1 : Circle) ∈ halfOpenArc ε :=
  ⟨0, ⟨neg_lt_zero.2 hε, hε.le⟩, Circle.exp_zero⟩

/-- Pulling back `{1} ∪ {e^{iθ} : θ ∈ (-π, -γ] ∪ (γ, π]}` along `((↑) : Circle → ℂ)` yields
`{1} ∪ (halfOpenArc γ)ᶜ` whenever `0 < γ < π`. -/
theorem preimage_coe_spectralGapSet {γ : ℝ} (hγ₀ : 0 < γ) (hγπ : γ < Real.pi) :
    (((↑) : Circle → ℂ) ⁻¹'
      ({1} ∪ (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) ''
        (Set.Ioc (-Real.pi) (-γ) ∪ Set.Ioc γ Real.pi))) = {1} ∪ (halfOpenArc γ)ᶜ := by
  refine Set.ext fun z ↦ ⟨?_, ?_⟩
  · rintro (hz1 | ⟨θ, hθ, hθz⟩)
    · exact Or.inl (Subtype.ext hz1)
    · right; let z' : Circle := z; intro hmem
      have harg := (mem_halfOpenArc_iff hγπ.le z').1 hmem
      have hθ_Ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
        rcases hθ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨h₁, (h₂.trans (neg_nonpos.2 hγ₀.le)).trans (hγ₀.le.trans hγπ.le)⟩
        · exact ⟨(neg_lt_zero.2 Real.pi_pos).trans (hγ₀.trans h₁), h₂⟩
      have hθ_eq : θ = (z' : ℂ).arg := (Circle.arg_exp hθ_Ioc.1 hθ_Ioc.2).symm.trans
        (congrArg (fun w : Circle ↦ (w : ℂ).arg) (Subtype.ext hθz : Circle.exp θ = z'))
      rcases hθ with ⟨_, h₂⟩ | ⟨h₁, _⟩ <;> linarith [harg.1, harg.2]
  · rintro (rfl | hz)
    · exact Or.inl rfl
    · right; let z' : Circle := z
      have hz' : (z' : ℂ).arg ∉ Set.Ioc (-γ) γ :=
        fun h ↦ hz ((mem_halfOpenArc_iff hγπ.le z').2 h)
      refine ⟨(z' : ℂ).arg, ?_, congrArg Subtype.val (Circle.exp_arg z')⟩
      have harg := Complex.arg_mem_Ioc (z' : ℂ)
      rcases le_or_gt (z' : ℂ).arg (-γ) with hle | hgt
      · exact Or.inl ⟨harg.1, hle⟩
      · exact Or.inr ⟨lt_of_not_ge fun hle ↦ hz' ⟨hgt, hle⟩, harg.2⟩

/-- The principal-argument map `z ↦ (z : ℂ).arg` is a measurable embedding `Circle → ℝ`. -/
theorem measurableEmbedding_coe_arg : MeasurableEmbedding (fun z : Circle ↦ (z : ℂ).arg) where
  injective := Circle.injective_arg
  measurable := measurable_coe_arg
  measurableSet_image' s hs := by
    have himg : (fun z : Circle ↦ (z : ℂ).arg) '' s =
        Set.Ioc (-Real.pi) Real.pi ∩ Circle.exp ⁻¹' s := by
      ext θ
      refine ⟨fun ⟨z, hz, hθ⟩ ↦ hθ ▸ ⟨Complex.arg_mem_Ioc (z : ℂ), by simpa [Circle.exp_arg]⟩,
        fun ⟨⟨hθ₁, hθ₂⟩, hθs⟩ ↦ ⟨Circle.exp θ, hθs, Circle.arg_exp hθ₁ hθ₂⟩⟩
    rw [himg]; exact measurableSet_Ioc.inter (Circle.exp.continuous.measurable hs)

/-- Angle pullback measure `f^* μ` on `ℝ` (supported on `(-π, π]`) of a Borel measure `μ` on
`Circle` along `θ ↦ e^{iθ}` on `(-π, π]`, defined via `Measure.map (fun z ↦ (z : ℂ).arg) μ`. -/
noncomputable def argPullbackMeasure (μ : Measure Circle) : Measure ℝ :=
  Measure.map (fun z : Circle ↦ (z : ℂ).arg) μ

/-- Definitional characterization of `argPullbackMeasure`. -/
theorem argPullbackMeasure_def (μ : Measure Circle) :
    argPullbackMeasure μ = Measure.map (fun z : Circle ↦ (z : ℂ).arg) μ := (rfl)

/-- The angle pullback of a finite Borel measure on `Circle` is finite. -/
instance instIsFiniteMeasureArgPullbackMeasure (μ : Measure Circle) [IsFiniteMeasure μ] :
    IsFiniteMeasure (argPullbackMeasure μ) := by rw [argPullbackMeasure_def]; infer_instance

/-- The angle pullback measure vanishes outside `(-π, π]`. -/
theorem argPullbackMeasure_compl_Ioc_pi (μ : Measure Circle) :
    argPullbackMeasure μ (Set.Ioc (-Real.pi) Real.pi)ᶜ = 0 := by
  rw [argPullbackMeasure_def, Measure.map_apply measurable_coe_arg measurableSet_Ioc.compl,
    show (fun z : Circle ↦ (z : ℂ).arg) ⁻¹' (Set.Ioc (-Real.pi) Real.pi)ᶜ = ∅ by
      ext z; simp [Complex.arg_mem_Ioc (z : ℂ)], measure_empty]

/-- Restricting `argPullbackMeasure μ` to `(-π, π]` leaves it unchanged. -/
@[simp] theorem restrict_Ioc_pi_argPullbackMeasure (μ : Measure Circle) :
    (argPullbackMeasure μ).restrict (Set.Ioc (-Real.pi) Real.pi) = argPullbackMeasure μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (argPullbackMeasure_compl_Ioc_pi μ))

/-- For `ε ≤ π`, `argPullbackMeasure μ (Set.Ioc (-ε) ε)` equals `μ (halfOpenArc ε)`. -/
theorem argPullbackMeasure_Ioc {ε : ℝ} (hε : ε ≤ Real.pi) (μ : Measure Circle) :
    argPullbackMeasure μ (Set.Ioc (-ε) ε) = μ (halfOpenArc ε) := by
  rw [argPullbackMeasure_def, Measure.map_apply measurable_coe_arg measurableSet_Ioc]
  exact congrArg (⇑μ) (Set.ext fun z ↦ (mem_halfOpenArc_iff hε z).symm)

/-- Total mass preservation for `argPullbackMeasure` in `ℝ≥0∞`. -/
@[simp] theorem argPullbackMeasure_univ (μ : Measure Circle) :
    argPullbackMeasure μ Set.univ = μ Set.univ := by
  rw [argPullbackMeasure_def, Measure.map_apply measurable_coe_arg MeasurableSet.univ,
    Set.preimage_univ]

/-- Real total mass preservation for `argPullbackMeasure`. -/
@[simp] theorem argPullbackMeasure_real_univ (μ : Measure Circle) :
    (argPullbackMeasure μ).real Set.univ = μ.real Set.univ := by simp [measureReal_def]

/-- Integrability against `argPullbackMeasure μ` is equivalent to integrability of `z ↦ g z.arg`
against `μ`. -/
theorem integrable_argPullbackMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Circle} {g : ℝ → E} :
    Integrable g (argPullbackMeasure μ) ↔ Integrable (fun z : Circle ↦ g (z : ℂ).arg) μ :=
  argPullbackMeasure_def μ ▸ measurableEmbedding_coe_arg.integrable_map_iff

/-- Change of variables for Bochner integrals over `ℝ` against `argPullbackMeasure μ`. -/
theorem integral_argPullbackMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Circle) (g : ℝ → E) :
    ∫ θ : ℝ, g θ ∂(argPullbackMeasure μ) = ∫ z : Circle, g (z : ℂ).arg ∂μ :=
  argPullbackMeasure_def μ ▸ measurableEmbedding_coe_arg.integral_map g

/-- Change of variables for Bochner integrals over `(-π, π]` against `argPullbackMeasure μ`. -/
theorem setIntegral_Ioc_pi_argPullbackMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Circle) (g : ℝ → E) :
    ∫ θ in Set.Ioc (-Real.pi) Real.pi, g θ ∂(argPullbackMeasure μ) =
      ∫ z : Circle, g (z : ℂ).arg ∂μ := by
  rw [restrict_Ioc_pi_argPullbackMeasure, integral_argPullbackMeasure]

/-- Chord-length identity `‖e^{iθ} - 1‖ = 2 |sin(θ / 2)|` on `Circle`. -/
theorem norm_exp_sub_one (θ : ℝ) : ‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsplit : (Circle.exp θ : ℂ) - 1 =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I) := by
    have hθ : ((θ : ℂ) * Complex.I) =
        (((θ / 2 : ℝ) : ℂ) * Complex.I) + (((θ / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have hdiff : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) =
        ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [show -(((θ / 2 : ℝ) : ℂ) * Complex.I) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [Circle.coe_exp, ← hdiff, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, hθ]
  rw [hsplit, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, one_mul, mul_one]

/-- Sine-quotient representation of `‖((e^{iθ})^K - 1) / (e^{iθ} - 1)‖^2` on `(-π, π] \ {0}`. -/
theorem norm_sq_exp_pow_sub_one_div {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi \ {0}) (K : ℕ) :
    ‖((Circle.exp θ : ℂ) ^ K - 1) / ((Circle.exp θ : ℂ) - 1)‖ ^ 2 =
      |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 := by
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hθ.2 with hlt | hgt
    · exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hθ.1.1]))
    · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [hθ.1.2, Real.pi_pos]))
  have hpow : ((Circle.exp θ : ℂ) ^ K) = (Circle.exp (θ * (K : ℝ)) : ℂ) := by
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, mul_comm]
  rw [hpow, norm_div, norm_exp_sub_one, norm_exp_sub_one, abs_div]
  congr 1; have habs_ne : |Real.sin (θ / 2)| ≠ 0 := abs_ne_zero.2 hsin_ne; field_simp [habs_ne]

/-- Lower pointwise scaling exponent `d_μ^-(1)` in `EReal` of `μ` at `z = 1`. -/
noncomputable def lowerPointwiseExpAtOne (μ : Measure Circle) : EReal := by
  classical exact if ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε) then
    (Filter.liminf (fun ε : ℝ ↦ ((Real.log (μ.real (halfOpenArc ε)) / Real.log ε) : EReal))
      (𝓝[>] (0 : ℝ))) else ⊤

/-- Definitional characterization of `lowerPointwiseExpAtOne`. -/
theorem lowerPointwiseExpAtOne_def (μ : Measure Circle) :
    lowerPointwiseExpAtOne μ = by
      classical exact if ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε) then
        (Filter.liminf (fun ε : ℝ ↦ ((Real.log (μ.real (halfOpenArc ε)) / Real.log ε) : EReal))
          (𝓝[>] (0 : ℝ))) else ⊤ := (rfl)

/-- Upper pointwise scaling exponent `d_μ^+(1)` in `EReal` of `μ` at `z = 1`. -/
noncomputable def upperPointwiseExpAtOne (μ : Measure Circle) : EReal := by
  classical exact if ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε) then
    (Filter.limsup (fun ε : ℝ ↦ ((Real.log (μ.real (halfOpenArc ε)) / Real.log ε) : EReal))
      (𝓝[>] (0 : ℝ))) else ⊤

/-- Definitional characterization of `upperPointwiseExpAtOne`. -/
theorem upperPointwiseExpAtOne_def (μ : Measure Circle) :
    upperPointwiseExpAtOne μ = by
      classical exact if ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε) then
        (Filter.limsup (fun ε : ℝ ↦ ((Real.log (μ.real (halfOpenArc ε)) / Real.log ε) : EReal))
          (𝓝[>] (0 : ℝ))) else ⊤ := (rfl)

/-- Evaluation of `lowerPointwiseExpAtOne μ` when `μ (halfOpenArc ε) > 0` for all small `ε > 0`. -/
theorem lowerPointwiseExpAtOne_of_eventually_pos {μ : Measure Circle}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)) :
    lowerPointwiseExpAtOne μ =
      Filter.liminf (fun ε : ℝ ↦ ((Real.log (μ.real (halfOpenArc ε)) / Real.log ε) : EReal))
        (𝓝[>] (0 : ℝ)) := by classical simp [lowerPointwiseExpAtOne_def, h]

/-- Evaluation of `upperPointwiseExpAtOne μ` when `μ (halfOpenArc ε) > 0` for all small `ε > 0`. -/
theorem upperPointwiseExpAtOne_of_eventually_pos {μ : Measure Circle}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)) :
    upperPointwiseExpAtOne μ =
      Filter.limsup (fun ε : ℝ ↦ ((Real.log (μ.real (halfOpenArc ε)) / Real.log ε) : EReal))
        (𝓝[>] (0 : ℝ)) := by classical simp [upperPointwiseExpAtOne_def, h]

/-- Value `⊤` of `lowerPointwiseExpAtOne μ` when `μ (halfOpenArc ε)` is not eventually positive. -/
theorem lowerPointwiseExpAtOne_of_not_eventually_pos {μ : Measure Circle}
    (h : ¬ ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)) :
    lowerPointwiseExpAtOne μ = ⊤ := by classical simp [lowerPointwiseExpAtOne_def, h]

/-- Value `⊤` of `upperPointwiseExpAtOne μ` when `μ (halfOpenArc ε)` is not eventually positive. -/
theorem upperPointwiseExpAtOne_of_not_eventually_pos {μ : Measure Circle}
    (h : ¬ ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)) :
    upperPointwiseExpAtOne μ = ⊤ := by classical simp [upperPointwiseExpAtOne_def, h]

/-- `lowerPointwiseExpAtOne μ` never exceeds `upperPointwiseExpAtOne μ`. -/
theorem lowerPointwiseExpAtOne_le_upperPointwiseExpAtOne (μ : Measure Circle) :
    lowerPointwiseExpAtOne μ ≤ upperPointwiseExpAtOne μ := by
  classical
  by_cases h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)
  · rw [lowerPointwiseExpAtOne_of_eventually_pos h, upperPointwiseExpAtOne_of_eventually_pos h]
    exact Filter.liminf_le_limsup
  · rw [upperPointwiseExpAtOne_of_not_eventually_pos h]; exact le_top

/-- If `upperPointwiseExpAtOne μ < ⊤`, then `0 < μ (halfOpenArc ε)` for every `ε > 0`. -/
theorem measure_halfOpenArc_pos_of_upperPointwiseExpAtOne_lt_top {μ : Measure Circle}
    (h : upperPointwiseExpAtOne μ < ⊤) {ε : ℝ} (hε : 0 < ε) : 0 < μ (halfOpenArc ε) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc δ) := by
    by_contra hnot; rw [upperPointwiseExpAtOne_of_not_eventually_pos hnot] at h; exact lt_irrefl _ h
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  exact (hsub ⟨lt_min hε (half_pos hδ₀), (min_le_right _ _).trans_lt (half_lt_self hδ₀)⟩).trans_le
    (measure_mono (halfOpenArc_mono (min_le_left _ _)))

section FiniteMeasurePointwiseExp

variable {μ : Measure Circle} [IsFiniteMeasure μ]

/-- For every finite Borel measure `μ` on `Circle`, `0 ≤ lowerPointwiseExpAtOne μ`. -/
theorem lowerPointwiseExpAtOne_nonneg : 0 ≤ lowerPointwiseExpAtOne μ := by
  classical
  by_cases h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)
  · rw [lowerPointwiseExpAtOne_of_eventually_pos h]
    let c : ℝ := Real.log (μ.real Set.univ)
    have hlim_real : Tendsto (fun ε : ℝ ↦ c / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
    have hlim_ereal :
        Tendsto (fun ε : ℝ ↦ ((c / Real.log ε : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) :=
      EReal.tendsto_coe.2 hlim_real
    rw [← hlim_ereal.liminf_eq]; refine Filter.liminf_le_liminf ?_
    filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with ε hε_pos ⟨hε₀, hε₁⟩
    rw [← EReal.coe_div, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonpos_of_le (Real.log_neg hε₀ hε₁).le
      (Real.log_le_log (ENNReal.toReal_pos hε_pos.ne' (measure_ne_top μ _))
        (measureReal_mono (Set.subset_univ _)))
  · rw [lowerPointwiseExpAtOne_of_not_eventually_pos h]; exact le_top

/-- For every finite Borel measure `μ` on `Circle`, `0 ≤ upperPointwiseExpAtOne μ`. -/
theorem upperPointwiseExpAtOne_nonneg : 0 ≤ upperPointwiseExpAtOne μ :=
  lowerPointwiseExpAtOne_nonneg.trans (lowerPointwiseExpAtOne_le_upperPointwiseExpAtOne μ)

/-- If `upperPointwiseExpAtOne μ < ⊤` for finite `μ`, then `0 < μ.real (halfOpenArc ε)` (`ε > 0`).
-/
theorem measureReal_halfOpenArc_pos_of_upperPointwiseExpAtOne_lt_top
    (h : upperPointwiseExpAtOne μ < ⊤) {ε : ℝ} (hε : 0 < ε) : 0 < μ.real (halfOpenArc ε) :=
  ENNReal.toReal_pos (measure_halfOpenArc_pos_of_upperPointwiseExpAtOne_lt_top h hε).ne'
    (measure_ne_top μ _)

end FiniteMeasurePointwiseExp

/-! ### Ergodic averages, fixed-point projection, reduced operator, and irregular set -/

section ErgodicOperators

open ContinuousLinearMap

section ErgodicAvgOp

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Discrete ergodic average operator `(1 / K) ∑_{j = 0}^{K - 1} U ^ j` of `U : H →L[ℂ] H`. -/
noncomputable def ergodicAvgOp (U : H →L[ℂ] H) (K : ℕ) : H →L[ℂ] H :=
  (K : ℂ)⁻¹ • ∑ j ∈ Finset.range K, U ^ j

/-- Definitional characterization of `ergodicAvgOp`. -/
theorem ergodicAvgOp_def (U : H →L[ℂ] H) (K : ℕ) :
    ergodicAvgOp U K = (K : ℂ)⁻¹ • ∑ j ∈ Finset.range K, U ^ j := (rfl)

/-- Pointwise evaluation of `ergodicAvgOp U K`. -/
@[simp, grind =] theorem ergodicAvgOp_apply (U : H →L[ℂ] H) (K : ℕ) (ψ : H) :
    ergodicAvgOp U K ψ = (K : ℂ)⁻¹ • ∑ j ∈ Finset.range K, (U ^ j) ψ := by
  rw [ergodicAvgOp_def, smul_apply, sum_apply]

/-- Applying `ergodicAvgOp U K` to `ψ` agrees with `birkhoffAverage ℂ U id K ψ`. -/
theorem ergodicAvgOp_apply_eq_birkhoffAverage (U : H →L[ℂ] H) (K : ℕ) (ψ : H) :
    ergodicAvgOp U K ψ = birkhoffAverage ℂ U _root_.id K ψ := by
  rw [ergodicAvgOp_apply, birkhoffAverage, birkhoffSum]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; clear hj
  induction j with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ', Function.comp_apply, id_eq]; rfl

end ErgodicAvgOp

section SpectralErgodic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral projection `P^U({1})` onto `{φ ∈ H : U φ = φ}` for a unitary operator `U`. -/
noncomputable def invariantProj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) : H →L[ℂ] H :=
  (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1)

/-- Definitional characterization of `invariantProj`. -/
theorem invariantProj_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    invariantProj U hU = (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1) := (rfl)

/-- `invariantProj U hU` equals `(LinearMap.eqLocus U.toLinearMap 1).starProjection`. -/
theorem invariantProj_eq_starProjection_eqLocus (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    invariantProj U hU = (LinearMap.eqLocus U.toLinearMap 1).starProjection :=
  invariantProj_def U hU ▸ U.circleSpectralPVM_proj_one_eq_starProjection_eqLocus hU

/-- The range of `invariantProj U hU` is `LinearMap.eqLocus U.toLinearMap 1`. -/
theorem range_invariantProj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    (invariantProj U hU).range = LinearMap.eqLocus U.toLinearMap 1 := by
  rw [invariantProj_def, ← U.ker_sub_smul_eq_range_circleSpectralPVM_singleton hU 1]
  ext ψ; simp [LinearMap.mem_ker, LinearMap.mem_eqLocus, sub_eq_zero]

/-- Composing `U` on the left with `invariantProj U hU` fixes `invariantProj U hU`. -/
theorem comp_invariantProj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.comp (invariantProj U hU) = invariantProj U hU :=
  invariantProj_def U hU ▸ U.comp_circleSpectralPVM_proj_one hU

/-- Composing `invariantProj U hU` with `U` on the right fixes `invariantProj U hU`. -/
theorem invariantProj_comp (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    (invariantProj U hU).comp U = invariantProj U hU :=
  invariantProj_def U hU ▸ U.circleSpectralPVM_proj_one_comp hU

/-- Idempotence of `invariantProj U hU` as an operator product. -/
theorem invariantProj_idem (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    invariantProj U hU * invariantProj U hU = invariantProj U hU :=
  invariantProj_def U hU ▸ (U.circleSpectralPVM hU).proj_idem {1} (measurableSet_singleton 1)

/-- Applying `invariantProj U hU` twice equals applying it once. -/
@[simp, grind =] theorem invariantProj_apply_self (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ψ : H) : invariantProj U hU (invariantProj U hU ψ) = invariantProj U hU ψ :=
  invariantProj_def U hU ▸
    (U.circleSpectralPVM hU).proj_apply_proj {1} (measurableSet_singleton 1) ψ

/-- Subtracting `invariantProj U hU ψ` does not increase the norm of `ψ`. -/
theorem norm_sub_invariantProj_le (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) :
    ‖ψ - invariantProj U hU ψ‖ ≤ ‖ψ‖ := by
  have hcompl : ψ - invariantProj U hU ψ =
      (U.circleSpectralPVM hU).proj ({1} : Set Circle)ᶜ (measurableSet_singleton 1).compl ψ := by
    rw [(U.circleSpectralPVM hU).proj_compl {1} (measurableSet_singleton 1), sub_apply, id_apply,
      invariantProj_def]
  rw [hcompl]; exact (U.circleSpectralPVM hU).norm_proj_apply_le _ _ ψ

/-- Subtracting `invariantProj U hU ψ` kills the atom at `1` in `(U.circleSpectralPVM hU).diag`. -/
theorem circleSpectralPVM_diag_sub_invariantProj_singleton_one (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) :
    ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) {1} = 0 :=
  invariantProj_def U hU ▸ U.circleSpectralPVM_diag_sub_proj_singleton_apply_singleton hU 1 ψ

private lemma pow_apply_invariantProj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (j : ℕ)
    (ψ : H) : (U ^ j) (invariantProj U hU ψ) = invariantProj U hU ψ := by
  induction j with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]; exact DFunLike.congr_fun (comp_invariantProj U hU) ψ

/-- For `K ≥ 1`, `ergodicAvgOp U K (ψ - invariantProj U hU ψ)` equals
`ergodicAvgOp U K ψ - invariantProj U hU ψ`. -/
theorem ergodicAvgOp_sub_invariantProj_apply (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ψ : H) {K : ℕ} (hK : 1 ≤ K) :
    ergodicAvgOp U K (ψ - invariantProj U hU ψ) = ergodicAvgOp U K ψ - invariantProj U hU ψ := by
  have hK₀ : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hK)
  rw [map_sub]; congr 1; rw [ergodicAvgOp_apply]
  have hsum : (∑ j ∈ Finset.range K, (U ^ j) (invariantProj U hU ψ)) =
      (K : ℂ) • invariantProj U hU ψ := by
    trans ∑ _j ∈ Finset.range K, invariantProj U hU ψ
    · exact Finset.sum_congr rfl fun j _ ↦ pow_apply_invariantProj U hU j ψ
    · rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, smul_smul, inv_mul_cancel₀ hK₀, one_smul]

/-- Reduced operator `L = U P^U(Circle \ {1})` of a unitary operator `U : H →L[ℂ] H`. -/
noncomputable def reducedUnitary (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) : H →L[ℂ] H :=
  U.comp ((U.circleSpectralPVM hU).proj ({1} : Set Circle)ᶜ (measurableSet_singleton 1).compl)

/-- Definitional characterization of `reducedUnitary`. -/
theorem reducedUnitary_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    reducedUnitary U hU =
      U.comp ((U.circleSpectralPVM hU).proj ({1} : Set Circle)ᶜ
        (measurableSet_singleton 1).compl) := (rfl)

/-- For every `j ≥ 1`, `(reducedUnitary U hU) ^ j = U ^ j - invariantProj U hU`. -/
theorem pow_reducedUnitary (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) {j : ℕ} (hj : 1 ≤ j) :
    (reducedUnitary U hU) ^ j = U ^ j - invariantProj U hU := by
  rw [reducedUnitary_def, invariantProj_def]
  exact U.pow_comp_circleSpectralPVM_proj_compl_one hU hj

/-- If `1 : ℂ` is an accumulation point of `spectrum ℂ U`, `1 ∈ spectrum ℂ (reducedUnitary U hU)`.
-/
theorem one_mem_spectrum_reducedUnitary_of_accPt (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ U))) : (1 : ℂ) ∈ spectrum ℂ (reducedUnitary U hU) :=
  reducedUnitary_def U hU ▸
    U.mem_spectrum_comp_circleSpectralPVM_proj_compl_singleton_of_accPt hU (w := 1) hacc

/-- Set `𝒢(U)` of vectors `ψ : H` with `limsup K^ε ‖A_K ψ - ψ^*‖^2 = ⊤` and
`liminf K^{2 - ε} ‖A_K ψ - ψ^*‖^2 = 0` for all `ε > 0`. -/
def ergodicIrregularSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) : Set H :=
  {ψ : H | ∀ ε : ℝ, 0 < ε →
    Filter.limsup (fun K : ℕ ↦
      (((K : ℝ) ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal)) atTop = ⊤ ∧
    Filter.liminf (fun K : ℕ ↦
      (((K : ℝ) ^ (2 - ε) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop = 0}

/-- Definitional characterization of `ergodicIrregularSet`. -/
theorem ergodicIrregularSet_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    ergodicIrregularSet U hU = {ψ : H | ∀ ε : ℝ, 0 < ε →
      Filter.limsup (fun K : ℕ ↦
        (((K : ℝ) ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal)) atTop = ⊤ ∧
      Filter.liminf (fun K : ℕ ↦
        (((K : ℝ) ^ (2 - ε) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
        atTop = 0} := (rfl)

/-- Membership characterization for `ergodicIrregularSet U hU`. -/
@[simp, grind =] theorem mem_ergodicIrregularSet_iff (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) : ψ ∈ ergodicIrregularSet U hU ↔ ∀ ε : ℝ, 0 < ε →
      Filter.limsup (fun K : ℕ ↦
        (((K : ℝ) ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal)) atTop = ⊤ ∧
      Filter.liminf (fun K : ℕ ↦
        (((K : ℝ) ^ (2 - ε) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
        atTop = 0 := Iff.rfl

/-! ### von Neumann's Ergodic Theorem, von Neumann's Lemma, and Spectral-Gap Rate -/

private lemma opNorm_le_one_of_mem_unitary (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖U‖ ≤ 1 := by
  refine U.opNorm_le_bound zero_le_one fun x ↦ ?_
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, (Unitary.mem_iff.1 hU).1,
      one_apply_eq_self, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le

/-- **von Neumann's Mean Ergodic Theorem** for unitary operators: for every `ψ : H`,
`ergodicAvgOp U K ψ` converges in norm to `invariantProj U hU ψ` as `K → ∞`. -/
theorem tendsto_ergodicAvgOp_invariantProj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ψ : H) : Tendsto (fun K : ℕ ↦ ergodicAvgOp U K ψ) atTop (𝓝 (invariantProj U hU ψ)) := by
  have hlim := U.tendsto_birkhoffAverage_orthogonalProjection
    (opNorm_le_one_of_mem_unitary U hU) ψ
  have hproj : ((U.eqLocus (1 : H →L[ℂ] H)).orthogonalProjectionOnto ψ : H) =
      invariantProj U hU ψ := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, invariantProj_eq_starProjection_eqLocus U hU]
    rfl
  rw [hproj] at hlim
  exact hlim.congr fun K ↦ (ergodicAvgOp_apply_eq_birkhoffAverage U K ψ).symm

/-- **von Neumann's spectral integral identity** on `Circle`: for every `ψ : H` and `K ≥ 1`,
`‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2` equals `(1 / K^2)` times the integral of
`‖(z^K - 1) / (z - 1)‖^2` against `(U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)`. -/
theorem norm_sq_ergodicAvgOp_sub_invariantProj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ψ : H) {K : ℕ} (hK : 1 ≤ K) :
    ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 =
      (1 / (K : ℝ) ^ 2) *
        ∫ z : Circle, ‖((z : ℂ) ^ K - 1) / ((z : ℂ) - 1)‖ ^ 2
          ∂((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  let φ : H := ψ - invariantProj U hU ψ
  let pC : C(Circle, ℂ) := ⟨fun z : Circle ↦ ∑ j ∈ Finset.range K, (z : ℂ) ^ j, by fun_prop⟩
  have hint_eq :
      (U.circleSpectralPVM hU).integral (TauCeti.BoundedBorelFunction.ofContinuousMap pC) =
        ∑ j ∈ Finset.range K, U ^ j := by
    have hpC : pC = ∑ j ∈ Finset.range K, ⟨fun z : Circle ↦ (z : ℂ) ^ j, by fun_prop⟩ := by
      ext z; simp [pC]
    rw [hpC, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ U.integral_circleSpectralPVM_pow hU j
  have hvec : ergodicAvgOp U K ψ - invariantProj U hU ψ =
      (K : ℂ)⁻¹ • (U.circleSpectralPVM hU).integral
        (TauCeti.BoundedBorelFunction.ofContinuousMap pC) φ := by
    rw [← ergodicAvgOp_sub_invariantProj_apply U hU ψ hK, ergodicAvgOp_def, ← hint_eq, smul_apply]
  rw [hvec, norm_smul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow, ← one_div,
    U.norm_sq_integral_circleSpectralPVM_apply hU _ φ]; congr 1
  have hae : ∀ᵐ z ∂(U.circleSpectralPVM hU).diag φ, z ≠ (1 : Circle) := by
    rw [ae_iff, show {z : Circle | ¬ z ≠ (1 : Circle)} = {1} by ext z; simp]
    exact circleSpectralPVM_diag_sub_invariantProj_singleton_one U hU ψ
  refine integral_congr_ae ?_; filter_upwards [hae] with z hz
  rw [TauCeti.BoundedBorelFunction.ofContinuousMap_apply]
  exact congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) (geom_sum_eq (fun h ↦ hz (Subtype.ext h)) K)

/-- **von Neumann's spectral integral identity in angle coordinates**: for every `ψ : H` and
`K ≥ 1`, `‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2` equals `(1 / K^2)` times the integral
over `(-π, π]` of `|sin(θ K / 2) / sin(θ / 2)|^2` against the angle pullback of
`(U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)`. -/
theorem norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {K : ℕ} (hK : 1 ≤ K) :
    ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 = (1 / (K : ℝ) ^ 2) *
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
        ∂(argPullbackMeasure
          ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ))) := by
  let φ : H := ψ - invariantProj U hU ψ
  rw [norm_sq_ergodicAvgOp_sub_invariantProj U hU ψ hK,
    setIntegral_Ioc_pi_argPullbackMeasure]; congr 1
  have hae : ∀ᵐ z ∂(U.circleSpectralPVM hU).diag φ, z ≠ (1 : Circle) := by
    rw [ae_iff, show {z : Circle | ¬ z ≠ (1 : Circle)} = {1} by ext z; simp]
    exact circleSpectralPVM_diag_sub_invariantProj_singleton_one U hU ψ
  refine integral_congr_ae ?_; filter_upwards [hae] with z hz
  simpa [Circle.exp_arg] using norm_sq_exp_pow_sub_one_div
    ⟨Complex.arg_mem_Ioc (z : ℂ), fun h0 ↦ hz (Circle.arg_eq_zero.1 h0)⟩ K

private lemma sin_quotient_sq_le_of_mem_gap {γ : ℝ} (hγ₀ : 0 < γ) (K : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) (-γ) ∪ Set.Ioc γ Real.pi) :
    |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 ≤ (4 / γ) ^ 2 := by
  have habs : γ / 2 ≤ |θ / 2| ∧ |θ / 2| ≤ Real.pi / 2 := by
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    rw [abs_div, h2]; rcases hθ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hsin_γ : γ / 4 ≤ Real.sin (γ / 2) :=
    ((div_le_div_of_nonneg_left hγ₀.le Real.pi_pos Real.pi_le_four).trans_eq (by field_simp)).trans
      (Real.mul_le_sin (by positivity : 0 ≤ γ / 2) (habs.1.trans habs.2))
  have hsin_mono : Real.sin (γ / 2) ≤ |Real.sin (θ / 2)| := by
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg (θ / 2)) (by linarith [Real.pi_pos])
    have habs_sin : |Real.sin (θ / 2)| = Real.sin |θ / 2| := by
      rcases le_or_gt 0 (θ / 2) with h0 | h0
      · rw [abs_of_nonneg h0] at hnn ⊢; exact abs_of_nonneg hnn
      · rw [abs_of_neg h0] at hnn ⊢; rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hnn]
    rw [habs_sin]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) habs.2 habs.1
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2; rw [abs_div]
  exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity)
    (hsin_γ.trans hsin_mono)).trans_eq (by field_simp [hγ₀.ne'])

/-- **von Neumann's Ergodic Theorem with a spectral gap at `z = 1`**: if `0 < γ < π` and
`spectrum ℂ U ⊆ {1} ∪ {e^{iθ} : θ ∈ (-π, -γ] ∪ (γ, π]}`, then for every `K ≥ 1`,
`‖ergodicAvgOp U K - invariantProj U hU‖ ≤ 4 / (γ * K)`. -/
theorem norm_ergodicAvgOp_sub_invariantProj_le_of_spectral_gap (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {γ : ℝ} (hγ₀ : 0 < γ) (hγπ : γ < Real.pi)
    (hgap : spectrum ℂ U ⊆ {1} ∪
      (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) '' (Set.Ioc (-Real.pi) (-γ) ∪ Set.Ioc γ Real.pi))
    {K : ℕ} (hK : 1 ≤ K) :
    ‖ergodicAvgOp U K - invariantProj U hU‖ ≤ 4 / (γ * (K : ℝ)) := by
  have := U.isStarNormal_of_mem_unitary hU
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  refine (ergodicAvgOp U K - invariantProj U hU).opNorm_le_bound (by positivity) fun ψ ↦ ?_
  rw [sub_apply]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  let φ : H := ψ - invariantProj U hU ψ
  let μ : Measure Circle := (U.circleSpectralPVM hU).diag φ
  let ν : Measure ℝ := argPullbackMeasure μ
  have hμ_diff : μ (halfOpenArc γ \ {1}) = 0 := by
    have hmeas : MeasurableSet (halfOpenArc γ \ {1}) :=
      (measurableSet_halfOpenArc γ).diff (measurableSet_singleton 1)
    rw [show μ = (U.circleSpectralPVM hU).diag φ from rfl, U.circleSpectralPVM_diag hU φ,
      Measure.map_apply (U.measurable_spectrumToCircle hU) hmeas]
    have hempty : U.spectrumToCircle hU ⁻¹' (halfOpenArc γ \ {1}) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun w hw ↦ ?_
      have hw_gap : U.spectrumToCircle hU w ∈ ({1} ∪ (halfOpenArc γ)ᶜ : Set Circle) :=
        preimage_coe_spectralGapSet hγ₀ hγπ ▸
          hgap ((U.coe_spectrumToCircle hU w).symm ▸ w.2)
      exact hw_gap.elim hw.2 fun hwc ↦ hwc hw.1
    rw [hempty, measure_empty]
  have hμ_arc : μ (halfOpenArc γ) = 0 := by
    have hsub : halfOpenArc γ ⊆ (halfOpenArc γ \ {1}) ∪ {1} := fun z hz ↦ by
      by_cases hz1 : z = 1
      · exact Or.inr (Set.mem_singleton_iff.2 hz1)
      · exact Or.inl ⟨hz, hz1⟩
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
    rw [hμ_diff, circleSpectralPVM_diag_sub_invariantProj_singleton_one U hU ψ, add_zero]
  have hν_gap_compl : ν (Set.Ioc (-Real.pi) (-γ) ∪ Set.Ioc γ Real.pi)ᶜ = 0 := by
    have hcov : (Set.Ioc (-Real.pi) (-γ) ∪ Set.Ioc γ Real.pi)ᶜ ⊆
        (Set.Ioc (-Real.pi) Real.pi)ᶜ ∪ Set.Ioc (-γ) γ := fun θ hθ ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Ioc, not_or, not_and] at hθ ⊢
      exact if hpi : -Real.pi < θ ∧ θ ≤ Real.pi then
        Or.inr ⟨lt_of_not_ge (hθ.1 hpi.1), le_of_not_gt fun hc ↦ hθ.2 hc hpi.2⟩
      else Or.inl fun h1 h2 ↦ hpi ⟨h1, h2⟩
    refine le_antisymm ((measure_mono hcov).trans ((measure_union_le _ _).trans ?_)) zero_le
    rw [argPullbackMeasure_compl_Ioc_pi μ, argPullbackMeasure_Ioc hγπ.le μ, hμ_arc, add_zero]
  let g : ℝ → ℝ := fun θ ↦ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
  have hg_meas : Measurable g := by fun_prop
  have hae_bound : ∀ᵐ θ ∂ν, g θ ≤ (4 / γ) ^ 2 :=
    (ae_iff.2 hν_gap_compl).mono fun _ hθ ↦ sin_quotient_sq_le_of_mem_gap hγ₀ K hθ
  have hg_int : Integrable g ν :=
    .of_bound hg_meas.aestronglyMeasurable ((4 / γ) ^ 2)
      (hae_bound.mono fun _ hθ ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  rw [norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin U hU ψ hK,
    restrict_Ioc_pi_argPullbackMeasure]
  calc
    (1 / (K : ℝ) ^ 2) * ∫ θ : ℝ, g θ ∂ν
        ≤ (1 / (K : ℝ) ^ 2) * ∫ _ : ℝ, (4 / γ) ^ 2 ∂ν :=
          mul_le_mul_of_nonneg_left (integral_mono_ae hg_int (integrable_const _) hae_bound)
            (by positivity)
    _ = (1 / (K : ℝ) ^ 2) * (‖φ‖ ^ 2 * (4 / γ) ^ 2) := by
          rw [integral_const, smul_eq_mul,
            show ν.real Set.univ = μ.real Set.univ from argPullbackMeasure_real_univ μ,
            (U.circleSpectralPVM hU).diag_real_univ φ]
    _ ≤ (1 / (K : ℝ) ^ 2) * (‖ψ‖ ^ 2 * (4 / γ) ^ 2) := by
          gcongr; exact norm_sub_invariantProj_le U hU ψ
    _ = (4 / (γ * (K : ℝ)) * ‖ψ‖) ^ 2 := by field_simp [hγ₀.ne', hK_pos.ne']

end SpectralErgodic

end ErgodicOperators

end Papers.arxiv_2209_05290
