module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Standing Assumptions, Operators, and Functionals (`arXiv:2211.12246v7`, Section 2)

Core definitions, standing assumptions `(A1)`–`(A6)` and `(A4')`–`(A5')`, cutoff and $L^p$
inclusion operators, extended-real control objective, value function, and measure-theoretic /
convex-analytic foundations for optimal control problems with $L^0(\Omega)$ control cost.

## Main declarations

- `Papers.arxiv_2211_12246.IsFiniteLebesgueSet` (`(A1)`),
  `Papers.arxiv_2211_12246.ae_tendsto_average_ball_inter_domain`: finite-measure Lebesgue domains
  in $\mathbb{R}^d$, atomlessness of `volume.restrict Ω`, and Lebesgue differentiation along open
  balls intersected with $\Omega$.
- `Papers.arxiv_2211_12246.charFun`, `Papers.arxiv_2211_12246.eLpNorm_charFun_sub_eq`,
  `Papers.arxiv_2211_12246.chiMulCLM`, `Papers.arxiv_2211_12246.lpInclusionCLM`: characteristic
  functions, $L^s$ identities for $\chi_A - \chi_B$, the cutoff operator $u \mapsto \chi_A u$ on
  $L^2(\Omega)$, and the canonical embedding $L^q(\Omega) \hookrightarrow L^p(\Omega)$.
- `Papers.arxiv_2211_12246.IsAdmissibleCost` (`(A3)`),
  `Papers.arxiv_2211_12246.IsStrongConvexCost`,
  `Papers.arxiv_2211_12246.IsStronglyConvexCost` (`(A4)`),
  `Papers.arxiv_2211_12246.HasBoundedDom` (`(A4')`),
  `Papers.arxiv_2211_12246.HasSmoothingOperator` (`(A5)`),
  `Papers.arxiv_2211_12246.HasAdjointSmoothing` (`(A5')`): standing cost and smoothing classes,
  quadratic growth (Eq. (2.2)), and strong-convexity subgradient inequality.
- `Papers.arxiv_2211_12246.costIntegral`, `Papers.arxiv_2211_12246.controlObj` (Eq. (1.4)),
  `Papers.arxiv_2211_12246.valueFunc` (Eq. (1.5)), `Papers.arxiv_2211_12246.stateOf`
  (Eq. (2.4)), `Papers.arxiv_2211_12246.adjointOf` (Eq. (2.5)): control objective, value
  function, state, and adjoint state.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Section 2:
- `(A1)` (`top.tex:308–309`): `IsFiniteLebesgueSet`
- `(A3)` (`top.tex:312–313`): `IsAdmissibleCost`
- `(A4)` (`top.tex:314–319`): `IsStronglyConvexCost`
- `(A5)` (`top.tex:320–322`): `HasSmoothingOperator`
- `(A4')` (`top.tex:979–980`): `HasBoundedDom`
- `(A5')` (`top.tex:981–982`): `HasAdjointSmoothing`
- Eqs. (1.4)–(1.5) (`top.tex:151–169`): `controlObj`, `valueFunc`
- Eq. (2.1) (`top.tex:386–389`): `controlObj_chi_le`
- Eq. (2.2) (`top.tex:392–394`): `IsStrongConvexCost.coercive`
- Eqs. (2.4)–(2.5) (`top.tex:420–426`): `stateOf`, `adjointOf`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff InnerProductSpace

namespace Papers.arxiv_2211_12246

section DomainAndDifferentiation

/-- Assumption `(A1)`: $\Omega \subset \mathbb{R}^d$ is Lebesgue measurable with finite measure
$|\Omega| < \infty$. -/
class IsFiniteLebesgueSet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- $\Omega$ is Lebesgue (null-)measurable in $\mathbb{R}^d$. -/
  nullMeasurable : NullMeasurableSet Ω volume
  /-- The Lebesgue measure of $\Omega$ is finite. -/
  volume_ne_top : volume Ω ≠ ⊤

/-- Defining characterization of `IsFiniteLebesgueSet`. -/
@[simp, grind =]
theorem isFiniteLebesgueSet_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsFiniteLebesgueSet Ω ↔ NullMeasurableSet Ω volume ∧ volume Ω ≠ ⊤ :=
  ⟨fun h ↦ ⟨h.nullMeasurable, h.volume_ne_top⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every finite-measure Lebesgue subset $\Omega \subset \mathbb{R}^d$ induces a finite restricted
Lebesgue measure `volume.restrict Ω`. -/
theorem IsFiniteLebesgueSet.isFiniteMeasure_restrict {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.volume_ne_top.lt_top⟩

/-- For $d \ge 1$, the ambient Lebesgue measure on $\mathbb{R}^d$ is atomless. -/
theorem isAtomless_volume_euclidean {d : ℕ} [NeZero d] :
    IsAtomless (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using NeZero.pos d
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos hfin
  let _ := hnt
  exact isAtomless_iff_nullSingletonClass.mpr inferInstance

/-- For $d \ge 1$ and Lebesgue measurable $\Omega \subset \mathbb{R}^d$, the restricted measure
`volume.restrict Ω` is atomless. -/
theorem isAtomless_volume_restrict {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : NullMeasurableSet Ω volume) :
    IsAtomless (volume.restrict Ω) := by
  obtain ⟨Ω₀, _, hΩ₀_meas, hΩ₀_ae⟩ := hΩ.exists_measurable_subset_ae_eq
  rw [← Measure.restrict_congr_set hΩ₀_ae]
  have hatomless : IsAtomless (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    isAtomless_volume_euclidean
  exact @IsAtomless.restrict _ _ _ hatomless Ω₀ hΩ₀_meas

/-- **Lebesgue differentiation theorem along open balls in $\mathbb{R}^d$:** for any
`f ∈ L¹(ℝ^d)`, the open-ball averages `|B_r(x)|⁻¹ ∫_{B_r(x)} f(y) dy` converge to `f(x)` as
`r ↘ 0` for Lebesgue-almost every `x ∈ ℝ^d`. -/
theorem ae_tendsto_average_ball_of_integrable {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ ↦ (∫ y in ball x r, f y ∂volume) / volume.real (ball x r))
        (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub
    volume hf.locallyIntegrable] with x hx
  have hzero : Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, ‖f y - f x‖ ∂volume) (𝓝[>] 0) (𝓝 0) := by
    refine hx.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hae := Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero volume x r hr.ne'
    rw [setAverage_eq, setAverage_eq, measureReal_def, measure_congr hae, ← measureReal_def,
      Measure.restrict_congr_set hae]
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |(∫ y in ball x r, f y ∂volume) / volume.real (ball x r) - f x| ≤
        ⨍ y in ball x r, ‖f y - f x‖ ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hvol_pos : 0 < volume.real (ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
    have hball_fin : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hf_on : IntegrableOn f (ball x r) volume := hf.integrableOn
    have hc_on : IntegrableOn (fun _ ↦ f x) (ball x r) volume := integrableOn_const hball_fin
    have hsub : (∫ y in ball x r, f y ∂volume) / volume.real (ball x r) - f x =
        ⨍ y in ball x r, (f y - f x) ∂volume := by
      rw [setAverage_eq, smul_eq_mul, integral_sub hf_on hc_on, setIntegral_const, smul_eq_mul]
      field_simp [hvol_pos.ne']
    rw [hsub, ← Real.norm_eq_abs, setAverage_eq, norm_smul, norm_inv,
      Real.norm_of_nonneg measureReal_nonneg, setAverage_eq, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero

/-- **Domain-restricted Lebesgue differentiation:** for a finite-measure Lebesgue set
$\Omega \subset \mathbb{R}^d$ and $f \in L^1(\Omega)$, the averages
`|B_r(x)|⁻¹ ∫_{B_r(x) ∩ Ω} f(y) dy` converge to `f(x)` as `r ↘ 0` for almost every `x ∈ Ω`. -/
theorem ae_tendsto_average_ball_inter_domain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun r : ℝ ↦ (∫ y in ball x r ∩ Ω, f y ∂volume) / volume.real (ball x r))
        (𝓝[>] 0) (𝓝 (f x)) := by
  have hind_int : Integrable (Ω.indicator f) volume :=
    (integrable_indicator_iff₀ hΩ.nullMeasurable).mpr hf
  have hle : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun r : ℝ ↦
        (∫ y in ball x r, Ω.indicator f y ∂volume) / volume.real (ball x r))
        (𝓝[>] 0) (𝓝 (Ω.indicator f x)) :=
    ae_restrict_of_ae (ae_tendsto_average_ball_of_integrable hind_int)
  filter_upwards [hle, ae_restrict_mem₀ hΩ.nullMeasurable] with x hx hxΩ
  rw [indicator_of_mem hxΩ] at hx
  refine hx.congr fun r ↦ ?_
  congr 1
  have hnm : NullMeasurableSet Ω (volume.restrict (ball x r)) :=
    hΩ.nullMeasurable.mono_ac Measure.restrict_le_self.absolutelyContinuous
  rw [integral_indicator₀ hnm, Measure.restrict_restrict₀ hnm, Set.inter_comm Ω (ball x r)]

end DomainAndDifferentiation

section CharacteristicAndCutoff

/-- Characteristic function $\chi_A : E \to \mathbb{R}$ taking `1` on `A` and `0` outside `A`. -/
def charFun {E : Type*} (A : Set E) (x : E) : ℝ :=
  A.indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `charFun`. -/
theorem charFun_def {E : Type*} (A : Set E) :
    (charFun A : E → ℝ) = A.indicator (fun _ ↦ (1 : ℝ)) := by rfl

/-- Pointwise evaluation of `charFun A`. -/
@[simp, grind =]
theorem charFun_apply {E : Type*} (A : Set E) (x : E) :
    charFun A x = A.indicator (fun _ ↦ (1 : ℝ)) x := by rfl

/-- `charFun A x = 1` when `x ∈ A`. -/
theorem charFun_of_mem {E : Type*} {A : Set E} {x : E} (hx : x ∈ A) : charFun A x = 1 :=
  indicator_of_mem hx _

/-- `charFun A x = 0` when `x ∉ A`. -/
theorem charFun_of_notMem {E : Type*} {A : Set E} {x : E} (hx : x ∉ A) : charFun A x = 0 :=
  indicator_of_notMem hx _

/-- Range of `charFun`: every value is `0` or `1`. -/
theorem charFun_eq_zero_or_one {E : Type*} (A : Set E) (x : E) :
    charFun A x = 0 ∨ charFun A x = 1 := by
  by_cases hx : x ∈ A
  · exact Or.inr (charFun_of_mem hx)
  · exact Or.inl (charFun_of_notMem hx)

/-- `0 ≤ charFun A x ≤ 1`. -/
theorem charFun_nonneg_le_one {E : Type*} (A : Set E) (x : E) :
    0 ≤ charFun A x ∧ charFun A x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- Pointwise identity `|χ_A(x) - χ_B(x)| = χ_{A ∆ B}(x)`. -/
theorem abs_charFun_sub {E : Type*} (A B : Set E) (x : E) :
    |charFun A x - charFun B x| = charFun (A ∆ B) x := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    simp [charFun, mem_symmDiff, hxA, hxB]

/-- Signed difference identity: `χ_B(x) - χ_A(x) = χ_{B \ A}(x) - χ_{A \ B}(x)`. -/
theorem charFun_sub_eq_sdiff {E : Type*} (A B : Set E) (x : E) :
    charFun B x - charFun A x = charFun (B \ A) x - charFun (A \ B) x := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [charFun, hxA, hxB]

/-- Measurability of `charFun A` when `A` is null-measurable. -/
theorem aesm_charFun {E : Type*} [MeasurableSpace E] {μ : Measure E} {A : Set E}
    (hA : NullMeasurableSet A μ) : AEStronglyMeasurable (charFun A) μ :=
  aestronglyMeasurable_const.indicator₀ hA

/-- `charFun A` belongs to `MemLp _ p μ` for any `p : ℝ≥0∞` on a finite-measure space. -/
theorem memLp_charFun {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {A : Set E} (hA : NullMeasurableSet A μ) (p : ℝ≥0∞) : MemLp (charFun A) p μ :=
  MemLp.of_bound (aesm_charFun hA) 1 (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (charFun_nonneg_le_one A x).1]
    exact (charFun_nonneg_le_one A x).2)

/-- `charFun A - charFun B` belongs to `MemLp _ p μ` on a finite-measure space. -/
theorem memLp_charFun_sub {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) (p : ℝ≥0∞) :
    MemLp (fun x ↦ charFun A x - charFun B x) p μ :=
  (memLp_charFun hA p).sub (memLp_charFun hB p)

/-- Set integral equals integral against `charFun A` for null-measurable sets. -/
theorem setIntegral_eq_integral_charFun_mul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {A : Set E} (hA : NullMeasurableSet A μ) (f : E → ℝ) :
    ∫ x in A, f x ∂μ = ∫ x, charFun A x * f x ∂μ := by
  rw [← integral_indicator₀ hA]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [charFun, hx]

/-- Exact $L^s$-norm formula for characteristic differences:
`‖χ_A - χ_B‖_{L^s} = μ(A ∆ B)^{1/s}` for all finite `s > 0`. -/
theorem eLpNorm_charFun_sub_eq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hst : s ≠ ∞) :
    eLpNorm (fun x ↦ charFun A x - charFun B x) s μ = (μ (A ∆ B)) ^ (1 / s.toReal) := by
  obtain ⟨S, _, hS_meas, hS_ae⟩ := (hA.symmDiff hB).exists_measurable_subset_ae_eq
  have hμ_eq : μ S = μ (A ∆ B) := measure_congr hS_ae
  have haesm_S : AEStronglyMeasurable (S.indicator (fun _ ↦ (1 : ℝ))) μ :=
    aestronglyMeasurable_const.indicator hS_meas
  have hnorm_ae : ∀ᵐ x ∂μ, ‖charFun A x - charFun B x‖ = ‖S.indicator (fun _ ↦ (1 : ℝ)) x‖ := by
    filter_upwards [hS_ae.mem_iff] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_charFun_sub]
    by_cases hxS : x ∈ S
    · rw [charFun_of_mem (hx.mp hxS), indicator_of_mem hxS]; norm_num
    · rw [charFun_of_notMem (fun h ↦ hxS (hx.mpr h)), indicator_of_notMem hxS]; norm_num
  calc eLpNorm (fun x ↦ charFun A x - charFun B x) s μ
      = eLpNorm (S.indicator (fun _ ↦ (1 : ℝ))) s μ :=
        eLpNorm_congr_norm_ae ((aesm_charFun hA).sub (aesm_charFun hB)) haesm_S hnorm_ae
    _ = (μ S) ^ (1 / s.toReal) := by
        rw [eLpNorm_indicator_const hS_meas.nullMeasurableSet hs0 hst, eNorm_one, one_mul]
    _ = (μ (A ∆ B)) ^ (1 / s.toReal) := by rw [hμ_eq]

/-- Real $L^s$-norm power identity for characteristic differences:
`‖χ_A - χ_B‖_{L^s} = μ.real (A ∆ B) ^ (1 / s.toReal)` for all finite `s > 0`. -/
theorem toReal_eLpNorm_charFun_sub_eq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hst : s ≠ ∞) :
    (eLpNorm (fun x ↦ charFun A x - charFun B x) s μ).toReal =
      (μ.real (A ∆ B)) ^ (1 / s.toReal) := by
  rw [eLpNorm_charFun_sub_eq μ hA hB hs0 hst, measureReal_def, ← ENNReal.toReal_rpow]

/-- Real $L^1$ norm of `χ_A - χ_B` equals `μ.real (A ∆ B)`. -/
theorem lintegral_abs_charFun_sub_eq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) :
    (∫ x, |charFun A x - charFun B x| ∂μ) = μ.real (A ∆ B) := by
  have hint : Integrable (fun x ↦ |charFun A x - charFun B x|) μ :=
    ((memLp_charFun_sub hA hB 1).integrable le_rfl).abs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hint.aestronglyMeasurable]
  have h_eq : (fun x ↦ ENNReal.ofReal |charFun A x - charFun B x|) =
      fun x ↦ ‖charFun A x - charFun B x‖ₑ := by
    ext x; rw [Real.eNorm_eq_ofReal_abs]
  have haesm : AEStronglyMeasurable (fun x ↦ charFun A x - charFun B x) μ :=
    (aesm_charFun hA).sub (aesm_charFun hB)
  have h1 := eLpNorm_charFun_sub_eq μ hA hB one_ne_zero ENNReal.one_ne_top
  rw [eLpNorm_one_eq_lintegral_eNorm haesm, ENNReal.toReal_one, div_one, ENNReal.rpow_one] at h1
  rw [h_eq, h1, measureReal_def]

lemma memLp_indicator_lp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {A : Set E} (hA : NullMeasurableSet A μ) (u : Lp ℝ 2 μ) :
    MemLp (A.indicator u) 2 μ :=
  MemLp.mono (Lp.memLp u) ((Lp.aestronglyMeasurable u).indicator₀ hA)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, abs_zero]; exact abs_nonneg _)

/-- Multiplication by the characteristic function $\chi_A$ as a continuous linear operator on
$L^2(\mu)$, for any null-measurable set `A`. -/
def chiMulCLM {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A : Set E} (hA : NullMeasurableSet A μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_indicator_lp hA u).toLp (A.indicator u)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_indicator_lp hA (u + v)),
          MemLp.coeFn_toLp (memLp_indicator_lp hA u),
          MemLp.coeFn_toLp (memLp_indicator_lp hA v),
          Lp.coeFn_add u v,
          Lp.coeFn_add ((memLp_indicator_lp hA u).toLp (A.indicator u))
            ((memLp_indicator_lp hA v).toLp (A.indicator v))] with x h1 h2 h3 hadd hadd2
        rw [h1, hadd2, Pi.add_apply, h2, h3]
        by_cases hx : x ∈ A
        · simp only [indicator_of_mem hx]
          exact hadd
        · simp [hx]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_indicator_lp hA (c • u)),
          MemLp.coeFn_toLp (memLp_indicator_lp hA u),
          Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((memLp_indicator_lp hA u).toLp (A.indicator u))] with x h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2]
        by_cases hx : x ∈ A
        · simp only [indicator_of_mem hx]
          exact hs1
        · simp [hx] }
    1
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
      refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable u).indicator₀ hA)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, abs_zero]; exact abs_nonneg _

/-- Almost-everywhere pointwise characterization of `chiMulCLM`. -/
theorem chiMulCLM_coeFn {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A : Set E} (hA : NullMeasurableSet A μ) (u : Lp ℝ 2 μ) :
    ⇑(chiMulCLM μ hA u) =ᵐ[μ] A.indicator u := by
  change ⇑((memLp_indicator_lp hA u).toLp (A.indicator u)) =ᵐ[μ] A.indicator u
  exact MemLp.coeFn_toLp (memLp_indicator_lp hA u)

/-- Almost-everywhere product formula `⇑(chiMulCLM μ hA u) =ᵐ[μ] fun x ↦ charFun A x * u x`. -/
theorem chiMulCLM_coeFn_mul {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A : Set E} (hA : NullMeasurableSet A μ) (u : Lp ℝ 2 μ) :
    ⇑(chiMulCLM μ hA u) =ᵐ[μ] fun x ↦ charFun A x * u x := by
  filter_upwards [chiMulCLM_coeFn μ hA u] with x hx
  by_cases h : x ∈ A <;> simp [hx, charFun, h]

/-- Operator norm bound `‖chiMulCLM μ hA u‖ ≤ ‖u‖`. -/
theorem norm_chiMulCLM_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A : Set E} (hA : NullMeasurableSet A μ) (u : Lp ℝ 2 μ) :
    ‖chiMulCLM μ hA u‖ ≤ ‖u‖ := by
  have hle : ‖chiMulCLM μ hA‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖chiMulCLM μ hA u‖ ≤ ‖chiMulCLM μ hA‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- Idempotency: `chiMulCLM μ hA (chiMulCLM μ hA u) = chiMulCLM μ hA u`. -/
@[simp]
theorem chiMulCLM_idem {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A : Set E} (hA : NullMeasurableSet A μ) (u : Lp ℝ 2 μ) :
    chiMulCLM μ hA (chiMulCLM μ hA u) = chiMulCLM μ hA u := by
  refine Lp.ext ?_
  filter_upwards [chiMulCLM_coeFn μ hA (chiMulCLM μ hA u), chiMulCLM_coeFn μ hA u] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ A <;> simp [hx, h2]

/-- Self-adjointness of `chiMulCLM μ hA` in `Lp ℝ 2 μ`. -/
theorem chiMulCLM_inner_left {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A : Set E} (hA : NullMeasurableSet A μ) (u v : Lp ℝ 2 μ) :
    ⟪chiMulCLM μ hA u, v⟫_ℝ = ⟪u, chiMulCLM μ hA v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [chiMulCLM_coeFn μ hA u, chiMulCLM_coeFn μ hA v] with x hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  by_cases hx : x ∈ A <;> simp [hx]

/-- Inner product formula `⟪v, chiMulCLM μ hA u⟫ = ∫ x, charFun A x * v x * u x ∂μ`. -/
theorem inner_chiMulCLM {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A : Set E} (hA : NullMeasurableSet A μ) (v u : Lp ℝ 2 μ) :
    ⟪v, chiMulCLM μ hA u⟫_ℝ = ∫ x, charFun A x * v x * u x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [chiMulCLM_coeFn_mul μ hA u] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx]
  ring

/-- Inner product of `v : Lp ℝ 2 μ` with `chiMulCLM μ hB u - chiMulCLM μ hA u'`. -/
theorem inner_chiMulCLM_sub {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (v u u' : Lp ℝ 2 μ) :
    ⟪v, chiMulCLM μ hB u - chiMulCLM μ hA u'⟫_ℝ =
      ∫ x, v x * (charFun B x * u x - charFun A x * u' x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (chiMulCLM μ hB u) (chiMulCLM μ hA u'),
    chiMulCLM_coeFn_mul μ hB u, chiMulCLM_coeFn_mul μ hA u'] with x hsub hBu hAu'
  rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hBu, hAu', mul_comm (v x)]

/-- Equivalence `chiMulCLM μ hA u = u ↔ ∀ᵐ x ∂μ, charFun A x * u x = u x`. -/
theorem chiMulCLM_eq_self_iff {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A : Set E} (hA : NullMeasurableSet A μ) (u : Lp ℝ 2 μ) :
    chiMulCLM μ hA u = u ↔ ∀ᵐ x ∂μ, charFun A x * u x = u x := by
  refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext ?_⟩
  · have heq : (chiMulCLM μ hA u : E → ℝ) =ᵐ[μ] u := by rw [h]
    filter_upwards [chiMulCLM_coeFn_mul μ hA u, heq] with y hy1 hy2
    exact hy1.symm.trans hy2
  · filter_upwards [chiMulCLM_coeFn_mul μ hA u, h] with x hx1 hx2
    exact hx1.trans hx2

/-- Canonical continuous linear embedding `Lp ℝ q μ →L[ℝ] Lp ℝ p μ` on a finite-measure space
for `1 ≤ p ≤ q`. -/
def lpInclusionCLM {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Lp ℝ q μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hpq).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent hpq),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent hpq),
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent hpq).toLp f)
            (((Lp.memLp g).mono_exponent hpq).toLp g)] with x h1 h2 h3 hfg1 hfg2
        rw [h1, hfg2, Pi.add_apply, h2, h3, hfg1, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent hpq),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq), Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hpq).toLp f)] with x h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, hs1, Pi.smul_apply, h2] }
    ((μ.real Set.univ) ^ (1 / p.toReal - 1 / q.toReal))
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f)
      have hexp_nonneg : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
        rcases eq_or_ne q ⊤ with rfl | hq
        · simp [one_div]
        · have hp_ne_top : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq)).ne
          have hp_pos : 0 < p.toReal :=
            ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp_ne_top
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos (ENNReal.toReal_mono hq hpq))
      have hrpow_eq : μ Set.univ ^ (1 / p.toReal - 1 / q.toReal) =
          ENNReal.ofReal ((μ.real Set.univ) ^ (1 / p.toReal - 1 / q.toReal)) := by
        calc μ Set.univ ^ (1 / p.toReal - 1 / q.toReal)
            = ENNReal.ofReal (μ.real Set.univ) ^ (1 / p.toReal - 1 / q.toReal) := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
          _ = ENNReal.ofReal ((μ.real Set.univ) ^ (1 / p.toReal - 1 / q.toReal)) :=
              ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hexp_nonneg
      have hmul_ne_top : eLpNorm f q μ * μ Set.univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ := by
        rw [hrpow_eq]
        exact ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ENNReal.ofReal_ne_top
      have htoReal := ENNReal.toReal_mono hmul_ne_top hle
      rw [ENNReal.toReal_mul, hrpow_eq, ENNReal.toReal_ofReal (by positivity), mul_comm] at htoReal
      exact htoReal

/-- Almost-everywhere equality for `lpInclusionCLM`. -/
theorem lpInclusionCLM_coeFn {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (f : Lp ℝ q μ) :
    ⇑(lpInclusionCLM μ hpq f) =ᵐ[μ] ⇑f := by
  change ⇑(((Lp.memLp f).mono_exponent hpq).toLp f) =ᵐ[μ] ⇑f
  exact MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq)

/-- Injectivity of `lpInclusionCLM`. -/
theorem lpInclusionCLM_injective {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Function.Injective (lpInclusionCLM μ hpq) := by
  intro f g hfg
  refine Lp.ext ?_
  have hcoe : (lpInclusionCLM μ hpq f : E → ℝ) =ᵐ[μ] lpInclusionCLM μ hpq g := by
    rw [hfg]
  filter_upwards [lpInclusionCLM_coeFn μ hpq f, lpInclusionCLM_coeFn μ hpq g, hcoe]
    with x hf hg heq
  exact hf.symm.trans (heq.trans hg)

/-- Preserved $L^q$-seminorm under `lpInclusionCLM`. -/
theorem eLpNorm_lpInclusionCLM {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (f : Lp ℝ q μ) :
    eLpNorm (lpInclusionCLM μ hpq f) q μ = eLpNorm f q μ :=
  eLpNorm_congr_ae (lpInclusionCLM_coeFn μ hpq f)

/-- Preserved `Lp` norm in `L^q` when viewing `lpInclusionCLM` back in `L^q`. -/
theorem toReal_eLpNorm_lpInclusionCLM {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f : Lp ℝ q μ) :
    (eLpNorm (lpInclusionCLM μ hpq f) q μ).toReal = ‖f‖ := by
  rw [eLpNorm_lpInclusionCLM, Lp.norm_def]

end CharacteristicAndCutoff

section CostFunctionals

/-- Effective domain $\mathrm{dom}\,g := \{u \in \mathbb{R} \mid g(u) < +\infty\}$. -/
def effDom (g : ℝ → EReal) : Set ℝ := {u : ℝ | g u < ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def (g : ℝ → EReal) : effDom g = {u : ℝ | g u < ⊤} := by rfl

/-- Membership characterization of `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {g : ℝ → EReal} {u : ℝ} : u ∈ effDom g ↔ g u < ⊤ := Iff.rfl

/-- Effective domain membership is equivalent to `g u ≠ ⊤`. -/
theorem mem_effDom_iff_ne_top {g : ℝ → EReal} {u : ℝ} : u ∈ effDom g ↔ g u ≠ ⊤ := by
  rw [mem_effDom_iff, lt_top_iff_ne_top]

/-- Assumption `(A3)`: $g : \mathbb{R} \to \bar{\mathbb{R}}$ is proper, convex, lower
semicontinuous, nonnegative everywhere, and satisfies $g(u) = 0 \iff u = 0$. -/
class IsAdmissibleCost (g : ℝ → EReal) : Prop where
  /-- Epigraph of $g$ is convex. -/
  convex_epigraph : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)}
  /-- $g$ is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous g
  /-- $g(u) \ge 0$ for all $u \in \mathbb{R}$. -/
  nonneg : ∀ u : ℝ, 0 ≤ g u
  /-- $g(u) = 0$ if and only if $u = 0$. -/
  eq_zero_iff : ∀ u : ℝ, g u = 0 ↔ u = 0

/-- Defining characterization of `IsAdmissibleCost`. -/
@[simp, grind =]
theorem isAdmissibleCost_iff {g : ℝ → EReal} :
    IsAdmissibleCost g ↔ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous g ∧ (∀ u : ℝ, 0 ≤ g u) ∧ (∀ u : ℝ, g u = 0 ↔ u = 0) :=
  ⟨fun h ↦ ⟨h.convex_epigraph, h.lowerSemicontinuous, h.nonneg, h.eq_zero_iff⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Under `(A3)`, $g(0) = 0$. -/
theorem IsAdmissibleCost.map_zero {g : ℝ → EReal} (hg : IsAdmissibleCost g) : g 0 = 0 :=
  (hg.eq_zero_iff 0).mpr rfl

/-- Under `(A3)`, $g(u) \ne \bot$ for every $u \in \mathbb{R}$. -/
theorem IsAdmissibleCost.ne_bot {g : ℝ → EReal} (hg : IsAdmissibleCost g) (u : ℝ) : g u ≠ ⊥ :=
  ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hg.nonneg u))

/-- Under `(A3)`, $0 \in \mathrm{dom}\,g$. -/
theorem IsAdmissibleCost.zero_mem_effDom {g : ℝ → EReal} (hg : IsAdmissibleCost g) :
    0 ∈ effDom g := by
  simp [hg.map_zero]

/-- Under `(A3)`, $\mathrm{dom}\,g$ is convex. -/
theorem IsAdmissibleCost.convex_effDom {g : ℝ → EReal} (hg : IsAdmissibleCost g) :
    Convex ℝ (effDom g) := by
  simpa [effDom, lt_top_iff_ne_top] using TauCeti.convex_setOf_ne_top hg.convex_epigraph

/-- Under `(A3)`, $g$ is Borel measurable. -/
theorem IsAdmissibleCost.measurable {g : ℝ → EReal} (hg : IsAdmissibleCost g) :
    Measurable g :=
  hg.lowerSemicontinuous.measurable

/-- Under `(A3)`, $g(u) > 0$ for every $u \ne 0$. -/
theorem IsAdmissibleCost.pos_of_ne_zero {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {u : ℝ} (hu : u ≠ 0) : 0 < g u :=
  lt_of_le_of_ne (hg.nonneg u) (fun h ↦ hu ((hg.eq_zero_iff u).mp h.symm))

/-- Real convex subdifferential $\partial g(u) \subset \mathbb{R}$ using `LinearMap.mul ℝ ℝ`. -/
def realSubdiff (g : ℝ → EReal) (u : ℝ) : Set ℝ :=
  TauCeti.subdifferential (LinearMap.mul ℝ ℝ) g u

/-- Definitional unfolding of `realSubdiff`. -/
theorem realSubdiff_def (g : ℝ → EReal) (u : ℝ) :
    realSubdiff g u = TauCeti.subdifferential (LinearMap.mul ℝ ℝ) g u := by rfl

/-- Characterization of membership in `realSubdiff`. -/
@[simp, grind =]
theorem mem_realSubdiff_iff {g : ℝ → EReal} {u p : ℝ} :
    p ∈ realSubdiff g u ↔ g u ≠ ⊥ ∧ g u ≠ ⊤ ∧
      ∀ v : ℝ, g u + ((v - u) * p : ℝ) ≤ g v := by
  rw [realSubdiff_def, TauCeti.mem_subdifferential_iff]
  rfl

/-- Parameterized $\mu$-strong convexity ($\mu \ge 0$) of $g$ on $\mathrm{dom}\,g$, unifying `(A4)`
($\mu > 0$) and the convex case ($\mu = 0$). -/
class IsStrongConvexCost (g : ℝ → EReal) (μ : ℝ) : Prop where
  /-- Nonnegativity of the convexity modulus $\mu \ge 0$. -/
  mu_nonneg : 0 ≤ μ
  /-- Strong convexity inequality `(A4)` on $\mathrm{dom}\,g$. -/
  strong_convex : ∀ ⦃u v : ℝ⦄, g u ≠ ⊤ → g v ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
    ((μ / 2 * t * (1 - t) * (u - v) ^ 2 : ℝ) : EReal) + g (t * u + (1 - t) * v) ≤
      (t : EReal) * g u + ((1 - t : ℝ) : EReal) * g v

/-- Assumption `(A4)`: $g$ is strongly convex on $\mathrm{dom}\,g$ with modulus $\mu > 0$. -/
class IsStronglyConvexCost (g : ℝ → EReal) (μ : ℝ) : Prop extends IsStrongConvexCost g μ where
  /-- Positivity of the strong convexity modulus $\mu > 0$. -/
  mu_pos : 0 < μ

/-- Every admissible cost `(A3)` satisfies `IsStrongConvexCost g 0`. -/
theorem IsAdmissibleCost.isStrongConvexCost_zero {g : ℝ → EReal} (hg : IsAdmissibleCost g) :
    IsStrongConvexCost g 0 where
  mu_nonneg := le_rfl
  strong_convex u v hu hv t ht0 ht1 := by
    have hle := TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hu hv ht0.le
      (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
    rw [zero_div, zero_mul, zero_mul, zero_mul, EReal.coe_zero, zero_add]
    rw [smul_eq_mul, smul_eq_mul] at hle
    refine hle.trans_eq ?_
    rw [← EReal.coe_toReal hu (hg.ne_bot u), ← EReal.coe_toReal hv (hg.ne_bot v)]
    simp only [EReal.toReal_coe, ← EReal.coe_mul, ← EReal.coe_add]

/-- Quadratic growth `(2.2)`: $g(u) \ge \frac{\mu}{2}|u|^2$ for all $u \in \mathbb{R}$
(including $u \notin \mathrm{dom}\,g$). -/
theorem IsStrongConvexCost.coercive {g : ℝ → EReal} {μ : ℝ}
    (hg : IsAdmissibleCost g) (hμ : IsStrongConvexCost g μ) (u : ℝ) :
    ((μ / 2 * u ^ 2 : ℝ) : EReal) ≤ g u := by
  rcases eq_or_ne (g u) ⊤ with htop | hne
  · rw [htop]; exact le_top
  have hreal : ∀ t ∈ Ioo (0 : ℝ) 1, μ / 2 * (1 - t) * u ^ 2 ≤ (g u).toReal := by
    intro t ⟨ht0, ht1⟩
    have hg0_nt : g 0 ≠ ⊤ := by rw [hg.map_zero]; exact EReal.coe_ne_top 0
    have hsc := hμ.strong_convex hne hg0_nt ht0 ht1
    rw [sub_zero, mul_zero, add_zero, hg.map_zero, mul_zero, add_zero] at hsc
    have hnonneg : (0 : EReal) ≤ g (t * u) := hg.nonneg (t * u)
    have h1 : ((μ / 2 * t * (1 - t) * u ^ 2 : ℝ) : EReal) ≤ (t : EReal) * g u :=
      (le_add_of_nonneg_right hnonneg).trans hsc
    rw [← EReal.coe_toReal hne (hg.ne_bot u), ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (inv_pos.mpr ht0).le, mul_inv_cancel₀ ht0.ne']
  have hlim : Tendsto (fun t : ℝ ↦ μ / 2 * (1 - t) * u ^ 2) (𝓝[>] 0) (𝓝 (μ / 2 * u ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ μ / 2 * (1 - t) * u ^ 2) := by fun_prop
    simpa only [sub_zero, mul_one] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle_real : μ / 2 * u ^ 2 ≤ (g u).toReal :=
    le_of_tendsto hlim (Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun t ht ↦ hreal t ht)
  rw [← EReal.coe_toReal hne (hg.ne_bot u), EReal.coe_le_coe_iff]
  exact hle_real

/-- Strong-convexity subgradient inequality: if $p \in \partial g(u)$ and $g$ satisfies `(A3)` and
$\mu$-strong convexity ($\mu \ge 0$), then $g(v) \ge g(u) + p(v - u) + \frac{\mu}{2}|v - u|^2$
for all $v \in \mathbb{R}$. -/
theorem IsStrongConvexCost.subgrad_quad_le {g : ℝ → EReal} {μ : ℝ}
    (hg : IsAdmissibleCost g) (hμ : IsStrongConvexCost g μ) {u p : ℝ} (hp : p ∈ realSubdiff g u)
    (v : ℝ) :
    g u + ((p * (v - u) + μ / 2 * (v - u) ^ 2 : ℝ) : EReal) ≤ g v := by
  rcases eq_or_ne (g v) ⊤ with htop | hvt
  · rw [htop]; exact le_top
  have hp' := mem_realSubdiff_iff.mp hp
  have hut : g u ≠ ⊤ := hp'.2.1
  have hreal : ∀ t ∈ Ioo (0 : ℝ) 1,
      p * (v - u) + μ / 2 * (1 - t) * (v - u) ^ 2 ≤ (g v).toReal - (g u).toReal := by
    intro t ⟨ht0, ht1⟩
    set w : ℝ := t * v + (1 - t) * u
    have hw_sub : w - u = t * (v - u) := by dsimp [w]; ring
    have hsc := hμ.strong_convex hvt hut ht0 ht1
    have hwt : g w ≠ ⊤ := by
      intro hbot
      have hsc' := hsc
      rw [show t * v + (1 - t) * u = w from rfl, hbot, EReal.coe_add_top] at hsc'
      have h1 : (t : EReal) * g v ≠ ⊤ := (EReal.mul_ne_top (t : EReal) (g v)).mpr
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hg.ne_bot v), Or.inl (EReal.coe_ne_top _), Or.inr hvt⟩
      have h2 : ((1 - t : ℝ) : EReal) * g u ≠ ⊤ :=
        (EReal.mul_ne_top ((1 - t : ℝ) : EReal) (g u)).mpr
          ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hg.ne_bot u), Or.inl (EReal.coe_ne_top _),
            Or.inr hut⟩
      exact (EReal.add_ne_top h1 h2) (top_unique hsc')
    have hsub := hp'.2.2 w
    rw [hw_sub, ← EReal.coe_toReal hut (hg.ne_bot u), ← EReal.coe_toReal hwt (hg.ne_bot w),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    rw [← EReal.coe_toReal hwt (hg.ne_bot w), ← EReal.coe_toReal hvt (hg.ne_bot v),
      ← EReal.coe_toReal hut (hg.ne_bot u), ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsc
    have hcomb : t * (p * (v - u)) + μ / 2 * t * (1 - t) * (v - u) ^ 2 ≤
        t * ((g v).toReal - (g u).toReal) := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr ht0).le
    calc p * (v - u) + μ / 2 * (1 - t) * (v - u) ^ 2
        = t⁻¹ * (t * (p * (v - u)) + μ / 2 * t * (1 - t) * (v - u) ^ 2) := by
          field_simp [ht0.ne']
      _ ≤ t⁻¹ * (t * ((g v).toReal - (g u).toReal)) := hdiv
      _ = (g v).toReal - (g u).toReal := by field_simp [ht0.ne']
  have hlim : Tendsto (fun t : ℝ ↦ p * (v - u) + μ / 2 * (1 - t) * (v - u) ^ 2) (𝓝[>] 0)
      (𝓝 (p * (v - u) + μ / 2 * (v - u) ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ p * (v - u) + μ / 2 * (1 - t) * (v - u) ^ 2) := by
      fun_prop
    simpa only [sub_zero, mul_one] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle_real : p * (v - u) + μ / 2 * (v - u) ^ 2 ≤ (g v).toReal - (g u).toReal :=
    le_of_tendsto hlim (Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun t ht ↦ hreal t ht)
  rw [← EReal.coe_toReal hut (hg.ne_bot u), ← EReal.coe_toReal hvt (hg.ne_bot v),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Monotonicity of subgradients for $\mu$-strongly convex functions: if $p_1 \in \partial g(u_1)$
and $p_2 \in \partial g(u_2)$, then $(p_2 - p_1)(u_2 - u_1) \ge \mu |u_2 - u_1|^2$. -/
theorem IsStrongConvexCost.subgrad_mono {g : ℝ → EReal} {μ : ℝ}
    (hg : IsAdmissibleCost g) (hμ : IsStrongConvexCost g μ) {u₁ u₂ p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ realSubdiff g u₁) (hp₂ : p₂ ∈ realSubdiff g u₂) :
    μ * (u₂ - u₁) ^ 2 ≤ (p₂ - p₁) * (u₂ - u₁) := by
  have hp₁' := mem_realSubdiff_iff.mp hp₁
  have hp₂' := mem_realSubdiff_iff.mp hp₂
  have h1 := hμ.subgrad_quad_le hg hp₁ u₂
  have h2 := hμ.subgrad_quad_le hg hp₂ u₁
  rw [← EReal.coe_toReal hp₁'.2.1 (hg.ne_bot u₁), ← EReal.coe_toReal hp₂'.2.1 (hg.ne_bot u₂),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  linarith [show (u₁ - u₂) ^ 2 = (u₂ - u₁) ^ 2 by ring,
    show p₂ * (u₁ - u₂) = -(p₂ * (u₂ - u₁)) by ring]

/-- Assumption `(A4')`: $\mathrm{dom}\,g$ is a bounded subset of $\mathbb{R}$. -/
class HasBoundedDom (g : ℝ → EReal) : Prop where
  /-- Boundedness of the effective domain $\{u \in \mathbb{R} \mid g(u) < +\infty\}$. -/
  bounded_dom : Bornology.IsBounded (effDom g)

/-- Canonical uniform bound on `|u|` over `effDom g` (at least `1`, keeping denominators
positive). -/
def domBound (g : ℝ → EReal) : ℝ :=
  max 1 (sSup ((fun u : ℝ ↦ |u|) '' effDom g))

/-- Definitional unfolding of `domBound`. -/
theorem domBound_def (g : ℝ → EReal) :
    domBound g = max 1 (sSup ((fun u : ℝ ↦ |u|) '' effDom g)) := by rfl

/-- `0 < domBound g` and `1 ≤ domBound g`. -/
theorem one_le_domBound (g : ℝ → EReal) : 1 ≤ domBound g :=
  le_max_left _ _

/-- Under `(A4')`, every `u ∈ effDom g` satisfies `|u| ≤ domBound g`. -/
theorem HasBoundedDom.abs_le_domBound {g : ℝ → EReal} (hbdd : HasBoundedDom g)
    {u : ℝ} (hu : u ∈ effDom g) : |u| ≤ domBound g := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd.bounded_dom
  have hbddA : BddAbove ((fun v : ℝ ↦ |v|) '' effDom g) :=
    ⟨R, fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ by simpa only [Real.norm_eq_abs] using hR v hv⟩
  exact (le_csSup hbddA ⟨u, hu, rfl⟩).trans (le_max_right _ _)

end CostFunctionals

section SmoothingAndObjective

/-- Assumption `(A5)`: there exists `q > 6` with $S^* S \in \mathcal{L}(L^2(\Omega), L^q(\Omega))$
and $S^* y_d \in L^q(\Omega)$. -/
class HasSmoothingOperator {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y) (q : ℝ≥0∞) [Fact (1 ≤ q)] : Prop where
  /-- Smoothing integrability exponent $q > 6$. -/
  six_lt_q : 6 < q
  /-- $S^* S$ lifts to a continuous linear operator $L^2(\Omega) \to L^q(\Omega)$. -/
  exists_lift_comp : ∃ T : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ q (volume.restrict Ω),
    ∀ u : Lp ℝ 2 (volume.restrict Ω),
      (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
        (S.adjoint (S u) : EuclideanSpace ℝ (Fin d) → ℝ)
  /-- $S^* y_d$ lies in $L^q(\Omega)$. -/
  memLp_adjoint_yd : MemLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)

/-- Assumption `(A5')`: there exists `q > 3` such that $S^* \in \mathcal{L}(Y, L^q(\Omega))$. -/
class HasAdjointSmoothing {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (q : ℝ≥0∞) [Fact (1 ≤ q)] : Prop where
  /-- Smoothing integrability exponent $q > 3$. -/
  three_lt_q : 3 < q
  /-- $S^*$ lifts to a continuous linear operator $Y \to L^q(\Omega)$. -/
  exists_lift_adjoint : ∃ T : Y →L[ℝ] Lp ℝ q (volume.restrict Ω),
    ∀ y : Y,
      (T y : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
        (S.adjoint y : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Every `(A5')` operator with $q > 6$ satisfies `(A5)` for every $y_d \in Y$. -/
theorem HasAdjointSmoothing.toHasSmoothingOperator {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (hq6 : 6 < q) (yd : Y) :
    HasSmoothingOperator S yd q where
  six_lt_q := hq6
  exists_lift_comp := by
    obtain ⟨T, hT⟩ := hS.exists_lift_adjoint
    exact ⟨T.comp S, fun u ↦ hT (S u)⟩
  memLp_adjoint_yd := by
    obtain ⟨T, hT⟩ := hS.exists_lift_adjoint
    exact (Lp.memLp (T yd)).ae_eq (hT yd)

/-- Canonical lift of $S^* S$ from `HasSmoothingOperator`. -/
def sstarSLift {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ q (volume.restrict Ω) :=
  Classical.choose hS.exists_lift_comp

/-- Almost-everywhere characterization of `sstarSLift`. -/
theorem sstarSLift_coeFn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) (u : Lp ℝ 2 (volume.restrict Ω)) :
    (sstarSLift hS u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      (S.adjoint (S u) : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Classical.choose_spec hS.exists_lift_comp u

/-- Uniqueness of `sstarSLift`: any continuous linear lift agreeing a.e. with $S^* S$ coincides
with `sstarSLift hS`. -/
theorem sstarSLift_unique {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q)
    {T : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ q (volume.restrict Ω)}
    (hT : ∀ u, (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      (S.adjoint (S u) : EuclideanSpace ℝ (Fin d) → ℝ)) :
    T = sstarSLift hS := by
  ext1 u
  exact Lp.ext ((hT u).trans (sstarSLift_coeFn hS u).symm)

/-- Canonical lift of $S^*$ from `HasAdjointSmoothing`. -/
def sstarLift {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) :
    Y →L[ℝ] Lp ℝ q (volume.restrict Ω) :=
  Classical.choose hS.exists_lift_adjoint

/-- Almost-everywhere characterization of `sstarLift`. -/
theorem sstarLift_coeFn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (y : Y) :
    (sstarLift hS y : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      (S.adjoint y : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Classical.choose_spec hS.exists_lift_adjoint y

/-- Extended-real integral $\int_\Omega^+ g(u(x))\,dx \in [0, +\infty] \subset \bar{\mathbb{R}}$,
avoiding finite-integral totalization outside $\mathrm{dom}\,g$. -/
def costIntegral {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : ℝ → EReal) (u : Lp ℝ 2 μ) : EReal :=
  ((∫⁻ x, (g (u x)).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `costIntegral`. -/
theorem costIntegral_def {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : ℝ → EReal) (u : Lp ℝ 2 μ) :
    costIntegral μ g u = ((∫⁻ x, (g (u x)).toENNReal ∂μ : ℝ≥0∞) : EReal) := by rfl

/-- `costIntegral μ g u` never takes `⊥`. -/
theorem costIntegral_ne_bot {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : ℝ → EReal) (u : Lp ℝ 2 μ) : costIntegral μ g u ≠ ⊥ :=
  EReal.coe_ennreal_ne_bot _

/-- `0 ≤ costIntegral μ g u`. -/
theorem costIntegral_nonneg {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : ℝ → EReal) (u : Lp ℝ 2 μ) : 0 ≤ costIntegral μ g u :=
  EReal.coe_ennreal_nonneg _

/-- `costIntegral` agrees with `∫⁻ (g (f x)).toENNReal` whenever `f =ᵐ[μ] u`. -/
theorem costIntegral_eq_lintegral_of_ae_eq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (g : ℝ → EReal) {u : Lp ℝ 2 μ} {f : E → ℝ} (hf : f =ᵐ[μ] u) :
    costIntegral μ g u = ((∫⁻ x, (g (f x)).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  rw [costIntegral_def]
  congr 1
  refine lintegral_congr_ae (hf.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

/-- `costIntegral μ g 0 = 0` when `g 0 = 0`. -/
@[simp]
theorem costIntegral_zero {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {g : ℝ → EReal} (hg0 : g 0 = 0) : costIntegral μ g 0 = 0 := by
  rw [costIntegral_eq_lintegral_of_ae_eq g (Lp.coeFn_zero ℝ 2 μ).symm]
  simp [hg0]

/-- Restricting `u` to `A` via `chiMulCLM` cannot increase `costIntegral` when `g 0 = 0` and
`0 ≤ g`. -/
theorem costIntegral_chi_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {A : Set E} (hA : NullMeasurableSet A μ)
    (u : Lp ℝ 2 μ) :
    costIntegral μ g (chiMulCLM μ hA u) ≤ costIntegral μ g u := by
  rw [costIntegral_eq_lintegral_of_ae_eq g (chiMulCLM_coeFn μ hA u).symm, costIntegral_def,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  refine lintegral_mono_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, hg.map_zero]

/-- Finiteness of `costIntegral μ g u` yields a.e. membership in `effDom g`, integrability of
`(g ∘ u).toReal`, and equality with the Bochner integral. -/
theorem costIntegral_integrable_of_ne_top {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {u : Lp ℝ 2 μ} (hu : costIntegral μ g u ≠ ⊤) :
    (∀ᵐ x ∂μ, g (u x) ≠ ⊤) ∧ Integrable (fun x ↦ (g (u x)).toReal) μ ∧
      costIntegral μ g u = ((∫ x, (g (u x)).toReal ∂μ : ℝ) : EReal) := by
  rw [costIntegral_def, ne_eq, EReal.coe_ennreal_eq_top_iff] at hu
  have hm_enn : AEMeasurable (fun x ↦ (g (u x)).toENNReal) μ :=
    hg.measurable.ereal_toENNReal.comp_aemeasurable (Lp.aestronglyMeasurable u).aemeasurable
  have hae_lt : ∀ᵐ x ∂μ, (g (u x)).toENNReal < ⊤ := ae_lt_top' hm_enn hu
  have hae_top : ∀ᵐ x ∂μ, g (u x) ≠ ⊤ := by
    filter_upwards [hae_lt] with x hx
    exact fun htop ↦ hx.ne (by simp [htop])
  have hae_enorm : ∀ᵐ x ∂μ, ‖(g (u x)).toReal‖ₑ = (g (u x)).toENNReal := by
    filter_upwards [hae_top] with x hx
    have hnn : 0 ≤ (g (u x)).toReal := EReal.toReal_nonneg (hg.nonneg (u x))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    calc ENNReal.ofReal (g (u x)).toReal
        = ((g (u x)).toReal : EReal).toENNReal := (EReal.real_coe_toENNReal _).symm
      _ = (g (u x)).toENNReal := by rw [EReal.coe_toReal hx (hg.ne_bot _)]
  have hm_real : AEStronglyMeasurable (fun x ↦ (g (u x)).toReal) μ :=
    (hg.measurable.ereal_toReal.comp_aemeasurable
      (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable
  have hint : Integrable (fun x ↦ (g (u x)).toReal) μ := by
    refine ⟨hm_real, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae_enorm]
    exact lt_top_iff_ne_top.mpr hu
  have hofReal_ae : (fun x ↦ ENNReal.ofReal (g (u x)).toReal) =ᵐ[μ]
      fun x ↦ (g (u x)).toENNReal := by
    filter_upwards [hae_enorm] with x hx
    have hnn : 0 ≤ (g (u x)).toReal := EReal.toReal_nonneg (hg.nonneg (u x))
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn] using hx
  have heq : costIntegral μ g u = ((∫ x, (g (u x)).toReal ∂μ : ℝ) : EReal) := by
    rw [costIntegral_def,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x ↦ EReal.toReal_nonneg (hg.nonneg _)) hm_real,
      lintegral_congr_ae hofReal_ae, EReal.coe_ennreal_toReal hu]
  exact ⟨hae_top, hint, heq⟩

/-- Converse representation: when `(g ∘ u)` is finite a.e. and `(g ∘ u).toReal` is integrable,
`costIntegral` equals the Bochner integral. -/
theorem costIntegral_eq_coe_of_integrable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {u : Lp ℝ 2 μ}
    (htop : ∀ᵐ x ∂μ, g (u x) ≠ ⊤) (hint : Integrable (fun x ↦ (g (u x)).toReal) μ) :
    costIntegral μ g u = ((∫ x, (g (u x)).toReal ∂μ : ℝ) : EReal) := by
  have hae : (fun x ↦ (g (u x)).toENNReal) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g (u x)).toReal := by
    filter_upwards [htop] with x hx
    rw [← EReal.real_coe_toENNReal, EReal.coe_toReal hx (hg.ne_bot _)]
  have hlt : ∫⁻ x, (g (u x)).toENNReal ∂μ ≠ ⊤ := by
    rw [lintegral_congr_ae hae]
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    refine ne_top_of_le_ne_top hfin.ne (le_of_eq (lintegral_congr_ae (Eventually.of_forall ?_)))
    intro x
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (EReal.toReal_nonneg (hg.nonneg _))]
  exact (costIntegral_integrable_of_ne_top hg (by
    rw [costIntegral_def, ne_eq, EReal.coe_ennreal_eq_top_iff]; exact hlt)).2.2

/-- Control objective (Eq. `(1.4)`, `top.tex:151–153`):
$J(u, A) := \frac{1}{2}\|S(\chi_A u) - y_d\|_Y^2 + \int_\Omega (g(u(x)) + \chi_A(x)\beta(x))\,dx$.
-/
def controlObj {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (u : Lp ℝ 2 (volume.restrict Ω)) : EReal :=
  (((1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2 +
    ∫ x in A, β x ∂(volume.restrict Ω) : ℝ) : EReal) +
      costIntegral (volume.restrict Ω) g u

/-- Definitional unfolding of `controlObj`. -/
theorem controlObj_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    controlObj Ω S yd g β A hA u =
      (((1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2 +
        ∫ x in A, β x ∂(volume.restrict Ω) : ℝ) : EReal) +
          costIntegral (volume.restrict Ω) g u := by rfl

/-- `controlObj` never takes `⊥`. -/
theorem controlObj_ne_bot {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    controlObj Ω S yd g β A hA u ≠ ⊥ := by
  rw [controlObj_def]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, costIntegral_ne_bot _ _ _⟩

/-- Evaluation of `controlObj` at `u = 0` when `g 0 = 0`. -/
@[simp]
theorem controlObj_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} (hg0 : g 0 = 0) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω)) :
    controlObj Ω S yd g β A hA 0 =
      (((1 / 2 : ℝ) * ‖yd‖ ^ 2 + ∫ x in A, β x ∂(volume.restrict Ω) : ℝ) : EReal) := by
  simp [controlObj_def, costIntegral_zero _ hg0]

/-- Inequality (2.1) (`top.tex:386–388`): $J(\chi_A u, A) \le J(u, A)$. -/
theorem controlObj_chi_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    controlObj Ω S yd g β A hA (chiMulCLM (volume.restrict Ω) hA u) ≤
      controlObj Ω S yd g β A hA u := by
  rw [controlObj_def, controlObj_def, chiMulCLM_idem]
  exact add_le_add le_rfl (costIntegral_chi_le _ hg hA u)

/-- Minimizer predicate for the subproblem `(P_A)`. -/
def IsSubproblemMin {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  IsMinOn (controlObj Ω S yd g β A hA) univ uA

/-- Unfolding characterization of `IsSubproblemMin`. -/
@[simp, grind =]
theorem isSubproblemMin_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} :
    IsSubproblemMin Ω S yd g β A hA uA ↔
      ∀ u : Lp ℝ 2 (volume.restrict Ω),
        controlObj Ω S yd g β A hA uA ≤ controlObj Ω S yd g β A hA u := by
  simp [IsSubproblemMin, isMinOn_univ_iff]

/-- Associated state `(2.4)`: $y_A := S(\chi_A u_A)$. -/
def stateOf {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) : Y :=
  S (chiMulCLM (volume.restrict Ω) hA uA)

/-- Definitional unfolding of `stateOf`. -/
theorem stateOf_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    stateOf Ω S A hA uA = S (chiMulCLM (volume.restrict Ω) hA uA) := by rfl

/-- Associated adjoint state `(2.5)`: $p_A := S^*(y_A - y_d)$. -/
def adjointOf {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) : Lp ℝ 2 (volume.restrict Ω) :=
  S.adjoint (stateOf Ω S A hA uA - yd)

/-- Definitional unfolding of `adjointOf`. -/
theorem adjointOf_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    adjointOf Ω S yd A hA uA = S.adjoint (stateOf Ω S A hA uA - yd) := by rfl

/-- Canonical $L^q(\Omega)$ representative of the adjoint state $p_A = S^*(S(\chi_A u_A) - y_d)$
under `(A5)`. -/
@[expose] def adjointLq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) : Lp ℝ q (volume.restrict Ω) :=
  sstarSLift hS (chiMulCLM (volume.restrict Ω) hA uA) -
    hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)

private lemma coeFn_sub_ae_eq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {q : ℝ≥0∞} {a b : Lp ℝ q μ} {a' b' : Lp ℝ 2 μ}
    (ha : ⇑a =ᵐ[μ] ⇑a') (hb : ⇑b =ᵐ[μ] ⇑b') :
    ⇑(a - b) =ᵐ[μ] ⇑(a' - b') := by
  filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_sub a' b', ha, hb] with x hx1 hx2 hxa hxb
  rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, hxa, hxb]

private theorem coeFn_adjointLq_aux {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) (u : Lp ℝ 2 (volume.restrict Ω)) :
    ⇑(sstarSLift hS u - hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ))
      =ᵐ[volume.restrict Ω] ⇑(S.adjoint (S u) - S.adjoint yd) :=
  coeFn_sub_ae_eq (a' := S.adjoint (S u)) (b' := S.adjoint yd)
    (sstarSLift_coeFn hS u) hS.memLp_adjoint_yd.coeFn_toLp

/-- Almost-everywhere equality `⇑(adjointLq ...) =ᵐ[μ] ⇑(adjointOf ...)`. -/
theorem adjointLq_coeFn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    ⇑(adjointLq Ω hS A hA uA) =ᵐ[volume.restrict Ω] ⇑(adjointOf Ω S yd A hA uA) := by
  have hadj : adjointOf Ω S yd A hA uA =
      S.adjoint (S (chiMulCLM (volume.restrict Ω) hA uA)) - S.adjoint yd := by
    rw [adjointOf_def, stateOf_def, map_sub]
  exact (coeFn_adjointLq_aux hS (chiMulCLM (volume.restrict Ω) hA uA)).trans
    (Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℝ 2 (volume.restrict Ω) ↦ ⇑f) hadj.symm))

/-- Value function `(1.5)`: $J(A) := \inf_{u \in L^2(\Omega)} J(u, A)$ (evaluated in $\mathbb{R}$;
equal to the exact extended-real infimum under `(A1)–(A3), (A6)`). -/
def valueFunc {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)) : ℝ :=
  (⨅ u : Lp ℝ 2 (volume.restrict Ω), controlObj Ω S yd g β A hA u).toReal

/-- Definitional unfolding of `valueFunc`. -/
theorem valueFunc_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)) :
    valueFunc Ω S yd g β A hA =
      (⨅ u : Lp ℝ 2 (volume.restrict Ω), controlObj Ω S yd g β A hA u).toReal := by rfl

/-- Uniform lower bound on `controlObj` under `(A3), (A6)`. -/
theorem neg_lintegral_abs_beta_le_controlObj {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    ((- ∫ x, |β x| ∂(volume.restrict Ω) : ℝ) : EReal) ≤ controlObj Ω S yd g β A hA u := by
  have h1 : (- ∫ x, |β x| ∂(volume.restrict Ω)) ≤ ∫ x in A, β x ∂(volume.restrict Ω) := by
    have hle : |∫ x in A, β x ∂(volume.restrict Ω)| ≤ ∫ x, |β x| ∂(volume.restrict Ω) := by
      calc |∫ x in A, β x ∂(volume.restrict Ω)|
          ≤ ∫ x in A, |β x| ∂(volume.restrict Ω) := abs_integral_le_integral_abs
        _ ≤ ∫ x, |β x| ∂(volume.restrict Ω) :=
            setIntegral_le_integral hβ.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
    linarith [neg_abs_le (∫ x in A, β x ∂(volume.restrict Ω))]
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2 := by
    positivity
  have h3 : (((- ∫ x, |β x| ∂(volume.restrict Ω) : ℝ) : EReal)) ≤
      (((1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2 +
        ∫ x in A, β x ∂(volume.restrict Ω) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith)
  exact h3.trans (le_add_of_nonneg_right (costIntegral_nonneg _ _ _))

/-- Under `(A1)–(A3), (A6)`, the value function `valueFunc` coincides in `EReal` with the true
infimum `⨅ u, controlObj ... u`. -/
theorem coe_valueFunc_eq_iInf {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω)) :
    (valueFunc Ω S yd g β A hA : EReal) =
      ⨅ u : Lp ℝ 2 (volume.restrict Ω), controlObj Ω S yd g β A hA u := by
  rw [valueFunc_def]
  refine EReal.coe_toReal ?_ ?_
  · exact ne_top_of_le_ne_top (by rw [controlObj_zero S yd hg.map_zero]; exact EReal.coe_ne_top _)
      (iInf_le (controlObj Ω S yd g β A hA) 0)
  · have hbot : ((- ∫ x, |β x| ∂(volume.restrict Ω) : ℝ) : EReal) ≤
        ⨅ u : Lp ℝ 2 (volume.restrict Ω), controlObj Ω S yd g β A hA u :=
      le_iInf (neg_lintegral_abs_beta_le_controlObj S yd hβ hA)
    exact ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le hbot)

/-- For any minimizer `uA` of `(P_A)`, `controlObj ... uA = (valueFunc ... : EReal)` and
`valueFunc = (controlObj ... uA).toReal`. -/
theorem controlObj_eq_coe_valueFunc_of_isMin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    controlObj Ω S yd g β A hA uA = (valueFunc Ω S yd g β A hA : EReal) ∧
      (controlObj Ω S yd g β A hA uA).toReal = valueFunc Ω S yd g β A hA := by
  have hi : (⨅ u, controlObj Ω S yd g β A hA u) = controlObj Ω S yd g β A hA uA :=
    le_antisymm (iInf_le _ uA) (le_iInf (isSubproblemMin_iff.mp hmin))
  have h1 : controlObj Ω S yd g β A hA uA = (valueFunc Ω S yd g β A hA : EReal) :=
    hi.symm.trans (coe_valueFunc_eq_iInf S yd hg hβ hA).symm
  exact ⟨h1, by rw [h1, EReal.toReal_coe]⟩

/-- A minimizer `uA` of `(P_A)` has finite objective value (even without `β ∈ L¹`), hence finite
`costIntegral` and `(g ∘ uA)` finite a.e. -/
theorem controlObj_ne_top_of_isMin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    controlObj Ω S yd g β A hA uA ≠ ⊤ ∧ costIntegral (volume.restrict Ω) g uA ≠ ⊤ := by
  have hle : controlObj Ω S yd g β A hA uA ≤ controlObj Ω S yd g β A hA 0 :=
    isSubproblemMin_iff.mp hmin 0
  rw [controlObj_zero S yd hg.map_zero β hA] at hle
  have hobj_nt : controlObj Ω S yd g β A hA uA ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hcost_nt : costIntegral (volume.restrict Ω) g uA ≠ ⊤ := by
    intro htop
    rw [controlObj_def, htop, EReal.coe_add_top] at hobj_nt
    exact hobj_nt rfl
  exact ⟨hobj_nt, hcost_nt⟩

/-- Uniform lower bound `-∫_Ω |β| ≤ valueFunc A` for all measurable subsets `A`. -/
theorem neg_lintegral_abs_beta_le_valueFunc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω)) :
    (- ∫ x, |β x| ∂(volume.restrict Ω)) ≤ valueFunc Ω S yd g β A hA := by
  rw [← EReal.coe_le_coe_iff, coe_valueFunc_eq_iInf S yd hg hβ hA]
  exact le_iInf (neg_lintegral_abs_beta_le_controlObj S yd hβ hA)

/-- `valueFunc` is invariant under changing the set `A` on a null set relative to `Ω`. -/
theorem valueFunc_congr_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    (hAB : A =ᵐ[volume.restrict Ω] B) :
    valueFunc Ω S yd g β A hA = valueFunc Ω S yd g β B hB := by
  have hchi : chiMulCLM (volume.restrict Ω) hA = chiMulCLM (volume.restrict Ω) hB := by
    ext1 u
    refine Lp.ext ?_
    filter_upwards [chiMulCLM_coeFn_mul (volume.restrict Ω) hA u,
      chiMulCLM_coeFn_mul (volume.restrict Ω) hB u, hAB.mem_iff] with x hxA hxB hmem
    rw [hxA, hxB]
    by_cases hx : x ∈ A
    · rw [charFun_of_mem hx, charFun_of_mem (hmem.mp hx)]
    · rw [charFun_of_notMem hx, charFun_of_notMem (fun h ↦ hx (hmem.mpr h))]
  have hint : ∫ x in A, β x ∂(volume.restrict Ω) = ∫ x in B, β x ∂(volume.restrict Ω) :=
    setIntegral_congr_set hAB
  have hobj : controlObj Ω S yd g β A hA = controlObj Ω S yd g β B hB := by
    ext1 u
    simp only [controlObj_def, hchi, hint]
  simp only [valueFunc_def, hobj]

end SmoothingAndObjective

end Papers.arxiv_2211_12246

end

end
