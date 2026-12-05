module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.AntiConcentration.MaxDensity
public import Papers.arxiv_2208_09534.StatuljavicusDecay
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Density
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Normalized Partial-Sum Laws, Plancherel Smoothing, and Fourier-Inversion Densities

Formalizes the normalized partial-sum infrastructure (`normalizedSumLaw`, `normalizedSumDensity`,
`normalizedSum`), the Plancherel identity for bounded-density laws, Section 2 Proposition 2.1
(Equations (2.1)–(2.3)) on smoothing of convolved densities, and Equation (6.1) (Fourier-inversion
representation of `p_n(x)`) of S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's local
limit theorem, its refinement, and related results* (`arXiv:2208.09534v2`), under standard Lean
axioms.

## Main declarations

- `normalizedSumLaw`, `normalizedSumDensity`, `normalizedSum`: law, continuous Fourier-inversion
  density, and normalized partial sum $(X_1 + \dots + X_n) / \sqrt{n}$.
- `hasLaw_normalizedSum`, `variance_id_normalizedSumLaw`,
  `one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le`: i.i.d. law, variance invariance,
  and sharp lower bound $M \ge 1 / (2\sqrt{3})$.
- `integral_norm_charFun_sq_eq`, `integral_norm_charFun_sq_le`, `integral_norm_charFun_sum_le`,
  `hasPDF_sum_of_maxDensity_le`, `maxDensity_sum_le_prod_rpow`,
  `uniformContinuous_charFunDensity_sum`, `tendsto_charFunDensity_sum_cocompact`: Plancherel
  identity and Section 2 Proposition 2.1 ((2.1)–(2.3)).
- `normalizedSumDensity_le_sqrt_div`, `normalizedSumDensity_eq_re_integral`: growth bound and
  Equation (6.1) Fourier-inversion formula.

## Source correspondence

- `main.tex`:
  - Section 2, Proposition 2.1 & Equations (2.1)–(2.3) (lines 407–462):
    `integral_norm_charFun_sq_eq`, `integral_norm_charFun_sq_le`,
    `integrable_charFun_sum_of_maxDensity_le`, `integral_norm_charFun_sum_le`,
    `hasPDF_sum_of_maxDensity_le`, `pdf_sum_ae_eq_charFunDensity`, `charFunDensity_sum_le`,
    `maxDensity_sum_le_prod_rpow`, `uniformContinuous_charFunDensity_sum`,
    `tendsto_charFunDensity_sum_cocompact`.
  - Section 6, Equation (6.1) (lines 1323–1334): `normalizedSumDensity_eq_re_integral`,
    `normalizedSumDensity_le_sqrt_div`, `uniformContinuous_normalizedSumDensity`,
    `tendsto_normalizedSumDensity_cocompact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology FourierTransform

/-! ### Normalized sums, laws, and Fourier-inversion densities -/

section NormalizedSums

/-- Law of the normalized partial sum $(X_1 + \dots + X_n) / \sqrt{n}$ for i.i.d. copies of `X`
under `P`. At `n = 0` this equals `Measure.dirac 0`. -/
noncomputable def normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) : Measure ℝ :=
  ((P.map X).convolutionPower n).map ((Real.sqrt n)⁻¹ * ·)

/-- Canonical continuous Fourier-inversion density of `normalizedSumLaw X P n` on `ℝ`. -/
noncomputable def normalizedSumDensity {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  (normalizedSumLaw X P n).charFunDensity x

/-- Normalized partial sum $(X_0 + \dots + X_{n - 1}) / \sqrt{n}$ of a sequence `X : ℕ → Ω → ℝ`. -/
noncomputable def normalizedSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, X k ω) / Real.sqrt n

/-- Definitional unfolding of `normalizedSumLaw`. -/
theorem normalizedSumLaw_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) : normalizedSumLaw X P n = ((P.map X).convolutionPower n).map ((Real.sqrt n)⁻¹ * ·) :=
  by rw [normalizedSumLaw]

/-- Definitional unfolding of `normalizedSumDensity`. -/
theorem normalizedSumDensity_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) (x : ℝ) : normalizedSumDensity X P n x = (normalizedSumLaw X P n).charFunDensity x :=
  by rw [normalizedSumDensity]

/-- Definitional unfolding of `normalizedSum`. -/
theorem normalizedSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    normalizedSum X n ω = (∑ k ∈ Finset.range n, X k ω) / Real.sqrt n := by
  rw [normalizedSum]

@[simp]
theorem normalizedSumLaw_zero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    normalizedSumLaw X P 0 = Measure.dirac 0 := by
  rw [normalizedSumLaw_def, Measure.convolutionPower_zero,
    Measure.map_dirac' (measurable_const_mul _)]
  simp

@[simp]
theorem normalizedSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    normalizedSum X 0 ω = 0 := by
  simp [normalizedSum_def]

/-- The normalized partial-sum law `normalizedSumLaw X P n` is a probability measure. -/
theorem isProbabilityMeasure_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (n : ℕ) :
    IsProbabilityMeasure (normalizedSumLaw X P n) := by
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr
    inferInstance

/-- A finite upper bound on `maxDensity X P` implies `AEMeasurable X P`. -/
theorem mem_maxDensity_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {M : ℝ} (hM : maxDensity X P ≤ ENNReal.ofReal M) :
    AEMeasurable X P :=
  let _ := ((maxDensity_le_ofReal_iff (X := X) (P := P)).mp hM).1
  HasPDF.aemeasurable X P volume

/-- A finite upper bound `maxDensity X P ≤ ENNReal.ofReal M` forces `0 < M`. -/
theorem pos_of_maxDensity_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} (hM : maxDensity X P ≤ ENNReal.ofReal M) :
    0 < M :=
  let h := (maxDensity_le_ofReal_iff (X := X) (P := P)).mp hM
  let _ := h.1
  pos_of_pdf_ae_le h.2

/-- Characteristic function of `normalizedSumLaw X P n` at frequency `t`. -/
@[simp]
theorem charFun_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (n : ℕ) (t : ℝ) :
    charFun (normalizedSumLaw X P n) t = charFun (P.map X) ((Real.sqrt n)⁻¹ * t) ^ n := by
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [normalizedSumLaw_def, charFun_map_mul, Measure.charFun_convolutionPower]

/-- Pointwise nonnegativity of `normalizedSumDensity`. -/
theorem normalizedSumDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (n : ℕ) (x : ℝ) :
    0 ≤ normalizedSumDensity X P n x := by
  have := isProbabilityMeasure_normalizedSumLaw hX n; exact Measure.charFunDensity_nonneg x

/-- Continuity of `normalizedSumDensity`. -/
theorem continuous_normalizedSumDensity {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (n : ℕ) :
    Continuous (normalizedSumDensity X P n) := by
  have := isProbabilityMeasure_normalizedSumLaw hX n; exact Measure.continuous_charFunDensity

/-- Any i.i.d. sequence with common marginal law `P.map X` has `normalizedSum Xseq n`
distributed according to `normalizedSumLaw X P n`. -/
theorem hasLaw_normalizedSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℝ} {Xseq : ℕ → Ω' → ℝ}
    (hindep : iIndepFun Xseq P') (hident : ∀ k : ℕ, IdentDistrib (Xseq k) X P' P) (n : ℕ) :
    HasLaw (normalizedSum Xseq n) (normalizedSumLaw X P n) P' := by
  have hsum := hindep.hasLaw_finset_sum_convolutionPower
    (fun k ↦ ⟨(hident k).aemeasurable_fst, (hident k).map_eq⟩) (Finset.range n)
  rw [Finset.card_range] at hsum
  have heq : normalizedSum Xseq n = ((Real.sqrt n)⁻¹ * ·) ∘ (∑ k ∈ Finset.range n, Xseq k) := by
    ext ω; simp [normalizedSum_def, div_eq_inv_mul, Finset.sum_apply]
  rw [heq, normalizedSumLaw_def]
  exact HasLaw.comp ⟨(measurable_const_mul _).aemeasurable, rfl⟩ hsum

/-- A finite upper bound on `(normalizedSumLaw X P n₀).maxDensity` forces `0 < n₀`. -/
theorem pos_of_maxDensity_normalizedSumLaw_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {n₀ : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) : 0 < n₀ := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · rw [normalizedSumLaw_zero, Measure.maxDensity_dirac] at hM
    exact False.elim (ENNReal.ofReal_lt_top.not_ge hM)
  · exact hn₀

/-- Existence of a canonical i.i.d. sequence on `ℕ → ℝ` with marginal law `P.map X`. -/
theorem canonical_iid_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∃ (P' : Measure (ℕ → ℝ)) (Xseq : ℕ → (ℕ → ℝ) → ℝ), IsProbabilityMeasure P' ∧
      iIndepFun Xseq P' ∧ (∀ k, Measurable (Xseq k)) ∧ (∀ k, IdentDistrib (Xseq k) X P' P) ∧
      ∀ k, MemLp (Xseq k) 2 P' := by
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  let P' : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P.map X
  let Xseq : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  refine ⟨P', Xseq, inferInstance, iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P.map X),
    fun k ↦ measurable_pi_apply k, fun k ↦ ⟨(measurable_pi_apply k).aemeasurable,
      hX.aemeasurable, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P.map X) k⟩,
    fun k ↦ ?_⟩
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_pi_apply k).aemeasurable).mp ?_
  rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P.map X)]
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX

private lemma memLp_id_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (n : ℕ) :
    MemLp id 2 (normalizedSumLaw X P n) := by
  obtain ⟨P', Xseq, hP', hindep, _, hident, hmem⟩ := canonical_iid_seq hX
  have hlaw := hasLaw_normalizedSum (P := P) (P' := P') hindep hident n
  have hsum_mem : MemLp (normalizedSum Xseq n) 2 P' := by
    have hfun : normalizedSum Xseq n = (Real.sqrt n)⁻¹ • (∑ k ∈ Finset.range n, Xseq k) := by
      ext ω; simp [normalizedSum_def, div_eq_inv_mul]
    rw [hfun]; exact (memLp_finsetSum' (Finset.range n) fun k _ ↦ hmem k).const_smul _
  rw [← hlaw.map_eq]
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mpr hsum_mem

/-- Under unit variance, `normalizedSumLaw X P n` has variance `1` for every `1 ≤ n`. -/
theorem variance_id_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hvar : variance X P = 1)
    {n : ℕ} (hn : 1 ≤ n) : variance id (normalizedSumLaw X P n) = 1 := by
  obtain ⟨P', Xseq, hP', hindep, _, hident, hmem⟩ := canonical_iid_seq hX
  have hlaw := hasLaw_normalizedSum (P := P) (P' := P') hindep hident n
  have hvar_k : ∀ k : ℕ, variance (Xseq k) P' = 1 := fun k ↦ (hident k).variance_eq.trans hvar
  rw [← hlaw.variance_eq, show normalizedSum Xseq n =
      fun ω ↦ (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, Xseq k) ω by
    ext ω; simp [normalizedSum_def, div_eq_inv_mul], variance_const_mul,
    IndepFun.variance_sum (fun k _ ↦ hmem k) fun i _ j _ hij ↦ hindep.indepFun hij]
  simp_rw [hvar_k, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Under unit variance and `(normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M`,
automatically `1 / (2 * √3) ≤ M` (and hence `0 < M`). -/
theorem one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (hvar : variance X P = 1) {n₀ : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) :
    1 / (2 * Real.sqrt 3) ≤ M := by
  have hn₀ : 0 < n₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have := isProbabilityMeasure_normalizedSumLaw hX.aemeasurable n₀
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM
  have hunc := one_div_two_sqrt_three_sqrt_variance_le_of_rnDeriv_ae_le hac hrn
    (memLp_id_normalizedSumLaw hX n₀)
  rwa [variance_id_normalizedSumLaw hX hvar hn₀, Real.sqrt_one, mul_one] at hunc

end NormalizedSums

/-! ### Plancherel identity and Section 2 density smoothing (Proposition 2.1) -/

section Proposition21

private lemma measure_maxDensity_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    μ.maxDensity ≠ 0 := by
  intro h0
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.zero_ne_top).mp h0.le
  have h1 : μ Set.univ = 0 := by
    rw [← Measure.withDensity_rnDeriv_eq μ volume hac, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (lintegral_eq_zero_iff' (Measure.measurable_rnDeriv μ volume).aemeasurable).mpr
      (hrn.mono fun _ hx ↦ nonpos_iff_eq_zero.mp hx)
  exact one_ne_zero (measure_univ (μ := μ) ▸ h1)

/-- The essential supremum density `maxDensity X P` is nonzero for any probability law. -/
theorem maxDensity_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) : maxDensity X P ≠ 0 := by
  by_cases hX : HasPDF X P volume
  · have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
    rw [maxDensity_eq_map_maxDensity hX.aemeasurable]; exact measure_maxDensity_ne_zero
  · rw [maxDensity_of_not_hasPDF hX]; exact ENNReal.top_ne_zero

private lemma charFun_eq_fourier_rnDeriv {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    (t : ℝ) : charFun μ t =
      𝓕 (fun x : ℝ ↦ ((μ.rnDeriv volume x).toReal : ℂ)) (-(2 * Real.pi)⁻¹ * t) := by
  have hwd := Measure.withDensity_rnDeriv_eq μ volume hμ
  rw [Real.fourier_eq]
  conv_lhs => rw [charFun_apply_real, ← hwd,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ volume)
      (Measure.rnDeriv_lt_top μ volume)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Complex.real_smul, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    mul_comm (Complex.exp _), RCLike.inner_apply]
  simp only [starRingEnd_apply, star_trivial, mul_comm (-(2 * Real.pi)⁻¹ * t) x]
  congr 2; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact_mod_cast congrArg (fun u : ℝ ↦ (u : ℂ) * Complex.I)
    (show (t * x : ℝ) = 2 * Real.pi * -(x * (-(2 * Real.pi)⁻¹ * t)) by field_simp [hpi])

private lemma density_l1_l2_of_rnDeriv_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) :
    (Integrable (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) volume ∧
        ∫ x : ℝ, (μ.rnDeriv volume x).toReal = 1) ∧
      MemLp (fun x : ℝ ↦ ((μ.rnDeriv volume x).toReal : ℂ)) 2 (volume : Measure ℝ) ∧
      Integrable (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal ^ 2) volume := by
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hμ hM
  have hq_nn : ∀ x, 0 ≤ (μ.rnDeriv volume x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hq_le : ∀ᵐ x ∂volume, (μ.rnDeriv volume x).toReal ≤ M :=
    hM.mono fun x hx ↦ ENNReal.toReal_le_of_le_ofReal hM_pos.le hx
  have hwd : μ = volume.withDensity fun x ↦ ENNReal.ofReal (μ.rnDeriv volume x).toReal := by
    refine (Measure.withDensity_rnDeriv_eq μ volume hμ).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top μ volume] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hqm : AEMeasurable (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) volume :=
    (Measure.measurable_rnDeriv μ volume).ennreal_toReal.aemeasurable
  have hq_int : Integrable (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) volume :=
    integrable_of_eq_withDensity hwd hqm (ae_of_all _ hq_nn)
  have hq_one : ∫ x : ℝ, (μ.rnDeriv volume x).toReal = 1 := by
    have h1 := integral_withDensity_ofReal (μ := volume) hqm (ae_of_all _ hq_nn) (fun _ ↦ (1 : ℝ))
    rw [← hwd] at h1; simpa [smul_eq_mul, mul_one, probReal_univ] using h1.symm
  have hq_sq : Integrable (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal ^ 2) volume := by
    refine (hq_int.const_mul M).mono' ((hqm.pow_const 2).aestronglyMeasurable)
      (hq_le.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]; exact mul_le_mul_of_nonneg_right hx (hq_nn x)
  have hqC_mem : MemLp (fun x : ℝ ↦ ((μ.rnDeriv volume x).toReal : ℂ)) 2 (volume : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq_norm (f := fun x : ℝ ↦ ((μ.rnDeriv volume x).toReal : ℂ))
      hq_int.ofReal.aestronglyMeasurable).mpr ?_
    simpa [Complex.norm_real, sq_abs] using hq_sq
  exact ⟨⟨hq_int, hq_one⟩, hqC_mem, hq_sq⟩

/-- **Plancherel identity for probability measures with bounded density**:
`∫ t : ℝ, ‖charFun μ t‖ ^ 2 = 2 * π * ∫ x : ℝ, (μ.rnDeriv volume x).toReal ^ 2`. -/
theorem integral_norm_charFun_sq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) :
    ∫ t : ℝ, ‖charFun μ t‖ ^ 2 =
      2 * Real.pi * ∫ x : ℝ, (μ.rnDeriv volume x).toReal ^ 2 := by
  let q : ℝ → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  let qC : ℝ → ℂ := fun x ↦ (q x : ℂ)
  obtain ⟨⟨hq_int, _⟩, hqC_mem2, _⟩ := density_l1_l2_of_rnDeriv_le hμ hM
  have hplanch := hq_int.ofReal.eLpNorm_fourier_two_eq hqC_mem2
  have hf_mem2 : MemLp (𝓕 qC) 2 (volume : Measure ℝ) := hq_int.ofReal.memLp_fourier_two hqC_mem2
  have hplanch_sq : ∫ u : ℝ, ‖𝓕 qC u‖ ^ 2 = ∫ x : ℝ, q x ^ 2 := by
    have hnorm := congrArg (fun z : ℝ≥0∞ ↦ (z.toReal) ^ 2) hplanch
    have hL : ∫ u : ℝ, ‖hf_mem2.toLp (𝓕 qC) u‖ ^ 2 = ∫ u : ℝ, ‖𝓕 qC u‖ ^ 2 :=
      integral_congr_ae (hf_mem2.coeFn_toLp.mono fun u hu ↦ by dsimp only; rw [hu])
    have hR : ∫ x : ℝ, ‖hqC_mem2.toLp qC x‖ ^ 2 = ∫ x : ℝ, ‖qC x‖ ^ 2 :=
      integral_congr_ae (hqC_mem2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hqC_sq : ∫ x : ℝ, ‖qC x‖ ^ 2 = ∫ x : ℝ, q x ^ 2 := by
      congr 1; ext x; simp [qC, sq_abs]
    have hlhs : ∫ u : ℝ, ‖𝓕 qC u‖ ^ 2 = ∫ x : ℝ, ‖qC x‖ ^ 2 := by
      rw [← hL, ← hR, Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
        Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf_mem2.coeFn_toLp,
        eLpNorm_congr_ae hqC_mem2.coeFn_toLp, hnorm]
    exact hlhs.trans hqC_sq
  calc ∫ t : ℝ, ‖charFun μ t‖ ^ 2
      = ∫ t : ℝ, ‖𝓕 qC (-(2 * Real.pi)⁻¹ * t)‖ ^ 2 :=
        integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [charFun_eq_fourier_rnDeriv hμ t])
    _ = |(-(2 * Real.pi)⁻¹)⁻¹| * ∫ u : ℝ, ‖𝓕 qC u‖ ^ 2 := by
        rw [Measure.integral_comp_mul_left (fun u ↦ ‖𝓕 qC u‖ ^ 2) (-(2 * Real.pi)⁻¹), smul_eq_mul]
    _ = 2 * Real.pi * ∫ x : ℝ, q x ^ 2 := by
        rw [hplanch_sq, abs_inv, abs_neg, abs_of_pos (by positivity), inv_inv]

/-- Plancherel $L^2$ upper bound for characteristic functions of probability measures with density
bounded by `M`: `∫ t : ℝ, ‖charFun μ t‖ ^ 2 ≤ 2 * π * M`. -/
theorem integral_norm_charFun_sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) :
    ∫ t : ℝ, ‖charFun μ t‖ ^ 2 ≤ 2 * Real.pi * M := by
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hμ hM
  let q : ℝ → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  obtain ⟨⟨hq_int, hq_one⟩, _, hq_sq⟩ := density_l1_l2_of_rnDeriv_le hμ hM
  have hq_le : ∀ᵐ x ∂volume, q x ≤ M :=
    hM.mono fun x hx ↦ ENNReal.toReal_le_of_le_ofReal hM_pos.le hx
  rw [integral_norm_charFun_sq_eq hμ hM]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ x : ℝ, q x ^ 2 ≤ ∫ x : ℝ, M * q x :=
        integral_mono_ae hq_sq (hq_int.const_mul M)
          (hq_le.mono fun x hx ↦ by
            dsimp only; rw [sq]; exact mul_le_mul_of_nonneg_right hx ENNReal.toReal_nonneg)
    _ = M * ∫ x : ℝ, q x := integral_const_mul M q
    _ = M := by rw [hq_one, mul_one]

/-- Integrability of `‖charFun μ‖ ^ m` for every `m ≥ 2` when `μ` has density bounded by `M`. -/
theorem integrable_norm_charFun_pow_of_maxDensity_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hμ : μ.maxDensity ≤ ENNReal.ofReal M) {m : ℕ} (hm : 2 ≤ m) :
    Integrable (fun t : ℝ ↦ ‖charFun μ t‖ ^ m) volume := by
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hμ
  obtain ⟨⟨hq_int, _⟩, hqC_mem, _⟩ := density_l1_l2_of_rnDeriv_le hac hrn
  have hint2 : Integrable (fun t : ℝ ↦ ‖charFun μ t‖ ^ 2) volume := by
    have hf2 : Integrable (fun u : ℝ ↦ ‖𝓕 (fun x : ℝ ↦ ((μ.rnDeriv volume x).toReal : ℂ)) u‖ ^ 2)
        volume := (hq_int.ofReal.memLp_fourier_two hqC_mem).norm.integrable_sq
    have hcomp := (integrable_comp_mul_left_iff
      (fun u ↦ ‖𝓕 (fun x : ℝ ↦ ((μ.rnDeriv volume x).toReal : ℂ)) u‖ ^ 2)
      (neg_ne_zero.mpr (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0)))).mpr hf2
    exact hcomp.congr (ae_of_all _ fun t ↦ by dsimp only; rw [charFun_eq_fourier_rnDeriv hac t])
  refine hint2.mono' ((continuous_charFun (μ := μ)).norm.pow m).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one t) hm

/-- Equation (2.1) and $L^1$ integrability of the characteristic function of a sum of `m ≥ 2`
independent random variables with bounded densities. -/
theorem integral_norm_charFun_sum_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {M : ι → ℝ}
    (hm : 2 ≤ Fintype.card ι) (hindep : iIndepFun ξ P)
    (hM : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)) :
    Integrable (charFun (P.map (fun ω ↦ ∑ i, ξ i ω))) volume ∧
      ∫ t : ℝ, ‖charFun (P.map (fun ω ↦ ∑ i, ξ i ω)) t‖ ≤
        2 * Real.pi * (∏ i, M i) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  have hm_pos : 0 < Fintype.card ι := lt_of_lt_of_le (by norm_num) hm
  have hm_ξ : ∀ i, AEMeasurable (ξ i) P := fun i ↦ mem_maxDensity_aemeasurable (hM i)
  have hM_pos : ∀ i, 0 < M i := fun i ↦ pos_of_maxDensity_le (hM i)
  have hμ_max : ∀ i, (P.map (ξ i)).maxDensity ≤ ENNReal.ofReal (M i) := fun i ↦ by
    rw [← maxDensity_eq_map_maxDensity (hm_ξ i)]; exact hM i
  have hcf_prod : ∀ t : ℝ, charFun (P.map (fun ω ↦ ∑ i, ξ i ω)) t =
      ∏ i, charFun (P.map (ξ i)) t := fun t ↦ by
    simpa only [Finset.prod_apply] using congrFun (hindep.charFun_map_fun_sum_eq_prod hm_ξ) t
  let f : ι → ℝ → ℝ≥0∞ := fun i t ↦ ENNReal.ofReal (‖charFun (P.map (ξ i)) t‖ ^ Fintype.card ι)
  let p : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hp_sum : ∑ i : ι, p i = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne')
  have hlint_i : ∀ i : ι, ∫⁻ t : ℝ, f i t ≤ ENNReal.ofReal (2 * Real.pi * M i) := fun i ↦ by
    have hint_i := integrable_norm_charFun_pow_of_maxDensity_le (hμ_max i) hm
    have := (Measure.isProbabilityMeasure_map_iff (hm_ξ i)).mpr ‹_›
    obtain ⟨hac_i, hrn_i⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp (hμ_max i)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_i (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal ((integral_mono hint_i
      (integrable_norm_charFun_pow_of_maxDensity_le (hμ_max i) le_rfl) fun t ↦
      pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one t) hm).trans
      (integral_norm_charFun_sq_le hac_i hrn_i))
  have hprod_eq : ∀ t : ℝ, ENNReal.ofReal ‖charFun (P.map (fun ω ↦ ∑ i, ξ i ω)) t‖ =
      ∏ i : ι, f i t ^ p i := fun t ↦ by
    rw [hcf_prod t, Complex.norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [f, p]
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (norm_nonneg _) _) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one]
  have hlint_le : ∫⁻ t : ℝ, ENNReal.ofReal ‖charFun (P.map (fun ω ↦ ∑ i, ξ i ω)) t‖ ≤
      ENNReal.ofReal (2 * Real.pi * (∏ i, M i) ^ ((Fintype.card ι : ℝ)⁻¹)) := by
    simp_rw [hprod_eq]
    refine (ENNReal.lintegral_prod_norm_pow_le Finset.univ
      (fun i _ ↦ (ENNReal.measurable_ofReal.comp
        ((continuous_charFun (μ := P.map (ξ i))).norm.pow _).measurable).aemeasurable)
      hp_sum fun i _ ↦ by positivity).trans ?_
    refine (Finset.prod_le_prod fun i _ ↦
        ENNReal.rpow_le_rpow (hlint_i i) (by positivity)).trans_eq ?_
    have hC_nn : ∀ i : ι, 0 ≤ 2 * Real.pi * M i := fun i ↦ by
      have hi := hM_pos i; positivity
    have hinv_nn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
    calc ∏ i : ι, ENNReal.ofReal (2 * Real.pi * M i) ^ (Fintype.card ι : ℝ)⁻¹
        = ∏ i : ι, ENNReal.ofReal ((2 * Real.pi * M i) ^ (Fintype.card ι : ℝ)⁻¹) :=
          Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_rpow_of_nonneg (hC_nn i) hinv_nn
      _ = ENNReal.ofReal (∏ i : ι, (2 * Real.pi * M i) ^ (Fintype.card ι : ℝ)⁻¹) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hC_nn i) _).symm
      _ = ENNReal.ofReal (2 * Real.pi * (∏ i, M i) ^ (Fintype.card ι : ℝ)⁻¹) := by
          congr 1
          have h2pi_pow : (2 * Real.pi) ^ ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)) =
              2 * Real.pi := by
            rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one]
          simp_rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) (hM_pos _).le,
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi)]
          rw [h2pi_pow, ← Real.finsetProd_rpow _ _ fun i _ ↦ (hM_pos i).le]
  have := (Measure.isProbabilityMeasure_map_iff
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hm_ξ i)).mpr ‹_›
  have hrhs_nn : 0 ≤ 2 * Real.pi * (∏ i, M i) ^ (Fintype.card ι : ℝ)⁻¹ :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (hM_pos i).le) _)
  refine ⟨⟨continuous_charFun.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr <| by
    simpa [ofReal_norm] using hlint_le.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
    continuous_charFun.norm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hrhs_nn hlint_le

/-- Integrability part of Equation (2.1) for a sum of `m ≥ 2` independent bounded-density
random variables. -/
theorem integrable_charFun_sum_of_maxDensity_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {M : ι → ℝ}
    (hm : 2 ≤ Fintype.card ι) (hindep : iIndepFun ξ P)
    (hM : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)) :
    Integrable (charFun (P.map (fun ω ↦ ∑ i, ξ i ω))) volume :=
  (integral_norm_charFun_sum_le hm hindep hM).1

/-- Pointwise Fourier-inversion density representation (`HasPDF`) for sums of `m ≥ 2`
independent bounded-density random variables. -/
theorem hasPDF_sum_of_maxDensity_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {M : ι → ℝ}
    (hm : 2 ≤ Fintype.card ι) (hindep : iIndepFun ξ P)
    (hM : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)) :
    HasPDF (fun ω ↦ ∑ i, ξ i ω) P volume := by
  have hm_sum : AEMeasurable (fun ω ↦ ∑ i, ξ i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ mem_maxDensity_aemeasurable (hM i)
  have := (Measure.isProbabilityMeasure_map_iff hm_sum).mpr ‹_›
  have hint := integrable_charFun_sum_of_maxDensity_le hm hindep hM
  exact hasPDF_of_hasLaw_withDensity
    (Measure.continuous_charFunDensity.measurable.aemeasurable.ennreal_ofReal)
    ⟨hm_sum, Measure.eq_withDensity_charFunDensity hint⟩

/-- Equation (2.2): the canonical Lebesgue density of `∑ i, ξ i` agrees a.e. with the
continuous Fourier-inversion density `(P.map (fun ω ↦ ∑ i, ξ i ω)).charFunDensity`. -/
theorem pdf_sum_ae_eq_charFunDensity {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {M : ι → ℝ}
    (hm : 2 ≤ Fintype.card ι) (hindep : iIndepFun ξ P)
    (hM : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)) :
    pdf (fun ω ↦ ∑ i, ξ i ω) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal ((P.map (fun ω ↦ ∑ i, ξ i ω)).charFunDensity x) := by
  have hm_sum : AEMeasurable (fun ω ↦ ∑ i, ξ i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ mem_maxDensity_aemeasurable (hM i)
  have := (Measure.isProbabilityMeasure_map_iff hm_sum).mpr ‹_›
  have hint := integrable_charFun_sum_of_maxDensity_le hm hindep hM
  exact pdf_eq_of_hasLaw_withDensity
    (Measure.continuous_charFunDensity.measurable.aemeasurable.ennreal_ofReal)
    ⟨hm_sum, Measure.eq_withDensity_charFunDensity hint⟩

/-- Pointwise density bound `q(x) ≤ (∏ i, M i) ^ (1 / card ι)` for `x : ℝ`. -/
theorem charFunDensity_sum_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {M : ι → ℝ}
    (hm : 2 ≤ Fintype.card ι) (hindep : iIndepFun ξ P)
    (hM : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)) (x : ℝ) :
    (P.map (fun ω ↦ ∑ i, ξ i ω)).charFunDensity x ≤
      (∏ i, M i) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  refine (Measure.charFunDensity_le _ x).trans ?_
  calc (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun (P.map (fun ω ↦ ∑ i, ξ i ω)) t‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (∏ i, M i) ^ ((Fintype.card ι : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (integral_norm_charFun_sum_le hm hindep hM).2 (by positivity)
    _ = (∏ i, M i) ^ ((Fintype.card ι : ℝ)⁻¹) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi]

/-- Equation (2.3) in `ℝ≥0∞`: geometric-mean upper bound on `maxDensity` of independent sums. -/
theorem maxDensity_sum_le_prod_rpow {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ}
    (hm : 2 ≤ Fintype.card ι) (hindep : iIndepFun ξ P) :
    maxDensity (fun ω ↦ ∑ i, ξ i ω) P ≤
      (∏ i, maxDensity (ξ i) P) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hm))
  by_cases htop : ∃ i, maxDensity (ξ i) P = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hprod_top : ∏ i, maxDensity (ξ i) P = ⊤ :=
      WithTop.prod_eq_top_iff.mpr
        ⟨⟨i₀, Finset.mem_univ i₀, hi₀⟩, fun j _ ↦ maxDensity_ne_zero (ξ j)⟩
    rw [hprod_top, ENNReal.top_rpow_of_pos hm_pos]; exact le_top
  · push Not at htop
    let M : ι → ℝ := fun i ↦ (maxDensity (ξ i) P).toReal
    have hM_le : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i) := fun i ↦
      (ENNReal.ofReal_toReal (htop i)).symm.le
    refine ((maxDensity_le_ofReal_iff (X := fun ω ↦ ∑ i, ξ i ω) (P := P)
      (M := (∏ i, M i) ^ ((Fintype.card ι : ℝ)⁻¹))).mpr
      ⟨hasPDF_sum_of_maxDensity_le hm hindep hM_le,
        (pdf_sum_ae_eq_charFunDensity hm hindep hM_le).mono fun x hx ↦ hx ▸
          ENNReal.ofReal_le_ofReal (charFunDensity_sum_le hm hindep hM_le x)⟩).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        hm_pos.le, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (htop i)

private lemma tendsto_charFunDensity_cocompact {μ : Measure ℝ}
    (_hμ : Integrable (charFun μ) volume) :
    Tendsto μ.charFunDensity (cocompact ℝ) (𝓝 0) := by
  have hrl := Real.zero_at_infty_fourier (fun v : ℝ ↦ charFun μ ((-2 * Real.pi) • v))
  have hrl_re : Tendsto (fun x : ℝ ↦ (𝓕 (fun v : ℝ ↦
      charFun μ ((-2 * Real.pi) • v)) x).re) (cocompact ℝ) (𝓝 0) :=
    (by simpa [Complex.zero_re] using Complex.continuous_re.continuousAt.tendsto (x := (0 : ℂ)) :
      Tendsto (fun z : ℂ ↦ z.re) (𝓝 0) (𝓝 0)).comp hrl
  have heq : (fun x : ℝ ↦ μ.charFunDensity x) =
      (fun x : ℝ ↦ (𝓕 (fun v : ℝ ↦ charFun μ ((-2 * Real.pi) • v)) x).re) ∘ fun x : ℝ ↦ -x := by
    ext x; simp only [Function.comp_apply, Measure.charFunDensity_eq_re_fourierInv,
      Real.fourierInv_eq_fourier_neg]
  rw [show μ.charFunDensity = _ from heq]
  exact hrl_re.comp (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact

/-- Vanishing at infinity of the Fourier-inversion density of a sum of `m ≥ 2` independent
bounded-density random variables (Riemann-Lebesgue part of Proposition 2.1). -/
theorem tendsto_charFunDensity_sum_cocompact {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {M : ι → ℝ}
    (hm : 2 ≤ Fintype.card ι) (hindep : iIndepFun ξ P)
    (hM : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)) :
    Tendsto (P.map (fun ω ↦ ∑ i, ξ i ω)).charFunDensity (cocompact ℝ) (𝓝 0) :=
  tendsto_charFunDensity_cocompact (integrable_charFun_sum_of_maxDensity_le hm hindep hM)

/-- Uniform continuity of the Fourier-inversion density of a sum of `m ≥ 2` independent
bounded-density random variables (Proposition 2.1). -/
theorem uniformContinuous_charFunDensity_sum {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {M : ι → ℝ}
    (hm : 2 ≤ Fintype.card ι) (hindep : iIndepFun ξ P)
    (hM : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)) :
    UniformContinuous (P.map (fun ω ↦ ∑ i, ξ i ω)).charFunDensity := by
  have hm_sum : AEMeasurable (fun ω ↦ ∑ i, ξ i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ mem_maxDensity_aemeasurable (hM i)
  have := (Measure.isProbabilityMeasure_map_iff hm_sum).mpr ‹_›
  exact Measure.continuous_charFunDensity.uniformContinuous_of_tendsto_cocompact
    (tendsto_charFunDensity_sum_cocompact hm hindep hM)

/-- Integrability and Plancherel $L^n$ bound for `‖charFun (P.map X) t‖ ^ n` when
`2 * n₀ ≤ n`. -/
theorem integrable_norm_charFun_pow_of_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {n₀ n : ℕ} {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 2 * n₀ ≤ n) : Integrable (fun u : ℝ ↦ ‖charFun (P.map X) u‖ ^ n) volume ∧
      ∫ u : ℝ, ‖charFun (P.map X) u‖ ^ n ≤ 2 * Real.pi * M / Real.sqrt n₀ := by
  have hn₀ : 0 < n₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have := isProbabilityMeasure_normalizedSumLaw hX n₀
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  obtain ⟨hac₀, hrn₀⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM
  have hs0 : 0 < Real.sqrt n₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₀)
  have hint_2n0 : Integrable (fun u : ℝ ↦ ‖charFun (P.map X) u‖ ^ (2 * n₀)) volume := by
    have hcomp := (integrable_comp_mul_left_iff
      (fun t ↦ ‖charFun (normalizedSumLaw X P n₀) t‖ ^ 2) hs0.ne').mpr
      (integrable_norm_charFun_pow_of_maxDensity_le hM le_rfl)
    refine hcomp.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [charFun_normalizedSumLaw hX n₀, inv_mul_cancel_left₀ hs0.ne',
      norm_pow, ← pow_mul, mul_comm n₀ 2]
  have hint_n : Integrable (fun u : ℝ ↦ ‖charFun (P.map X) u‖ ^ n) volume :=
    hint_2n0.mono' (continuous_charFun.norm.pow n).aestronglyMeasurable (ae_of_all _ fun u ↦ by
      simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one u) hn)
  have hcomp := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ ‖charFun (normalizedSumLaw X P n₀) t‖ ^ 2) (Real.sqrt n₀)
  have hfun : (fun u : ℝ ↦ ‖charFun (normalizedSumLaw X P n₀) (Real.sqrt n₀ * u)‖ ^ 2) =
      fun u : ℝ ↦ ‖charFun (P.map X) u‖ ^ (2 * n₀) := by
    ext u; rw [charFun_normalizedSumLaw hX n₀, inv_mul_cancel_left₀ hs0.ne', norm_pow,
      ← pow_mul, mul_comm n₀ 2]
  rw [hfun, abs_inv, abs_of_pos hs0, smul_eq_mul] at hcomp
  have h2_sub : ∫ u : ℝ, ‖charFun (P.map X) u‖ ^ (2 * n₀) ≤ 2 * Real.pi * M / Real.sqrt n₀ := by
    calc ∫ u : ℝ, ‖charFun (P.map X) u‖ ^ (2 * n₀)
        = (Real.sqrt n₀)⁻¹ * ∫ t : ℝ, ‖charFun (normalizedSumLaw X P n₀) t‖ ^ 2 := hcomp
      _ ≤ (Real.sqrt n₀)⁻¹ * (2 * Real.pi * M) :=
          mul_le_mul_of_nonneg_left (integral_norm_charFun_sq_le hac₀ hrn₀) (by positivity)
      _ = 2 * Real.pi * M / Real.sqrt n₀ := by ring
  exact ⟨hint_n, (integral_mono hint_n hint_2n0 fun u ↦
    pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one u) hn).trans h2_sub⟩

/-- Integrability of `charFun (normalizedSumLaw X P n)` for all `2 * n₀ ≤ n`. -/
theorem integrable_charFun_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    Integrable (charFun (normalizedSumLaw X P n)) volume := by
  have hn₀ : 0 < n₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn
  have := isProbabilityMeasure_normalizedSumLaw hX n
  have hcomp_n := (integrable_comp_mul_left_iff (fun u ↦ ‖charFun (P.map X) u‖ ^ n)
    (inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne')).mpr
    (integrable_norm_charFun_pow_of_normalizedSumLaw hX hM hn).1
  refine (integrable_norm_iff continuous_charFun.aestronglyMeasurable).mp
    (hcomp_n.congr (ae_of_all _ fun t ↦ ?_))
  simp only [charFun_normalizedSumLaw hX n, norm_pow]

/-- Measure-level density representation for `normalizedSumLaw X P n` when `2 * n₀ ≤ n`:
`normalizedSumLaw X P n = volume.withDensity (ENNReal.ofReal ∘ normalizedSumDensity X P n)`. -/
theorem eq_withDensity_normalizedSumDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    normalizedSumLaw X P n =
      volume.withDensity fun x ↦ ENNReal.ofReal (normalizedSumDensity X P n x) := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  exact Measure.eq_withDensity_charFunDensity (integrable_charFun_normalizedSumLaw hX hM hn)

/-- For `2 * n₀ ≤ n`, any i.i.d. sequence with common marginal law `P.map X` satisfies
`HasPDF (normalizedSum Xseq n) P' volume`. -/
theorem hasPDF_normalizedSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Xseq : ℕ → Ω' → ℝ} (hX : AEMeasurable X P)
    (hindep : iIndepFun Xseq P') (hident : ∀ k : ℕ, IdentDistrib (Xseq k) X P' P)
    {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    HasPDF (normalizedSum Xseq n) P' volume := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  have hlaw := hasLaw_normalizedSum (P := P) (P' := P') hindep hident n
  rw [eq_withDensity_normalizedSumDensity hX hM hn] at hlaw
  exact hasPDF_of_hasLaw_withDensity
    (continuous_normalizedSumDensity hX n).measurable.aemeasurable.ennreal_ofReal hlaw

/-- Pointwise upper bound `normalizedSumDensity X P n x ≤ √(n / n₀) * M` for all `2 * n₀ ≤ n`
(from Plancherel on `Z_{n₀}` and `|f|^n ≤ |f|^{2 n₀}`). -/
theorem normalizedSumDensity_le_sqrt_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) (x : ℝ) :
    normalizedSumDensity X P n x ≤ Real.sqrt ((n : ℝ) / n₀) * M := by
  have hn₀ : 0 < n₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn
  have := isProbabilityMeasure_normalizedSumLaw hX n
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ ‖charFun (P.map X) u‖ ^ n) (Real.sqrt n)⁻¹
  have hfun : (fun t : ℝ ↦ ‖charFun (P.map X) ((Real.sqrt n)⁻¹ * t)‖ ^ n) =
      fun t : ℝ ↦ ‖charFun (normalizedSumLaw X P n) t‖ := by
    ext t; rw [charFun_normalizedSumLaw hX n, norm_pow]
  rw [hfun, abs_inv, abs_inv, abs_of_pos hsn, inv_inv, smul_eq_mul] at hcomp
  have hn_t : ∫ t : ℝ, ‖charFun (normalizedSumLaw X P n) t‖ ≤
      2 * Real.pi * Real.sqrt ((n : ℝ) / n₀) * M := by
    rw [hcomp]
    calc Real.sqrt n * ∫ u : ℝ, ‖charFun (P.map X) u‖ ^ n
        ≤ Real.sqrt n * (2 * Real.pi * M / Real.sqrt n₀) :=
          mul_le_mul_of_nonneg_left (integrable_norm_charFun_pow_of_normalizedSumLaw hX hM hn).2
            hsn.le
      _ = 2 * Real.pi * Real.sqrt ((n : ℝ) / n₀) * M := by
          rw [Real.sqrt_div (Nat.cast_nonneg n)]; ring
  rw [normalizedSumDensity_def]
  refine (Measure.charFunDensity_le _ x).trans ?_
  calc (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun (normalizedSumLaw X P n) t‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.sqrt ((n : ℝ) / n₀) * M) :=
        mul_le_mul_of_nonneg_left hn_t (by positivity)
    _ = Real.sqrt ((n : ℝ) / n₀) * M := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi]

/-- Vanishing at infinity of `normalizedSumDensity X P n` for all `2 * n₀ ≤ n`. -/
theorem tendsto_normalizedSumDensity_cocompact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    Tendsto (normalizedSumDensity X P n) (cocompact ℝ) (𝓝 0) :=
  tendsto_charFunDensity_cocompact (integrable_charFun_normalizedSumLaw hX hM hn)

/-- Uniform continuity of `normalizedSumDensity X P n` for all `2 * n₀ ≤ n`. -/
theorem uniformContinuous_normalizedSumDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    UniformContinuous (normalizedSumDensity X P n) :=
  (continuous_normalizedSumDensity hX n).uniformContinuous_of_tendsto_cocompact
    (tendsto_normalizedSumDensity_cocompact hX hM hn)

/-- Equation (6.1): explicit Fourier-inversion formula for the density `p_n(x)` of $Z_n$ in terms
of the characteristic function `charFun (P.map X) t`:
`normalizedSumDensity X P n x = √n / (2 * π) * (∫ t, cexp (-(I * t * x * √n)) * f t ^ n).re`. -/
theorem normalizedSumDensity_eq_re_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    normalizedSumDensity X P n x =
      Real.sqrt n / (2 * Real.pi) *
        (∫ t : ℝ, Complex.exp (-(Complex.I * t * x * Real.sqrt n)) *
          charFun (P.map X) t ^ n).re := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [normalizedSumDensity_def, Measure.charFunDensity_def]
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-(t * x * Complex.I)) * charFun (normalizedSumLaw X P n) t)
    (Real.sqrt n)
  have hfun : (fun u : ℝ ↦ Complex.exp (-((Real.sqrt n * u : ℝ) * x * Complex.I)) *
      charFun (normalizedSumLaw X P n) (Real.sqrt n * u)) =
      fun t : ℝ ↦ Complex.exp (-(Complex.I * t * x * Real.sqrt n)) *
        charFun (P.map X) t ^ n := by
    ext t; rw [charFun_normalizedSumLaw hX n, inv_mul_cancel_left₀ hsn.ne']
    congr 2; push_cast; ring
  rw [hfun, abs_inv, abs_of_pos hsn, Complex.real_smul] at hsub
  have hint_eq : ∫ t : ℝ, Complex.exp (-(t * x * Complex.I)) * charFun (normalizedSumLaw X P n) t =
      Real.sqrt n * ∫ t : ℝ, Complex.exp (-(Complex.I * t * x * Real.sqrt n)) *
        charFun (P.map X) t ^ n := by
    rw [hsub, ← mul_assoc]
    have hmul : (Real.sqrt n : ℂ) * ((Real.sqrt n)⁻¹ : ℝ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hsn.ne'
    rw [hmul, one_mul]
  rw [hint_eq, Complex.re_ofReal_mul]; ring

end Proposition21

end Papers.arxiv_2208_09534
