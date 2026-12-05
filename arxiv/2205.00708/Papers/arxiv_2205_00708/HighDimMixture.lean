module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.TensorConditionalLaw
public import Papers.arxiv_2205_00708.Defs
public import Papers.arxiv_2205_00708.HighDimOscillation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Mixture Oscillation Bounds and Non-Vacuity Witness for High-Dimensional Tensors

Third-moment oscillation bounds for mixtures of exchangeable, dissociated, vanishing-diagonal
high-dimensional (`1 ≤ d`, `4 * d ≤ n`) random tensors (`arXiv:2205.00708v3`), together with a
concrete non-vacuity witness for the fourth-moment and dissociated oscillation bounds, all proved
under standard Lean axioms.

## Main declarations

- Mixture oscillation bounds: `isExchangeableFinTensor_eval_iff`, `tensorOsc_le_of_mixture`, and
  `tensorOsc_le_of_kernel_mixture` (Proposition `p12.7` part (2), `(e12.22)`, `(e3.10)`).
- Concrete non-vacuity witness: `exists_witness_highDimOscillation`.

## Source correspondence

- `Tensors-v3.tex`:
  - `\label{subsec3.2}` (`\label{e3.10}`).
  - `\label{subsec12.2}`: Proposition `\label{p12.7}` part (2)
    (`\label{e12.22}`, `\label{e12.32}`–`\label{e12.36}`).
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Local Exchangeability and Analytic Helpers -/

section LocalHelpers

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma identDistrib_of_perm_mix {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    (π : Equiv.Perm (Fin n)) :
    IdentDistrib (fun ω (i : Fin d → Fin n) ↦ X (π ∘ i) ω)
      (fun ω (i : Fin d → Fin n) ↦ X i ω) P P :=
  ⟨AEMeasurable.of_eval fun i ↦ hmeas (π ∘ i), AEMeasurable.of_eval hmeas, hExch π⟩

private lemma identDistrib_entry_of_injective_mix (h2 : 2 * d ≤ n) {P : Measure Ω}
    {X : (Fin d → Fin n) → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hExch : IsExchangeableFinTensor P X) {i : Fin d → Fin n} (hi : Function.Injective i) :
    IdentDistrib (X i) (X (canonIdx₀ h2)) P P := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (canonIdx₀ h2) i (injective_canonIdx₀ h2) hi
  have h := (identDistrib_of_perm_mix hmeas hExch π).comp (measurable_pi_apply (canonIdx₀ h2))
  change IdentDistrib (fun ω ↦ X (π ∘ canonIdx₀ h2) ω) (X (canonIdx₀ h2)) P P at h
  rwa [show π ∘ canonIdx₀ h2 = i from funext hπ] at h

private lemma integral_pair_eq_of_perm_mix {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    {π : Equiv.Perm (Fin n)} {i₁ i₂ j₁ j₂ : Fin d → Fin n}
    (h1 : π ∘ i₁ = j₁) (h2 : π ∘ i₂ = j₂) :
    (∫ ω, X j₁ ω * X j₂ ω ∂P) = ∫ ω, X i₁ ω * X i₂ ω ∂P := by
  have h := ((identDistrib_of_perm_mix hmeas hExch π).comp
    ((measurable_pi_apply i₁).mul (measurable_pi_apply i₂))).integral_eq
  change (∫ ω, X (π ∘ i₁) ω * X (π ∘ i₂) ω ∂P) = _ at h; rwa [h1, h2] at h

private lemma pcIdx₂_eq_canonOverlapIdx_mix (hd : 1 ≤ d) (h4 : 4 * d ≤ n) :
    pcIdx₂ hd h4 = canonOverlapIdx (by omega : 2 * d ≤ n) 1 hd := funext fun r ↦ by
  by_cases hr : r.1 = 0
  · exact Fin.ext (by
      rw [pcIdx₂_apply_zero hd h4 hr, canonOverlapIdx_apply_lt _ 1 hd (by omega)]; exact hr.symm)
  · exact Fin.ext (by rw [pcIdx₂_apply_pos hd h4 hr, canonOverlapIdx_apply_ge _ 1 hd (by omega)])

private lemma exists_perm_pcIdx₁₂_to_pcIdx₃₄_mix (hd : 1 ≤ d) (h4 : 4 * d ≤ n) :
    ∃ π : Equiv.Perm (Fin n),
      π ∘ pcIdx₁ hd h4 = pcIdx₃ hd h4 ∧ π ∘ pcIdx₂ hd h4 = pcIdx₄ hd h4 := by
  let g : Fin (2 * d - 1) → Fin n := fun k ↦ ⟨k.1, by omega⟩
  let f : Fin (2 * d - 1) → Fin n := fun k ↦ ⟨2 * d - 1 + k.1, by omega⟩
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair g f
    (fun _ _ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h))
    (fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; simp only [f] at hv; omega))
  refine ⟨π, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · change π (g ⟨r.1, by omega⟩) = pcIdx₃ hd h4 r
    rw [hπ]; exact Fin.ext (by simp [f, pcIdx₃_apply])
  · by_cases hr : r.1 = 0
    · change π (pcIdx₂ hd h4 r) = pcIdx₄ hd h4 r
      rw [show pcIdx₂ hd h4 r = g ⟨0, by omega⟩ from Fin.ext (by rw [pcIdx₂_apply_zero hd h4 hr]),
        hπ]; exact Fin.ext (by rw [pcIdx₄_apply_zero hd h4 hr]; simp [f])
    · change π (pcIdx₂ hd h4 r) = pcIdx₄ hd h4 r
      rw [show pcIdx₂ hd h4 r = g ⟨d + r.1 - 1, by omega⟩ from
        Fin.ext (by rw [pcIdx₂_apply_pos hd h4 hr]), hπ]
      exact Fin.ext (by rw [pcIdx₄_apply_pos hd h4 hr]; simp only [f]; omega)

private lemma integral_abs_le_sqrt_integral_sq_mix {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf2 : MemLp f 2 P) : ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]; refine Real.sqrt_le_sqrt ?_
  let m : ℝ := ∫ ω, |f ω| ∂P
  have hsq : Integrable (fun ω ↦ f ω ^ 2) P := hf2.integrable_sq
  have h2m : Integrable (fun ω ↦ 2 * m * |f ω|) P := (hf2.integrable one_le_two).abs.const_mul _
  have hnn : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [show (|f ω| - m) ^ 2 = (f ω ^ 2 - 2 * m * |f ω|) + m ^ 2 by rw [← sq_abs (f ω)]; ring]),
    integral_add (f := fun ω ↦ f ω ^ 2 - 2 * m * |f ω|) (g := fun _ ↦ m ^ 2)
      (hsq.sub h2m) (integrable_const _),
    integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * m * |f ω|) hsq h2m,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  change m ^ 2 ≤ _; linarith

private lemma integrable_abs_pow_three_of_memLp_mix {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 3 P) :
    Integrable (fun ω ↦ |f ω| ^ 3) P :=
  (hf.integrable_norm_pow (by norm_num)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

end LocalHelpers

/-! ## Proposition `p12.7` Part (2): Mixture Oscillation Bounds (`(e12.22)`, `(e3.10)`) -/

section MixtureBound

variable {n d : ℕ} {Ω Ω₀ : Type*} [MeasurableSpace Ω]

/-- Bridge between `IsExchangeableFinTensor` on the canonical coordinate tensor and
`tensorReindex`-invariance. -/
theorem isExchangeableFinTensor_eval_iff {μ : Measure ((Fin d → Fin n) → ℝ)} :
    IsExchangeableFinTensor μ (fun i x ↦ x i) ↔
      ∀ π : Equiv.Perm (Fin n), μ.map (tensorReindex π) = μ := by
  simp only [isExchangeableFinTensor_iff, tensorReindex_def, Measure.map_id']

private lemma integral_pc_eq_delta_sq_of_dissociated (hd : 1 ≤ d) (h4 : 4 * d ≤ n)
    {ν : Measure ((Fin d → Fin n) → ℝ)}
    (hexch : IsExchangeableFinTensor ν (fun i x ↦ x i))
    (hdiss : IsDissociatedFinTensor ν (fun i x ↦ x i)) :
    (∫ x, x (pcIdx₁ hd h4) * x (pcIdx₂ hd h4) * x (pcIdx₃ hd h4) * x (pcIdx₄ hd h4) ∂ν) =
      tensorDelta (by omega : 2 * d ≤ n) 1 hd ν (fun i x ↦ x i) ^ 2 := by
  let K : Finset (Fin n) := Finset.univ.image (pcIdx₁ hd h4) ∪ Finset.univ.image (pcIdx₂ hd h4)
  let L : Finset (Fin n) := Finset.univ.image (pcIdx₃ hd h4) ∪ Finset.univ.image (pcIdx₄ hd h4)
  have hm1 : pcIdx₁ hd h4 ∈ Fintype.piFinset fun _ : Fin d ↦ K :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hm2 : pcIdx₂ hd h4 ∈ Fintype.piFinset fun _ : Fin d ↦ K :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
  have hm3 : pcIdx₃ hd h4 ∈ Fintype.piFinset fun _ : Fin d ↦ L :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hm4 : pcIdx₄ hd h4 ∈ Fintype.piFinset fun _ : Fin d ↦ L :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
  let φK : (↥(Fintype.piFinset fun _ : Fin d ↦ K) → ℝ) → ℝ :=
    fun z ↦ z ⟨pcIdx₁ hd h4, hm1⟩ * z ⟨pcIdx₂ hd h4, hm2⟩
  let φL : (↥(Fintype.piFinset fun _ : Fin d ↦ L) → ℝ) → ℝ :=
    fun z ↦ z ⟨pcIdx₃ hd h4, hm3⟩ * z ⟨pcIdx₄ hd h4, hm4⟩
  have hind : IndepFun (fun x : (Fin d → Fin n) → ℝ ↦ x (pcIdx₁ hd h4) * x (pcIdx₂ hd h4))
      (fun x : (Fin d → Fin n) → ℝ ↦ x (pcIdx₃ hd h4) * x (pcIdx₄ hd h4)) ν :=
    (hdiss K L (disjoint_pcIdx₁₂_pcIdx₃₄ hd h4)).comp (φ := φK) (ψ := φL)
      ((measurable_pi_apply _).mul (measurable_pi_apply _))
      ((measurable_pi_apply _).mul (measurable_pi_apply _))
  have hmul := hind.integral_fun_mul_eq_mul_integral
    (by fun_prop : Measurable fun x : (Fin d → Fin n) → ℝ ↦
      x (pcIdx₁ hd h4) * x (pcIdx₂ hd h4)).aestronglyMeasurable
    (by fun_prop : Measurable fun x : (Fin d → Fin n) → ℝ ↦
      x (pcIdx₃ hd h4) * x (pcIdx₄ hd h4)).aestronglyMeasurable
  obtain ⟨π, hπ1, hπ2⟩ := exists_perm_pcIdx₁₂_to_pcIdx₃₄_mix hd h4
  have hsym := integral_pair_eq_of_perm_mix (fun i ↦ (measurable_pi_apply i).aemeasurable) hexch
    hπ1 hπ2
  calc _ = ∫ x, (x (pcIdx₁ hd h4) * x (pcIdx₂ hd h4)) *
            (x (pcIdx₃ hd h4) * x (pcIdx₄ hd h4)) ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = (∫ x, x (pcIdx₁ hd h4) * x (pcIdx₂ hd h4) ∂ν) ^ 2 := by rw [hmul, hsym, sq]
    _ = _ := by rw [tensorDelta_def, pcIdx₂_eq_canonOverlapIdx_mix hd h4]; rfl

private lemma memLp_three_all_of_mixture [MeasurableSpace Ω₀] (h2 : 2 * d ≤ n)
    {P₀ : Measure Ω₀} {κ : Ω₀ → Measure ((Fin d → Fin n) → ℝ)} (hκ_meas : Measurable κ)
    (hκ_exch : ∀ᵐ ω₀ ∂P₀, IsExchangeableFinTensor (κ ω₀) (fun i x ↦ x i))
    (hκ_diag : ∀ᵐ ω₀ ∂P₀, ∀ᵐ x ∂(κ ω₀), IsVanishingDiagTensor x)
    (h3₀ : MemLp (fun x : (Fin d → Fin n) → ℝ ↦ x (canonIdx₀ h2)) 3 (P₀.bind κ))
    (i : Fin d → Fin n) : MemLp (fun x : (Fin d → Fin n) → ℝ ↦ x i) 3 (P₀.bind κ) := by
  have hm_i : AEStronglyMeasurable (fun x : (Fin d → Fin n) → ℝ ↦ x i) (P₀.bind κ) :=
    (measurable_pi_apply i).aestronglyMeasurable
  have hm_0 : AEStronglyMeasurable (fun x : (Fin d → Fin n) → ℝ ↦ x (canonIdx₀ h2)) (P₀.bind κ) :=
    (measurable_pi_apply (canonIdx₀ h2)).aestronglyMeasurable
  have hlt0 : ∫⁻ x, ‖x (canonIdx₀ h2)‖ₑ ^ (3 : ℝ) ∂(P₀.bind κ) < ∞ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm_0).mp
      h3₀.eLpNorm_lt_top
  have hle : ∫⁻ x, ‖x i‖ₑ ^ (3 : ℝ) ∂(P₀.bind κ) ≤
      ∫⁻ x, ‖x (canonIdx₀ h2)‖ₑ ^ (3 : ℝ) ∂(P₀.bind κ) := by
    rw [Measure.lintegral_bind hκ_meas.aemeasurable
        ((measurable_pi_apply i).eNorm.pow_const _).aemeasurable,
      Measure.lintegral_bind hκ_meas.aemeasurable
        ((measurable_pi_apply (canonIdx₀ h2)).eNorm.pow_const _).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hκ_exch, hκ_diag] with ω₀ hexch hdiag
    by_cases hi : Function.Injective i
    · have hmap := ((identDistrib_entry_of_injective_mix h2
        (fun k ↦ (measurable_pi_apply k).aemeasurable) hexch hi).comp
        (continuous_eNorm.measurable.pow_const (3 : ℝ))).map_eq
      change (κ ω₀).map (fun x ↦ ‖x i‖ₑ ^ (3 : ℝ)) =
        (κ ω₀).map (fun x ↦ ‖x (canonIdx₀ h2)‖ₑ ^ (3 : ℝ)) at hmap
      exact le_of_eq (calc ∫⁻ x, ‖x i‖ₑ ^ (3 : ℝ) ∂(κ ω₀)
          = ∫⁻ y, y ∂((κ ω₀).map (fun x ↦ ‖x i‖ₑ ^ (3 : ℝ))) :=
            (lintegral_map measurable_id ((measurable_pi_apply i).eNorm.pow_const _)).symm
        _ = ∫⁻ y, y ∂((κ ω₀).map (fun x ↦ ‖x (canonIdx₀ h2)‖ₑ ^ (3 : ℝ))) := by rw [hmap]
        _ = ∫⁻ x, ‖x (canonIdx₀ h2)‖ₑ ^ (3 : ℝ) ∂(κ ω₀) :=
            lintegral_map measurable_id ((measurable_pi_apply (canonIdx₀ h2)).eNorm.pow_const _))
    · rw [lintegral_congr_ae (hdiag.mono fun x hx ↦ show ‖x i‖ₑ ^ (3 : ℝ) = 0 by simp [hx i hi]),
        lintegral_zero]
      exact bot_le
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm_i]
  simpa using hle.trans_lt hlt0

/-- Oscillation bound for a mixture `P₀.bind κ = P.map (fun ω i ↦ X i ω)` of almost surely
exchangeable, dissociated, vanishing-diagonal random tensors. -/
theorem tensorOsc_le_of_mixture [MeasurableSpace Ω₀] (hd : 1 ≤ d) (h4 : 4 * d ≤ n)
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : (Fin d → Fin n) → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    {κ : Ω₀ → Measure ((Fin d → Fin n) → ℝ)} (hκ_meas : Measurable κ)
    (hκ_eq : P₀.bind κ = P.map (fun ω i ↦ X i ω))
    (hκ_prob : ∀ᵐ ω₀ ∂P₀, IsProbabilityMeasure (κ ω₀))
    (hκ_exch : ∀ᵐ ω₀ ∂P₀, IsExchangeableFinTensor (κ ω₀) (fun i x ↦ x i))
    (hκ_diss : ∀ᵐ ω₀ ∂P₀, IsDissociatedFinTensor (κ ω₀) (fun i x ↦ x i))
    (hκ_diag : ∀ᵐ ω₀ ∂P₀, ∀ᵐ x ∂(κ ω₀), IsVanishingDiagTensor x)
    (h3 : MemLp (X (canonIdx₀ (by omega : 2 * d ≤ n))) 3 P)
    (h4pc : Integrable (fun ω ↦ X (pcIdx₁ hd h4) ω * X (pcIdx₂ hd h4) ω *
      X (pcIdx₃ hd h4) ω * X (pcIdx₄ hd h4) ω) P) :
    tensorOsc hd (by omega : 2 * d ≤ n) P X ≤
      Real.sqrt (tensorPC hd h4 P X) +
        16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P) + 1) /
          (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h2 : 2 * d ≤ n := by omega
  let μ : Measure ((Fin d → Fin n) → ℝ) := P.map (fun ω i ↦ X i ω)
  have hκ_eq' : P₀.bind κ = μ := hκ_eq
  have hX_meas : AEMeasurable (fun ω (i : Fin d → Fin n) ↦ X i ω) P := AEMeasurable.of_eval hmeas
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX_meas).mpr inferInstance
  let Z : ((Fin d → Fin n) → ℝ) → ℝ := fun x ↦
    (1 / (n : ℝ)) * ∑ j : Fin n, ((1 / (n : ℝ) ^ (d - 1)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), x i) ^ 2
  have hZ_meas : Measurable Z := by fun_prop
  set δ₁ : ℝ := tensorDelta h2 1 hd P X
  let δ_ω : Ω₀ → ℝ := fun ω₀ ↦ tensorDelta h2 1 hd (κ ω₀) (fun i x ↦ x i)
  let K_ω : Ω₀ → ℝ := fun ω₀ ↦ ∫ x, |x (canonIdx₀ h2)| ^ 3 ∂(κ ω₀)
  have hK_meas : Measurable (fun x : (Fin d → Fin n) → ℝ ↦ |x (canonIdx₀ h2)| ^ 3) := by fun_prop
  have h3_μ₀ : MemLp (fun x : (Fin d → Fin n) → ℝ ↦ x (canonIdx₀ h2)) 3 μ :=
    (memLp_map_measure_iff (measurable_pi_apply (canonIdx₀ h2)).aestronglyMeasurable hX_meas).mpr h3
  have hK_int_μ : Integrable (fun x : (Fin d → Fin n) → ℝ ↦ |x (canonIdx₀ h2)| ^ 3) μ :=
    integrable_abs_pow_three_of_memLp_mix h3_μ₀
  have hK_bind := (Measure.integrable_bind_iff hκ_meas hK_meas.aestronglyMeasurable).mp
    (hκ_eq'.symm ▸ hK_int_μ)
  have hK_int_P₀ : Integrable K_ω P₀ :=
    Measure.integrable_integral_bind hκ_meas (hκ_eq'.symm ▸ hK_int_μ)
  have hK_eq : ∫ ω₀, K_ω ω₀ ∂P₀ = ∫ ω, |X (canonIdx₀ h2) ω| ^ 3 ∂P := by
    have h1 := Measure.integral_bind hκ_meas.aemeasurable (hκ_eq'.symm ▸ hK_int_μ)
    rw [hκ_eq'] at h1; exact h1.symm.trans (integral_map hX_meas hK_meas.aestronglyMeasurable)
  have h2_μ_all : ∀ i, MemLp (fun x : (Fin d → Fin n) → ℝ ↦ x i) 2 μ := fun i ↦
    (hκ_eq' ▸ memLp_three_all_of_mixture h2 hκ_meas hκ_exch hκ_diag (hκ_eq'.symm ▸ h3_μ₀)
      i).mono_exponent (by norm_num)
  have hZabs_meas : Measurable (fun x ↦ |Z x - δ₁|) := by fun_prop
  have hZ_int_μ : Integrable (fun x ↦ |Z x - δ₁|) μ :=
    (((integrable_finsetSum Finset.univ fun j _ ↦
      ((memLp_finsetSum (Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j))
        fun i _ ↦ h2_μ_all i).const_mul _).integrable_sq).const_mul _).sub
      (integrable_const δ₁)).abs
  have hosc_eq : tensorOsc hd h2 P X = ∫ ω₀, (∫ x, |Z x - δ₁| ∂(κ ω₀)) ∂P₀ := by
    have h1 : tensorOsc hd h2 P X = ∫ x, |Z x - δ₁| ∂μ := by
      rw [tensorOsc_def]; exact (integral_map hX_meas hZabs_meas.aestronglyMeasurable).symm
    rw [h1, ← hκ_eq', Measure.integral_bind hκ_meas.aemeasurable (hκ_eq'.symm ▸ hZ_int_μ)]
  have hosc_int_P₀ : Integrable (fun ω₀ ↦ ∫ x, |Z x - δ₁| ∂(κ ω₀)) P₀ :=
    Measure.integrable_integral_bind hκ_meas (hκ_eq'.symm ▸ hZ_int_μ)
  have hg12_int_μ : Integrable (fun x : (Fin d → Fin n) → ℝ ↦
      x (canonIdx₀ h2) * x (canonOverlapIdx h2 1 hd)) μ := (h2_μ_all _).integrable_mul (h2_μ_all _)
  have hδ_int_P₀ : Integrable δ_ω P₀ :=
    Measure.integrable_integral_bind hκ_meas (hκ_eq'.symm ▸ hg12_int_μ)
  have hδ_mean : ∫ ω₀, δ_ω ω₀ ∂P₀ = δ₁ := by
    have h1 := Measure.integral_bind hκ_meas.aemeasurable (hκ_eq'.symm ▸ hg12_int_μ)
    rw [hκ_eq'] at h1; dsimp only [δ_ω, tensorDelta_def]
    exact h1.symm.trans (integral_map hX_meas (by fun_prop : Measurable
      fun x : (Fin d → Fin n) → ℝ ↦
        x (canonIdx₀ h2) * x (canonOverlapIdx h2 1 hd)).aestronglyMeasurable)
  let q : ((Fin d → Fin n) → ℝ) → ℝ := fun x ↦
    x (pcIdx₁ hd h4) * x (pcIdx₂ hd h4) * x (pcIdx₃ hd h4) * x (pcIdx₄ hd h4)
  have hq_meas : Measurable q := by fun_prop
  have hq_int_μ : Integrable q μ :=
    (integrable_map_measure hq_meas.aestronglyMeasurable hX_meas).mpr h4pc
  have hq_int_P₀ : Integrable (fun ω₀ ↦ ∫ x, q x ∂(κ ω₀)) P₀ :=
    Measure.integrable_integral_bind hκ_meas (hκ_eq'.symm ▸ hq_int_μ)
  have hq_eq : ∫ ω₀, (∫ x, q x ∂(κ ω₀)) ∂P₀ =
      ∫ ω, X (pcIdx₁ hd h4) ω * X (pcIdx₂ hd h4) ω *
        X (pcIdx₃ hd h4) ω * X (pcIdx₄ hd h4) ω ∂P := by
    have h1 := Measure.integral_bind hκ_meas.aemeasurable (hκ_eq'.symm ▸ hq_int_μ)
    rw [hκ_eq'] at h1; exact h1.symm.trans (integral_map hX_meas hq_meas.aestronglyMeasurable)
  have hq_ae_sq : ∀ᵐ ω₀ ∂P₀, ∫ x, q x ∂(κ ω₀) = δ_ω ω₀ ^ 2 := by
    filter_upwards [hκ_exch, hκ_diss] with ω₀ hexch hdiss
    exact integral_pc_eq_delta_sq_of_dissociated hd h4 hexch hdiss
  have hδ_sq_int : Integrable (fun ω₀ ↦ δ_ω ω₀ ^ 2) P₀ := hq_int_P₀.congr hq_ae_sq
  have hδ_diff_L1 : ∫ ω₀, |δ_ω ω₀ - δ₁| ∂P₀ ≤ Real.sqrt (tensorPC hd h4 P X) := by
    have h12 : Integrable (fun ω₀ ↦ δ_ω ω₀ ^ 2 - 2 * δ₁ * δ_ω ω₀) P₀ :=
      hδ_sq_int.sub (hδ_int_P₀.const_mul (2 * δ₁))
    have hsq_eq : ∫ ω₀, (δ_ω ω₀ - δ₁) ^ 2 ∂P₀ =
        (∫ ω, X (pcIdx₁ hd h4) ω * X (pcIdx₂ hd h4) ω *
          X (pcIdx₃ hd h4) ω * X (pcIdx₄ hd h4) ω ∂P) - δ₁ ^ 2 := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring :
          (fun ω₀ ↦ (δ_ω ω₀ - δ₁) ^ 2) =ᵐ[P₀] fun ω₀ ↦ (δ_ω ω₀ ^ 2 - 2 * δ₁ * δ_ω ω₀) + δ₁ ^ 2),
        integral_add (f := fun ω₀ ↦ δ_ω ω₀ ^ 2 - 2 * δ₁ * δ_ω ω₀) (g := fun _ ↦ δ₁ ^ 2)
          h12 (integrable_const _),
        integral_sub (f := fun ω₀ ↦ δ_ω ω₀ ^ 2) (g := fun ω₀ ↦ 2 * δ₁ * δ_ω ω₀)
          hδ_sq_int (hδ_int_P₀.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul, hδ_mean,
        ← integral_congr_ae hq_ae_sq, hq_eq]
      ring
    have hδ_L2 : MemLp δ_ω 2 P₀ :=
      (memLp_two_iff_integrable_sq hδ_int_P₀.aestronglyMeasurable).mpr hδ_sq_int
    exact (integral_abs_le_sqrt_integral_sq_mix (hδ_L2.sub (memLp_const δ₁))).trans
      (Real.sqrt_le_sqrt (by dsimp only [Pi.sub_apply]; rw [hsq_eq]; exact le_abs_self _))
  have hae_bound : ∀ᵐ ω₀ ∂P₀, ∫ x, |Z x - δ₁| ∂(κ ω₀) ≤
      |δ_ω ω₀ - δ₁| + 16 * (d : ℝ) * (K_ω ω₀ + 1) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hZ_bind := (Measure.integrable_bind_iff hκ_meas hZabs_meas.aestronglyMeasurable).mp
      (hκ_eq'.symm ▸ hZ_int_μ)
    filter_upwards [hκ_prob, hκ_exch, hκ_diss, hκ_diag, hK_bind.1, hZ_bind.1] with
      ω₀ _ hexch hdiss hdiag hKω hZω
    have h3ω : MemLp (fun x : (Fin d → Fin n) → ℝ ↦ x (canonIdx₀ h2)) 3 (κ ω₀) := by
      have hm0 : AEStronglyMeasurable (fun x : (Fin d → Fin n) → ℝ ↦ x (canonIdx₀ h2)) (κ ω₀) :=
        (measurable_pi_apply (canonIdx₀ h2)).aestronglyMeasurable
      have hfin := hKω.hasFiniteIntegral; rw [hasFiniteIntegral_iff_eNorm] at hfin
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm0]
      simpa using hfin.trans_eq' (lintegral_congr fun x ↦ by
        simp only [Real.eNorm_eq_ofReal_abs, abs_pow, abs_abs, ENNReal.ofReal_pow (abs_nonneg _),
          ← ENNReal.rpow_natCast, Nat.cast_ofNat])
    have hosc_ω := tensorOsc_le_of_dissociated_of_vanishingDiag hd h4
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hexch hdiss hdiag h3ω
    have hZω_int : Integrable (fun x ↦ |Z x - δ_ω ω₀|) (κ ω₀) :=
      (hZω.add (integrable_const |δ₁ - δ_ω ω₀|)).mono'
        (by fun_prop : Measurable fun x ↦ |Z x - δ_ω ω₀|).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]; simpa using abs_add_le (Z x - δ₁) (δ₁ - δ_ω ω₀))
    have htri : ∫ x, |Z x - δ₁| ∂(κ ω₀) ≤ (∫ x, |Z x - δ_ω ω₀| ∂(κ ω₀)) + |δ_ω ω₀ - δ₁| := by
      have hadd : Integrable (fun x ↦ |Z x - δ_ω ω₀| + |δ_ω ω₀ - δ₁|) (κ ω₀) :=
        hZω_int.add (integrable_const _)
      calc ∫ x, |Z x - δ₁| ∂(κ ω₀)
          ≤ ∫ x, (|Z x - δ_ω ω₀| + |δ_ω ω₀ - δ₁|) ∂(κ ω₀) :=
            integral_mono hZω hadd fun x ↦ by
              simpa using abs_add_le (Z x - δ_ω ω₀) (δ_ω ω₀ - δ₁)
        _ = (∫ x, |Z x - δ_ω ω₀| ∂(κ ω₀)) + |δ_ω ω₀ - δ₁| := by
            rw [integral_add hZω_int (integrable_const _), integral_const, probReal_univ, one_smul]
    change tensorOsc hd h2 (κ ω₀) (fun i x ↦ x i) ≤
      16 * (d : ℝ) * (K_ω ω₀ + 1) / (n : ℝ) ^ (1 / 4 : ℝ) at hosc_ω
    rw [tensorOsc_def] at hosc_ω
    have hosc_ω' : ∫ x, |Z x - δ_ω ω₀| ∂(κ ω₀) ≤
        16 * (d : ℝ) * (K_ω ω₀ + 1) / (n : ℝ) ^ (1 / 4 : ℝ) := hosc_ω
    linarith
  have hrhs_int : Integrable (fun ω₀ ↦
      |δ_ω ω₀ - δ₁| + 16 * (d : ℝ) * (K_ω ω₀ + 1) / (n : ℝ) ^ (1 / 4 : ℝ)) P₀ :=
    (hδ_int_P₀.sub (integrable_const δ₁)).abs.add
      (((hK_int_P₀.add (integrable_const 1)).const_mul (16 * (d : ℝ))).div_const _)
  rw [hosc_eq]
  calc _ ≤ ∫ ω₀, (|δ_ω ω₀ - δ₁| +
          16 * (d : ℝ) * (K_ω ω₀ + 1) / (n : ℝ) ^ (1 / 4 : ℝ)) ∂P₀ :=
        integral_mono_ae hosc_int_P₀ hrhs_int hae_bound
    _ = (∫ ω₀, |δ_ω ω₀ - δ₁| ∂P₀) +
          16 * (d : ℝ) * ((∫ ω₀, K_ω ω₀ ∂P₀) + 1) / (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [integral_add (f := fun ω₀ ↦ |δ_ω ω₀ - δ₁|)
          (g := fun ω₀ ↦ 16 * (d : ℝ) * (K_ω ω₀ + 1) / (n : ℝ) ^ (1 / 4 : ℝ))
          (hδ_int_P₀.sub (integrable_const δ₁)).abs
          (((hK_int_P₀.add (integrable_const 1)).const_mul _).div_const _),
          integral_div, integral_const_mul,
          integral_add (f := K_ω) (g := fun _ ↦ (1 : ℝ)) hK_int_P₀ (integrable_const 1),
          integral_const, probReal_univ, one_smul]
    _ ≤ Real.sqrt (tensorPC hd h4 P X) +
          16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ h2) ω| ^ 3 ∂P) + 1) / (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hK_eq]; linarith

/-- Kernel formulation of the mixture oscillation bound, matching
`comp_map_tensorFinRestrict_condExpKernel_tensorTail` and
`ae_map_tensorFinRestrict_condExpKernel_tensorTail_zero` directly for any sub-σ-algebra `m₀ ≤ mΩ₀`
and kernel `κ` with `κ ∘ₘ P₀ = P.map X`. -/
theorem tensorOsc_le_of_kernel_mixture {m₀ : MeasurableSpace Ω₀} [mΩ₀ : MeasurableSpace Ω₀]
    (hd : 1 ≤ d) (h4 : 4 * d ≤ n) (hm₀ : m₀ ≤ mΩ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : (Fin d → Fin n) → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (κ : @Kernel Ω₀ ((Fin d → Fin n) → ℝ) m₀ _)
    (hκ_eq : κ ∘ₘ P₀ = P.map (fun ω i ↦ X i ω))
    (hκ_prob : ∀ᵐ ω₀ ∂P₀, IsProbabilityMeasure (κ ω₀))
    (hκ_exch : ∀ᵐ ω₀ ∂P₀, ∀ π : Equiv.Perm (Fin n), (κ ω₀).map (tensorReindex π) = κ ω₀)
    (hκ_diss : ∀ᵐ ω₀ ∂P₀, IsDissociatedFinTensor (κ ω₀) (fun i x ↦ x i))
    (hκ_diag : ∀ᵐ ω₀ ∂P₀, ∀ᵐ x ∂(κ ω₀), IsVanishingDiagTensor x)
    (h3 : MemLp (X (canonIdx₀ (by omega : 2 * d ≤ n))) 3 P)
    (h4pc : Integrable (fun ω ↦ X (pcIdx₁ hd h4) ω * X (pcIdx₂ hd h4) ω *
      X (pcIdx₃ hd h4) ω * X (pcIdx₄ hd h4) ω) P) :
    tensorOsc hd (by omega : 2 * d ≤ n) P X ≤
      Real.sqrt (tensorPC hd h4 P X) +
        16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P) + 1) /
          (n : ℝ) ^ (1 / 4 : ℝ) :=
  tensorOsc_le_of_mixture hd h4 hmeas (κ.measurable.mono hm₀ le_rfl) hκ_eq hκ_prob
    (hκ_exch.mono fun _ h ↦ isExchangeableFinTensor_eval_iff.mpr h) hκ_diss hκ_diag h3 h4pc

end MixtureBound

/-! ## Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness for the high-dimensional oscillation bounds: on
`Ω = Fin 8 → Bool` with the i.i.d. uniform product measure `P`, the rank-1 symmetric
vanishing-diagonal Rademacher `2`-tensor `X (a, b) ω = 1_{a ≠ b} ε(ω a) ε(ω b)` satisfies
`IsTensorA1`, `IsTensorA2`, `IsDissociatedFinTensor`, `MemLp (X (canonIdx₀ _)) 4 P`, and has unit
off-diagonal variance. -/
theorem exists_witness_highDimOscillation :
    ∃ (P : Measure (Fin 8 → Bool)) (_ : IsProbabilityMeasure P)
      (X : (Fin 2 → Fin 8) → (Fin 8 → Bool) → ℝ),
      IsTensorA1 P X ∧ IsTensorA2 P X ∧ IsDissociatedFinTensor P X ∧
      MemLp (X (canonIdx₀ (by omega : 2 * 2 ≤ 8))) 4 P ∧
      ∫ ω, X (canonIdx₀ (by omega : 2 * 2 ≤ 8)) ω ^ 2 ∂P = 1 := by
  let μ₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (Fin 8 → Bool) := Measure.pi fun _ : Fin 8 ↦ μ₀
  let ε : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : (Fin 2 → Fin 8) → (Fin 8 → Bool) → ℝ := fun i ω ↦
    if i 0 = i 1 then 0 else ε (ω (i 0)) * ε (ω (i 1))
  have hε_mean : ∫ b, ε b ∂μ₀ = 0 := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; simp [ε]
  have hind_coord : iIndepFun (fun (k : Fin 8) (ω : Fin 8 → Bool) ↦ ω k) P :=
    iIndepFun_pi (μ := fun _ ↦ μ₀) (X := fun _ b ↦ b) (fun _ ↦ aemeasurable_id)
  have hsq_val : ∀ i : Fin 2 → Fin 8, ∀ ω, X i ω ^ 2 = if i 0 = i 1 then 0 else 1 := fun i ω ↦ by
    by_cases h : i 0 = i 1
    · simp [X, h]
    · simp only [X, h, ↓reduceIte, mul_pow]; cases ω (i 0) <;> cases ω (i 1) <;> norm_num [ε]
  have habs_le : ∀ i ω, |X i ω| ≤ 1 := fun i ω ↦ by
    by_cases h : i 0 = i 1
    · simp [X, h]
    · simp only [X, h, ↓reduceIte]; cases ω (i 0) <;> cases ω (i 1) <;> norm_num [ε]
  have hA1 : IsTensorA1 P X := fun i ↦ by
    refine ⟨(measurable_of_finite _).aemeasurable, ?_, ?_, ?_⟩
    · by_cases h : i 0 = i 1
      · simp [X, h]
      · have hmul := ((hind_coord.indepFun h).comp (measurable_of_finite ε)
          (measurable_of_finite ε)).integral_fun_mul_eq_mul_integral
          (measurable_of_finite _).aestronglyMeasurable
          (measurable_of_finite _).aestronglyMeasurable
        have hm0 : ∫ ω, ε (ω (i 0)) ∂P = 0 := by
          have hmp := (measurePreserving_eval (fun _ : Fin 8 ↦ μ₀) (i 0)).map_eq
          rw [← integral_map (measurable_pi_apply (i 0)).aemeasurable
            (measurable_of_finite ε).aestronglyMeasurable, hmp, hε_mean]
        simpa [X, h, hm0] using hmul
    · simp only [hsq_val]; split_ifs <;> simp [probReal_univ]
    · calc ∫⁻ ω, ‖X i ω‖ₑ ^ (3 : ℝ) ∂P ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            have h1 : ENNReal.ofReal |X i ω| ≤ 1 := by
              simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (habs_le i ω)
            exact (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq (by simp)
        _ < ∞ := by simp
  have hA2 : IsTensorA2 P X := by
    refine ⟨fun ω i τ ↦ ?_, fun π ↦ ?_, fun ω i hi ↦ ?_⟩
    · have hne : τ 0 ≠ τ 1 := fun h ↦ Fin.zero_ne_one (τ.injective h)
      generalize h0 : τ 0 = a at hne ⊢; generalize h1 : τ 1 = b at hne ⊢
      fin_cases a <;> fin_cases b
      · exact (hne rfl).elim
      · simp [X, h0, h1]
      · simp only [X, Function.comp_apply, h0, h1]
        change (if i 1 = i 0 then 0 else ε (ω (i 1)) * ε (ω (i 0))) = _
        by_cases h : i 0 = i 1 <;> simp [h, eq_comm, mul_comm]
      · exact (hne rfl).elim
    · have hmp := measurePreserving_piCongrLeft (fun _ : Fin 8 ↦ μ₀) π.symm
      have hcomp : (fun ω (i : Fin 2 → Fin 8) ↦ X (π ∘ i) ω) =
          (fun ω (i : Fin 2 → Fin 8) ↦ X i ω) ∘
            MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) π.symm :=
        funext fun ω ↦ funext fun i ↦ by
          simp [X, π.injective.eq_iff, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hcomp, ← Measure.map_map (measurable_of_finite _) (MeasurableEquiv.measurable _),
        hmp.map_eq]
    · have h01 : i 0 = i 1 := by
        by_contra hne; apply hi; intro a b hab; fin_cases a <;> fin_cases b
        · rfl
        · exact (hne hab).elim
        · exact (hne hab.symm).elim
        · rfl
      simp [X, h01]
  have hdiss : IsDissociatedFinTensor P X := fun K L hKL ↦ by
    let build (S : Finset (Fin 8)) : (↥S → Bool) → (↥(Fintype.piFinset fun _ : Fin 2 ↦ S) → ℝ) :=
      fun z q ↦ if q.1 0 = q.1 1 then 0 else
        ε (z ⟨q.1 0, Fintype.mem_piFinset.mp q.2 0⟩) * ε (z ⟨q.1 1, Fintype.mem_piFinset.mp q.2 1⟩)
    exact (hind_coord.indepFun_finset K L hKL (fun _ ↦ measurable_pi_apply _)).comp
      (φ := build K) (ψ := build L) (measurable_of_finite _) (measurable_of_finite _)
  refine ⟨P, inferInstance, X, hA1, hA2, hdiss, MemLp.of_bound
    (measurable_of_finite _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact habs_le _ ω), ?_⟩
  have h01 : canonIdx₀ (by omega : 2 * 2 ≤ 8) 0 ≠ canonIdx₀ (by omega : 2 * 2 ≤ 8) 1 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  simp [hsq_val, h01, probReal_univ]

end NonVacuityWitness

end Papers.arxiv_2205_00708
