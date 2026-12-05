module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.CompositeShell
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# I.i.d. Gaussian Codebook, Chebyshev Cost Bound, and Effective Channel Laws

This module constructs the i.i.d. Gaussian codebook distribution `iidGaussianCodebook` for user 2,
proves the Chebyshev cost-violation bound `(iidGaussianCodebook n₂ (P₂ - δ)).real (spcSet n₂ P₂)ᶜ
≤ 2 * (P₂ - δ)^2 / (n₂ * δ^2)`, and establishes the Gaussian convolution and effective channel
laws for User 1 (treating user 2 as noise), User 2 SIC phase 1 (early decoding of `m₁`), and
User 2 SIC phase 2 (decoding `m₂` after subtracting `x₁^{n₂}(m₁)`), following Appendix C.1
(, `main.tex:536–666`) of Marcel Mross, Pin-Hsun Lin, and Eduard A.
Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
Blocklength Constraints* (`arXiv:2202.02110v1`).

## Main declarations

- `iidGaussianCodebook`, `isProbabilityMeasure_iidGaussianCodebook`,
  `iidGaussianCodebook_real_compl_spcSet`.
- `awgn_gaussian_interference_law`, `user1_effGain`, `user1_effSigmaSq`, `user1_effKernel`,
  `user1_effDensity`, `user1_effRefDensity`, `user1_effRefMeasure`, `user1_eff_rn_bound`,
  `user1_outage_confusion_bounds`.
- `sic1_eff_rn_bound`, `sic1_outage_confusion_bounds`.
- `sic2_effRefDensity`, `sic2_effRefMeasure`, `sic2_induced_output_eq_ref`,
  `sic2_outage_confusion_bounds`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Appendix C.1 (, lines 541–666): `iidGaussianCodebook`,
  `iidGaussianCodebook_real_compl_spcSet`, `awgn_gaussian_interference_law`, `user1_eff_rn_bound`,
  `user1_outage_confusion_bounds`, `sic1_eff_rn_bound`, `sic1_outage_confusion_bounds`,
  `sic2_outage_confusion_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### I.i.d. Gaussian codebook measure and Chebyshev cost-violation bound -/

/-- I.i.d. Gaussian codebook distribution $\mathcal{N}(0, \bar{\mathsf{P}}_2)^{\otimes n_2}$
on `EuclideanSpace ℝ (Fin n₂)` (`main.tex:541–545`). -/
@[expose] def iidGaussianCodebook (n₂ : ℕ) (P_bar : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n₂)) :=
  (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 (Real.toNNReal P_bar)).map (WithLp.toLp 2)

/-- Defining formula for `iidGaussianCodebook`. -/
theorem iidGaussianCodebook_def (n₂ : ℕ) (P_bar : ℝ) :
    iidGaussianCodebook n₂ P_bar =
      (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 (Real.toNNReal P_bar)).map (WithLp.toLp 2) :=
  rfl

/-- `iidGaussianCodebook n₂ P_bar` is always a probability measure. -/
instance isProbabilityMeasure_iidGaussianCodebook (n₂ : ℕ) (P_bar : ℝ) :
    IsProbabilityMeasure (iidGaussianCodebook n₂ P_bar) := by
  rw [iidGaussianCodebook_def]
  have : AEMeasurable (WithLp.toLp 2 : (Fin n₂ → ℝ) → EuclideanSpace ℝ (Fin n₂))
      (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 (Real.toNNReal P_bar)) :=
    (WithLp.measurable_toLp 2 _).aemeasurable
  infer_instance

private lemma memLp_two_id_chiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) :
    MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.chiSquaredMeasure k) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · rw [TauCeti.Probability.chiSquaredMeasure_zero]
    exact integrable_dirac (by norm_num)
  · have h2 : -(k / 2) < (2 : ℝ) := by linarith
    simpa only [id_eq, Real.rpow_two] using
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk_pos 2).mpr h2

/-- Chebyshev power-constraint violation bound for an i.i.d. Gaussian codebook of variance
`P_bar = P₂ - δ` (`0 ≤ P_bar`, `0 < δ`, `0 < n₂`):
`(iidGaussianCodebook n₂ (P₂ - δ)).real (spcSet n₂ P₂)ᶜ ≤ 2 * (P₂ - δ)^2 / (n₂ * δ^2)`. -/
theorem iidGaussianCodebook_real_compl_spcSet {n₂ : ℕ} (hn₂ : 0 < n₂) {P₂ δ : ℝ}
    (hP_bar : 0 ≤ P₂ - δ) (hδ : 0 < δ) :
    (iidGaussianCodebook n₂ (P₂ - δ)).real (spcSet n₂ P₂)ᶜ ≤
      2 * (P₂ - δ) ^ 2 / ((n₂ : ℝ) * δ ^ 2) := by
  let P_bar : ℝ := P₂ - δ
  let v : ℝ≥0 := Real.toNNReal P_bar
  have hv_coe : (v : ℝ) = P_bar := Real.coe_toNNReal P_bar hP_bar
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hn₂_nn : (0 : ℝ) ≤ (n₂ : ℝ) := hn₂_pos.le
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (n₂ : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn₂_nn
  have hmap_norm :
      (iidGaussianCodebook n₂ P_bar).map (fun x : EuclideanSpace ℝ (Fin n₂) ↦ ‖x‖ ^ 2) =
        (TauCeti.Probability.chiSquaredMeasure (n₂ : ℝ)).map (P_bar * ·) := by
    rw [iidGaussianCodebook_def, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have hcomp : (fun x : EuclideanSpace ℝ (Fin n₂) ↦ ‖x‖ ^ 2) ∘ (WithLp.toLp 2) =
        fun y : Fin n₂ → ℝ ↦ ∑ i : Fin n₂, y i ^ 2 := by
      ext y
      simp [EuclideanSpace.real_norm_sq_eq]
    rw [hcomp, TauCeti.Probability.map_sum_sq_pi_gaussianReal v, Fintype.card_fin, hv_coe]
  have hpre : (spcSet n₂ P₂)ᶜ =
      (fun x : EuclideanSpace ℝ (Fin n₂) ↦ ‖x‖ ^ 2) ⁻¹' {s : ℝ | (n₂ : ℝ) * P₂ < s} := by
    ext x
    simp [spcSet_def]
  have hle_set : (iidGaussianCodebook n₂ P_bar) (spcSet n₂ P₂)ᶜ ≤
      (TauCeti.Probability.chiSquaredMeasure (n₂ : ℝ))
        {u : ℝ | (n₂ : ℝ) * δ ≤ |P_bar * u - (n₂ : ℝ) * P_bar|} := by
    have hlt_meas : MeasurableSet {s : ℝ | (n₂ : ℝ) * P₂ < s} :=
      measurableSet_lt measurable_const measurable_id
    rw [hpre, ← Measure.map_apply (by fun_prop) hlt_meas,
      hmap_norm, Measure.map_apply (measurable_const_mul P_bar) hlt_meas]
    refine measure_mono fun u hu ↦ ?_
    simp only [mem_preimage, mem_ofPred_eq] at hu ⊢
    have hsub : P_bar * u - (n₂ : ℝ) * P_bar > (n₂ : ℝ) * δ := by
      dsimp only [P_bar] at hu ⊢; linarith
    exact (le_abs_self _).trans' hsub.le
  have hmem : MemLp (fun u : ℝ ↦ P_bar * u) 2 (TauCeti.Probability.chiSquaredMeasure (n₂ : ℝ)) :=
    (memLp_two_id_chiSquaredMeasure hn₂_nn).const_mul P_bar
  have hmean : (∫ u : ℝ, P_bar * u ∂TauCeti.Probability.chiSquaredMeasure (n₂ : ℝ)) =
      (n₂ : ℝ) * P_bar := by
    rw [integral_const_mul, TauCeti.Probability.integral_id_chiSquaredMeasure hn₂_nn, mul_comm]
  have hvar : variance (fun u : ℝ ↦ P_bar * u)
      (TauCeti.Probability.chiSquaredMeasure (n₂ : ℝ)) =
      2 * (n₂ : ℝ) * P_bar ^ 2 := by
    have hv1 : (fun u : ℝ ↦ P_bar * u) = P_bar • id := by ext u; simp [smul_eq_mul]
    rw [hv1, variance_smul, TauCeti.Probability.variance_id_chiSquaredMeasure hn₂_nn]
    ring
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (mul_pos hn₂_pos hδ)
  rw [hmean, hvar] at hcheb
  have hle_enn : (iidGaussianCodebook n₂ P_bar) (spcSet n₂ P₂)ᶜ ≤
      ENNReal.ofReal (2 * (n₂ : ℝ) * P_bar ^ 2 / ((n₂ : ℝ) * δ) ^ 2) :=
    hle_set.trans hcheb
  have hreal : (iidGaussianCodebook n₂ P_bar).real (spcSet n₂ P₂)ᶜ ≤
      2 * (n₂ : ℝ) * P_bar ^ 2 / ((n₂ : ℝ) * δ) ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn
  refine hreal.trans_eq ?_
  dsimp only [P_bar]
  field_simp [hn₂_pos.ne']

/-! ### Independent Gaussian superposition and coordinatewise interference laws -/

private lemma gaussianReal_prod_linear_comb (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) (a b : ℝ) :
    ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      gaussianReal (a * m₁ + b * m₂)
        (.mk (a ^ 2) (sq_nonneg a) * v₁ + .mk (b ^ 2) (sq_nonneg b) * v₂) := by
  have hmap1 : (gaussianReal m₁ v₁).map (fun x ↦ a * x) =
      gaussianReal (a * m₁) (.mk (a ^ 2) (sq_nonneg a) * v₁) :=
    gaussianReal_map_const_mul a
  have hmap2 : (gaussianReal m₂ v₂).map (fun y ↦ b * y) =
      gaussianReal (b * m₂) (.mk (b ^ 2) (sq_nonneg b) * v₂) :=
    gaussianReal_map_const_mul b
  have hprod : ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)).map
      (Prod.map (fun x ↦ a * x) (fun y ↦ b * y)) =
      (gaussianReal (a * m₁) (.mk (a ^ 2) (sq_nonneg a) * v₁)).prod
        (gaussianReal (b * m₂) (.mk (b ^ 2) (sq_nonneg b) * v₂)) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hmap1, hmap2]
  have hcomp : (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (fun x ↦ a * x) (fun y ↦ b * y) := by
    ext p; rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hprod]
  exact gaussianReal_conv_gaussianReal

/-- Vector Gaussian noise superposition law: if `X₂ ~ iidGaussianCodebook n₂ P_bar` (`0 ≤ P_bar`)
and `Z ~ N(0, I_n₁)` independently, then for deterministic `x₁ : ℝ^{n₁}` and gain `h ≥ 0`,
`√h • x₁ + √h • zeroPadRight hn X₂ + Z` has independent Gaussian coordinates of mean
`√h * x₁ i` and variance `1 + h * P_bar` (`i < n₂`) or `1` (`i ≥ n₂`). -/
theorem awgn_gaussian_interference_law {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) {h P_bar : ℝ}
    (hh : 0 ≤ h) (hP : 0 ≤ P_bar) (x₁ : EuclideanSpace ℝ (Fin n₁)) :
    ((iidGaussianCodebook n₂ P_bar).prod (stdGaussian (EuclideanSpace ℝ (Fin n₁)))).map
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        WithLp.toLp 2 fun i : Fin n₁ ↦
          Real.sqrt h * x₁ i + Real.sqrt h * zeroPadRight hn p.1 i + p.2 i) =
      (Measure.pi fun i : Fin n₁ ↦
        gaussianReal (Real.sqrt h * x₁ i)
          (Real.toNNReal (if (i : ℕ) < n₂ then 1 + h * P_bar else 1))).map
        (WithLp.toLp 2) := by
  let sigmaSq : Fin n₁ → ℝ≥0 := fun i ↦
    Real.toNNReal (if (i : ℕ) < n₂ then 1 + h * P_bar else 1)
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin n₁)) =
      (Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1).map (WithLp.toLp 2) :=
    (map_pi_eq_stdGaussian (ι := Fin n₁)).symm
  let μ₁ : Measure (Fin n₂ → ℝ) := Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 (Real.toNNReal P_bar)
  let μ₂ : Measure (Fin n₁ → ℝ) := Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1
  have hprod_map : (iidGaussianCodebook n₂ P_bar).prod (stdGaussian (EuclideanSpace ℝ (Fin n₁))) =
      (μ₁.prod μ₂).map (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) := by
    rw [iidGaussianCodebook_def, hstd,
      ← Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)]
  let ψ : (Fin n₂ → ℝ) × (Fin n₁ → ℝ) → (Fin n₁ → ℝ) := fun q i ↦
    Real.sqrt h * x₁ i +
      (if hi : (i : ℕ) < n₂ then Real.sqrt h * q.1 ⟨i.1, hi⟩ else 0) + q.2 i
  have hψ_meas : Measurable ψ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    dsimp only [ψ]
    by_cases hi : (i : ℕ) < n₂
    · simp only [hi, ↓reduceDIte]
      exact (measurable_const.add
        (measurable_const.mul
          ((measurable_pi_apply (⟨i.1, hi⟩ : Fin n₂)).comp measurable_fst))).add
        ((measurable_pi_apply i).comp measurable_snd)
    · simp only [hi, ↓reduceDIte, add_zero]
      exact measurable_const.add ((measurable_pi_apply i).comp measurable_snd)
  have hcomp_eq : (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
      WithLp.toLp 2 fun i : Fin n₁ ↦
        Real.sqrt h * x₁ i + Real.sqrt h * zeroPadRight hn p.1 i + p.2 i) ∘
      Prod.map (WithLp.toLp 2) (WithLp.toLp 2) =
      (WithLp.toLp 2) ∘ ψ := by
    ext q i
    change Real.sqrt h * x₁ i + Real.sqrt h * zeroPadRight hn (WithLp.toLp 2 q.1) i +
        (WithLp.toLp 2 q.2) i = ψ q i
    dsimp only [ψ]
    by_cases hi : (i : ℕ) < n₂
    · have hcast : Fin.castLE hn ⟨i.1, hi⟩ = i := Fin.ext rfl
      have hzp : zeroPadRight hn (WithLp.toLp 2 q.1) i = q.1 ⟨i.1, hi⟩ := by
        calc zeroPadRight hn (WithLp.toLp 2 q.1) i
            = zeroPadRight hn (WithLp.toLp 2 q.1) (Fin.castLE hn ⟨i.1, hi⟩) := by rw [hcast]
          _ = q.1 ⟨i.1, hi⟩ := zeroPadRight_castLE hn _ _
      simp [hi, hzp]
    · have hge : n₂ ≤ (i : ℕ) := not_lt.mp hi
      simp [hi, zeroPadRight_of_le hn _ hge]
  have hmap_base : (μ₁.prod μ₂).map ψ =
      Measure.pi fun i : Fin n₁ ↦ gaussianReal (Real.sqrt h * x₁ i) (sigmaSq i) := by
    let e₂ : Fin n₁ → ℝ≥0 := fun i ↦ if (i : ℕ) < n₂ then Real.toNNReal P_bar else 0
    have hμ₁_eq : (Measure.pi fun i : Fin n₁ ↦ gaussianReal 0 (e₂ i)).map
        (fun w₁ : Fin n₁ → ℝ ↦ fun j : Fin n₂ ↦ w₁ (Fin.castLE hn j)) = μ₁ := by
      have hk := kernelPi_map_comp
        (fun i : Fin n₁ ↦ Kernel.const Unit (gaussianReal 0 (e₂ i))) (Fin.castLE_injective hn)
      have hk0 := Kernel.ext_iff.mp hk ()
      rw [Kernel.map_apply _ (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hn j))]
        at hk0
      simp only [kernelPi_apply, Kernel.const_apply] at hk0
      rw [hk0]
      congr 1
      ext j
      simp [e₂, j.isLt]
    have hzip_meas : Measurable (fun p : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) ↦
        (fun j : Fin n₂ ↦ p.1 (Fin.castLE hn j), p.2)) :=
      (measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply (Fin.castLE hn j)).comp measurable_fst).prodMk measurable_snd
    have hprod_zip :
        ((Measure.pi fun i : Fin n₁ ↦ gaussianReal 0 (e₂ i)).prod μ₂).map
          (fun p : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) ↦
            (fun j : Fin n₂ ↦ p.1 (Fin.castLE hn j), p.2)) =
        μ₁.prod μ₂ := by
      have hm1 : Measurable (fun w₁ : Fin n₁ → ℝ ↦ fun j : Fin n₂ ↦ w₁ (Fin.castLE hn j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hn j)
      have hcomp_prod : (fun p : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) ↦
          (fun j : Fin n₂ ↦ p.1 (Fin.castLE hn j), p.2)) =
          Prod.map (fun w₁ : Fin n₁ → ℝ ↦ fun j : Fin n₂ ↦ w₁ (Fin.castLE hn j)) id := rfl
      rw [hcomp_prod, ← Measure.map_prod_map _ _ hm1 measurable_id, hμ₁_eq, Measure.map_id]
    let pairPi : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) ≃ᵐ (Fin n₁ → ℝ × ℝ) :=
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n₁)).symm
    have hpairPi_law : ((Measure.pi fun i : Fin n₁ ↦ gaussianReal 0 (e₂ i)).prod μ₂).map
        pairPi =
        Measure.pi fun i : Fin n₁ ↦ (gaussianReal 0 (e₂ i)).prod (gaussianReal 0 1) :=
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n₁)
        (fun i ↦ gaussianReal 0 (e₂ i)) (fun _ ↦ gaussianReal 0 1)).symm.map_eq
    let ψ_pair : (Fin n₁ → ℝ × ℝ) → (Fin n₁ → ℝ) := fun w i ↦
      Real.sqrt h * x₁ i + ((if (i : ℕ) < n₂ then Real.sqrt h else 0) * (w i).1 + 1 * (w i).2)
    have hcomp_ψ : ψ ∘ (fun p : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) ↦
        (fun j : Fin n₂ ↦ p.1 (Fin.castLE hn j), p.2)) = ψ_pair ∘ pairPi := by
      ext p i
      change Real.sqrt h * x₁ i +
          (if hi : (i : ℕ) < n₂ then Real.sqrt h * p.1 (Fin.castLE hn ⟨i.1, hi⟩) else 0) +
          p.2 i =
        Real.sqrt h * x₁ i + ((if (i : ℕ) < n₂ then Real.sqrt h else 0) * p.1 i + 1 * p.2 i)
      by_cases hi : (i : ℕ) < n₂
      · simp [hi, Fin.castLE_mk]
        ring
      · simp [hi]
    have hψ_pair_meas : Measurable ψ_pair := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      dsimp only [ψ_pair]
      exact measurable_const.add
        ((measurable_const.mul (measurable_fst.comp (measurable_pi_apply i))).add
          (measurable_const.mul (measurable_snd.comp (measurable_pi_apply i))))
    have hpi_map : (Measure.pi fun i : Fin n₁ ↦ (gaussianReal 0 (e₂ i)).prod (gaussianReal 0 1)).map
        ψ_pair =
        Measure.pi fun i : Fin n₁ ↦ gaussianReal (Real.sqrt h * x₁ i) (sigmaSq i) := by
      let f_i : Fin n₁ → ℝ × ℝ → ℝ := fun i p ↦
        Real.sqrt h * x₁ i + ((if (i : ℕ) < n₂ then Real.sqrt h else 0) * p.1 + 1 * p.2)
      have hf_i_meas : ∀ i, Measurable (f_i i) := fun i ↦ by
        dsimp only [f_i]
        exact measurable_const.add
          ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
      have hψ_eq : ψ_pair = fun w i ↦ f_i i (w i) := rfl
      rw [hψ_eq, Measure.pi_map_pi fun i ↦ (hf_i_meas i).aemeasurable]
      congr 1
      ext i
      have hf_comp : f_i i =
          (fun y : ℝ ↦ Real.sqrt h * x₁ i + y) ∘
            (fun p : ℝ × ℝ ↦ (if (i : ℕ) < n₂ then Real.sqrt h else 0) * p.1 + 1 * p.2) := by
        ext p; rfl
      have hlin_meas : Measurable
          (fun p : ℝ × ℝ ↦ (if (i : ℕ) < n₂ then Real.sqrt h else 0) * p.1 + 1 * p.2) :=
        (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
      rw [hf_comp, ← Measure.map_map (measurable_const_add _) hlin_meas,
        gaussianReal_prod_linear_comb, gaussianReal_map_const_add]
      simp only [mul_zero, add_zero, zero_add]
      refine congrFun (congrArg DFunLike.coe (congrArg (gaussianReal (Real.sqrt h * x₁ i))
        (NNReal.eq ?_))) _
      by_cases hi : (i : ℕ) < n₂
      · simp only [e₂, hi, ↓reduceIte, sigmaSq, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk,
          NNReal.coe_one, Real.sq_sqrt hh, Real.coe_toNNReal P_bar hP,
          Real.coe_toNNReal (1 + h * P_bar) (by positivity)]
        ring
      · simp [e₂, hi, sigmaSq]
    rw [← hprod_zip, Measure.map_map hψ_meas hzip_meas, hcomp_ψ,
      ← Measure.map_map hψ_pair_meas pairPi.measurable, hpairPi_law, hpi_map]
  have hmain_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        WithLp.toLp 2 fun i : Fin n₁ ↦
          Real.sqrt h * x₁ i + Real.sqrt h * zeroPadRight hn p.1 i + p.2 i) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    have hp1 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        zeroPadRight hn p.1 i) :=
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp
        ((measurable_zeroPadRight hn).comp measurable_fst)
    have hp2 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        p.2 i) :=
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp measurable_snd
    exact (measurable_const.add (measurable_const.mul hp1)).add hp2
  rw [hprod_map, Measure.map_map hmain_meas
      ((WithLp.measurable_toLp 2 _).prodMap (WithLp.measurable_toLp 2 _)),
    hcomp_eq, ← Measure.map_map (WithLp.measurable_toLp 2 _) hψ_meas, hmap_base]

private lemma gaussian_measurePi_withDensity_fin :
    ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (f i))) →
      Measure.pi (fun i : Fin n ↦ (volume : Measure ℝ).withDensity (f i)) =
        (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
          fun w : Fin n → ℝ ↦ ∏ i : Fin n, f i (w i)
  | 0, _, _, _ => by
      refine Measure.pi_eq fun s _ ↦ ?_
      simp
  | n + 1, f, hf, hσ => by
      refine Measure.pi_eq fun s hs ↦ ?_
      have hrect : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
      rw [withDensity_apply _ hrect]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0
      have hprod_lint : ∫⁻ p in s 0 ×ˢ Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
          f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i)
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) =
          (∫⁻ y₀ in s 0, f 0 y₀) *
            ∫⁻ w in Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
              ∏ i : Fin n, f (Fin.succ i) (w i)
              ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
        rw [← Measure.prod_restrict]
        exact lintegral_prod_mul (hf 0).aemeasurable
          (Finset.measurable_fun_prod Finset.univ fun i _ ↦
            (hf (Fin.succ i)).comp (measurable_pi_apply i)).aemeasurable
      have hpre : e.symm ⁻¹' Set.pi Set.univ s =
          s 0 ×ˢ Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)) := by
        ext ⟨y₀, w⟩
        simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h (Fin.succ i)⟩,
          fun ⟨h0, hw⟩ i ↦ Fin.cases (by simpa using h0) (fun j ↦ by simpa using hw j) i⟩
      have hih := gaussian_measurePi_withDensity_fin n (fun i ↦ f (Fin.succ i))
        (fun i ↦ hf (Fin.succ i)) (fun i ↦ hσ (Fin.succ i))
      have hih_eval := congrFun (congrArg DFunLike.coe hih)
        (Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)))
      rw [withDensity_apply _ (MeasurableSet.univ_pi fun i ↦ hs (Fin.succ i)),
        Measure.pi_pi (fun i : Fin n ↦ (volume : Measure ℝ).withDensity (f (Fin.succ i)))
          (fun i : Fin n ↦ s (Fin.succ i))] at hih_eval
      have heq_fn : (fun p : ℝ × (Fin n → ℝ) ↦ ∏ i : Fin (n + 1), f i (e.symm p i)) =
          fun p : ℝ × (Fin n → ℝ) ↦ f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i) := by
        ext ⟨y₀, w⟩
        rw [Fin.prod_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [← hpre] at hprod_lint
      symm
      calc ∏ i : Fin (n + 1), (volume.withDensity (f i)) (s i)
          = (volume.withDensity (f 0)) (s 0) *
              ∏ i : Fin n, (volume.withDensity (f (Fin.succ i))) (s (Fin.succ i)) :=
            Fin.prod_univ_succ _
        _ = (∫⁻ y₀ in s 0, f 0 y₀) *
              ∫⁻ w in Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
                ∏ i : Fin n, f (Fin.succ i) (w i)
                ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
            rw [withDensity_apply _ (hs 0), hih_eval]
        _ = ∫⁻ p in e.symm ⁻¹' Set.pi Set.univ s,
              ∏ i : Fin (n + 1), f i (e.symm p i)
              ∂((volume : Measure ℝ).prod
                (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) := by
            rw [← hprod_lint, heq_fn]
        _ = ∫⁻ w in Set.pi Set.univ s, ∏ i : Fin (n + 1), f i (w i)
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) := by
            have hmp_s : (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) =
                ((volume : Measure ℝ).prod
                  (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))).map e.symm :=
              (hmp.symm e).map_eq.symm
            rw [hmp_s, Measure.restrict_map e.symm.measurable hrect,
              lintegral_map (f := fun w : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), f i (w i))
                (Finset.measurable_fun_prod Finset.univ fun i _ ↦
                  (hf i).comp (measurable_pi_apply i))
                e.symm.measurable]

private lemma gaussian_kernel_withDensity_aux {n : ℕ} (μ : Fin n → ℝ) (σsq : Fin n → ℝ≥0)
    (hσ : ∀ i, σsq i ≠ 0) :
    (Measure.pi fun i : Fin n ↦ gaussianReal (μ i) (σsq i)).map (WithLp.toLp 2) =
      (blockVolume n).withDensity fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (μ i) (σsq i) (y i)) := by
  let d : Fin n → ℝ → ℝ≥0∞ := fun i yᵢ ↦ ENNReal.ofReal (gaussianPDFReal (μ i) (σsq i) yᵢ)
  have hd_meas : ∀ i, Measurable (d i) := fun i ↦
    ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal _ _)
  have h_each : ∀ i : Fin n, gaussianReal (μ i) (σsq i) = (volume : Measure ℝ).withDensity (d i) :=
    fun i ↦ by
      rw [gaussianReal_of_var_ne_zero _ (hσ i)]
      refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
      simp [d, gaussianPDF_def]
  have hσ_each : ∀ i : Fin n, SigmaFinite ((volume : Measure ℝ).withDensity (d i)) := fun i ↦ by
    rw [← h_each i]; infer_instance
  have hpi : (Measure.pi fun i : Fin n ↦ gaussianReal (μ i) (σsq i)) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        fun w : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (μ i) (σsq i) (w i)) := by
    simp_rw [h_each]
    rw [gaussian_measurePi_withDensity_fin n d hd_meas hσ_each]
    refine withDensity_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp_rw [d, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [hpi]
  ext s hs
  rw [Measure.map_apply (WithLp.measurable_toLp 2 _) hs,
    withDensity_apply _ ((WithLp.measurable_toLp 2 _) hs),
    withDensity_apply _ hs, blockVolume_def,
    Measure.restrict_map (WithLp.measurable_toLp 2 _) hs,
    lintegral_map
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (μ i) (σsq i) (y i)))
      (ENNReal.measurable_ofReal.comp
        (Finset.measurable_fun_prod Finset.univ fun i _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))))
      (WithLp.measurable_toLp 2 _)]

/-! ### User 1 effective channel (treating user 2 as Gaussian noise) -/

/-- Effective prefix gain `g₁ = h₁ / (1 + h₁ * P_bar)` at user 1 (`main.tex:645`). -/
@[expose] def user1EffGain (h₁ P_bar : ℝ) : ℝ :=
  h₁ / (1 + h₁ * P_bar)

/-- Defining formula for `user1EffGain`. -/
theorem user1EffGain_def (h₁ P_bar : ℝ) :
    user1EffGain h₁ P_bar = h₁ / (1 + h₁ * P_bar) := rfl

/-- Coordinatewise effective noise variance at user 1 (`main.tex:631–634`): `1 + h₁ * P_bar` on
the first `n₂` symbols and `1` on symbols `n₂ .. n₁ - 1`. -/
@[expose] def user1EffVar (h₁ P_bar : ℝ) (n₂ : ℕ) {n₁ : ℕ} (i : Fin n₁) : ℝ :=
  if (i : ℕ) < n₂ then 1 + h₁ * P_bar else 1

/-- Defining formula for `user1EffVar`. -/
theorem user1EffVar_def (h₁ P_bar : ℝ) (n₂ : ℕ) {n₁ : ℕ} (i : Fin n₁) :
    user1EffVar h₁ P_bar n₂ i = if (i : ℕ) < n₂ then 1 + h₁ * P_bar else 1 := rfl

/-- Coordinatewise effective gain at user 1 after normalizing each coordinate's noise variance to
`1`: `g₁ = h₁ / (1 + h₁ * P_bar)` for `i < n₂` and `h₁` for `i ≥ n₂`. -/
@[expose] def user1NormGain (h₁ P_bar : ℝ) (n₂ : ℕ) {n₁ : ℕ} (i : Fin n₁) : ℝ :=
  if (i : ℕ) < n₂ then user1EffGain h₁ P_bar else h₁

/-- Defining formula for `user1NormGain`. -/
theorem user1NormGain_def (h₁ P_bar : ℝ) (n₂ : ℕ) {n₁ : ℕ} (i : Fin n₁) :
    user1NormGain h₁ P_bar n₂ i = if (i : ℕ) < n₂ then user1EffGain h₁ P_bar else h₁ := rfl

/-- Normalized received vector at user 1: scales coordinate `i < n₂` by `1 / √(1 + h₁ * P_bar)`
and leaves coordinate `i ≥ n₂` unchanged (`main.tex:626–635`). -/
@[expose] def user1Normalize (h₁ P_bar : ℝ) (n₂ : ℕ) {n₁ : ℕ}
    (y : EuclideanSpace ℝ (Fin n₁)) : EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 fun i : Fin n₁ ↦ y i / Real.sqrt (user1EffVar h₁ P_bar n₂ i)

/-- Defining formula for `user1Normalize`. -/
theorem user1Normalize_def (h₁ P_bar : ℝ) (n₂ : ℕ) {n₁ : ℕ}
    (y : EuclideanSpace ℝ (Fin n₁)) :
    user1Normalize h₁ P_bar n₂ y =
      WithLp.toLp 2 fun i : Fin n₁ ↦ y i / Real.sqrt (user1EffVar h₁ P_bar n₂ i) := rfl

/-- Effective channel kernel for decoding `m₁` at user 1 over `(X₂, Z₁)`, returning the
normalized vector `user1Normalize h₁ P_bar n₂ (√h₁ x₁ + √h₁ [X₂, 0] + Z₁)`. -/
@[expose] def user1EffKernel (h₁ P_bar : ℝ) (n₁ n₂ : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₁)) :=
  (kernelPi fun i : Fin n₁ ↦
    (awgnSingleKernel (user1NormGain h₁ P_bar n₂ i)).comap
      (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦ x₁ i)
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))).map
    (WithLp.toLp 2)

/-- Defining formula for `user1EffKernel`. -/
theorem user1EffKernel_def (h₁ P_bar : ℝ) (n₁ n₂ : ℕ) :
    user1EffKernel h₁ P_bar n₁ n₂ =
      (kernelPi fun i : Fin n₁ ↦
        (awgnSingleKernel (user1NormGain h₁ P_bar n₂ i)).comap
          (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦ x₁ i)
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))).map
        (WithLp.toLp 2) := rfl

/-- `user1EffKernel h₁ P_bar n₁ n₂` is a Markov kernel. -/
instance instIsMarkovKernelUser1EffKernel (h₁ P_bar : ℝ) (n₁ n₂ : ℕ) :
    IsMarkovKernel (user1EffKernel h₁ P_bar n₁ n₂) := by
  rw [user1EffKernel_def]
  exact Kernel.IsMarkovKernel.map _ (WithLp.measurable_toLp 2 _)

/-- Density of `user1EffKernel h₁ P_bar n₁ n₂ x₁` w.r.t. `blockVolume n₁`. -/
@[expose] def user1EffDensity (h₁ P_bar : ℝ) (n₁ n₂ : ℕ)
    (x₁ y : EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  ∏ i : Fin n₁, awgnDensity (user1NormGain h₁ P_bar n₂ i) (x₁ i) (y i)

/-- Defining formula for `user1EffDensity`. -/
theorem user1EffDensity_def (h₁ P_bar : ℝ) (n₁ n₂ : ℕ)
    (x₁ y : EuclideanSpace ℝ (Fin n₁)) :
    user1EffDensity h₁ P_bar n₁ n₂ x₁ y =
      ∏ i : Fin n₁, awgnDensity (user1NormGain h₁ P_bar n₂ i) (x₁ i) (y i) := rfl

/-- Normalized Gaussian reference density `∏ i, awgnRefDensity (user1NormGain ... i) P₁ (y i)`
for user 1 (`main.tex:636–644`). -/
@[expose] def user1EffRefDensity (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ)
    (y : EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  ∏ i : Fin n₁, awgnRefDensity (user1NormGain h₁ P_bar n₂ i) P₁ (y i)

/-- Defining formula for `user1EffRefDensity`. -/
theorem user1EffRefDensity_def (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ)
    (y : EuclideanSpace ℝ (Fin n₁)) :
    user1EffRefDensity h₁ P_bar P₁ n₁ n₂ y =
      ∏ i : Fin n₁, awgnRefDensity (user1NormGain h₁ P_bar n₂ i) P₁ (y i) := rfl

/-- Normalized Gaussian reference probability measure for user 1. -/
@[expose] def user1EffRefMeasure (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n₁)) :=
  (Measure.pi fun i : Fin n₁ ↦
    gaussianReal 0 (Real.toNNReal (1 + user1NormGain h₁ P_bar n₂ i * P₁))).map
    (WithLp.toLp 2)

/-- Defining formula for `user1EffRefMeasure`. -/
theorem user1EffRefMeasure_def (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ) :
    user1EffRefMeasure h₁ P_bar P₁ n₁ n₂ =
      (Measure.pi fun i : Fin n₁ ↦
        gaussianReal 0 (Real.toNNReal (1 + user1NormGain h₁ P_bar n₂ i * P₁))).map
        (WithLp.toLp 2) := rfl

/-- `user1EffRefMeasure h₁ P_bar P₁ n₁ n₂` is a probability measure. -/
instance instIsProbabilityMeasureUser1EffRefMeasure (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ) :
    IsProbabilityMeasure (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂) := by
  rw [user1EffRefMeasure_def]
  have : AEMeasurable (WithLp.toLp 2 : (Fin n₁ → ℝ) → EuclideanSpace ℝ (Fin n₁))
      (Measure.pi fun i : Fin n₁ ↦
        gaussianReal 0 (Real.toNNReal (1 + user1NormGain h₁ P_bar n₂ i * P₁))) :=
    (WithLp.measurable_toLp 2 _).aemeasurable
  infer_instance

/-- Law equivalence: normalizing `√h₁ x₁ + √h₁ [X₂, 0] + Z₁` via `user1Normalize` produces
the exact distribution `user1EffKernel h₁ P_bar n₁ n₂ x₁`. -/
theorem user1Normalize_interference_law {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) {h₁ P_bar : ℝ}
    (hh₁ : 0 ≤ h₁) (hP : 0 ≤ P_bar) (x₁ : EuclideanSpace ℝ (Fin n₁)) :
    ((iidGaussianCodebook n₂ P_bar).prod (stdGaussian (EuclideanSpace ℝ (Fin n₁)))).map
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        user1Normalize h₁ P_bar n₂
          (WithLp.toLp 2 fun i : Fin n₁ ↦
            Real.sqrt h₁ * x₁ i + Real.sqrt h₁ * zeroPadRight hn p.1 i + p.2 i)) =
      user1EffKernel h₁ P_bar n₁ n₂ x₁ := by
  have hnorm_meas : Measurable (user1Normalize h₁ P_bar n₂ (n₁ := n₁)) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).div_const _
  have hraw_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        WithLp.toLp 2 fun i : Fin n₁ ↦
          Real.sqrt h₁ * x₁ i + Real.sqrt h₁ * zeroPadRight hn p.1 i + p.2 i) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    have hp1 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        zeroPadRight hn p.1 i) :=
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp
        ((measurable_zeroPadRight hn).comp measurable_fst)
    have hp2 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        p.2 i) :=
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp measurable_snd
    exact (measurable_const.add (measurable_const.mul hp1)).add hp2
  have hcomp :
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        user1Normalize h₁ P_bar n₂
          (WithLp.toLp 2 fun i : Fin n₁ ↦
            Real.sqrt h₁ * x₁ i + Real.sqrt h₁ * zeroPadRight hn p.1 i + p.2 i)) =
        user1Normalize h₁ P_bar n₂ ∘
          (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
            WithLp.toLp 2 fun i : Fin n₁ ↦
              Real.sqrt h₁ * x₁ i + Real.sqrt h₁ * zeroPadRight hn p.1 i + p.2 i) := rfl
  rw [hcomp, ← Measure.map_map hnorm_meas hraw_meas,
    awgn_gaussian_interference_law hn hh₁ hP x₁,
    Measure.map_map hnorm_meas (WithLp.measurable_toLp 2 _)]
  have hcomp2 : (user1Normalize h₁ P_bar n₂ ∘ (WithLp.toLp 2)) =
      (WithLp.toLp 2) ∘ (fun w : Fin n₁ → ℝ ↦
        fun i : Fin n₁ ↦ w i / Real.sqrt (user1EffVar h₁ P_bar n₂ i)) := by
    ext w i; rfl
  have hscale_meas : Measurable (fun w : Fin n₁ → ℝ ↦
      fun i : Fin n₁ ↦ w i / Real.sqrt (user1EffVar h₁ P_bar n₂ i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).div_const _
  let g_scale : Fin n₁ → ℝ → ℝ := fun i y ↦ y / Real.sqrt (user1EffVar h₁ P_bar n₂ i)
  have hscale_eq : (fun w : Fin n₁ → ℝ ↦ fun i : Fin n₁ ↦
      w i / Real.sqrt (user1EffVar h₁ P_bar n₂ i)) = fun w i ↦ g_scale i (w i) := rfl
  have hpi_map :
      (Measure.pi fun i : Fin n₁ ↦
        gaussianReal (Real.sqrt h₁ * x₁ i)
          (Real.toNNReal (if (i : ℕ) < n₂ then 1 + h₁ * P_bar else 1))).map
          (fun w i ↦ g_scale i (w i)) =
        Measure.pi fun i : Fin n₁ ↦
          (gaussianReal (Real.sqrt h₁ * x₁ i)
            (Real.toNNReal (if (i : ℕ) < n₂ then 1 + h₁ * P_bar else 1))).map (g_scale i) :=
    Measure.pi_map_pi (f := g_scale) fun i ↦
      (measurable_id.div_const (Real.sqrt (user1EffVar h₁ P_bar n₂ i))).aemeasurable
  rw [hcomp2, ← Measure.map_map (WithLp.measurable_toLp 2 _) hscale_meas, hscale_eq,
    hpi_map, user1EffKernel, Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply]
  congr 1
  have h_each : ∀ i : Fin n₁,
      (gaussianReal (Real.sqrt h₁ * x₁ i)
          (Real.toNNReal (if (i : ℕ) < n₂ then 1 + h₁ * P_bar else 1))).map
          (g_scale i) =
        (awgnSingleKernel (user1NormGain h₁ P_bar n₂ i)).comap
          (fun x₁' : EuclideanSpace ℝ (Fin n₁) ↦ x₁' i)
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)) x₁ := fun i ↦ by
    rw [Kernel.comap_apply, awgnSingleKernel_apply]
    have hvar_pos : 0 < user1EffVar h₁ P_bar n₂ i := by
      dsimp only [user1EffVar]; split_ifs <;> positivity
    have hdiv_eq : g_scale i = fun y ↦ (Real.sqrt (user1EffVar h₁ P_bar n₂ i))⁻¹ * y := by
      ext y; dsimp only [g_scale]; ring
    rw [hdiv_eq, gaussianReal_map_const_mul]
    have hmean : (Real.sqrt (user1EffVar h₁ P_bar n₂ i))⁻¹ * (Real.sqrt h₁ * x₁ i) =
        Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x₁ i := by
      dsimp only [user1NormGain, user1EffVar, user1EffGain]
      by_cases hi : (i : ℕ) < n₂
      · simp only [hi, ↓reduceIte]
        rw [Real.sqrt_div hh₁, div_eq_inv_mul, mul_assoc]
      · simp [hi, Real.sqrt_one]
    have hvar : NNReal.mk (((Real.sqrt (user1EffVar h₁ P_bar n₂ i))⁻¹) ^ 2) (sq_nonneg _) *
        Real.toNNReal (if (i : ℕ) < n₂ then 1 + h₁ * P_bar else 1) = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow,
        Real.sq_sqrt hvar_pos.le,
        Real.coe_toNNReal _ (by split_ifs <;> positivity :
          0 ≤ if (i : ℕ) < n₂ then 1 + h₁ * P_bar else 1)]
      change (user1EffVar h₁ P_bar n₂ i)⁻¹ * user1EffVar h₁ P_bar n₂ i = 1
      exact inv_mul_cancel₀ hvar_pos.ne'
    rw [hmean, hvar]
  exact congrArg Measure.pi (funext h_each)

/-- Density representation of `user1EffKernel h₁ P_bar n₁ n₂ x₁` w.r.t. `blockVolume n₁`. -/
theorem user1EffKernel_eq_withDensity (h₁ P_bar : ℝ) (n₁ n₂ : ℕ)
    (x₁ : EuclideanSpace ℝ (Fin n₁)) :
    user1EffKernel h₁ P_bar n₁ n₂ x₁ =
      (blockVolume n₁).withDensity fun y ↦
        ENNReal.ofReal (user1EffDensity h₁ P_bar n₁ n₂ x₁ y) := by
  rw [user1EffKernel, Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply]
  have hpi : (Measure.pi fun i : Fin n₁ ↦
      ((awgnSingleKernel (user1NormGain h₁ P_bar n₂ i)).comap
        (fun x' : EuclideanSpace ℝ (Fin n₁) ↦ x' i)
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))) x₁) =
      Measure.pi fun i : Fin n₁ ↦
        gaussianReal (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x₁ i) 1 := by
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    rw [Kernel.comap_apply, awgnSingleKernel_apply]
  rw [hpi, gaussian_kernel_withDensity_aux _ _ (fun _ ↦ one_ne_zero)]
  rfl

/-- Density representation of `user1EffRefMeasure h₁ P_bar P₁ n₁ n₂` w.r.t. `blockVolume n₁`. -/
theorem user1EffRefMeasure_eq_withDensity {h₁ P_bar P₁ : ℝ}
    (hh₁ : 0 ≤ h₁) (hP : 0 ≤ P_bar) (hP₁ : 0 ≤ P₁) (n₁ n₂ : ℕ) :
    user1EffRefMeasure h₁ P_bar P₁ n₁ n₂ =
      (blockVolume n₁).withDensity fun y ↦
        ENNReal.ofReal (user1EffRefDensity h₁ P_bar P₁ n₁ n₂ y) := by
  have hg_nn : ∀ i : Fin n₁, 0 ≤ user1NormGain h₁ P_bar n₂ i := fun i ↦ by
    dsimp only [user1NormGain, user1EffGain]
    split_ifs <;> positivity
  have hv_ne : ∀ i : Fin n₁,
      Real.toNNReal (1 + user1NormGain h₁ P_bar n₂ i * P₁) ≠ 0 := fun i ↦
    (Real.toNNReal_pos.mpr (by have := mul_nonneg (hg_nn i) hP₁; linarith)).ne'
  rw [user1EffRefMeasure, gaussian_kernel_withDensity_aux _ _ hv_ne]
  rfl

/-- Normalized Radon–Nikodym constant for user 1's composite shell output: product of the
Molavian-Jazi–Laneman constants over the `n₂`-prefix (effective gain `g₁`) and `(n₁ - n₂)`-suffix
(gain `h₁`). -/
@[expose] def user1RnConst (h₁ P_bar P₁ : ℝ) : ℝ :=
  (shellOutConstant *
    ((1 + user1EffGain h₁ P_bar * P₁) / Real.sqrt (1 + 2 * (user1EffGain h₁ P_bar * P₁)))) *
  (shellOutConstant * ((1 + h₁ * P₁) / Real.sqrt (1 + 2 * (h₁ * P₁))))

/-- Defining formula for `user1RnConst`. -/
theorem user1RnConst_def (h₁ P_bar P₁ : ℝ) :
    user1RnConst h₁ P_bar P₁ =
      (shellOutConstant *
        ((1 + user1EffGain h₁ P_bar * P₁) / Real.sqrt (1 + 2 * (user1EffGain h₁ P_bar * P₁)))) *
      (shellOutConstant * ((1 + h₁ * P₁) / Real.sqrt (1 + 2 * (h₁ * P₁)))) := rfl

/-- Nonnegativity and lower bound `1 ≤ user1RnConst`. -/
theorem one_le_user1RnConst {h₁ P_bar P₁ : ℝ} (hh₁ : 0 ≤ h₁) (hP : 0 ≤ P_bar) (hP₁ : 0 ≤ P₁) :
    1 ≤ user1RnConst h₁ P_bar P₁ := by
  have hg₁ : 0 ≤ user1EffGain h₁ P_bar := by dsimp only [user1EffGain]; positivity
  have hsc : 1 ≤ shellOutConstant := by linarith [twelve_le_shellOutConstant]
  have hr1 : 1 ≤ (1 + user1EffGain h₁ P_bar * P₁) /
      Real.sqrt (1 + 2 * (user1EffGain h₁ P_bar * P₁)) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul,
      ← Real.sqrt_sq (by positivity : 0 ≤ 1 + user1EffGain h₁ P_bar * P₁)]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hg₁ hP₁])
  have hr2 : 1 ≤ (1 + h₁ * P₁) / Real.sqrt (1 + 2 * (h₁ * P₁)) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul,
      ← Real.sqrt_sq (by positivity : 0 ≤ 1 + h₁ * P₁)]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hh₁ hP₁])
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsc hr1)
    (one_le_mul_of_one_le_of_one_le hsc hr2)

/-- Uniform composite-shell Radon–Nikodym bound for user 1's effective channel (`1 ≤ n₂ ≤ n₁`):
the induced output density under `compositeShellMeasure n₂ n₁ hn P₁` is everywhere at most
`user1RnConst h₁ P_bar P₁ * user1EffRefDensity h₁ P_bar P₁ n₁ n₂ y`. -/
theorem user1_eff_rn_bound {n₂ n₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁) {h₁ P_bar P₁ : ℝ}
    (hh₁ : 0 < h₁) (hP : 0 ≤ P_bar) (hP₁ : 0 ≤ P₁) (y : EuclideanSpace ℝ (Fin n₁)) :
    (∫ x₁, user1EffDensity h₁ P_bar n₁ n₂ x₁ y ∂compositeShellMeasure n₂ n₁ hn P₁) ≤
      user1RnConst h₁ P_bar P₁ * user1EffRefDensity h₁ P_bar P₁ n₁ n₂ y := by
  have hg₁_pos : 0 < user1EffGain h₁ P_bar := by dsimp only [user1EffGain]; positivity
  let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
  have hf_inr : ∀ k : Fin (n₁ - n₂), fEquiv (Sum.inr k) = ⟨n₂ + k.1, by omega⟩ := fun k ↦
    Fin.ext (by simp [fEquiv])
  have href_eq : user1EffRefDensity h₁ P_bar P₁ n₁ n₂ y =
      blockAwgnRefDensity n₂ (user1EffGain h₁ P_bar) P₁ (prefixVec hn y) *
        blockAwgnRefDensity (n₁ - n₂) h₁ P₁ (suffixVec hn y) := by
    rw [user1EffRefDensity, blockAwgnRefDensity_def, blockAwgnRefDensity_def,
      ← Fintype.prod_equiv fEquiv
        (fun u ↦ awgnRefDensity (user1NormGain h₁ P_bar n₂ (fEquiv u)) P₁ (y (fEquiv u)))
        (fun i ↦ awgnRefDensity (user1NormGain h₁ P_bar n₂ i) P₁ (y i)) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      (Finset.prod_congr rfl fun k _ ↦ ?_)
    · have hj : fEquiv (Sum.inl j) = Fin.castLE hn j := Fin.ext (by simp [fEquiv])
      have hgain : user1NormGain h₁ P_bar n₂ (Fin.castLE hn j) = user1EffGain h₁ P_bar := by
        dsimp only [user1NormGain]; simp [j.isLt]
      rw [hj, hgain, prefixVec_apply]
    · let ik : Fin n₁ := ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
        (Nat.add_sub_cancel' hn)⟩
      have hfik : fEquiv (Sum.inr k) = ik := hf_inr k
      have hnlt : ¬ (ik : ℕ) < n₂ := by simp [ik]
      have hgain : user1NormGain h₁ P_bar n₂ ik = h₁ := by
        dsimp only [user1NormGain]; simp [hnlt]
      have hsuf : suffixVec hn y k = y ik := rfl
      rw [hfik, hgain, hsuf]
  have hden_join : ∀ xpref xsuf,
      user1EffDensity h₁ P_bar n₁ n₂ (joinVec hn xpref xsuf) y =
        blockAwgnDensity n₂ (user1EffGain h₁ P_bar) xpref (prefixVec hn y) *
          blockAwgnDensity (n₁ - n₂) h₁ xsuf (suffixVec hn y) := by
    intro xpref xsuf
    rw [user1EffDensity, blockAwgnDensity_def, blockAwgnDensity_def,
      ← Fintype.prod_equiv fEquiv
        (fun u ↦ awgnDensity (user1NormGain h₁ P_bar n₂ (fEquiv u))
          (joinVec hn xpref xsuf (fEquiv u)) (y (fEquiv u)))
        (fun i ↦ awgnDensity (user1NormGain h₁ P_bar n₂ i)
          (joinVec hn xpref xsuf i) (y i)) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      (Finset.prod_congr rfl fun k _ ↦ ?_)
    · have hj : fEquiv (Sum.inl j) = Fin.castLE hn j := Fin.ext (by simp [fEquiv])
      have hgain : user1NormGain h₁ P_bar n₂ (Fin.castLE hn j) = user1EffGain h₁ P_bar := by
        dsimp only [user1NormGain]; simp [j.isLt]
      have hj_coord : joinVec hn xpref xsuf (Fin.castLE hn j) = xpref j := by
        simp [joinVec_apply, j.isLt]
      rw [hj, hgain, hj_coord, prefixVec_apply]
    · let ik : Fin n₁ := ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
        (Nat.add_sub_cancel' hn)⟩
      have hfik : fEquiv (Sum.inr k) = ik := hf_inr k
      have hnlt : ¬ (ik : ℕ) < n₂ := by simp [ik]
      have hgain : user1NormGain h₁ P_bar n₂ ik = h₁ := by
        dsimp only [user1NormGain]; simp [hnlt]
      have hk_coord : joinVec hn xpref xsuf ik = xsuf k := by
        simp [joinVec_apply, ik, hnlt]
      have hsuf : suffixVec hn y k = y ik := rfl
      rw [hfik, hgain, hk_coord, hsuf]
  have hcont : Continuous (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
      user1EffDensity h₁ P_bar n₁ n₂ x₁ y) := by
    dsimp only [user1EffDensity, awgnDensity_def]
    simp_rw [gaussianPDFReal_def]
    fun_prop
  have : IsProbabilityMeasure (shellSphereMeasure n₂ P₁) :=
    isProbabilityMeasure_shellSphereMeasure hn₂ P₁
  rw [compositeShellMeasure_def,
    integral_map (measurable_joinVec hn).aemeasurable hcont.aestronglyMeasurable]
  simp_rw [hden_join]
  rw [integral_prod_mul (f := fun xpref ↦ blockAwgnDensity n₂ (user1EffGain h₁ P_bar) xpref
        (prefixVec hn y))
      (g := fun xsuf ↦ blockAwgnDensity (n₁ - n₂) h₁ xsuf (suffixVec hn y)),
    ← shellOutputDensity_def]
  have h1 := shellOutputDensity_le_rn_mul_blockAwgnRefDensity hn₂ hg₁_pos hP₁ (prefixVec hn y)
  have href1_nn : 0 ≤ blockAwgnRefDensity n₂ (user1EffGain h₁ P_bar) P₁ (prefixVec hn y) := by
    rw [blockAwgnRefDensity_def]
    exact Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
  have href2_nn : 0 ≤ blockAwgnRefDensity (n₁ - n₂) h₁ P₁ (suffixVec hn y) := by
    rw [blockAwgnRefDensity_def]
    exact Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
  have hsc_nn : 0 ≤ shellOutConstant := by linarith [twelve_le_shellOutConstant]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · have hsuf0 : (∫ xsuf, blockAwgnDensity (n₂ - n₂) h₁ xsuf (suffixVec (le_refl n₂) y)
        ∂suffixShellMeasure n₂ n₂ P₁) = 1 := by
      have hsuf_dir : suffixShellMeasure n₂ n₂ P₁ = Measure.dirac 0 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl n₂))
      rw [hsuf_dir, integral_dirac, blockAwgnDensity_def]
      have huniv : (Finset.univ : Finset (Fin (n₂ - n₂))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k; exact absurd k.isLt (by omega)
      rw [huniv, Finset.prod_empty]
    have href_suf1 : blockAwgnRefDensity (n₂ - n₂) h₁ P₁ (suffixVec (le_refl n₂) y) = 1 := by
      rw [blockAwgnRefDensity_def]
      have huniv : (Finset.univ : Finset (Fin (n₂ - n₂))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k; exact absurd k.isLt (by omega)
      rw [huniv, Finset.prod_empty]
    rw [hsuf0, mul_one, href_eq, href_suf1, mul_one]
    have hK2 : 1 ≤ shellOutConstant * ((1 + h₁ * P₁) / Real.sqrt (1 + 2 * (h₁ * P₁))) := by
      have hsc1 : 1 ≤ shellOutConstant := by linarith [twelve_le_shellOutConstant]
      have hr2 : 1 ≤ (1 + h₁ * P₁) / Real.sqrt (1 + 2 * (h₁ * P₁)) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul,
          ← Real.sqrt_sq (by positivity : 0 ≤ 1 + h₁ * P₁)]
        exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hh₁.le hP₁])
      exact one_le_mul_of_one_le_of_one_le hsc1 hr2
    have hK1_le : shellOutConstant *
        ((1 + user1EffGain h₁ P_bar * P₁) / Real.sqrt (1 + 2 * (user1EffGain h₁ P_bar * P₁))) ≤
        user1RnConst h₁ P_bar P₁ := by
      rw [user1RnConst]
      exact le_mul_of_one_le_right (mul_nonneg hsc_nn (by positivity)) hK2
    exact h1.trans (mul_le_mul_of_nonneg_right hK1_le href1_nn)
  · have hsuf_pos : 1 ≤ n₁ - n₂ := Nat.sub_pos_of_lt hlt
    have hsuf_eq : suffixShellMeasure n₁ n₂ P₁ = shellSphereMeasure (n₁ - n₂) P₁ :=
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)
    rw [hsuf_eq, ← shellOutputDensity_def]
    have h2 := shellOutputDensity_le_rn_mul_blockAwgnRefDensity hsuf_pos hh₁ hP₁ (suffixVec hn y)
    have h2_nn : 0 ≤ shellOutputDensity (n₁ - n₂) h₁ P₁ (suffixVec hn y) :=
      shellOutputDensity_nonneg _ _ _ _
    have hm := mul_le_mul h1 h2 h2_nn (mul_nonneg (mul_nonneg hsc_nn (by positivity)) href1_nn)
    refine hm.trans_eq ?_
    rw [user1RnConst, href_eq]
    ring

end Papers.arxiv_2202_02110
