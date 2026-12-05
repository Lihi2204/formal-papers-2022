module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.McKendrickKernels

/-!
# McKendrick PDE Lyapunov Operator and 3-PI Representation (`arXiv:2212.08119v1`)

This module constructs the separable symmetric Lyapunov kernels $H_1, H_2$ for the McKendrick
population PDE with mortality rate $c = -1$, and proves the operator identity
$-(\mathcal{T}^*\mathcal{A} + \mathcal{A}^*\mathcal{T}) = \mathcal{P}_{\{0, H_1, H_2\}}$.

## Main declarations

- **Lyapunov kernels and separability**: `mckendrickH1`, `mckendrickH2`,
  `isSeparableKernel_mckendrickH1`, `isSeparableKernel_mckendrickH2`.
- **Lyapunov 3-PI identity**: `mckendrick_H_eq_threePIOp`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section VII.A: McKendrick population PDE on $[0, 1]$.
  - Section VI (`\label{thm:LPI_stability}`, Theorem 6): Lyapunov 3-PI operator equation
    $H = -(\mathcal{T}^* R \mathcal{A} + \mathcal{A}^* R \mathcal{T})$ with $R = I$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

private def mckendrickH1Fun (s θ : ℝ) : ℝ :=
  (2 * (1 - s) + 1) * (1 + mckendrickQ θ) +
    mckendrickQ s * (2 * (1 - θ + mckendrickQ θ) + 1)

private def mckendrickH2Fun (s θ : ℝ) : ℝ :=
  (1 + mckendrickQ s) * (2 * (1 - θ) + 1) +
    (2 * (1 - s + mckendrickQ s) + 1) * mckendrickQ θ

private lemma hcont_mckendrickH1Fun : Continuous (fun z : ℝ × ℝ ↦ mckendrickH1Fun z.1 z.2) := by
  unfold mckendrickH1Fun
  exact ((continuous_const.mul (continuous_const.sub continuous_fst) |>.add continuous_const).mul
      (continuous_const.add (mckendrickQ_continuous.comp continuous_snd))).add
    ((mckendrickQ_continuous.comp continuous_fst).mul
      ((continuous_const.mul
        ((continuous_const.sub continuous_snd).add
          (mckendrickQ_continuous.comp continuous_snd))).add
        continuous_const))

private lemma hcont_mckendrickH2Fun : Continuous (fun z : ℝ × ℝ ↦ mckendrickH2Fun z.1 z.2) := by
  unfold mckendrickH2Fun
  exact ((continuous_const.add (mckendrickQ_continuous.comp continuous_fst)).mul
      (continuous_const.mul (continuous_const.sub continuous_snd) |>.add continuous_const)).add
    (((continuous_const.mul
        ((continuous_const.sub continuous_fst).add
          (mckendrickQ_continuous.comp continuous_fst))).add
        continuous_const).mul
      (mckendrickQ_continuous.comp continuous_snd))

private def hLinMat (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (2 * (1 - s) + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def hOneQMat (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 + mckendrickQ s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def hQMat (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  mckendrickQ s • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def hMixMat (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (2 * (1 - s + mckendrickQ s) + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma hLinMat_cont : ContinuousOn hLinMat (Set.Icc 0 1) :=
  ((continuous_const.mul (continuous_const.sub continuous_id) |>.add continuous_const).smul
    continuous_const).continuousOn

private lemma hOneQMat_cont : ContinuousOn hOneQMat (Set.Icc 0 1) :=
  ((continuous_const.add mckendrickQ_continuous).smul continuous_const).continuousOn

private lemma hQMat_cont : ContinuousOn hQMat (Set.Icc 0 1) :=
  (mckendrickQ_continuous.smul continuous_const).continuousOn

private lemma hMixMat_cont : ContinuousOn hMixMat (Set.Icc 0 1) :=
  (((continuous_const.mul
    ((continuous_const.sub continuous_id).add mckendrickQ_continuous)).add
    continuous_const).smul continuous_const).continuousOn

private def mckendrickH1a : IntervalLinfty2 0 1 1 1 :=
  IntervalLinfty2.ofContinuousOn (fun s θ ↦ hLinMat s * hOneQMat θ)
    (continuousOn_matrix_prod hLinMat hOneQMat hLinMat_cont hOneQMat_cont)

private def mckendrickH1b : IntervalLinfty2 0 1 1 1 :=
  IntervalLinfty2.ofContinuousOn (fun s θ ↦ hQMat s * hMixMat θ)
    (continuousOn_matrix_prod hQMat hMixMat hQMat_cont hMixMat_cont)

private def mckendrickH2a : IntervalLinfty2 0 1 1 1 :=
  IntervalLinfty2.ofContinuousOn (fun s θ ↦ hOneQMat s * hLinMat θ)
    (continuousOn_matrix_prod hOneQMat hLinMat hOneQMat_cont hLinMat_cont)

private def mckendrickH2b : IntervalLinfty2 0 1 1 1 :=
  IntervalLinfty2.ofContinuousOn (fun s θ ↦ hMixMat s * hQMat θ)
    (continuousOn_matrix_prod hMixMat hQMat hMixMat_cont hQMat_cont)

/-- Lower Volterra kernel $H_1$ of the McKendrick Lyapunov operator $H = -(T^* A + A^* T)$. -/
def mckendrickH1 : IntervalLinfty2 0 1 1 1 :=
  mckendrickH1a + mckendrickH1b

/-- Upper Volterra kernel $H_2$ of the McKendrick Lyapunov operator $H = -(T^* A + A^* T)$. -/
def mckendrickH2 : IntervalLinfty2 0 1 1 1 :=
  mckendrickH2a + mckendrickH2b

/-- Separability of `mckendrickH1`. -/
theorem isSeparableKernel_mckendrickH1 : IsSeparableKernel mckendrickH1 :=
  isSeparableKernel_add
    (isSeparableKernel_prodContinuousOn hLinMat hOneQMat hLinMat_cont hOneQMat_cont)
    (isSeparableKernel_prodContinuousOn hQMat hMixMat hQMat_cont hMixMat_cont)

/-- Separability of `mckendrickH2`. -/
theorem isSeparableKernel_mckendrickH2 : IsSeparableKernel mckendrickH2 :=
  isSeparableKernel_add
    (isSeparableKernel_prodContinuousOn hOneQMat hLinMat hOneQMat_cont hLinMat_cont)
    (isSeparableKernel_prodContinuousOn hMixMat hQMat hMixMat_cont hQMat_cont)

private lemma coeFn_mckendrickH1 :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        mckendrickH1 (s, θ) =
          mckendrickH1Fun s θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  refine Measure.ae_ae_of_ae_prod
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (p := fun z : ℝ × ℝ ↦ mckendrickH1 z =
      mckendrickH1Fun z.1 z.2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ?_
  filter_upwards [Lp.coeFn_add mckendrickH1a mckendrickH1b,
    IntervalLinfty2.coeFn_ofContinuousOn (fun s θ ↦ hLinMat s * hOneQMat θ)
      (continuousOn_matrix_prod hLinMat hOneQMat hLinMat_cont hOneQMat_cont),
    IntervalLinfty2.coeFn_ofContinuousOn (fun s θ ↦ hQMat s * hMixMat θ)
      (continuousOn_matrix_prod hQMat hMixMat hQMat_cont hMixMat_cont)] with z hadd h1 h2
  change (mckendrickH1a + mckendrickH1b) z = _
  rw [hadd, Pi.add_apply]
  change (mckendrickH1a : ℝ × ℝ → _) z + (mckendrickH1b : ℝ × ℝ → _) z = _
  dsimp only [mckendrickH1a, mckendrickH1b]
  rw [h1, h2]
  apply ContinuousLinearMap.ext
  intro v; ext i; fin_cases i
  simp [hLinMat, hOneQMat, hQMat, hMixMat, mckendrickH1Fun, map_smul]
  ring

private lemma coeFn_mckendrickH2 :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        mckendrickH2 (s, θ) =
          mckendrickH2Fun s θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  refine Measure.ae_ae_of_ae_prod
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (p := fun z : ℝ × ℝ ↦ mckendrickH2 z =
      mckendrickH2Fun z.1 z.2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ?_
  filter_upwards [Lp.coeFn_add mckendrickH2a mckendrickH2b,
    IntervalLinfty2.coeFn_ofContinuousOn (fun s θ ↦ hOneQMat s * hLinMat θ)
      (continuousOn_matrix_prod hOneQMat hLinMat hOneQMat_cont hLinMat_cont),
    IntervalLinfty2.coeFn_ofContinuousOn (fun s θ ↦ hMixMat s * hQMat θ)
      (continuousOn_matrix_prod hMixMat hQMat hMixMat_cont hQMat_cont)] with z hadd h1 h2
  change (mckendrickH2a + mckendrickH2b) z = _
  rw [hadd, Pi.add_apply]
  change (mckendrickH2a : ℝ × ℝ → _) z + (mckendrickH2b : ℝ × ℝ → _) z = _
  dsimp only [mckendrickH2a, mckendrickH2b]
  rw [h1, h2]
  apply ContinuousLinearMap.ext
  intro v; ext i; fin_cases i
  simp [hLinMat, hOneQMat, hQMat, hMixMat, mckendrickH2Fun, map_smul]
  ring

private lemma integral_Ioo_indicator_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ β in Set.Ioo (0 : ℝ) 1, (Set.Ioo u 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) β = 1 - u := by
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    show Set.Ioo u 1 ∩ Set.Ioo 0 1 = Set.Ioo u 1 by
      ext β; simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, lt_trans hu.1 h1.1, h1.2⟩⟩,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hu.2.le)]

private lemma mckendrick_kernel_Gram_eval {s θ : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hne : s ≠ θ) :
    2 * (∫ β in Set.Ioo (0 : ℝ) 1, mckendrickKVal β s * mckendrickKVal β θ) +
      mckendrickKVal s θ + mckendrickKVal θ s =
      if θ < s then mckendrickH1Fun s θ else mckendrickH2Fun s θ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hgram_lt : ∀ {u v : ℝ}, u ∈ Set.Ioo 0 1 → v ∈ Set.Ioo 0 1 → u < v →
      ∫ β in Set.Ioo (0 : ℝ) 1, mckendrickKVal β v * mckendrickKVal β u =
        (1 - v) * (1 + mckendrickQ u) + mckendrickQ v * (1 - u + mckendrickQ u) := by
    intro u v hu hv huv
    have h1v : Integrable (fun β : ℝ ↦ (Set.Ioo v 1).indicator (fun _ ↦ (1 : ℝ)) β) μ :=
      integrableOn_const (hs := by simp) |>.indicator measurableSet_Ioo
    have h2u : Integrable (fun β : ℝ ↦ (Set.Ioo u 1).indicator (fun _ ↦ (1 : ℝ)) β) μ :=
      integrableOn_const (hs := by simp) |>.indicator measurableSet_Ioo
    have h3uv : Integrable (fun _ : ℝ ↦ (mckendrickQ v * mckendrickQ u : ℝ)) μ :=
      integrableOn_const (hs := by simp)
    let f1 : ℝ → ℝ := fun β ↦ (1 + mckendrickQ u) * (Set.Ioo v 1).indicator (fun _ ↦ (1 : ℝ)) β
    let f2 : ℝ → ℝ := fun β ↦ mckendrickQ v * (Set.Ioo u 1).indicator (fun _ ↦ (1 : ℝ)) β
    let f3 : ℝ → ℝ := fun _ ↦ mckendrickQ v * mckendrickQ u
    have heq : (fun β : ℝ ↦ mckendrickKVal β v * mckendrickKVal β u) =ᵐ[μ]
        fun β ↦ (f1 + f2) β + f3 β := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
      simp only [mckendrickKVal_def, f1, f2, f3, Pi.add_apply]
      have hβu : β ∈ Set.Ioo u 1 ↔ u < β := ⟨fun h ↦ h.1, fun h ↦ ⟨h, hβ.2⟩⟩
      have hβv : β ∈ Set.Ioo v 1 ↔ v < β := ⟨fun h ↦ h.1, fun h ↦ ⟨h, hβ.2⟩⟩
      by_cases hvb : v < β <;> by_cases hub : u < β
      · simp only [Set.indicator_of_mem (hβv.mpr hvb), Set.indicator_of_mem (hβu.mpr hub),
          hvb, hub, ↓reduceIte]; ring
      · exact absurd (lt_trans huv hvb) hub
      · simp only [Set.indicator_of_notMem (mt hβv.mp hvb), Set.indicator_of_mem (hβu.mpr hub),
          hvb, hub, ↓reduceIte]; ring
      · simp only [Set.indicator_of_notMem (mt hβv.mp hvb),
          Set.indicator_of_notMem (mt hβu.mp hub), hvb, hub, ↓reduceIte]; ring
    rw [integral_congr_ae heq,
      integral_add (f := f1 + f2) (g := f3) ((h1v.const_mul _).add (h2u.const_mul _)) h3uv]
    simp only [Pi.add_apply]
    rw [integral_add (f := f1) (g := f2) (h1v.const_mul _) (h2u.const_mul _)]
    dsimp only [f1, f2, f3]
    rw [integral_const_mul, integral_const_mul, integral_const]
    have h1' := integral_Ioo_indicator_one hv
    have h2' := integral_Ioo_indicator_one hu
    change (1 + mckendrickQ u) * (∫ β in Set.Ioo 0 1, _) +
        mckendrickQ v * (∫ β in Set.Ioo 0 1, _) +
        μ.real Set.univ • (mckendrickQ v * mckendrickQ u) = _
    rw [h1', h2']
    have hmeas_one : μ.real Set.univ = 1 := by simp [μ, Measure.real, Real.volume_Ioo]
    rw [hmeas_one, smul_eq_mul, one_mul]
    ring
  rcases lt_or_gt_of_ne hne with hst | hts
  · have hnot : ¬θ < s := hst.not_gt
    simp only [hnot, ↓reduceIte]
    have hg := hgram_lt hs hθ hst
    have hmul : ∫ β in Set.Ioo (0 : ℝ) 1, mckendrickKVal β s * mckendrickKVal β θ =
        ∫ β in Set.Ioo (0 : ℝ) 1, mckendrickKVal β θ * mckendrickKVal β s :=
      integral_congr_ae (Filter.Eventually.of_forall fun β ↦ mul_comm _ _)
    rw [hmul, hg]
    simp only [mckendrickKVal_def, hst, hnot, ↓reduceIte, mckendrickH2Fun]
    ring
  · simp only [hts, ↓reduceIte]
    have hnot : ¬s < θ := hts.not_gt
    rw [hgram_lt hθ hs hts]
    simp only [mckendrickKVal_def, hts, hnot, ↓reduceIte, mckendrickH1Fun]
    ring

private lemma ae_prod_mem_Ioo_fst {μ : Measure ℝ} (hμ : μ = volume.restrict (Set.Ioo (0 : ℝ) 1)) :
    ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
  subst hμ; rw [ae_iff]
  have heq : {p : ℝ × ℝ | p.1 ∉ Set.Ioo (0 : ℝ) 1} = (Set.Ioo (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by
    ext p; simp
  rw [heq, Measure.prod_prod]; simp

private lemma ae_prod_mem_Ioo_snd {μ : Measure ℝ} (hμ : μ = volume.restrict (Set.Ioo (0 : ℝ) 1)) :
    ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  subst hμ; rw [ae_iff]
  have heq : {p : ℝ × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} = Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ := by
    ext p; simp
  rw [heq, Measure.prod_prod]; simp

private lemma mckendrick_threePI_H_val (xf : IntervalL2 0 1 1) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      threePIOp 0 mckendrickH1 mckendrickH2 xf s 0 =
        ∫ θ in Set.Ioo (0 : ℝ) 1,
          (if θ < s then mckendrickH1Fun s θ else mckendrickH2Fun s θ) * xf θ 0 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hmeas_xf := aesm_coord0 xf
  rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hcont_mckendrickH1Fun.continuousOn with ⟨C1, hC1⟩
  rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hcont_mckendrickH2Fun.continuousOn with ⟨C2, hC2⟩
  filter_upwards [coeFn_threePIOp 0 mckendrickH1 mckendrickH2 xf,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ⊤ μ,
    coeFn_mckendrickH1, coeFn_mckendrickH2, ae_restrict_mem measurableSet_Ioo] with
    s hs hz h1s h2s hmem
  have h0s : ((0 : IntervalLinfty 0 1 1 1) s) (xf s) = 0 := by rw [hz]; rfl
  have hc1' : Continuous (fun θ ↦ mckendrickH1Fun s θ) :=
    hcont_mckendrickH1Fun.comp (continuous_const.prodMk continuous_id)
  have hc2' : Continuous (fun θ ↦ mckendrickH2Fun s θ) :=
    hcont_mckendrickH2Fun.comp (continuous_const.prodMk continuous_id)
  have hs1 := scalar_kernel_slice_integral (C := C1)
    (Set.Ioo_subset_Ioo le_rfl hmem.2.le) hmem.1.le
    mckendrickH1 (mckendrickH1Fun s) hc1'
    (fun θ hθ ↦ by
      simpa only [Real.norm_eq_abs] using hC1 (s, θ) ⟨Set.Ioo_subset_Icc_self hmem,
        Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo le_rfl hmem.2.le hθ)⟩)
    h1s xf
  have hs2 := scalar_kernel_slice_integral (C := C2)
    (Set.Ioo_subset_Ioo hmem.1.le le_rfl) hmem.2.le
    mckendrickH2 (mckendrickH2Fun s) hc2'
    (fun θ hθ ↦ by
      simpa only [Real.norm_eq_abs] using hC2 (s, θ) ⟨Set.Ioo_subset_Icc_self hmem,
        Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo hmem.1.le le_rfl hθ)⟩)
    h2s xf
  rw [hs, PiLp.add_apply, PiLp.add_apply, h0s, PiLp.zero_apply, zero_add, hs1.2, hs2.2]
  have hint_k : IntervalIntegrable
      (fun θ ↦ (if θ < s then mckendrickH1Fun s θ else mckendrickH2Fun s θ) * xf θ 0)
      volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ?_
    have hmeas_fn : AEStronglyMeasurable
        (fun θ ↦ (if θ < s then mckendrickH1Fun s θ else mckendrickH2Fun s θ) * xf θ 0) μ :=
      (Measurable.ite measurableSet_Iio hc1'.measurable
        hc2'.measurable).aestronglyMeasurable.mul hmeas_xf
    refine ((scalar_lp_coord0_integrable xf).norm.const_mul (max (max C1 C2) 0)).mono'
      hmeas_fn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    split_ifs
    · have hbd : |mckendrickH1Fun s θ| ≤ C1 := by
        simpa only [Real.norm_eq_abs] using
          hC1 (s, θ) ⟨Set.Ioo_subset_Icc_self hmem, Set.Ioo_subset_Icc_self hθ⟩
      exact le_trans hbd (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hbd : |mckendrickH2Fun s θ| ≤ C2 := by
        simpa only [Real.norm_eq_abs] using
          hC2 (s, θ) ⟨Set.Ioo_subset_Icc_self hmem, Set.Ioo_subset_Icc_self hθ⟩
      exact le_trans hbd (le_trans (le_max_right _ _) (le_max_left _ _))
  rw [integral_split_at_s hmem hint_k]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    simp only [hθ.2, ↓reduceIte]
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    simp only [hθ.1.not_gt, ↓reduceIte]

private lemma mckendrick_TT_inner (xf yf : IntervalL2 0 1 1) :
    inner ℝ (piTOp 0 1 mckendrickBoundaryParams yf)
        (piTOp 0 1 mckendrickBoundaryParams xf) =
      ∫ p : ℝ × ℝ, ((yf p.1 0 * xf p.2 0) *
        ∫ β in Set.Ioo (0 : ℝ) 1, mckendrickKVal β p.1 * mckendrickKVal β p.2)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp⟩
  let T := piTOp 0 1 mckendrickBoundaryParams
  rcases mckendrickKVal_bound with ⟨Cq, _hCq0, hCq⟩
  have hmeas_k : Measurable (Function.uncurry mckendrickKVal) := by
    have hfun : Function.uncurry mckendrickKVal = fun p : ℝ × ℝ ↦
        (if p.2 < p.1 then (1 : ℝ) else 0) + mckendrickQ p.2 :=
      funext fun p ↦ mckendrickKVal_def p.1 p.2
    rw [hfun]
    exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
      measurable_const).add (mckendrickQ_continuous.measurable.comp measurable_snd)
  have hmeas_yf := aesm_coord0 yf
  have hmeas_xf := aesm_coord0 xf
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ yf p.1 0 * xf p.2 0) (μ.prod μ) :=
    (scalar_lp_coord0_integrable yf).mul_prod (scalar_lp_coord0_integrable xf)
  rw [scalar_interval_inner zero_le_one]
  have hcongr1 : ∫ β in Set.Ioo (0 : ℝ) 1, (T yf β 0) * (T xf β 0) =
      ∫ β in Set.Ioo (0 : ℝ) 1,
        (∫ s in Set.Ioo (0 : ℝ) 1, mckendrickKVal β s * yf s 0) *
          (∫ θ in Set.Ioo (0 : ℝ) 1, mckendrickKVal β θ * xf θ 0) := by
    refine integral_congr_ae ?_
    filter_upwards [mckendrick_coeFn_piTOp_kVal yf,
      mckendrick_coeFn_piTOp_kVal xf] with β h1 h2
    rw [h1, h2]
  rw [hcongr1]
  have hprod_mul : ∫ β in Set.Ioo (0 : ℝ) 1,
      (∫ s in Set.Ioo (0 : ℝ) 1, mckendrickKVal β s * yf s 0) *
        (∫ θ in Set.Ioo (0 : ℝ) 1, mckendrickKVal β θ * xf θ 0) =
      ∫ β in Set.Ioo (0 : ℝ) 1, (∫ p : ℝ × ℝ,
        (mckendrickKVal β p.1 * yf p.1 0) * (mckendrickKVal β p.2 * xf p.2 0) ∂(μ.prod μ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
    exact (MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun s ↦ mckendrickKVal β s * yf s 0)
      (fun θ ↦ mckendrickKVal β θ * xf θ 0)).symm
  rw [hprod_mul]
  have hint_trip : Integrable (Function.uncurry fun β (p : ℝ × ℝ) ↦
      (mckendrickKVal β p.1 * yf p.1 0) * (mckendrickKVal β p.2 * xf p.2 0))
      (μ.prod (μ.prod μ)) := by
    have hk1 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ mckendrickKVal q.1 q.2.1) :=
      hmeas_k.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hk2 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ mckendrickKVal q.1 q.2.2) :=
      hmeas_k.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hmeas_all : AEStronglyMeasurable (Function.uncurry fun β (p : ℝ × ℝ) ↦
        (mckendrickKVal β p.1 * yf p.1 0) * (mckendrickKVal β p.2 * xf p.2 0))
        (μ.prod (μ.prod μ)) :=
      (hk1.aestronglyMeasurable.mul hmeas_yf.comp_fst.comp_snd).mul
        (hk2.aestronglyMeasurable.mul hmeas_xf.comp_snd.comp_snd)
    refine ((hint_prod.norm.const_mul (Cq * Cq)).comp_snd μ).mono' hmeas_all ?_
    have hmem_fst : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ), q.1 ∈ Set.Ioo 0 1 := by
      rw [ae_iff]; have heq : {q : ℝ × (ℝ × ℝ) | q.1 ∉ Set.Ioo 0 1} =
        (Set.Ioo (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by ext q; simp
      rw [heq, Measure.prod_prod]; simp [μ]
    have hmem_snd1 : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ), q.2.1 ∈ Set.Ioo 0 1 := by
      rw [ae_iff]; have heq : {q : ℝ × (ℝ × ℝ) | q.2.1 ∉ Set.Ioo 0 1} =
        Set.univ ×ˢ ((Set.Ioo (0 : ℝ) 1)ᶜ ×ˢ Set.univ) := by ext q; simp
      rw [heq, Measure.prod_prod, Measure.prod_prod]; simp [μ]
    have hmem_snd2 : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ), q.2.2 ∈ Set.Ioo 0 1 := by
      rw [ae_iff]; have heq : {q : ℝ × (ℝ × ℝ) | q.2.2 ∉ Set.Ioo 0 1} =
        Set.univ ×ˢ (Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ) := by ext q; simp
      rw [heq, Measure.prod_prod, Measure.prod_prod]; simp [μ]
    filter_upwards [hmem_fst, hmem_snd1, hmem_snd2] with q h1 h2 h3
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    calc
      |mckendrickKVal q.1 q.2.1| * |yf q.2.1 0| * (|mckendrickKVal q.1 q.2.2| * |xf q.2.2 0|)
          ≤ Cq * |yf q.2.1 0| * (Cq * |xf q.2.2 0|) := by
            gcongr
            · exact hCq q.1 q.2.1 h1 h2
            · exact hCq q.1 q.2.2 h1 h3
      _ = Cq * Cq * (|yf q.2.1 0| * |xf q.2.2 0|) := by ring
  rw [MeasureTheory.integral_integral_swap hint_trip]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have heq : (fun β ↦ (mckendrickKVal β p.1 * yf p.1 0) * (mckendrickKVal β p.2 * xf p.2 0)) =
      fun β ↦ (yf p.1 0 * xf p.2 0) * (mckendrickKVal β p.1 * mckendrickKVal β p.2) := by
    funext β; ring
  dsimp only
  rw [heq, integral_const_mul]

/-- Characterization of the McKendrick Lyapunov operator
$H = -(\mathcal{T}^* \mathcal{A} + \mathcal{A}^* \mathcal{T})$ as the 3-PI operator
$\mathcal{P}_{\{0, H_1, H_2\}}$. -/
theorem mckendrick_H_eq_threePIOp :
    -((piTOp 0 1 mckendrickBoundaryParams).adjoint.comp
        ((ContinuousLinearMap.id ℝ _).comp
          (piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams (-1)))) +
      (piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams (-1))).adjoint.comp
        ((ContinuousLinearMap.id ℝ _).comp (piTOp 0 1 mckendrickBoundaryParams))) =
      threePIOp 0 mckendrickH1 mckendrickH2 := by
  let T := piTOp 0 1 mckendrickBoundaryParams
  let A := piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams (-1))
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp⟩
  apply ContinuousLinearMap.ext; intro xf
  apply ext_inner_left ℝ; intro yf
  have hA_eq : A = -T - ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext; intro v; exact mckendrick_piAOp_eq_neg_piTOp_sub_id v
  have hLHS : inner ℝ yf
      (-(T.adjoint.comp ((ContinuousLinearMap.id ℝ _).comp A) +
          A.adjoint.comp ((ContinuousLinearMap.id ℝ _).comp T)) xf) =
      2 * inner ℝ (T yf) (T xf) + inner ℝ yf (T xf) + inner ℝ (T yf) xf := by
    change inner ℝ yf (-(T.adjoint (A xf) + A.adjoint (T xf))) = _
    rw [inner_neg_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hA_eq]
    change -(inner ℝ (T yf) (-T xf - xf) + inner ℝ (-T yf - yf) (T xf)) = _
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right]
    ring
  rcases mckendrickKVal_bound with ⟨Cq, hCq0, hCq⟩
  have hmeas_k : Measurable (Function.uncurry mckendrickKVal) := by
    have hfun : Function.uncurry mckendrickKVal = fun p : ℝ × ℝ ↦
        (if p.2 < p.1 then (1 : ℝ) else 0) + mckendrickQ p.2 :=
      funext fun p ↦ mckendrickKVal_def p.1 p.2
    rw [hfun]
    exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
      measurable_const).add (mckendrickQ_continuous.measurable.comp measurable_snd)
  have hmeas_yf := aesm_coord0 yf
  have hmeas_xf := aesm_coord0 xf
  have hmeas_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ yf p.1 0 * xf p.2 0) (μ.prod μ) :=
    hmeas_yf.comp_fst.mul hmeas_xf.comp_snd
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ yf p.1 0 * xf p.2 0) (μ.prod μ) :=
    (scalar_lp_coord0_integrable yf).mul_prod (scalar_lp_coord0_integrable xf)
  have hmem_p1 := ae_prod_mem_Ioo_fst (μ := μ) rfl
  have hmem_p2 := ae_prod_mem_Ioo_snd (μ := μ) rfl
  have hint_k1 : Integrable (fun p : ℝ × ℝ ↦ (yf p.1 0 * xf p.2 0) * mckendrickKVal p.1 p.2)
      (μ.prod μ) := by
    refine (hint_prod.norm.const_mul Cq).mono' (hmeas_prod.mul hmeas_k.aestronglyMeasurable) ?_
    filter_upwards [hmem_p1, hmem_p2] with p h1 h2
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Cq]
    exact mul_le_mul_of_nonneg_left (hCq p.1 p.2 h1 h2) (abs_nonneg _)
  have hint_k2 : Integrable (fun p : ℝ × ℝ ↦ (yf p.1 0 * xf p.2 0) * mckendrickKVal p.2 p.1)
      (μ.prod μ) := by
    refine (hint_prod.norm.const_mul Cq).mono'
      (hmeas_prod.mul (hmeas_k.comp measurable_swap).aestronglyMeasurable) ?_
    filter_upwards [hmem_p1, hmem_p2] with p h1 h2
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Cq]
    exact mul_le_mul_of_nonneg_left (hCq p.2 p.1 h2 h1) (abs_nonneg _)
  have hint_gram : Integrable (fun p : ℝ × ℝ ↦
      (yf p.1 0 * xf p.2 0) *
        ∫ β in Set.Ioo (0 : ℝ) 1, mckendrickKVal β p.1 * mckendrickKVal β p.2) (μ.prod μ) := by
    have hm3 : Measurable (fun z : (ℝ × ℝ) × ℝ ↦
        mckendrickKVal z.2 z.1.1 * mckendrickKVal z.2 z.1.2) :=
      (hmeas_k.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        (hmeas_k.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    refine (hint_prod.norm.const_mul (Cq * Cq)).mono'
      (hmeas_prod.mul hm3.aestronglyMeasurable.integral_prod_right') ?_
    filter_upwards [hmem_p1, hmem_p2] with p h1 h2
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (Cq * Cq)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hbd : |∫ β in Set.Ioo (0 : ℝ) 1, mckendrickKVal β p.1 * mckendrickKVal β p.2| ≤
        ∫ _β in Set.Ioo (0 : ℝ) 1, Cq * Cq := by
      refine le_trans abs_integral_le_integral_abs (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrableOn_const (hs := by simp)) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
      rw [abs_mul]
      exact mul_le_mul (hCq β p.1 hβ h1) (hCq β p.2 hβ h2) (abs_nonneg _) hCq0
    have hconst : ∫ _β in Set.Ioo (0 : ℝ) 1, Cq * Cq = Cq * Cq := by
      rw [integral_const]
      have hm1 : μ.real Set.univ = 1 := by simp [μ, Measure.real, Real.volume_Ioo]
      change μ.real Set.univ • (Cq * Cq) = Cq * Cq
      rw [hm1, smul_eq_mul, one_mul]
    exact le_trans hbd hconst.le
  have hTT := mckendrick_TT_inner xf yf
  have hyT : inner ℝ yf (T xf) =
      ∫ p : ℝ × ℝ, (yf p.1 0 * xf p.2 0) * mckendrickKVal p.1 p.2 ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ hint_k1, scalar_interval_inner zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [mckendrick_coeFn_piTOp_kVal xf] with s hs
    rw [hs]
    have heq : (fun θ ↦ (yf s 0 * xf θ 0) * mckendrickKVal s θ) =
        fun θ ↦ yf s 0 * (mckendrickKVal s θ * xf θ 0) := by funext θ; ring
    rw [heq, integral_const_mul]
  have hTy : inner ℝ (T yf) xf =
      ∫ p : ℝ × ℝ, (yf p.1 0 * xf p.2 0) * mckendrickKVal p.2 p.1 ∂(μ.prod μ) := by
    rw [real_inner_comm, MeasureTheory.integral_prod_symm _ hint_k2,
      scalar_interval_inner zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [mckendrick_coeFn_piTOp_kVal yf] with θ hθ
    rw [hθ]
    have heq : (fun s ↦ (yf s 0 * xf θ 0) * mckendrickKVal θ s) =
        fun s ↦ xf θ 0 * (mckendrickKVal θ s * yf s 0) := by funext s; ring
    rw [heq, integral_const_mul]
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ≠ p.2 :=
    ae_iff.mpr (by simpa [ne_eq, not_not] using ae_prod_diag_null μ)
  have hint_rhs : Integrable (fun p : ℝ × ℝ ↦
      (yf p.1 0 * xf p.2 0) *
        (if p.2 < p.1 then mckendrickH1Fun p.1 p.2 else mckendrickH2Fun p.1 p.2)) (μ.prod μ) := by
    refine ((hint_gram.const_mul 2).add hint_k1 |>.add hint_k2).congr ?_
    filter_upwards [hmem_p1, hmem_p2, hdiag] with p h1 h2 hne
    simp only [Pi.add_apply]
    rw [← mckendrick_kernel_Gram_eval h1 h2 hne]
    ring
  have hRHS : inner ℝ yf (threePIOp 0 mckendrickH1 mckendrickH2 xf) =
      ∫ p : ℝ × ℝ, (yf p.1 0 * xf p.2 0) *
        (if p.2 < p.1 then mckendrickH1Fun p.1 p.2 else mckendrickH2Fun p.1 p.2) ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ hint_rhs, scalar_interval_inner zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [mckendrick_threePI_H_val xf] with s hs
    rw [hs]
    have heq : (fun θ ↦ (yf s 0 * xf θ 0) *
          (if θ < s then mckendrickH1Fun s θ else mckendrickH2Fun s θ)) =
        fun θ ↦ yf s 0 *
          ((if θ < s then mckendrickH1Fun s θ else mckendrickH2Fun s θ) * xf θ 0) := by
      funext θ; ring
    rw [heq, integral_const_mul]
  change inner ℝ yf
      (-(T.adjoint.comp ((ContinuousLinearMap.id ℝ _).comp A) +
          A.adjoint.comp ((ContinuousLinearMap.id ℝ _).comp T)) xf) = _
  have hadd12 : Integrable (fun p : ℝ × ℝ ↦
      2 * ((yf p.1 0 * xf p.2 0) *
        ∫ β in Set.Ioo (0 : ℝ) 1, mckendrickKVal β p.1 * mckendrickKVal β p.2) +
      (yf p.1 0 * xf p.2 0) * mckendrickKVal p.1 p.2) (μ.prod μ) :=
    (hint_gram.const_mul 2).add hint_k1
  rw [hLHS, hTT, hyT, hTy, hRHS, ← integral_const_mul,
    ← integral_add (hint_gram.const_mul 2) hint_k1]
  rw [← integral_add hadd12 hint_k2]
  refine integral_congr_ae ?_
  filter_upwards [hmem_p1, hmem_p2, hdiag] with p h1 h2 hne
  rw [← mckendrick_kernel_Gram_eval h1 h2 hne]
  ring

end Papers.arxiv_2212_08119
