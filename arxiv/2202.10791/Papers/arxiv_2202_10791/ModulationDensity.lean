module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.ModulationSpaces

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Monomial

/-!
# Special Windows $\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n)$ and Density in $M^1(\mathbb{Z}^n)$

This module formalizes the synthesis operator $V_g^*$ and the space of special windows
$\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n)$ from Section 3 of `arXiv:2202.10791`, proving
$\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n) \subseteq \mathcal{S}(\mathbb{Z}^n)$ and density of
$\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n)$ in $M^1(\mathbb{Z}^n)$.

## Main declarations

* `Papers.arxiv_2202_10791.stftAdjoint`: the STFT synthesis operator $V_g^*$.
* `Papers.arxiv_2202_10791.SchwartzCompactCoeff`: the subspace
  $\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n) \subseteq \ell^2(\mathbb{Z}^n)$.
* `Papers.arxiv_2202_10791.schwartzCompactCoeff_subset_schwartz`:
  $\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n) \subseteq \mathcal{S}(\mathbb{Z}^n)$.
* `Papers.arxiv_2202_10791.schwartzCompactCoeff_dense_M1`: norm-density of
  $\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n)$ in $M^1(\mathbb{Z}^n)$.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 3 (`main.tex:227-232`): $\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n)$ definition, inclusion
    in $\mathcal{S}(\mathbb{Z}^n)$, and density in $M^1(\mathbb{Z}^n)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-- The formal STFT adjoint / synthesis operator
$(V_g^* F)(k) = \sum_{m \in \mathbb{Z}^n} \int_{\mathbb{T}^n} F(m, w) (M_w T_m g)(k)\,dw$. -/
def stftAdjoint {n : ℕ} (g : SchwartzSeq n) (F : Lat n × Torus n → ℂ) (k : Lat n) : ℂ :=
  ∑' m : Lat n, ∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k

theorem stftAdjoint_def {n : ℕ} (g : SchwartzSeq n) (F : Lat n × Torus n → ℂ) (k : Lat n) :
    stftAdjoint g F k =
      ∑' m : Lat n, ∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k := by
  rw [stftAdjoint]

/-- The subspace $\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n)$ (`main.tex:228-231`) of functions in
$\ell^2(\mathbb{Z}^n)$ represented as $V_g^* F$ with
$F \in L^\infty(\mathbb{Z}^n \times \mathbb{T}^n)$ compactly supported. -/
def SchwartzCompactCoeff (n : ℕ) (g : SchwartzSeq n) : Set (ell2 n) :=
  { f : ell2 n | ∃ F : Lat n × Torus n → ℂ, Measurable F ∧ MemLp F ∞ (phaseMeas n) ∧
    HasCompactSupport F ∧ ∀ k : Lat n, f k = stftAdjoint g F k }

private lemma one_add_l1NormReal_sub_le' {n : ℕ} (k m : Lat n) :
    1 + l1NormReal k ≤ (1 + l1NormReal m) * (1 + l1NormReal (k - m)) := by
  have hm := l1NormReal_nonneg m
  have hkm := l1NormReal_nonneg (k - m)
  have hadd : l1NormReal k ≤ l1NormReal m + l1NormReal (k - m) := by
    have : k = m + (k - m) := by abel
    conv_lhs => rw [this]
    exact l1NormReal_add_le m (k - m)
  nlinarith

private lemma finite_fst_support_of_hasCompactSupport {n : ℕ} {F : Lat n × Torus n → ℂ}
    (hF : HasCompactSupport F) : {m : Lat n | ∃ w : Torus n, F (m, w) ≠ 0}.Finite := by
  have hcomp : IsCompact (Prod.fst '' tsupport F) := hF.isCompact.image continuous_fst
  have hfin : (Prod.fst '' tsupport F).Finite := hcomp.finite_of_discrete
  refine hfin.subset fun m ⟨w, hw⟩ ↦ ?_
  exact ⟨(m, w), subset_tsupport F hw, rfl⟩

private lemma ae_slice_norm_le_essSup {n : ℕ} {F : Lat n × Torus n → ℂ} (hF : Measurable F)
    (hmem : MemLp F ∞ (phaseMeas n)) (m : Lat n) :
    ∀ᵐ w : Torus n ∂volume, ‖F (m, w)‖ ≤ (eLpNorm F ∞ (phaseMeas n)).toReal := by
  let B : ℝ := (eLpNorm F ∞ (phaseMeas n)).toReal
  let A : Set (Lat n × Torus n) := {z | ¬ ‖F z‖ ≤ B}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.compl (measurableSet_le hF.norm measurable_const)
  have hae : ∀ᵐ z ∂phaseMeas n, ‖F z‖ ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := phaseMeas n)] with z hz
    have heq : eLpNormEssSup F (phaseMeas n) = ENNReal.ofReal B := by
      rw [← eLpNorm_exponent_top hF.aestronglyMeasurable,
        ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
    rw [heq, ← ofReal_norm] at hz
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hz
  have hzero : phaseMeas n A = 0 := measure_mono_null (fun z hz ↦ hz) hae
  have hlin : (∫⁻ z, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂phaseMeas n) = 0 := by
    rw [lintegral_indicator hA_meas]
    simp [hzero]
  rw [lintegral_phaseMeas (Measurable.indicator measurable_const hA_meas)] at hlin
  have hm0 : (∫⁻ w : Torus n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (m, w)) = 0 :=
    (tsum_eq_zero_iff.mp hlin) m
  have hslice_meas : MeasurableSet {w : Torus n | (m, w) ∈ A} :=
    hA_meas.preimage (measurable_const.prodMk measurable_id)
  have hvol0 : volume {w : Torus n | (m, w) ∈ A} = 0 := by
    rw [← setLIntegral_one, ← lintegral_indicator hslice_meas]
    convert hm0 using 1
    refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : (m, w) ∈ A <;> simp [Set.indicator, hw]
  exact ae_iff.mpr hvol0

theorem schwartzCompactCoeff_subset_schwartz {n : ℕ} (g : SchwartzSeq n) {f : ell2 n}
    (hf : f ∈ SchwartzCompactCoeff n g) : ∃ φ : SchwartzSeq n, (⇑φ : Lat n → ℂ) = ⇑f := by
  obtain ⟨F, hmeas, hmem, hcomp, hrep⟩ := hf
  have hfin : {m : Lat n | ∃ w : Torus n, F (m, w) ≠ 0}.Finite :=
    finite_fst_support_of_hasCompactSupport hcomp
  let s : Finset (Lat n) := hfin.toFinset
  let B : ℝ := (eLpNorm F ∞ (phaseMeas n)).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨⟨⇑f, fun j ↦ ?_⟩, rfl⟩
  obtain ⟨C, hC⟩ := g.decay j
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hpos : 0 ≤ (1 + l1NormReal (0 : Lat n)) ^ j * ‖g 0‖ := by
      have : 0 ≤ 1 + l1NormReal (0 : Lat n) := by simp
      positivity
    exact hpos.trans h0
  refine ⟨∑ m ∈ s, B * C * (1 + l1NormReal m) ^ j, fun k ↦ ?_⟩
  have hsum_k : f k = ∑ m ∈ s, ∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k := by
    rw [hrep k, stftAdjoint_def]
    refine tsum_eq_sum fun m hm ↦ ?_
    have hzero : ∀ w : Torus n, F (m, w) = 0 := by
      intro w
      by_contra hne
      exact hm (hfin.mem_toFinset.mpr ⟨w, hne⟩)
    simp [hzero]
  rw [hsum_k]
  have htri : ‖∑ m ∈ s, ∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k‖ ≤
      ∑ m ∈ s, ‖∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k‖ := norm_sum_le _ _
  have hterm : ∀ m ∈ s, (1 + l1NormReal k) ^ j *
      ‖∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k‖ ≤
      B * C * (1 + l1NormReal m) ^ j := by
    intro m _
    have hint_norm : Integrable (fun w : Torus n ↦ ‖F (m, w)‖ * ‖g (k - m)‖) volume := by
      refine Integrable.of_bound
        ((hmeas.comp (measurable_const.prodMk measurable_id)).norm.mul_const
          _).aestronglyMeasurable (B * ‖g (k - m)‖) ?_
      filter_upwards [ae_slice_norm_le_essSup hmeas hmem m] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    have hint_eq : ‖∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k‖ ≤
        B * ‖g (k - m)‖ := by
      calc ‖∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k‖
          ≤ ∫ w : Torus n, ‖F (m, w) * modFun w (transFun m (⇑g)) k‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _w : Torus n, B * ‖g (k - m)‖ := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · refine hint_norm.congr (Eventually.of_forall fun w ↦ ?_)
              dsimp only
              rw [norm_mul, modFun_apply, transFun_apply, norm_mul,
                UnitAddTorus.norm_mFourier_apply, one_mul]
            · filter_upwards [ae_slice_norm_le_essSup hmeas hmem m] with w hw
              rw [norm_mul, modFun_apply, transFun_apply, norm_mul,
                UnitAddTorus.norm_mFourier_apply, one_mul]
              exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ = B * ‖g (k - m)‖ := by simp
    have hpow : (1 + l1NormReal k) ^ j ≤
        (1 + l1NormReal m) ^ j * (1 + l1NormReal (k - m)) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [l1NormReal_nonneg k])
        (one_add_l1NormReal_sub_le' k m) j
    have hk0 : 0 ≤ (1 + l1NormReal k) ^ j := by
      have := l1NormReal_nonneg k; positivity
    calc (1 + l1NormReal k) ^ j * ‖∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k‖
        ≤ (1 + l1NormReal k) ^ j * (B * ‖g (k - m)‖) :=
          mul_le_mul_of_nonneg_left hint_eq hk0
      _ ≤ ((1 + l1NormReal m) ^ j * (1 + l1NormReal (k - m)) ^ j) * (B * ‖g (k - m)‖) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg hB (norm_nonneg _))
      _ = B * ((1 + l1NormReal (k - m)) ^ j * ‖g (k - m)‖) * (1 + l1NormReal m) ^ j := by ring
      _ ≤ B * C * (1 + l1NormReal m) ^ j := by
          have hm0 : 0 ≤ (1 + l1NormReal m) ^ j := by
            have := l1NormReal_nonneg m; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC (k - m)) hB) hm0
  have hk0 : 0 ≤ (1 + l1NormReal k) ^ j := by
    have := l1NormReal_nonneg k; positivity
  calc (1 + l1NormReal k) ^ j * ‖∑ m ∈ s, ∫ w, F (m, w) * modFun w (transFun m (⇑g)) k‖
      ≤ (1 + l1NormReal k) ^ j *
          ∑ m ∈ s, ‖∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k‖ :=
        mul_le_mul_of_nonneg_left htri hk0
    _ = ∑ m ∈ s, (1 + l1NormReal k) ^ j *
          ‖∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ m ∈ s, B * C * (1 + l1NormReal m) ^ j := Finset.sum_le_sum hterm

private lemma summable_finset_sum_of_forall {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) : Summable fun a : α ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

theorem schwartzCompactCoeff_dense_M1 {n : ℕ} {g : SchwartzSeq n} (hg : g ≠ 0) :
    ∀ (T : ModSpace n 1) (ε : ℝ), 0 < ε →
      ∃ f ∈ SchwartzCompactCoeff n g, ∃ f₁ : ellP n 1, (⇑f₁ : Lat n → ℂ) = ⇑f ∧
        ‖T - (ModSpace.toEllP n 1).symm f₁‖ < ε := by
  intro T ε hε
  let g₂ : ell2 n := SchwartzSeq.toEllP n (p := 2) g
  have hg₂_coe : (⇑g₂ : Lat n → ℂ) = ⇑g := funext fun k ↦ by simp [g₂]
  have hg₂_ne : g₂ ≠ 0 := by
    intro h
    apply hg
    ext k
    have := congrArg (fun x : ell2 n ↦ x k) h
    simpa [g₂] using this
  have hinner_ne : ⟪g₂, g₂⟫_ℂ ≠ 0 := by
    rw [inner_self_ne_zero]
    exact hg₂_ne
  let f₀ : ellP n 1 := ModSpace.toEllP n 1 T
  let f₂ : ell2 n := ⟨fun k ↦ f₀ k, (lp.memℓp f₀).of_exponent_ge (by norm_num)⟩
  have hf₂_coe : (⇑f₂ : Lat n → ℂ) = ⇑f₀ := rfl
  have hstft_eq_dual : stftFun (⇑g) (⇑f₂) = stftDual g T.toDual := by
    ext z
    have hinv := (ModSpace.toEllP n 1).symm_apply_apply T
    have hd : T.toDual = SchwartzDual.ofEllP f₀ :=
      (congrArg ModSpace.toDual hinv).symm.trans (ModSpace.toEllP_symm_toDual f₀)
    rw [hd, stftDual_ofEllP]
  have hmem_L1 : MemLp (stftFun (⇑g) (⇑f₂)) 1 (phaseMeas n) := by
    rw [hstft_eq_dual]
    exact (modSpaceMem_def g 1 T.toDual).mp
      ((modSpaceMem_iff_stdWindow hg (le_refl 1) T.toDual).mpr T.memLp')
  have hsum_L1 : Summable fun m : Lat n ↦ ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖ := by
    have hint : Integrable (stftFun (⇑g) (⇑f₂)) (phaseMeas n) :=
      memLp_one_iff_integrable.mp hmem_L1
    have hint' : Integrable (stftFun (⇑g) (⇑f₂)) (Measure.count.prod volume) := by
      rwa [← phaseMeas_def]
    have hsum := integrable_count_iff.mp hint'.integral_norm_prod_left
    simpa only [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] using hsum
  let Cg : ℝ := (∑' u : Lat n, ‖g u‖) / ‖⟪g₂, g₂⟫_ℂ‖
  have hCg0 : 0 ≤ Cg := by positivity
  let δ : ℝ := ε / (Cg + 1)
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ s : Finset (Lat n) in atTop,
      (∑' m : Lat n, if m ∈ s then 0 else ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) < δ := by
    have hsum_t : Tendsto (fun s : Finset (Lat n) ↦
        (∑' m : Lat n, ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) -
          ∑ m ∈ s, ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) atTop (𝓝 0) := by
      have hlim := (tendsto_const_nhds (x :=
        ∑' m : Lat n, ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖)).sub hsum_L1.hasSum
      simpa using hlim
    have hlt := hsum_t.eventually (gt_mem_nhds hδ)
    filter_upwards [hlt] with s hs
    have heq_tail : (∑' m : Lat n, if m ∈ s then 0 else
          ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) =
        (∑' m : Lat n, ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) -
          ∑ m ∈ s, ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖ := by
      have hs1 : Summable fun m : Lat n ↦
          if m ∈ s then ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖ else 0 :=
        summable_of_ne_finset_zero (s := s) fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm
      have hs2 : Summable fun m : Lat n ↦
          if m ∈ s then 0 else ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖ := by
        refine hsum_L1.of_norm_bounded fun m ↦ ?_
        split_ifs
        · rw [norm_zero]; exact integral_nonneg fun _ ↦ norm_nonneg _
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hadd := hs1.tsum_add hs2
      have hsum_f : (∑' m : Lat n,
            ((if m ∈ s then ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖ else 0) +
            (if m ∈ s then 0 else ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖))) =
          ∑' m : Lat n, ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖ := by
        refine tsum_congr fun m ↦ ?_; split_ifs <;> simp
      have hfin_ite : (∑' m : Lat n,
            if m ∈ s then ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖ else 0) =
          ∑ m ∈ s, ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖ := by
        rw [tsum_eq_sum (s := s) fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun h ↦ absurd hm h
      rw [hsum_f, hfin_ite] at hadd
      linarith
    rwa [heq_tail]
  obtain ⟨s, hs⟩ := hev.exists
  let F : Lat n × Torus n → ℂ := fun z ↦
    if z.1 ∈ s then (⟪g₂, g₂⟫_ℂ)⁻¹ * stftFun (⇑g) (⇑f₂) z else 0
  have hstft_cont : Continuous (stftFun (⇑g) (⇑f₂)) := by
    rw [hstft_eq_dual]
    exact stftDual_continuous g T.toDual
  have hF_meas : Measurable F :=
    Measurable.ite
      (MeasurableSet.preimage (MeasurableSet.of_discrete (s := (s : Set (Lat n)))) measurable_fst)
      (measurable_const.mul hstft_cont.measurable) measurable_zero
  have hF_comp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      (s.finite_toSet.isCompact.prod isCompact_univ) fun ⟨m, w⟩ hm ↦ ?_
    simp only [Function.mem_support, ne_eq, Set.mem_prod, Finset.mem_coe, Set.mem_univ,
      and_true, F] at hm ⊢
    by_contra hms
    simp [hms] at hm
  have hF_mem : MemLp F ∞ (phaseMeas n) := by
    refine memLp_top_of_bound hF_meas.aestronglyMeasurable
      (‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ * (‖f₂‖ * ‖g₂‖)) (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
    dsimp only [F]
    split_ifs
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← hg₂_coe, stftFun_ell2_eq_inner]
      calc ‖⟪modOp w (transOp m g₂), f₂⟫_ℂ‖
          ≤ ‖modOp w (transOp m g₂)‖ * ‖f₂‖ := norm_inner_le_norm _ _
        _ = ‖f₂‖ * ‖g₂‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
            mul_comm]
    · rw [norm_zero]; positivity
  let f_s_fun : Lat n → ℂ := stftAdjoint g F
  have hf_schwartz_pre : ∀ k : Lat n, f_s_fun k =
      (⟪g₂, g₂⟫_ℂ)⁻¹ * ∑ m ∈ s, ∫ w : Torus n,
        stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k := by
    intro k
    dsimp only [f_s_fun]
    rw [stftAdjoint_def]
    have hts : (∑' m : Lat n, ∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k) =
        ∑ m ∈ s, ∫ w : Torus n, F (m, w) * modFun w (transFun m (⇑g)) k :=
      tsum_eq_sum fun m hm ↦ by simp [F, hm]
    rw [hts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hF_m : (fun w : Torus n ↦ F (m, w) * modFun w (transFun m (⇑g)) k) =
        fun w : Torus n ↦ (⟪g₂, g₂⟫_ℂ)⁻¹ *
          (stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k) := by
      funext w; simp [F, hm, mul_assoc]
    rw [hF_m, integral_const_mul]
  have hf_s_mem2 : Memℓp f_s_fun 2 := by
    have h1 : Memℓp f_s_fun 1 := by
      rw [memℓp_gen_iff (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one]
      have hdom : ∀ m ∈ s, Summable fun k : Lat n ↦
          ‖∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖ := by
        intro m _
        let M : ℝ := ‖f₂‖ * ‖g₂‖
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          ((g.summable_norm.comp_injective (Equiv.subRight m).injective).mul_left M)
        calc ‖∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖
            ≤ ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _w : Torus n, M * ‖g (k - m)‖ := by
              refine integral_mono ?_ (integrable_const _) fun w ↦ ?_
              · have heq_w : (fun w : Torus n ↦
                    ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖) =
                    fun w ↦ ‖stftFun (⇑g) (⇑f₂) (m, w)‖ * ‖g (k - m)‖ := by
                  funext w
                  rw [norm_mul, modFun_apply, transFun_apply, norm_mul,
                    UnitAddTorus.norm_mFourier_apply, one_mul]
                rw [heq_w]
                exact Continuous.integrable_of_hasCompactSupport
                  (((hstft_cont.comp (continuous_const.prodMk continuous_id)).norm).mul_const _)
                  (HasCompactSupport.of_support_subset_isCompact isCompact_univ fun _ _ ↦ trivial)
              · rw [norm_mul, modFun_apply, transFun_apply, norm_mul,
                  UnitAddTorus.norm_mFourier_apply, one_mul]
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                rw [← hg₂_coe, stftFun_ell2_eq_inner]
                calc ‖⟪modOp w (transOp m g₂), f₂⟫_ℂ‖
                    ≤ ‖modOp w (transOp m g₂)‖ * ‖f₂‖ := norm_inner_le_norm _ _
                  _ = ‖f₂‖ * ‖g₂‖ := by rw [LinearIsometryEquiv.norm_map,
                      LinearIsometryEquiv.norm_map, mul_comm]
          _ = M * ‖g (k - m)‖ := by simp
      have hsum_all := summable_finset_sum_of_forall s
        (fun m k ↦ ‖∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖)
        hdom
      refine (hsum_all.mul_left ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ ?_
      rw [hf_schwartz_pre k, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    exact h1.of_exponent_ge (by norm_num)
  let f_s : ell2 n := ⟨f_s_fun, hf_s_mem2⟩
  have hf_s_in : f_s ∈ SchwartzCompactCoeff n g := ⟨F, hF_meas, hF_mem, hF_comp, fun _ ↦ rfl⟩
  obtain ⟨φ, hφ⟩ := schwartzCompactCoeff_subset_schwartz g hf_s_in
  let f₁ : ellP n 1 := SchwartzSeq.toEllP n (p := 1) φ
  refine ⟨f_s, hf_s_in, f₁, funext fun k ↦ by simp [f₁, hφ], ?_⟩
  have hnorm_diff : ‖T - (ModSpace.toEllP n 1).symm f₁‖ = ‖f₀ - f₁‖ := by
    rw [← (ModSpace.toEllP n 1).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
  rw [hnorm_diff]
  have hinv_k : ∀ k : Lat n, f₀ k = (⟪g₂, g₂⟫_ℂ)⁻¹ * ∑' m : Lat n,
      ∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k := fun k ↦ by
    have hinv := (prop2_1_inversion g₂ g₂ f₂ hinner_ne k).symm
    rw [hf₂_coe] at hinv
    rw [hinv]
    congr 1
    refine tsum_congr fun m ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [← hg₂_coe, ← hf₂_coe, modOp_apply, transOp_apply, modFun_apply, transFun_apply]
  have hnorm_mod : ∀ (m k : Lat n) (w : Torus n),
      ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖ =
        ‖stftFun (⇑g) (⇑f₂) (m, w)‖ * ‖g (k - m)‖ := fun m k w ↦ by
    rw [norm_mul, modFun_apply, transFun_apply, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]
  let a : Lat n → ℝ := fun m ↦ if m ∈ s then 0 else ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖
  have hterm_diff : ∀ k : Lat n, ‖(f₀ - f₁) k‖ ≤ ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ *
      ∑' m : Lat n, a m * ‖g (k - m)‖ := by
    intro k
    have hsub : (f₀ - f₁) k = (⟪g₂, g₂⟫_ℂ)⁻¹ *
        ∑' m : Lat n, (if m ∈ s then 0 else
          ∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k) := by
      rw [lp.coeFn_sub, Pi.sub_apply, show f₁ k = f_s_fun k from by
        have := congrFun hφ k; simpa [f₁] using this]
      rw [hinv_k k, hf_schwartz_pre k, ← mul_sub]
      congr 1
      have hsum_m : Summable fun m : Lat n ↦
          ∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (hsum_L1.mul_right (schwartzSeminorm n 0 g))
        calc ‖∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖
            ≤ ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖ :=
              norm_integral_le_integral_norm _
          _ = (∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) * ‖g (k - m)‖ := by
              have hfun : (fun w : Torus n ↦
                  ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖) =
                  fun w ↦ ‖stftFun (⇑g) (⇑f₂) (m, w)‖ * ‖g (k - m)‖ :=
                funext fun w ↦ hnorm_mod m k w
              rw [hfun]
              exact integral_mul_const _ _
          _ ≤ (∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) * schwartzSeminorm n 0 g := by
              refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
              simpa using le_schwartzSeminorm 0 g (k - m)
      have hs_fin : Summable fun m : Lat n ↦
          if m ∈ s then ∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k
          else 0 :=
        summable_of_ne_finset_zero (s := s) fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm
      have hfin_eq : (∑' m : Lat n, if m ∈ s then
            ∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k else 0) =
          ∑ m ∈ s, ∫ w : Torus n,
            stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k := by
        rw [tsum_eq_sum (s := s) fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun h ↦ absurd hm h
      have hsplit := hsum_m.tsum_sub hs_fin
      rw [← hfin_eq, ← hsplit]
      refine tsum_congr fun m ↦ ?_; split_ifs <;> simp
    rw [hsub, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hsum_norm : Summable fun m : Lat n ↦ a m * ‖g (k - m)‖ := by
      refine (hsum_L1.mul_right (schwartzSeminorm n 0 g)).of_nonneg_of_le
        (fun m ↦ by dsimp [a]; split_ifs <;> positivity) fun m ↦ ?_
      dsimp [a]
      split_ifs
      · rw [zero_mul]; positivity
      · refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
        simpa using le_schwartzSeminorm 0 g (k - m)
    have hdom_norm : Summable fun m : Lat n ↦
        ‖if m ∈ s then (0 : ℂ) else
          ∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖ := by
      refine hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      dsimp [a]
      split_ifs
      · simp
      · calc ‖∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖
            ≤ ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖ :=
              norm_integral_le_integral_norm _
          _ = (∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) * ‖g (k - m)‖ := by
              have hfun : (fun w : Torus n ↦
                  ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖) =
                  fun w ↦ ‖stftFun (⇑g) (⇑f₂) (m, w)‖ * ‖g (k - m)‖ :=
                funext fun w ↦ hnorm_mod m k w
              rw [hfun]
              exact integral_mul_const _ _
    calc ‖∑' m : Lat n, if m ∈ s then (0 : ℂ) else
            ∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖
        ≤ ∑' m : Lat n, ‖if m ∈ s then (0 : ℂ) else
            ∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖ :=
          norm_tsum_le_tsum_norm hdom_norm
      _ ≤ ∑' m : Lat n, a m * ‖g (k - m)‖ := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_) hdom_norm hsum_norm
          dsimp [a]
          split_ifs
          · simp
          · calc ‖∫ w : Torus n, stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖
                ≤ ∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖ :=
                  norm_integral_le_integral_norm _
              _ = (∫ w : Torus n, ‖stftFun (⇑g) (⇑f₂) (m, w)‖) * ‖g (k - m)‖ := by
                  have hfun : (fun w : Torus n ↦
                      ‖stftFun (⇑g) (⇑f₂) (m, w) * modFun w (transFun m (⇑g)) k‖) =
                      fun w ↦ ‖stftFun (⇑g) (⇑f₂) (m, w)‖ * ‖g (k - m)‖ :=
                    funext fun w ↦ hnorm_mod m k w
                  rw [hfun]
                  exact integral_mul_const _ _
  have h1_sum : Summable fun k : Lat n ↦ ‖(f₀ - f₁) k‖ := by
    simpa [one_div] using (lp.memℓp (f₀ - f₁)).summable (by norm_num)
  have h1norm : ENNReal.ofReal ‖f₀ - f₁‖ = ∑' k : Lat n, ‖(f₀ - f₁) k‖ₑ := by
    have hpr : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    have hnorm := lp.norm_eq_tsum_rpow hpr (f₀ - f₁)
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hnorm
    rw [hnorm, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h1_sum]
    exact tsum_congr fun k ↦ by rw [ofReal_norm]
  have ha_nonneg : ∀ m : Lat n, 0 ≤ a m := fun m ↦ by
    dsimp [a]; split_ifs <;> [exact le_rfl; exact integral_nonneg fun _ ↦ norm_nonneg _]
  have ha_sum : Summable a := by
    refine hsum_L1.of_nonneg_of_le ha_nonneg fun m ↦ ?_
    dsimp [a]; split_ifs <;> [exact integral_nonneg fun _ ↦ norm_nonneg _; exact le_rfl]
  have henn_le : ENNReal.ofReal ‖f₀ - f₁‖ ≤
      ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ₑ * (∑' m : Lat n, ENNReal.ofReal (a m)) * ∑' u : Lat n, ‖g u‖ₑ := by
    calc ENNReal.ofReal ‖f₀ - f₁‖ = ∑' k : Lat n, ‖(f₀ - f₁) k‖ₑ := h1norm
      _ ≤ ∑' k : Lat n, ENNReal.ofReal (‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ *
            ∑' m : Lat n, a m * ‖g (k - m)‖) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hterm_diff k)
      _ = ∑' k : Lat n, ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ₑ *
            ∑' m : Lat n, ENNReal.ofReal (a m) * ‖g (k - m)‖ₑ := by
          refine tsum_congr fun k ↦ ?_
          have hsm : Summable fun m : Lat n ↦ a m * ‖g (k - m)‖ := by
            refine (ha_sum.mul_right (schwartzSeminorm n 0 g)).of_nonneg_of_le
              (fun m ↦ mul_nonneg (ha_nonneg m) (norm_nonneg _)) fun m ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (by simpa using le_schwartzSeminorm 0 g (k - m)) (ha_nonneg m)
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
            ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (ha_nonneg m) (norm_nonneg _)) hsm]
          congr 1
          refine tsum_congr fun m ↦ ?_
          rw [ENNReal.ofReal_mul (ha_nonneg m), ofReal_norm]
      _ = ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ₑ * ∑' k : Lat n, ∑' m : Lat n,
            ENNReal.ofReal (a m) * ‖g (k - m)‖ₑ := by rw [ENNReal.tsum_mul_left]
      _ = ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ₑ * ∑' m : Lat n, ∑' k : Lat n,
            ENNReal.ofReal (a m) * ‖g (k - m)‖ₑ := by rw [tsum_comm]
      _ = ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ₑ * ∑' m : Lat n,
            (ENNReal.ofReal (a m) * ∑' u : Lat n, ‖g u‖ₑ) := by
          congr 1
          refine tsum_congr fun m ↦ ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          exact (Equiv.subRight m).tsum_eq fun u ↦ ‖g u‖ₑ
      _ = ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ₑ * (∑' m : Lat n, ENNReal.ofReal (a m)) * ∑' u : Lat n, ‖g u‖ₑ := by
          rw [ENNReal.tsum_mul_right, mul_assoc]
  have hr_eq : ‖(⟪g₂, g₂⟫_ℂ)⁻¹‖ₑ * (∑' m : Lat n, ENNReal.ofReal (a m)) * ∑' u : Lat n, ‖g u‖ₑ =
      ENNReal.ofReal (Cg * ∑' m : Lat n, a m) := by
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_sum,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) g.summable_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (tsum_nonneg ha_nonneg))]
    congr 1
    simp only [Cg, norm_inv, div_eq_mul_inv]
    ring
  rw [hr_eq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCg0 (tsum_nonneg ha_nonneg))] at henn_le
  have hbound : Cg * ∑' m : Lat n, a m < ε := by
    have hlt_a : ∑' m : Lat n, a m < δ := hs
    calc Cg * ∑' m : Lat n, a m
        ≤ Cg * δ := mul_le_mul_of_nonneg_left hlt_a.le hCg0
      _ < (Cg + 1) * δ := by
          have : 0 < δ := hδ
          linarith
      _ = ε := by simp only [δ]; field_simp [show Cg + 1 ≠ 0 by linarith]
  exact henn_le.trans_lt hbound

end Papers.arxiv_2202_10791

end
