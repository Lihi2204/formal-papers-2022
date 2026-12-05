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

public import Papers.arxiv_2202_10791.STFT

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Discrete Modulation Spaces $M^p(\mathbb{Z}^n)$

This module formalizes the core theory of Section 3 of `arXiv:2202.10791v2`:
the modulation spaces $M^p(\mathbb{Z}^n)$ for $1 \le p \le \infty$, independence of the nonzero
Schwartz window $g \in \mathcal{S}(\mathbb{Z}^n)$, the Banach space structure and exact isometric
identification $M^p(\mathbb{Z}^n) \simeq \ell^p(\mathbb{Z}^n)$ for all $1 \le p \le \infty$
(see `README.md` `## Formalization Notes` regarding the remark on `main.tex:227`), and
time-frequency shift invariance.

## Main declarations

* `Papers.arxiv_2202_10791.modSpaceMem`, `Papers.arxiv_2202_10791.modSpaceENorm`,
  `Papers.arxiv_2202_10791.modSpaceNorm`: window-dependent $M^p(\mathbb{Z}^n)$
  membership and norm.
* `Papers.arxiv_2202_10791.modSpaceMem_iff_stdWindow`,
  `Papers.arxiv_2202_10791.modSpaceNorm_equiv`: window independence across nonzero windows.
* `Papers.arxiv_2202_10791.ModSpace`: the Banach space $M^p(\mathbb{Z}^n)$, with
  `Papers.arxiv_2202_10791.ModSpace.toEllP` ($M^p(\mathbb{Z}^n) \simeq \ell^p(\mathbb{Z}^n)$) and
  `Papers.arxiv_2202_10791.modSpace_eq_ellP_discrepancy`.
* `Papers.arxiv_2202_10791.ModSpace.transOp`, `Papers.arxiv_2202_10791.ModSpace.modOp`:
  isometric time-frequency shifts on $M^p(\mathbb{Z}^n)$.

## Source correspondence

* `main.tex` (`arXiv:2202.10791v2`):
  * Section 3, Definition 3.1 (`main.tex:218-227, 233`): $M^p(\mathbb{Z}^n)$ definition, window
    independence, Banach property, $M^p \simeq \ell^p$ identification, and time-frequency shift
    boundedness.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Modulation Space Membership, Norm, and Window Independence -/

/-- A tempered distribution $T \in \mathcal{S}'(\mathbb{Z}^n)$ lies in $M^p(\mathbb{Z}^n)$ with
respect to a Schwartz window $g \in \mathcal{S}(\mathbb{Z}^n)$ iff
$V_g T \in L^p(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def modSpaceMem {n : ℕ} (g : SchwartzSeq n) (p : ℝ≥0∞) (T : SchwartzDual n) : Prop :=
  MemLp (stftDual g T) p (phaseMeas n)

theorem modSpaceMem_def {n : ℕ} (g : SchwartzSeq n) (p : ℝ≥0∞) (T : SchwartzDual n) :
    modSpaceMem g p T ↔ MemLp (stftDual g T) p (phaseMeas n) := by
  rw [modSpaceMem]

/-- The extended $M^p(\mathbb{Z}^n)$ norm $\|V_g T\|_{L^p(\mathbb{Z}^n \times \mathbb{T}^n)}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def modSpaceENorm {n : ℕ} (g : SchwartzSeq n) (p : ℝ≥0∞) (T : SchwartzDual n) : ℝ≥0∞ :=
  eLpNorm (stftDual g T) p (phaseMeas n)

theorem modSpaceENorm_def {n : ℕ} (g : SchwartzSeq n) (p : ℝ≥0∞) (T : SchwartzDual n) :
    modSpaceENorm g p T = eLpNorm (stftDual g T) p (phaseMeas n) := by
  rw [modSpaceENorm]

/-- The real-valued $M^p(\mathbb{Z}^n)$ norm $\|T\|_{M^p(\mathbb{Z}^n)}$ with respect to window
$g$. -/
def modSpaceNorm {n : ℕ} (g : SchwartzSeq n) (p : ℝ≥0∞) (T : SchwartzDual n) : ℝ :=
  (modSpaceENorm g p T).toReal

theorem modSpaceNorm_def {n : ℕ} (g : SchwartzSeq n) (p : ℝ≥0∞) (T : SchwartzDual n) :
    modSpaceNorm g p T = (modSpaceENorm g p T).toReal := by
  rw [modSpaceNorm]

private lemma schwartzDual_poly_bound {n : ℕ} (T : SchwartzDual n) :
    ∃ (J : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ φ : SchwartzSeq n, ‖T φ‖ ≤ C * schwartzSeminorm n J φ := by
  have hpre : T ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : SchwartzSeq n) := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (T 0) := by
      rw [map_zero]
      exact Metric.ball_mem_nhds 0 one_pos
    exact T.continuous.continuousAt.preimage_mem_nhds hball
  rw [(withSeminorms_schwartzSeq n).mem_nhds_iff] at hpre
  obtain ⟨s, r, hr, hsub⟩ := hpre
  let J : ℕ := s.sup id
  refine ⟨J, 2 / r, by positivity, fun φ ↦ ?_⟩
  have hle_J' : s.sup (schwartzSeminormFamily n) ≤ schwartzSeminorm n J :=
    Finset.sup_le fun j hj ↦ by
      rw [schwartzSeminormFamily_apply]
      exact schwartzSeminorm_mono (Finset.le_sup (f := id) hj)
  have hle_J : s.sup (schwartzSeminormFamily n) φ ≤ schwartzSeminorm n J φ := hle_J' φ
  set M : ℝ := s.sup (schwartzSeminormFamily n) φ
  have hM0 : 0 ≤ M := apply_nonneg _ _
  rcases eq_or_lt_of_le hM0 with hM_zero | hM_pos
  · have hT0 : ‖T φ‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖T φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      let t : ℂ := ((2 / ‖T φ‖ : ℝ) : ℂ)
      have hsmul : t • φ ∈ (s.sup (schwartzSeminormFamily n)).ball 0 r := by
        change s.sup (schwartzSeminormFamily n) (t • φ - 0) < r
        rw [sub_zero, map_smul_eq_mul]
        change ‖t‖ * M < r
        rw [← hM_zero, mul_zero]
        exact hr
      have hmem := hsub hsmul
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, smul_eq_mul,
        norm_mul, t, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 / ‖T φ‖)] at hmem
      have h2 : (2 / ‖T φ‖) * ‖T φ‖ = 2 := div_mul_cancel₀ 2 hpos.ne'
      linarith
    rw [hT0]
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  · let c : ℂ := ((r / (2 * M) : ℝ) : ℂ)
    have hcpos : 0 < r / (2 * M) := by positivity
    have hsmul : c • φ ∈ (s.sup (schwartzSeminormFamily n)).ball 0 r := by
      change s.sup (schwartzSeminormFamily n) (c • φ - 0) < r
      rw [sub_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
      change r / (2 * M) * M < r
      have hmul : r / (2 * M) * M = r / 2 := by field_simp [hM_pos.ne']
      linarith
    have hmem := hsub hsmul
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, smul_eq_mul,
      norm_mul, c, Complex.norm_real, Real.norm_of_nonneg hcpos.le] at hmem
    have hbound : ‖T φ‖ ≤ (2 / r) * M := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at hmem
      have : r * ‖T φ‖ ≤ 2 * M := hmem.le
      calc ‖T φ‖ = (r * ‖T φ‖) / r := by field_simp [hr.ne']
        _ ≤ (2 * M) / r := div_le_div_of_nonneg_right this hr.le
        _ = (2 / r) * M := by ring
    exact hbound.trans (mul_le_mul_of_nonneg_left hle_J (by positivity))

private lemma one_add_l1NormReal_sub_le {n : ℕ} (k m : Lat n) :
    1 + l1NormReal k ≤ (1 + l1NormReal m) * (1 + l1NormReal (k - m)) := by
  have hm := l1NormReal_nonneg m
  have hkm := l1NormReal_nonneg (k - m)
  have hadd : l1NormReal k ≤ l1NormReal m + l1NormReal (k - m) := by
    have : k = m + (k - m) := by abel
    conv_lhs => rw [this]
    exact l1NormReal_add_le m (k - m)
  nlinarith

private lemma summable_schwartzDual_coeff_mul_conj {n : ℕ} (g : SchwartzSeq n)
    (T : SchwartzDual n) (m : Lat n) :
    Summable fun k : Lat n ↦ ‖T (SchwartzSeq.single k 1) * conj (g (k - m))‖ := by
  obtain ⟨J, C, hC0, hC⟩ := schwartzDual_poly_bound T
  have hs_le : ∀ k : Lat n, schwartzSeminorm n J (SchwartzSeq.single k 1) ≤
      (1 + l1NormReal k) ^ J := by
    intro k
    rw [schwartzSeminorm_apply]
    refine ciSup_le fun j ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · have h0 : SchwartzSeq.single (n := n) k 1 j = 0 := by
        rw [SchwartzSeq.single_apply, ite_eq_right_iff]
        exact fun h ↦ absurd h hjk
      rw [h0, norm_zero, mul_zero]
      have := l1NormReal_nonneg k
      positivity
  have hm0 : 0 ≤ (1 + l1NormReal m) ^ J := by
    have := l1NormReal_nonneg m; positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((g.summable_weighted J).comp_injective (Equiv.subRight m).injective).mul_left
      (C * (1 + l1NormReal m) ^ J))
  rw [norm_mul, Complex.norm_conj]
  have hTk : ‖T (SchwartzSeq.single k 1)‖ ≤ C * (1 + l1NormReal k) ^ J :=
    (hC (SchwartzSeq.single k 1)).trans (mul_le_mul_of_nonneg_left (hs_le k) hC0)
  have hpow : (1 + l1NormReal k) ^ J ≤
      (1 + l1NormReal m) ^ J * (1 + l1NormReal (k - m)) ^ J := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [l1NormReal_nonneg k]) (one_add_l1NormReal_sub_le k m) J
  calc ‖T (SchwartzSeq.single k 1)‖ * ‖g (k - m)‖
      ≤ (C * (1 + l1NormReal k) ^ J) * ‖g (k - m)‖ :=
        mul_le_mul_of_nonneg_right hTk (norm_nonneg _)
    _ ≤ (C * ((1 + l1NormReal m) ^ J * (1 + l1NormReal (k - m)) ^ J)) * ‖g (k - m)‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0) (norm_nonneg _)
    _ = C * (1 + l1NormReal m) ^ J * ((1 + l1NormReal (k - m)) ^ J * ‖g (k - m)‖) := by ring

theorem stftDual_eq_fourierZn {n : ℕ} (g : SchwartzSeq n) (T : SchwartzDual n)
    (m : Lat n) (w : Torus n) :
    stftDual g T (m, w) =
      fourierZn (fun k : Lat n ↦ T (SchwartzSeq.single k 1) * conj (g (k - m))) w := by
  rw [stftDual_def, fourierZn_apply]
  have hsum := SchwartzDual.eq_tsum_single T
    (SchwartzSeq.conjCLM n (SchwartzSeq.modCLM w (SchwartzSeq.transCLM m g)))
  rw [← hsum.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [SchwartzSeq.conjCLM_apply, SchwartzSeq.modCLM_apply, SchwartzSeq.transCLM_apply,
    map_mul, ← UnitAddTorus.mFourier_neg]
  ring

private lemma fourierTn_stftDual {n : ℕ} (g : SchwartzSeq n) (T : SchwartzDual n)
    (m k : Lat n) :
    fourierTn (fun w : Torus n ↦ stftDual g T (m, w)) k =
      T (SchwartzSeq.single k 1) * conj (g (k - m)) := by
  have heq : (fun w : Torus n ↦ stftDual g T (m, w)) =
      fourierZn (fun j : Lat n ↦ T (SchwartzSeq.single j 1) * conj (g (j - m))) := by
    funext w; exact stftDual_eq_fourierZn g T m w
  rw [heq]
  exact fourierTn_fourierZn (summable_schwartzDual_coeff_mul_conj g T m) k

@[simp]
theorem modSpaceENorm_stdWindow {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (T : SchwartzDual n) :
    modSpaceENorm (stdWindow n) p T =
      eLpNorm (fun k : Lat n ↦ T (SchwartzSeq.single k 1)) p Measure.count := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [modSpaceENorm_def]
  have hmeas : AEStronglyMeasurable (stftDual (stdWindow n) T) (phaseMeas n) :=
    stftDual_aestronglyMeasurable (stdWindow n) T
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hmeas, eLpNorm_top_count_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      rw [stftDual_stdWindow, eNorm_mul, ← ofReal_norm, UnitAddTorus.norm_mFourier_apply,
        ENNReal.ofReal_one, one_mul]
      exact le_iSup (fun k : Lat n ↦ ‖T (SchwartzSeq.single k 1)‖ₑ) m
    · refine iSup_le fun m ↦ ?_
      have hpos : phaseMeas n ({m} ×ˢ (Set.univ : Set (Torus n))) ≠ 0 := by
        rw [phaseMeas_def, Measure.prod_prod]
        simp [MeasureTheory.measure_univ]
      have hae := ae_le_eLpNormEssSup (f := stftDual (stdWindow n) T) (μ := phaseMeas n)
      have hnon : ∃ z ∈ ({m} ×ˢ (Set.univ : Set (Torus n))),
          ‖stftDual (stdWindow n) T z‖ₑ ≤
            eLpNormEssSup (stftDual (stdWindow n) T) (phaseMeas n) := by
        by_contra hnot
        push Not at hnot
        have hzero : phaseMeas n ({m} ×ˢ (Set.univ : Set (Torus n))) = 0 :=
          measure_mono_null (fun z hz ↦ by simpa using hnot z hz) hae
        exact hpos hzero
      obtain ⟨⟨m', w'⟩, hm', hle⟩ := hnon
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at hm'
      subst hm'
      rw [stftDual_stdWindow, eNorm_mul, ← ofReal_norm, UnitAddTorus.norm_mFourier_apply,
        ENNReal.ofReal_one, one_mul] at hle
      exact hle
  · rw [eLpNorm_phaseMeas_eq hmeas hp0 hp_top, eLpNorm_count_eq_tsum _ hp0 hp_top]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have hconst : (fun w : Torus n ↦ ‖stftDual (stdWindow n) T (m, w)‖ₑ ^ p.toReal) =
        fun _ ↦ ‖T (SchwartzSeq.single m 1)‖ₑ ^ p.toReal := by
      funext w
      rw [stftDual_stdWindow, eNorm_mul, ← ofReal_norm, UnitAddTorus.norm_mFourier_apply,
        ENNReal.ofReal_one, one_mul]
    rw [hconst, lintegral_const, MeasureTheory.measure_univ, mul_one]

theorem modSpaceENorm_le_stdWindow {n : ℕ} (g : SchwartzSeq n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (T : SchwartzDual n) :
    modSpaceENorm g p T ≤
      (∑' u : Lat n, ‖g u‖ₑ) * modSpaceENorm (stdWindow n) p T := by
  rw [modSpaceENorm_def, modSpaceENorm_stdWindow hp]
  let f : Lat n → ℂ := fun k ↦ T (SchwartzSeq.single k 1)
  let K : (Lat n × Torus n) → Lat n → ℝ≥0∞ := fun z k ↦ ‖g (k - z.1)‖ₑ
  have hle_pt : ∀ z : Lat n × Torus n,
      ‖stftDual g T z‖ₑ ≤ ∫⁻ k : Lat n, K z k * ‖f k‖ₑ ∂Measure.count := by
    intro ⟨m, w⟩
    rw [stftDual_eq_fourierZn, fourierZn_apply, lintegral_count]
    calc ‖∑' k : Lat n, UnitAddTorus.mFourier (-k) w * (f k * conj (g (k - m)))‖ₑ
        ≤ ∑' k : Lat n, ‖UnitAddTorus.mFourier (-k) w * (f k * conj (g (k - m)))‖ₑ := by
          have hs := summable_schwartzDual_coeff_mul_conj g T m
          have hs' : Summable fun k : Lat n ↦
              ‖UnitAddTorus.mFourier (-k) w * (f k * conj (g (k - m)))‖ := by
            refine hs.congr fun k ↦ ?_
            dsimp only [f]
            rw [norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, norm_mul]
          have htri := norm_tsum_le_tsum_norm hs'
          calc ‖∑' k : Lat n, UnitAddTorus.mFourier (-k) w * (f k * conj (g (k - m)))‖ₑ
              ≤ ENNReal.ofReal (∑' k : Lat n,
                  ‖UnitAddTorus.mFourier (-k) w * (f k * conj (g (k - m)))‖) := by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal htri
            _ = ∑' k : Lat n, ‖UnitAddTorus.mFourier (-k) w * (f k * conj (g (k - m)))‖ₑ := by
                rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs']
                refine tsum_congr fun k ↦ ?_; rw [ofReal_norm]
      _ = ∑' k : Lat n, K (m, w) k * ‖f k‖ₑ := by
          refine tsum_congr fun k ↦ ?_
          rw [eNorm_mul, eNorm_mul, ← ofReal_norm (UnitAddTorus.mFourier (-k) w),
            UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one, one_mul]
          have hgc : ‖conj (g (k - m))‖ₑ = ‖g (k - m)‖ₑ := by
            rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
          rw [hgc, mul_comm]
  have hK_meas : Measurable (Function.uncurry K) := by
    change Measurable fun p : (Lat n × Torus n) × Lat n ↦ ‖g (p.2 - p.1.1)‖ₑ
    exact (measurable_of_countable (fun q : Lat n × Lat n ↦ ‖g (q.2 - q.1)‖ₑ)).comp
      (measurable_fst.fst.prodMk measurable_snd)
  have hfg : AEStronglyMeasurable (fun k : Lat n ↦ ‖f k‖ₑ) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f Measure.count :=
    (measurable_of_countable f).aestronglyMeasurable
  have hA : ∀ᵐ z ∂phaseMeas n, ∫⁻ k : Lat n, K z k ∂Measure.count ≤ ∑' u : Lat n, ‖g u‖ₑ :=
    Eventually.of_forall fun ⟨m, _⟩ ↦ by
      rw [lintegral_count]
      exact ((Equiv.subRight m).tsum_eq fun u ↦ ‖g u‖ₑ).le
  have hB : ∀ᵐ k ∂Measure.count,
      ∫⁻ z : Lat n × Torus n, K z k ∂phaseMeas n ≤ ∑' u : Lat n, ‖g u‖ₑ :=
    Eventually.of_forall fun k ↦ by
      have hmk : Measurable fun z : Lat n × Torus n ↦ K z k :=
        (measurable_of_countable (fun m : Lat n ↦ ‖g (k - m)‖ₑ)).comp measurable_fst
      rw [lintegral_phaseMeas hmk]
      have hconst : ∀ m : Lat n, (∫⁻ _w : Torus n, K (m, _w) k) = ‖g (k - m)‖ₑ := fun m ↦ by
        simp [K, MeasureTheory.measure_univ]
      simp_rw [hconst]
      exact ((Equiv.subLeft k).tsum_eq fun u ↦ ‖g u‖ₑ).le
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := phaseMeas n) (ν := Measure.count)
    hK_meas.aemeasurable hfg.aemeasurable hp hA hB
  have hpow_eq : (∑' u : Lat n, ‖g u‖ₑ) ^ (1 - p.toReal⁻¹) *
      (∑' u : Lat n, ‖g u‖ₑ) ^ p.toReal⁻¹ = ∑' u : Lat n, ‖g u‖ₑ := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      have hpinv : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpr1
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hpinv) (by positivity),
        sub_add_cancel, ENNReal.rpow_one]
  calc eLpNorm (stftDual g T) p (phaseMeas n)
      ≤ eLpNorm (fun z ↦ ∫⁻ k : Lat n, K z k * ‖f k‖ₑ ∂Measure.count) p (phaseMeas n) := by
        refine eLpNorm_mono_eNorm_ae (stftDual_aestronglyMeasurable g T) ?_
        exact Eventually.of_forall fun z ↦ by simpa [eNorm_eq_self] using hle_pt z
    _ ≤ _ := hschur
    _ = (∑' u : Lat n, ‖g u‖ₑ) * eLpNorm f p Measure.count := by
        rw [hpow_eq]
        congr 1
        exact eLpNorm_congr_eNorm_ae hfg hf_meas (Eventually.of_forall fun k ↦ eNorm_eq_self _)

theorem stdWindow_le_modSpaceENorm {n : ℕ} {g : SchwartzSeq n} (u₀ : Lat n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (T : SchwartzDual n) :
    ‖g u₀‖ₑ * modSpaceENorm (stdWindow n) p T ≤ modSpaceENorm g p T := by
  rw [modSpaceENorm_stdWindow hp, modSpaceENorm_def]
  let f : Lat n → ℂ := fun k ↦ T (SchwartzSeq.single k 1)
  have hf_meas : AEStronglyMeasurable f Measure.count :=
    (measurable_of_countable f).aestronglyMeasurable
  have hmeas_g : AEStronglyMeasurable (stftDual g T) (phaseMeas n) :=
    stftDual_aestronglyMeasurable g T
  have hpt : ∀ k : Lat n, ‖g u₀‖ₑ * ‖f k‖ₑ ≤ ∫⁻ w : Torus n, ‖stftDual g T (k - u₀, w)‖ₑ := by
    intro k
    have hcoeff := fourierTn_stftDual g T (k - u₀) k
    rw [sub_sub_cancel] at hcoeff
    have heq : ‖g u₀‖ₑ * ‖f k‖ₑ = ‖f k * conj (g u₀)‖ₑ := by
      rw [eNorm_mul, ← ofReal_norm (conj (g u₀)), Complex.norm_conj, ofReal_norm, mul_comm]
    rw [heq, ← hcoeff, fourierTn_eq_integral]
    calc ‖∫ w : Torus n, UnitAddTorus.mFourier k w * stftDual g T (k - u₀, w)‖ₑ
        ≤ ∫⁻ w : Torus n, ‖UnitAddTorus.mFourier k w * stftDual g T (k - u₀, w)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ w : Torus n, ‖stftDual g T (k - u₀, w)‖ₑ := by
          refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          dsimp only
          rw [eNorm_mul, ← ofReal_norm (UnitAddTorus.mFourier k w),
            UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one, one_mul]
  let K : Lat n → (Lat n × Torus n) → ℝ≥0∞ := fun k z ↦ if z.1 = k - u₀ then 1 else 0
  have hK_meas : Measurable (Function.uncurry K) := by
    change Measurable fun p : Lat n × (Lat n × Torus n) ↦
      if p.2.1 = p.1 - u₀ then (1 : ℝ≥0∞) else 0
    exact (measurable_of_countable (fun q : Lat n × Lat n ↦
      if q.2 = q.1 - u₀ then (1 : ℝ≥0∞) else 0)).comp (measurable_fst.prodMk measurable_snd.fst)
  have hA : ∀ᵐ k ∂Measure.count, ∫⁻ z : Lat n × Torus n, K k z ∂phaseMeas n ≤ 1 :=
    Eventually.of_forall fun k ↦ by
      have hmk : Measurable fun z : Lat n × Torus n ↦ K k z :=
        (measurable_of_countable (fun m : Lat n ↦
          if m = k - u₀ then (1 : ℝ≥0∞) else 0)).comp measurable_fst
      rw [lintegral_phaseMeas hmk]
      have hts : (∑' m : Lat n, ∫⁻ _w : Torus n, K k (m, _w)) = 1 := by
        rw [tsum_eq_single (k - u₀)]
        · simp [K, MeasureTheory.measure_univ]
        · intro m hm; simp [K, hm]
      rw [hts]
  have hB : ∀ᵐ z ∂phaseMeas n, ∫⁻ k : Lat n, K k z ∂Measure.count ≤ 1 :=
    Eventually.of_forall fun ⟨m, _w⟩ ↦ by
      rw [lintegral_count]
      have hts : (∑' k : Lat n, K k (m, _w)) = 1 := by
        rw [tsum_eq_single (m + u₀)]
        · simp [K]
        · intro k hk
          have hne : m ≠ k - u₀ := fun heq ↦ hk (by rw [heq]; abel)
          simp [K, hne]
      rw [hts]
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := Measure.count) (ν := phaseMeas n)
    hK_meas.aemeasurable hmeas_g.eNorm hp hA hB
  simp only [ENNReal.one_rpow, one_mul] at hschur
  have hl_eq : ∀ k : Lat n, (∫⁻ z : Lat n × Torus n, K k z * ‖stftDual g T z‖ₑ ∂phaseMeas n) =
      ∫⁻ w : Torus n, ‖stftDual g T (k - u₀, w)‖ₑ := fun k ↦ by
    have hm1 : Measurable fun z : Lat n × Torus n ↦ K k z * ‖stftDual g T z‖ₑ :=
      (hK_meas.comp (measurable_const.prodMk measurable_id)).mul
        (stftDual_continuous g T).measurable.eNorm
    rw [lintegral_phaseMeas hm1, tsum_eq_single (k - u₀)]
    · refine lintegral_congr_ae (Eventually.of_forall fun w ↦ by simp [K])
    · intro m hm; simp [K, hm]
  calc ‖g u₀‖ₑ * eLpNorm f p Measure.count
      = eLpNorm (g u₀ • f) p Measure.count := (eLpNorm_const_smul (g u₀) f p Measure.count).symm
    _ ≤ eLpNorm (fun k : Lat n ↦ ∫⁻ w : Torus n, ‖stftDual g T (k - u₀, w)‖ₑ) p Measure.count :=
        eLpNorm_mono_eNorm_ae (hf_meas.const_smul (g u₀))
          (Eventually.of_forall fun k ↦ by
            simpa only [Pi.smul_apply, smul_eq_mul, eNorm_mul, eNorm_eq_self] using hpt k)
    _ = eLpNorm (fun k : Lat n ↦ ∫⁻ z : Lat n × Torus n, K k z * ‖stftDual g T z‖ₑ ∂phaseMeas n)
          p Measure.count := by
        congr 1; funext k; exact (hl_eq k).symm
    _ ≤ eLpNorm (fun z ↦ ‖stftDual g T z‖ₑ) p (phaseMeas n) := hschur
    _ = eLpNorm (stftDual g T) p (phaseMeas n) :=
        eLpNorm_congr_eNorm_ae hmeas_g.eNorm.aestronglyMeasurable hmeas_g
          (Eventually.of_forall fun z ↦ eNorm_eNorm _)

theorem modSpaceMem_iff_stdWindow {n : ℕ} {g : SchwartzSeq n} (hg : g ≠ 0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (T : SchwartzDual n) :
    modSpaceMem g p T ↔ modSpaceMem (stdWindow n) p T := by
  have hne : ∃ u₀ : Lat n, g u₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (SchwartzSeq.ext h)
  obtain ⟨u₀, hu₀⟩ := hne
  have hg_lt : (∑' u : Lat n, ‖g u‖ₑ) < ∞ := by
    rw [show (∑' u : Lat n, ‖g u‖ₑ) = ENNReal.ofReal (∑' u : Lat n, ‖g u‖) from by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) g.summable_norm]
      refine tsum_congr fun u ↦ ?_; rw [ofReal_norm]]
    exact ENNReal.ofReal_lt_top
  have hu_pos : ‖g u₀‖ₑ ≠ 0 := eNorm_ne_zero.mpr hu₀
  constructor
  · intro hT
    rw [modSpaceMem_def, MemLp, ← modSpaceENorm_def] at hT ⊢
    have hle := stdWindow_le_modSpaceENorm (g := g) u₀ hp T
    have hmul := hle.trans_lt hT
    rcases (ENNReal.mul_lt_top_iff.mp hmul) with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hu_pos
    · rw [h0]; exact ENNReal.zero_lt_top
  · intro hT
    rw [modSpaceMem_def, MemLp, ← modSpaceENorm_def] at hT ⊢
    exact (modSpaceENorm_le_stdWindow g hp T).trans_lt (ENNReal.mul_lt_top hg_lt hT)

theorem modSpaceNorm_equiv {n : ℕ} {g₁ g₂ : SchwartzSeq n} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ T : SchwartzDual n,
      modSpaceMem (stdWindow n) p T →
        c₁ * modSpaceNorm g₁ p T ≤ modSpaceNorm g₂ p T ∧
          modSpaceNorm g₂ p T ≤ c₂ * modSpaceNorm g₁ p T := by
  have h1 : ∃ u₁ : Lat n, g₁ u₁ ≠ 0 := by
    by_contra h; push Not at h; exact hg₁ (SchwartzSeq.ext h)
  have h2 : ∃ u₂ : Lat n, g₂ u₂ ≠ 0 := by
    by_contra h; push Not at h; exact hg₂ (SchwartzSeq.ext h)
  obtain ⟨u₁, hu₁⟩ := h1
  obtain ⟨u₂, hu₂⟩ := h2
  let S₁ : ℝ := ∑' u : Lat n, ‖g₁ u‖
  let S₂ : ℝ := ∑' u : Lat n, ‖g₂ u‖
  have hS₁ : 0 < S₁ :=
    (norm_pos_iff.mpr hu₁).trans_le (g₁.summable_norm.le_tsum u₁ fun _ _ ↦ norm_nonneg _)
  have hS₂ : 0 < S₂ :=
    (norm_pos_iff.mpr hu₂).trans_le (g₂.summable_norm.le_tsum u₂ fun _ _ ↦ norm_nonneg _)
  refine ⟨‖g₂ u₂‖ / S₁, S₂ / ‖g₁ u₁‖, by positivity, by positivity, fun T hT ↦ ?_⟩
  have hT₁ : modSpaceENorm g₁ p T ≠ ∞ :=
    ((modSpaceMem_iff_stdWindow hg₁ hp T).mpr hT).eLpNorm_lt_top.ne
  have hT₂ : modSpaceENorm g₂ p T ≠ ∞ :=
    ((modSpaceMem_iff_stdWindow hg₂ hp T).mpr hT).eLpNorm_lt_top.ne
  have hT₀ : modSpaceENorm (stdWindow n) p T ≠ ∞ := hT.eLpNorm_lt_top.ne
  have hs₁ : (∑' u : Lat n, ‖g₁ u‖ₑ) = ENNReal.ofReal S₁ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) g₁.summable_norm]
    refine tsum_congr fun u ↦ ?_; rw [ofReal_norm]
  have hs₂ : (∑' u : Lat n, ‖g₂ u‖ₑ) = ENNReal.ofReal S₂ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) g₂.summable_norm]
    refine tsum_congr fun u ↦ ?_; rw [ofReal_norm]
  have h1_up : modSpaceNorm g₁ p T ≤ S₁ * modSpaceNorm (stdWindow n) p T := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (by rw [hs₁]; exact ENNReal.ofReal_ne_top)
      hT₀) (modSpaceENorm_le_stdWindow g₁ hp T)
    rwa [ENNReal.toReal_mul, hs₁, ENNReal.toReal_ofReal hS₁.le] at hle
  have h1_lo : ‖g₁ u₁‖ * modSpaceNorm (stdWindow n) p T ≤ modSpaceNorm g₁ p T := by
    have hle := ENNReal.toReal_mono hT₁ (stdWindow_le_modSpaceENorm (g := g₁) u₁ hp T)
    rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  have h2_up : modSpaceNorm g₂ p T ≤ S₂ * modSpaceNorm (stdWindow n) p T := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (by rw [hs₂]; exact ENNReal.ofReal_ne_top)
      hT₀) (modSpaceENorm_le_stdWindow g₂ hp T)
    rwa [ENNReal.toReal_mul, hs₂, ENNReal.toReal_ofReal hS₂.le] at hle
  have h2_lo : ‖g₂ u₂‖ * modSpaceNorm (stdWindow n) p T ≤ modSpaceNorm g₂ p T := by
    have hle := ENNReal.toReal_mono hT₂ (stdWindow_le_modSpaceENorm (g := g₂) u₂ hp T)
    rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  constructor
  · calc (‖g₂ u₂‖ / S₁) * modSpaceNorm g₁ p T
        ≤ (‖g₂ u₂‖ / S₁) * (S₁ * modSpaceNorm (stdWindow n) p T) :=
          mul_le_mul_of_nonneg_left h1_up (by positivity)
      _ = ‖g₂ u₂‖ * modSpaceNorm (stdWindow n) p T := by field_simp [hS₁.ne']
      _ ≤ modSpaceNorm g₂ p T := h2_lo
  · calc modSpaceNorm g₂ p T
        ≤ S₂ * modSpaceNorm (stdWindow n) p T := h2_up
      _ = (S₂ / ‖g₁ u₁‖) * (‖g₁ u₁‖ * modSpaceNorm (stdWindow n) p T) := by
          field_simp [norm_ne_zero_iff.mpr hu₁]
      _ ≤ (S₂ / ‖g₁ u₁‖) * modSpaceNorm g₁ p T := mul_le_mul_of_nonneg_left h1_lo (by positivity)

/-! ### 2. Banach Space Structure and $\ell^p(\mathbb{Z}^n)$ Identification -/

/-- The modulation space $M^p(\mathbb{Z}^n)$ ($1 \le p \le \infty$), realized on tempered
distributions $T \in \mathcal{S}'(\mathbb{Z}^n)$ satisfying
$V_g T \in L^p(\mathbb{Z}^n \times \mathbb{T}^n)$ (canonically normed with the window
$\delta_0 = \mathrm{stdWindow}\ n$). -/
structure ModSpace (n : ℕ) (p : ℝ≥0∞) where
  /-- Underlying tempered distribution in $\mathcal{S}'(\mathbb{Z}^n)$. -/
  toDual : SchwartzDual n
  memLp' : modSpaceMem (stdWindow n) p toDual

@[ext]
theorem ModSpace.ext {n : ℕ} {p : ℝ≥0∞} {T₁ T₂ : ModSpace n p}
    (h : T₁.toDual = T₂.toDual) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only [ModSpace.mk.injEq]; exact h

instance instZero_modSpace (n : ℕ) (p : ℝ≥0∞) : Zero (ModSpace n p) where
  zero := ⟨0, by rw [modSpaceMem_def, show stftDual (stdWindow n) 0 = 0 from by
    ext z; simp [stftDual_def]]; exact MemLp.zero⟩

instance instAdd_modSpace (n : ℕ) (p : ℝ≥0∞) : Add (ModSpace n p) where
  add T₁ T₂ := ⟨T₁.toDual + T₂.toDual, by
    rw [modSpaceMem_def, show stftDual (stdWindow n) (T₁.toDual + T₂.toDual) =
      stftDual (stdWindow n) T₁.toDual + stftDual (stdWindow n) T₂.toDual from by
        ext z; simp [stftDual_def]]
    exact T₁.memLp'.add T₂.memLp'⟩

instance instNeg_modSpace (n : ℕ) (p : ℝ≥0∞) : Neg (ModSpace n p) where
  neg T := ⟨-T.toDual, by
    rw [modSpaceMem_def, show stftDual (stdWindow n) (-T.toDual) =
      -stftDual (stdWindow n) T.toDual from by ext z; simp [stftDual_def]]
    exact T.memLp'.neg⟩

instance instSub_modSpace (n : ℕ) (p : ℝ≥0∞) : Sub (ModSpace n p) where
  sub T₁ T₂ := ⟨T₁.toDual - T₂.toDual, by
    rw [modSpaceMem_def, show stftDual (stdWindow n) (T₁.toDual - T₂.toDual) =
      stftDual (stdWindow n) T₁.toDual - stftDual (stdWindow n) T₂.toDual from by
        ext z; simp [stftDual_def]]
    exact T₁.memLp'.sub T₂.memLp'⟩

instance instSMul_modSpace (n : ℕ) (p : ℝ≥0∞) : SMul ℂ (ModSpace n p) where
  smul c T := ⟨c • T.toDual, by
    rw [modSpaceMem_def, show stftDual (stdWindow n) (c • T.toDual) =
      c • stftDual (stdWindow n) T.toDual from by ext z; simp [stftDual_def]]
    exact T.memLp'.const_smul c⟩

@[simp]
theorem ModSpace.toDual_zero (n : ℕ) (p : ℝ≥0∞) : (0 : ModSpace n p).toDual = 0 := rfl

@[simp]
theorem ModSpace.toDual_add {n : ℕ} {p : ℝ≥0∞} (T₁ T₂ : ModSpace n p) :
    (T₁ + T₂).toDual = T₁.toDual + T₂.toDual := rfl

@[simp]
theorem ModSpace.toDual_neg {n : ℕ} {p : ℝ≥0∞} (T : ModSpace n p) :
    (-T).toDual = -T.toDual := rfl

@[simp]
theorem ModSpace.toDual_sub {n : ℕ} {p : ℝ≥0∞} (T₁ T₂ : ModSpace n p) :
    (T₁ - T₂).toDual = T₁.toDual - T₂.toDual := rfl

@[simp]
theorem ModSpace.toDual_smul {n : ℕ} {p : ℝ≥0∞} (c : ℂ) (T : ModSpace n p) :
    (c • T).toDual = c • T.toDual := rfl

instance instAddCommGroup_modSpace (n : ℕ) (p : ℝ≥0∞) : AddCommGroup (ModSpace n p) where
  add_assoc a b c := by apply ModSpace.ext; exact add_assoc _ _ _
  zero_add a := by apply ModSpace.ext; exact zero_add _
  add_zero a := by apply ModSpace.ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ModSpace.ext; exact neg_add_cancel _
  add_comm a b := by apply ModSpace.ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply ModSpace.ext; exact sub_eq_add_neg _ _

instance instModule_modSpace (n : ℕ) (p : ℝ≥0∞) : Module ℂ (ModSpace n p) where
  one_smul a := by apply ModSpace.ext; exact one_smul _ _
  mul_smul c d a := by apply ModSpace.ext; exact mul_smul _ _ _
  smul_zero c := by apply ModSpace.ext; exact smul_zero _
  smul_add c a b := by apply ModSpace.ext; exact smul_add _ _ _
  add_smul c d a := by apply ModSpace.ext; exact add_smul _ _ _
  zero_smul a := by apply ModSpace.ext; exact zero_smul _ _

private def modSpaceToEllPFun {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ModSpace n p) :
    ellP n p :=
  ⟨fun k ↦ T.toDual (SchwartzSeq.single k 1), by
    change Memℓp (fun k ↦ T.toDual (SchwartzSeq.single k 1)) p
    rw [← memLp_count_iff_memℓp _ Fact.out, MemLp]
    have hmem := T.memLp'
    rw [modSpaceMem_def, MemLp, ← modSpaceENorm_def,
      modSpaceENorm_stdWindow Fact.out T.toDual] at hmem
    exact hmem⟩

private def modSpaceOfEllPFun {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ellP n p) :
    ModSpace n p :=
  ⟨SchwartzDual.ofEllP f, by
    rw [modSpaceMem_def, MemLp, ← modSpaceENorm_def, modSpaceENorm_stdWindow Fact.out]
    have heq : (fun k : Lat n ↦ SchwartzDual.ofEllP f (SchwartzSeq.single k 1)) = ⇑f := by
      funext k
      rw [SchwartzDual.ofEllP_apply, tsum_eq_single k]
      · simp
      · intro j hj; simp [hj]
    rw [heq, eLpNorm_count_eq_ofReal_norm f]
    exact ENNReal.ofReal_lt_top⟩

private def modSpaceEllPLinearEquiv (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ModSpace n p ≃ₗ[ℂ] ellP n p where
  toFun := modSpaceToEllPFun
  invFun := modSpaceOfEllPFun
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  left_inv T := by
    apply ModSpace.ext
    apply ContinuousLinearMap.ext
    intro φ
    change (modSpaceOfEllPFun (modSpaceToEllPFun T)).toDual φ = T.toDual φ
    dsimp only [modSpaceOfEllPFun]
    rw [SchwartzDual.ofEllP_apply]
    have hsum := SchwartzDual.eq_tsum_single T.toDual φ
    rw [← hsum.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp [modSpaceToEllPFun, mul_comm]
  right_inv f := by
    ext k
    simp only [modSpaceToEllPFun, modSpaceOfEllPFun, SchwartzDual.ofEllP_apply]
    rw [tsum_eq_single k]
    · simp
    · intro j hj; simp [hj]

instance instNorm_modSpace (n : ℕ) (p : ℝ≥0∞) : Norm (ModSpace n p) where
  norm T := modSpaceNorm (stdWindow n) p T.toDual

private lemma modSpaceNorm_eq_ellP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ModSpace n p) :
    ‖T‖ = ‖modSpaceEllPLinearEquiv n p T‖ := by
  change modSpaceNorm (stdWindow n) p T.toDual = _
  rw [modSpaceNorm_def, modSpaceENorm_stdWindow Fact.out T.toDual]
  change (eLpNorm (⇑(modSpaceEllPLinearEquiv n p T)) p Measure.count).toReal = _
  rw [eLpNorm_count_eq_ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- Normed vector space axioms for $M^p(\mathbb{Z}^n)$, inherited from $\ell^p(\mathbb{Z}^n)$. -/
theorem ModSpace.normedSpaceCore (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace.Core ℂ (ModSpace n p) :=
  { norm_nonneg := fun T ↦ by rw [modSpaceNorm_eq_ellP]; exact norm_nonneg _
    norm_eq_zero_iff := fun T ↦ by
      rw [modSpaceNorm_eq_ellP, norm_eq_zero, (modSpaceEllPLinearEquiv n p).map_eq_zero_iff]
    norm_smul := fun c T ↦ by
      rw [modSpaceNorm_eq_ellP, map_smul, norm_smul, ← modSpaceNorm_eq_ellP]
    norm_triangle := fun T₁ T₂ ↦ by
      rw [modSpaceNorm_eq_ellP, modSpaceNorm_eq_ellP, modSpaceNorm_eq_ellP, map_add]
      exact norm_add_le _ _ }

instance instNormedAddCommGroup_modSpace (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedAddCommGroup (ModSpace n p) :=
  NormedAddCommGroup.ofCore (ModSpace.normedSpaceCore n p)

instance instNormedSpace_modSpace (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace ℂ (ModSpace n p) :=
  NormedSpace.ofCore (ModSpace.normedSpaceCore n p)

@[simp]
theorem ModSpace.norm_def {n : ℕ} {p : ℝ≥0∞} (T : ModSpace n p) :
    ‖T‖ = modSpaceNorm (stdWindow n) p T.toDual := rfl

/-- Canonical linear isometric isomorphism $M^p(\mathbb{Z}^n) \simeq \ell^p(\mathbb{Z}^n)$ for all
$1 \le p \le \infty$ (`main.tex:227`, generalizing $M^2 = \ell^2$). -/
def ModSpace.toEllP (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ModSpace n p ≃ₗᵢ[ℂ] ellP n p where
  __ := modSpaceEllPLinearEquiv n p
  norm_map' T := (modSpaceNorm_eq_ellP T).symm

@[simp]
theorem ModSpace.toEllP_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ModSpace n p) (k : Lat n) :
    ModSpace.toEllP n p T k = T.toDual (SchwartzSeq.single k 1) := by
  rw [ModSpace.toEllP]; rfl

@[simp]
theorem ModSpace.toEllP_symm_toDual {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ellP n p) :
    ((ModSpace.toEllP n p).symm f).toDual = SchwartzDual.ofEllP f := by
  rw [ModSpace.toEllP]; rfl

theorem ModSpace.toEllP_symm_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ellP n p) (k : Lat n) :
    ((ModSpace.toEllP n p).symm f).toDual (SchwartzSeq.single k 1) = f k := by
  rw [ModSpace.toEllP_symm_toDual, SchwartzDual.ofEllP_apply, tsum_eq_single k]
  · simp
  · intro j hj; simp [hj]

instance instCompleteSpace_modSpace (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (ModSpace n p) :=
  (ModSpace.toEllP n p).toIsometryEquiv.completeSpace

/-- Identification $M^p(\mathbb{Z}^n) \simeq \ell^p(\mathbb{Z}^n)$ for all $1 \le p \le \infty$
(`main.tex:227`, see `README.md` `## Formalization Notes`): on the discrete group $\mathbb{Z}^n$,
for every $1 \le p \le \infty$ and every nonzero Schwartz window $g \in \mathcal{S}(\mathbb{Z}^n)$,
the space $M^p_g(\mathbb{Z}^n)$ equals the image of $\ell^p(\mathbb{Z}^n)$ in
$\mathcal{S}'(\mathbb{Z}^n)$ with two-sided equivalent norms, and
$M^p(\mathbb{Z}^n) \simeq \ell^p(\mathbb{Z}^n)$ as Banach spaces. -/
theorem modSpace_eq_ellP_discrepancy (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : SchwartzSeq n} (hg : g ≠ 0) :
    (Nonempty (ModSpace n p ≃ₗᵢ[ℂ] ellP n p)) ∧
      (∀ T : SchwartzDual n, modSpaceMem g p T ↔ ∃ f : ellP n p, T = SchwartzDual.ofEllP f) := by
  refine ⟨⟨ModSpace.toEllP n p⟩, fun T ↦ ?_⟩
  rw [modSpaceMem_iff_stdWindow hg Fact.out T]
  constructor
  · intro hT
    let T' : ModSpace n p := ⟨T, hT⟩
    refine ⟨ModSpace.toEllP n p T', ?_⟩
    have hinv := (ModSpace.toEllP n p).symm_apply_apply T'
    have hdu := (congrArg ModSpace.toDual hinv).symm
    rwa [ModSpace.toEllP_symm_toDual] at hdu
  · rintro ⟨f, rfl⟩
    rw [← ModSpace.toEllP_symm_toDual (n := n) (p := p) f]
    exact ((ModSpace.toEllP n p).symm f).memLp'

/-! ### 3. Time-Frequency Shift Invariance on $M^p(\mathbb{Z}^n)$ -/

/-- Translation operator $T_m$ on $M^p(\mathbb{Z}^n)$, acting isometrically via
$(T_m T)(\varphi) = T(T_{-m} \varphi)$. -/
def ModSpace.transOp (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : Lat n) :
    ModSpace n p ≃ₗᵢ[ℂ] ModSpace n p :=
  (ModSpace.toEllP n p).trans ((Papers.arxiv_2202_10791.transOp m).trans
    (ModSpace.toEllP n p).symm)

/-- Modulation operator $M_w$ on $M^p(\mathbb{Z}^n)$, acting isometrically via
$(M_w T)(\varphi) = T(M_w \varphi)$. -/
def ModSpace.modOp (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : Torus n) :
    ModSpace n p ≃ₗᵢ[ℂ] ModSpace n p :=
  (ModSpace.toEllP n p).trans ((Papers.arxiv_2202_10791.modOp w).trans
    (ModSpace.toEllP n p).symm)

@[simp]
theorem ModSpace.toEllP_transOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : Lat n)
    (T : ModSpace n p) :
    ModSpace.toEllP n p (ModSpace.transOp n m T) =
      Papers.arxiv_2202_10791.transOp m (ModSpace.toEllP n p T) := by
  rw [ModSpace.transOp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem ModSpace.toEllP_modOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : Torus n)
    (T : ModSpace n p) :
    ModSpace.toEllP n p (ModSpace.modOp n w T) =
      Papers.arxiv_2202_10791.modOp w (ModSpace.toEllP n p T) := by
  rw [ModSpace.modOp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem ModSpace.transOp_modOp_general_window {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : SchwartzSeq n} (hg : g ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Lat n) (w : Torus n) (T : ModSpace n p),
      modSpaceNorm g p (ModSpace.transOp n m (ModSpace.modOp n w T)).toDual ≤
        C * modSpaceNorm g p T.toDual := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ := modSpaceNorm_equiv (stdWindow_ne_zero n) hg (p := p) Fact.out
  obtain ⟨d₁, d₂, hd₁, hd₂, heq2⟩ := modSpaceNorm_equiv hg (stdWindow_ne_zero n) (p := p) Fact.out
  refine ⟨c₂ * d₂, mul_pos hc₂ hd₂, fun m w T ↦ ?_⟩
  have h1 := (heq (ModSpace.transOp n m (ModSpace.modOp n w T)).toDual
    (ModSpace.transOp n m (ModSpace.modOp n w T)).memLp').2
  have h2 := (heq2 T.toDual T.memLp').2
  have hiso : modSpaceNorm (stdWindow n) p (ModSpace.transOp n m (ModSpace.modOp n w T)).toDual =
      modSpaceNorm (stdWindow n) p T.toDual := by
    rw [← ModSpace.norm_def, ← ModSpace.norm_def,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  calc modSpaceNorm g p (ModSpace.transOp n m (ModSpace.modOp n w T)).toDual
      ≤ c₂ * modSpaceNorm (stdWindow n) p (ModSpace.transOp n m (ModSpace.modOp n w T)).toDual := h1
    _ = c₂ * modSpaceNorm (stdWindow n) p T.toDual := by rw [hiso]
    _ ≤ c₂ * (d₂ * modSpaceNorm g p T.toDual) := mul_le_mul_of_nonneg_left h2 hc₂.le
    _ = (c₂ * d₂) * modSpaceNorm g p T.toDual := by ring

end Papers.arxiv_2202_10791

end
