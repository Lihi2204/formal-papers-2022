module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v1),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12511.TradeOffClaimsAndThm3
public import Papers.arxiv_2202_12511.MonotoneOptimal
public import Papers.arxiv_2202_12511.MonotoneTwoLevel

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Monotone Optimal Efficiency and RCT Inadmissibility (Theorem 4)

Monotone optimal efficiency `optEffMon`, constant-design (RCT) efficiency, elementary
Cauchy–Schwarz monotone two-level inadmissibility for negative `zBar` under a tail condition,
unbounded and symmetric-density tail verifications, and Theorem 4 (`\label{thm:inadmissibility}`)
under standard Lean axioms.

## Source correspondence (`rev2.tex`)

- Monotone optimal efficiency: `optEffMon`, `optEffMon_def`,
  `exists_isOptimal_eff_monotoneDesigns`, `eff_eq_optEffMon_of_isOptimal`,
  `eff_eq_optEffMon_of_isOptimal_psiD`.
- RCT and Cauchy–Schwarz two-level domination (§5.2 `rev2.tex:1990-2002`): `twoLevelDesign_const`,
  `eff_const_design`, `twoLevelDesign_rct_properties`, `integral_Ici_id_sq_le`,
  `exists_monotone_dominating_rct_neg_of_tail`, `tail_condition_of_unbounded`,
  `tail_condition_of_symmetricPositiveDensity`.
- Theorem 4 (`\label{thm:inadmissibility}`, `rev2.tex:1761-1773`,
  Appendix E `rev2.tex:2522-2598`): `exists_monotone_dominating_rct`,
  `exists_monotone_dominating_rct_of_symmetricPositiveDensity`.
-/

public section

namespace Papers.arxiv_2202_12511

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Monotone Optimal Efficiency API -/

section MonotoneOptEff

/-- Optimal constrained `eff` value over `monotoneDesigns` at `(zBar, xzBar)`. -/
noncomputable def optEffMon (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ :=
  effOfMoments (∫ x, x ^ 2 ∂μ) zBar xzBar
    (optX2ZEff zBar xzBar (IMonMin μ zBar xzBar) (IMonMax μ zBar xzBar))

theorem optEffMon_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    optEffMon μ zBar xzBar =
      effOfMoments (∫ x, x ^ 2 ∂μ) zBar xzBar
        (optX2ZEff zBar xzBar (IMonMin μ zBar xzBar) (IMonMax μ zBar xzBar)) := by rfl

/-- The convex combination optimizer between `pMinMon` and `pMaxMon` at `optX2ZEff` maximizes both
`eff` over feasible monotone designs and `psiD` over feasible monotone designs with positive
information determinant, attaining efficiency `optEffMon μ zBar xzBar`. -/
theorem exists_isOptimal_eff_monotoneDesigns {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    let aOpt := optX2ZEff zBar xzBar (IMonMin μ zBar xzBar) (IMonMax μ zBar xzBar)
    let pOpt := convexCombinationOptimizer μ (pMinMon μ zBar xzBar) (pMaxMon μ zBar xzBar) aOpt
    IsFeasibleFor μ monotoneDesigns zBar xzBar pOpt ∧
      0 < (infoMatrix μ pOpt).det ∧
      (∀ q, IsFeasibleFor μ monotoneDesigns zBar xzBar q → eff μ q ≤ eff μ pOpt) ∧
      IsOptimalDesign μ (monotoneDesigns ∩ {q | 0 < (infoMatrix μ q).det}) psiD
        zBar xzBar pOpt ∧
      eff μ pOpt = optEffMon μ zBar xzBar := by
  have hz_mem : zBar ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_feasibleInputSpace_iff] at hq; exact ⟨hq.1, hq.2.1⟩
  have hz_abs : |zBar| < 1 := abs_lt.mpr hz_mem
  have hm11 : 0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := schurM_00_pos_of_noAtoms hμ hq
  let aOpt := optX2ZEff zBar xzBar (IMonMin μ zBar xzBar) (IMonMax μ zBar xzBar)
  let pOpt := convexCombinationOptimizer μ (pMinMon μ zBar xzBar) (pMaxMon μ zBar xzBar) aOpt
  have ha_lo : ex2z μ (pMinMon μ zBar xzBar) ≤ aOpt := by
    rw [← IMonMin_def]
    exact (optX2ZEff_mem_Icc (IMonMin_le_IMonMax hμ hq)).1
  have ha_hi : aOpt ≤ ex2z μ (pMaxMon μ zBar xzBar) := by
    rw [← IMonMax_def]
    exact (optX2ZEff_mem_Icc (IMonMin_le_IMonMax hμ hq)).2
  obtain ⟨hpOpt_feas, hpOpt_ex2z⟩ := convexCombinationOptimizer_feasible_and_ex2z hμ
    monotoneDesigns_subset_allDesigns convex_monotoneDesigns (pMinMon_isFeasibleFor hμ hq)
    (pMaxMon_isFeasibleFor hμ hq) ha_lo ha_hi
  have hpOpt_det : 0 < (infoMatrix μ pOpt).det :=
    infoMatrix_det_pos_of_noAtoms hμ (monotoneDesigns_subset_allDesigns hpOpt_feas.mem)
      (by rw [hpOpt_feas.ez_eq]; exact hz_mem)
  have hpOpt_eff : ∀ q, IsFeasibleFor μ monotoneDesigns zBar xzBar q → eff μ q ≤ eff μ pOpt := by
    intro q hqf
    have hq_mem : ex2z μ q ∈ Icc (IMonMin μ zBar xzBar) (IMonMax μ zBar xzBar) := by
      rw [← attainableX2Z_monotoneDesigns_eq_Icc hμ hq]
      exact mem_attainableX2Z_iff.mpr ⟨q, hqf, rfl⟩
    have hdist := (optX2ZEff_unique_maximizer (zBar := zBar) (xzBar := xzBar) hq_mem).1
    dsimp only [aOpt] at hpOpt_ex2z
    rw [← hpOpt_ex2z] at hdist
    exact (eff_le_of_aStar hμ hz_abs hm11 hqf.ez_eq hqf.exz_eq
      hpOpt_feas.ez_eq hpOpt_feas.exz_eq).1.mpr hdist
  have hpOpt_psiD :
      IsOptimalDesign μ (monotoneDesigns ∩ {q | 0 < (infoMatrix μ q).det}) psiD
        zBar xzBar pOpt := by
    refine (dOptimality_iff_eff hμ monotoneDesigns hm11).mpr
      ⟨isFeasibleFor_iff.mpr ⟨⟨hpOpt_feas.mem, hpOpt_det⟩, hpOpt_feas.ez_eq, hpOpt_feas.exz_eq⟩,
        fun q hqf ↦ hpOpt_eff q (isFeasibleFor_iff.mpr ⟨hqf.mem.1, hqf.ez_eq, hqf.exz_eq⟩)⟩
  have hpOpt_val : eff μ pOpt = optEffMon μ zBar xzBar := by
    rw [eff_eq_effOfMoments hμ pOpt, hpOpt_feas.ez_eq, hpOpt_feas.exz_eq, hpOpt_ex2z,
      optEffMon_def]
  exact ⟨hpOpt_feas, hpOpt_det, hpOpt_eff, hpOpt_psiD, hpOpt_val⟩

theorem eff_eq_optEffMon_of_isOptimal {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hpf : IsFeasibleFor μ monotoneDesigns zBar xzBar p)
    (hp_max : ∀ q, IsFeasibleFor μ monotoneDesigns zBar xzBar q → eff μ q ≤ eff μ p) :
    eff μ p = optEffMon μ zBar xzBar := by
  obtain ⟨hpOpt_feas, _, hpOpt_max, _, hpOpt_val⟩ := exists_isOptimal_eff_monotoneDesigns hμ hq
  exact le_antisymm (hpOpt_max p hpf) (hp_max _ hpOpt_feas) |>.trans hpOpt_val

theorem eff_eq_optEffMon_of_isOptimal_psiD {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ}
    (hp_opt : IsOptimalDesign μ (monotoneDesigns ∩ {q | 0 < (infoMatrix μ q).det}) psiD
      zBar xzBar p) :
    eff μ p = optEffMon μ zBar xzBar := by
  have hm11 : 0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := schurM_00_pos_of_noAtoms hμ hq
  obtain ⟨hp_feas, hp_max⟩ := (dOptimality_iff_eff hμ monotoneDesigns hm11).mp hp_opt
  obtain ⟨hpOpt_feas, hpOpt_det, hpOpt_eff, _, hpOpt_val⟩ :=
    exists_isOptimal_eff_monotoneDesigns hμ hq
  have hpOpt_feas' :
      IsFeasibleFor μ (monotoneDesigns ∩ {q | 0 < (infoMatrix μ q).det}) zBar xzBar _ :=
    isFeasibleFor_iff.mpr ⟨⟨hpOpt_feas.mem, hpOpt_det⟩, hpOpt_feas.ez_eq, hpOpt_feas.exz_eq⟩
  have hp_feas' : IsFeasibleFor μ monotoneDesigns zBar xzBar p :=
    isFeasibleFor_iff.mpr ⟨hp_feas.mem.1, hp_feas.ez_eq, hp_feas.exz_eq⟩
  exact le_antisymm (hpOpt_eff p hp_feas') (hp_max _ hpOpt_feas') |>.trans hpOpt_val

end MonotoneOptEff

/-! ### 2. RCT Efficiency, Cauchy–Schwarz, and Non-Symmetric Two-Level Domination -/

section RCTAndCauchySchwarzInadmissibility

theorem twoLevelDesign_const (c : ℝ) (t : EReal) : twoLevelDesign c c t = fun _ ↦ c := by
  ext x; rw [twoLevelDesign_apply]; split_ifs <;> rfl

theorem eff_const_design {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {zBar : ℝ}
    (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    eff μ (fun _ ↦ (1 + zBar) / 2) = (∫ x, x ^ 2 ∂μ) * (1 - zBar ^ 2) := by
  have _ := hμ.isProbabilityMeasure
  have hv_ne : ∫ x, x ^ 2 ∂μ ≠ 0 := hμ.integral_sq_pos.ne'
  have h1z_ne : 1 - zBar ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have hez : ez μ (fun _ ↦ (1 + zBar) / 2) = zBar := by rw [ez_const]; ring
  have hexz : exz μ (fun _ ↦ (1 + zBar) / 2) = 0 := exz_const hμ _
  have hex2z : ex2z μ (fun _ ↦ (1 + zBar) / 2) = zBar * ∫ x, x ^ 2 ∂μ := by
    rw [ex2z_const]; ring
  rw [eff_eq_effOfMoments hμ _, hez, hexz, hex2z, effOfMoments_def, detMOfMoments_def]
  field_simp [hv_ne, h1z_ne]; ring

theorem twoLevelDesign_rct_properties {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {zBar : ℝ}
    (hz : zBar ∈ Ioo (-1 : ℝ) 1) (t : EReal) :
    let θ := (1 + zBar) / 2
    let p₁ := twoLevelDesign θ θ t
    p₁ ∈ monotoneDesigns ∧ ez μ p₁ = zBar ∧ exz μ p₁ = 0 ∧
      ex2z μ p₁ = zBar * ∫ x, x ^ 2 ∂μ ∧ eff μ p₁ = (∫ x, x ^ 2 ∂μ) * (1 - zBar ^ 2) := by
  have _ := hμ.isProbabilityMeasure
  dsimp only
  rw [twoLevelDesign_const]
  refine ⟨mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_const ⟨by linarith [hz.1],
    by linarith [hz.2]⟩), by rw [ez_const]; ring, exz_const hμ _,
    by rw [ex2z_const]; ring, eff_const_design hμ hz⟩

/-- Elementary Cauchy–Schwarz inequality on `Ici t`, proved by integrating `(x - y)^2 ≥ 0`. -/
theorem integral_Ici_id_sq_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable id μ) (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) (t : ℝ) :
    (∫ x in Ici t, x ∂μ) ^ 2 ≤ μ.real (Ici t) * ∫ x in Ici t, x ^ 2 ∂μ := by
  have hid' : Integrable (fun x : ℝ ↦ x) μ := hid
  set q := μ.real (Ici t)
  set u := ∫ x in Ici t, x ∂μ
  set T₂ := ∫ x in Ici t, x ^ 2 ∂μ
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Ici t)) with hq0 | hq_pos
  · have hμ0 : μ (Ici t) = 0 := by
      rw [measureReal_def] at hq0
      exact (ENNReal.toReal_eq_zero_iff _).mp hq0.symm |>.resolve_right (measure_ne_top μ _)
    have hu0 : u = 0 := by simp [u, Measure.restrict_zero_set hμ0]
    rw [hu0, zero_pow two_ne_zero]
    exact mul_nonneg measureReal_nonneg
      (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _)
  · set y := u / q
    have hnn : 0 ≤ ∫ x in Ici t, (x - y) ^ 2 ∂μ :=
      setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
    have hrew : (fun x : ℝ ↦ (x - y) ^ 2) = fun x ↦ (x ^ 2 - (2 * y) * x) + y ^ 2 := by
      ext x; ring
    have hi1 : IntegrableOn (fun x : ℝ ↦ x ^ 2 - (2 * y) * x) (Ici t) μ :=
      hsq.integrableOn.sub (hid'.integrableOn.const_mul (2 * y))
    have hint : ∫ x in Ici t, (x - y) ^ 2 ∂μ = T₂ - 2 * y * u + y ^ 2 * q := by
      rw [hrew, integral_add hi1 integrableOn_const,
        integral_sub hsq.integrableOn (hid'.integrableOn.const_mul (2 * y)), integral_const_mul,
        setIntegral_const, smul_eq_mul, mul_comm]
      dsimp [u, T₂, q]; ring
    rw [hint] at hnn
    have halg : T₂ - 2 * y * u + y ^ 2 * q = T₂ - u ^ 2 / q := by
      dsimp [y]; field_simp [hq_pos.ne']; ring
    rw [halg] at hnn
    exact (div_le_iff₀ hq_pos).mp (sub_nonneg.mp hnn) |>.trans_eq (mul_comm _ _)

private lemma detMOfMoments_sub_rct (v z w d : ℝ) (hv : v ≠ 0) :
    detMOfMoments v z w (z * v + d) - v * (1 - z ^ 2) * (1 - z ^ 2 - w ^ 2 / v) =
      d * (2 * (-z) * (1 - z ^ 2) - 2 * z * w ^ 2 / v) - d ^ 2 * (1 - z ^ 2) / v -
        w ^ 2 * (1 + 3 * z ^ 2 - w ^ 2 / v) := by
  rw [detMOfMoments_def]; field_simp [hv]; ring

private lemma twoLevelDesign_upper_moments {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar t : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hF_lo : (1 - zBar) / 2 < cdf μ t) :
    let ℓ := 1 - (1 - zBar) / (2 * cdf μ t)
    let p₂ := twoLevelDesign ℓ 1 (t : EReal)
    let F := cdf μ t
    let q := μ.real (Ici t)
    let T₁ := ∫ x in Ici t, x ∂μ
    let T₂ := ∫ x in Ici t, x ^ 2 ∂μ
    let v := ∫ x, x ^ 2 ∂μ
    p₂ ∈ monotoneDesigns ∧ ez μ p₂ = zBar ∧
      exz μ p₂ = ((1 - zBar) / F) * T₁ ∧
      ex2z μ p₂ = zBar * v + ((1 - zBar) / F) * (T₂ - v * q) := by
  have _ := hμ.isProbabilityMeasure
  have hid' : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable_id
  dsimp only
  set F := cdf μ t
  set q := μ.real (Ici t)
  set T₁ := ∫ x in Ici t, x ∂μ
  set T₂ := ∫ x in Ici t, x ^ 2 ∂μ
  set v := ∫ x, x ^ 2 ∂μ
  set ℓ := 1 - (1 - zBar) / (2 * F)
  set p₂ := twoLevelDesign ℓ 1 (t : EReal)
  have h1z : 0 < 1 - zBar := by linarith [hz.2]
  have hF_pos : 0 < F := lt_trans (half_pos h1z) hF_lo
  have hℓ_pos : 0 < ℓ := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hℓ_lt : ℓ < 1 := by
    rw [sub_lt_self_iff]; positivity
  have hp₂_mem : p₂ ∈ monotoneDesigns := mem_monotoneDesigns_iff.mpr
    (isMonotoneRandomizedTest_twoLevelDesign ⟨hℓ_pos.le, hℓ_lt.le⟩ ⟨zero_le_one, le_rfl⟩
      hℓ_lt.le _)
  have hq_eq : q = 1 - F := by
    dsimp [q, F]
    rw [← measureReal_congr Ioi_ae_eq_Ici, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hIio_real : μ.real (Iio t) = F := by
    rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  have hp₂_eq : p₂ = fun x ↦ 1 - (1 - ℓ) * (Iio t).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x; simp only [p₂, twoLevelDesign_coe, Set.indicator_apply, mem_Iio]
    split_ifs <;> ring
  have hdisj : Disjoint (Iio t) (Ici t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (mem_Iio.mp h1) (mem_Ici.mp h2)
  have hIio_id : ∫ x in Iio t, x ∂μ = -T₁ := by
    have hsum := setIntegral_union hdisj measurableSet_Ici hid'.integrableOn hid'.integrableOn
    rw [Set.Iio_union_Ici, setIntegral_univ] at hsum
    have hid0 : ∫ x, x ∂μ = 0 := hμ.integral_id_eq_zero
    dsimp [T₁]; linarith
  have hIio_sq : ∫ x in Iio t, x ^ 2 ∂μ = v - T₂ := by
    have hsum := setIntegral_union hdisj measurableSet_Ici hμ.integrable_sq.integrableOn
      hμ.integrable_sq.integrableOn
    rw [Set.Iio_union_Ici, setIntegral_univ] at hsum
    dsimp [v, T₂]; linarith
  have h1ℓ : 1 - ℓ = (1 - zBar) / (2 * F) := by dsimp [ℓ]; ring
  have hez_eq : ez μ p₂ = zBar := by
    have hi : Integrable (fun x ↦ (1 - ℓ) * (Iio t).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul (1 - ℓ)
    rw [ez_def, hp₂_eq, integral_sub (integrable_const 1) hi, integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_const_mul,
      show (fun _ : ℝ ↦ (1 : ℝ)) = (1 : ℝ → ℝ) by rfl,
      integral_indicator_one measurableSet_Iio, hIio_real, h1ℓ]
    field_simp [hF_pos.ne']; ring
  have hexz_eq : exz μ p₂ = ((1 - zBar) / F) * T₁ := by
    have hx_eq : (fun x : ℝ ↦ x * p₂ x) =
        fun x ↦ x - (1 - ℓ) * (Iio t).indicator (fun y : ℝ ↦ y) x := by
      ext x; rw [hp₂_eq]; simp only [Set.indicator_apply]; split_ifs <;> ring
    have hi : Integrable (fun x ↦ (1 - ℓ) * (Iio t).indicator (fun y : ℝ ↦ y) x) μ :=
      (hid'.indicator measurableSet_Iio).const_mul (1 - ℓ)
    rw [exz_eq_two_mul_integral hμ, hx_eq, integral_sub hid' hi,
      show ∫ x : ℝ, x ∂μ = 0 from hμ.integral_id_eq_zero, integral_const_mul,
      integral_indicator measurableSet_Iio, hIio_id, h1ℓ]
    field_simp [hF_pos.ne']; ring
  have hex2z_eq : ex2z μ p₂ = zBar * v + ((1 - zBar) / F) * (T₂ - v * q) := by
    have hx2_eq : (fun x : ℝ ↦ x ^ 2 * p₂ x) =
        fun x ↦ x ^ 2 - (1 - ℓ) * (Iio t).indicator (fun y : ℝ ↦ y ^ 2) x := by
      ext x; rw [hp₂_eq]; simp only [Set.indicator_apply]; split_ifs <;> ring
    have hi : Integrable (fun x ↦ (1 - ℓ) * (Iio t).indicator (fun y : ℝ ↦ y ^ 2) x) μ :=
      (hμ.integrable_sq.indicator measurableSet_Iio).const_mul (1 - ℓ)
    rw [ex2z_def, hx2_eq, integral_sub hμ.integrable_sq hi, integral_const_mul,
      integral_indicator measurableSet_Iio, hIio_sq, h1ℓ, hq_eq]
    change 2 * (v - (1 - zBar) / (2 * F) * (v - T₂)) - v = _
    field_simp [hF_pos.ne']; ring
  exact ⟨hp₂_mem, hez_eq, hexz_eq, hex2z_eq⟩

private lemma rct_domination_ineq {v z q T₁ T₂ c δ t₀ : ℝ}
    (hv : 0 < v) (hz : z ∈ Ioo (-1 : ℝ) 0) (ht₀ : 0 < t₀) (hvt : v < t₀ ^ 2)
    (hq0 : 0 < q) (hqδ : q < δ) (hT₂_ge : t₀ ^ 2 * q ≤ T₂) (hT₂_lt : T₂ < δ)
    (hcs : T₁ ^ 2 ≤ q * T₂) (hc_gt : 1 - z < c) (hc_lt : c < 2)
    (hδ_le_1 : δ ≤ 1) (hδ_le_v : δ ≤ v * (1 - z ^ 2) / 8)
    (hδ_le_KB : δ ≤ (2 * (-z) * (1 - z ^ 2) * (1 - z) * (1 - v / t₀ ^ 2)) /
      (2 * (4 * ((1 - z ^ 2) / v + (1 + 3 * z ^ 2))))) :
    0 < 1 - z ^ 2 - (c * T₁) ^ 2 / v ∧
      v * (1 - z ^ 2) * (1 - z ^ 2 - (c * T₁) ^ 2 / v) <
        detMOfMoments v z (c * T₁) (z * v + c * (T₂ - v * q)) := by
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith only [hz.1, hz.2]
  have h1z : 0 < 1 - z := by linarith [hz.2]
  have h1vt : 0 < 1 - v / t₀ ^ 2 := sub_pos.mpr ((div_lt_one (sq_pos_of_pos ht₀)).mpr hvt)
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le (mul_pos (sq_pos_of_pos ht₀) hq0) hT₂_ge
  have hδ_pos : 0 < δ := hq0.trans hqδ
  have hc_pos : 0 < c := lt_trans h1z hc_gt
  have hc2_lt4 : c ^ 2 < 4 := by nlinarith only [hc_pos, hc_lt]
  set w := c * T₁
  set d := c * (T₂ - v * q)
  have hT₂_sub : (1 - v / t₀ ^ 2) * T₂ ≤ T₂ - v * q := by
    have hq_le : q ≤ T₂ / t₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos ht₀)).mpr (by linarith)
    have hvq : v * q ≤ (v / t₀ ^ 2) * T₂ := by
      calc v * q ≤ v * (T₂ / t₀ ^ 2) := mul_le_mul_of_nonneg_left hq_le hv.le
        _ = (v / t₀ ^ 2) * T₂ := by ring
    linarith
  have hd_ge : (1 - z) * (1 - v / t₀ ^ 2) * T₂ ≤ d := by
    have h1 : (1 - z) * (1 - v / t₀ ^ 2) * T₂ ≤ (1 - z) * (T₂ - v * q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hT₂_sub h1z.le
    have h2 : (1 - z) * (T₂ - v * q) ≤ c * (T₂ - v * q) :=
      mul_le_mul_of_nonneg_right hc_gt.le (le_trans (mul_nonneg h1vt.le hT₂_pos.le) hT₂_sub)
    exact h1.trans h2
  have hd_pos : 0 < d := lt_of_lt_of_le (mul_pos (mul_pos h1z h1vt) hT₂_pos) hd_ge
  have hd_le : d ≤ c * T₂ := by
    have hvq_nn : 0 ≤ v * q := mul_nonneg hv.le hq0.le
    exact mul_le_mul_of_nonneg_left (sub_le_self T₂ hvq_nn) hc_pos.le
  have hw2_le_qT2 : w ^ 2 ≤ c ^ 2 * q * T₂ := by
    rw [show w ^ 2 = c ^ 2 * T₁ ^ 2 by dsimp [w]; ring]
    calc c ^ 2 * T₁ ^ 2 ≤ c ^ 2 * (q * T₂) := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
      _ = c ^ 2 * q * T₂ := by ring
  have hw2_le_4dT2 : w ^ 2 ≤ 4 * δ * T₂ := by
    have h1 : c ^ 2 * q * T₂ ≤ 4 * q * T₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2_lt4.le hq0.le) hT₂_pos.le
    have h2 : 4 * q * T₂ ≤ 4 * δ * T₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hT₂_pos.le
    exact hw2_le_qT2.trans (h1.trans h2)
  have hw2_le_half : w ^ 2 ≤ v * (1 - z ^ 2) / 2 := by
    have h1 : 4 * δ * T₂ ≤ 4 * δ * δ :=
      mul_le_mul_of_nonneg_left hT₂_lt.le (by positivity)
    have h2 : 4 * δ * δ ≤ 4 * δ := by
      have : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le_1 hδ_pos.le
      linarith
    exact hw2_le_4dT2.trans (h1.trans (h2.trans (by linarith)))
  have hm00_pos : 0 < 1 - z ^ 2 - w ^ 2 / v := by
    have : w ^ 2 / v ≤ (1 - z ^ 2) / 2 := (div_le_iff₀ hv).mpr (by linarith)
    linarith
  set K := 2 * (-z) * (1 - z ^ 2) * (1 - z) * (1 - v / t₀ ^ 2)
  set B := 4 * ((1 - z ^ 2) / v + (1 + 3 * z ^ 2))
  have hB : 0 < B := by positivity
  have hterm1 : T₂ * K ≤ d * (2 * (-z) * (1 - z ^ 2) - 2 * z * w ^ 2 / v) := by
    have hzw : 0 ≤ -(2 * z * w ^ 2 / v) := by
      have : 0 ≤ (-z) * w ^ 2 := mul_nonneg (neg_pos.mpr hz.2).le (sq_nonneg w)
      simpa only [show -(2 * z * w ^ 2 / v) = 2 * (-z) * w ^ 2 / v by ring] using
        div_nonneg (by linarith) hv.le
    have h1 : T₂ * K ≤ d * (2 * (-z) * (1 - z ^ 2)) := by
      have hpos : 0 < 2 * (-z) * (1 - z ^ 2) := mul_pos (mul_pos two_pos (neg_pos.mpr hz.2)) h1z2
      calc T₂ * K = ((1 - z) * (1 - v / t₀ ^ 2) * T₂) * (2 * (-z) * (1 - z ^ 2)) := by
            dsimp [K]; ring
        _ ≤ d * (2 * (-z) * (1 - z ^ 2)) := mul_le_mul_of_nonneg_right hd_ge hpos.le
    have h2 : d * (2 * (-z) * (1 - z ^ 2)) ≤
        d * (2 * (-z) * (1 - z ^ 2) - 2 * z * w ^ 2 / v) :=
      mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
    exact h1.trans h2
  have hterm2 : d ^ 2 * (1 - z ^ 2) / v ≤ 4 * ((1 - z ^ 2) / v) * δ * T₂ := by
    have hd2 : d ^ 2 ≤ c ^ 2 * T₂ ^ 2 := by
      calc d ^ 2 ≤ (c * T₂) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_le 2
        _ = c ^ 2 * T₂ ^ 2 := mul_pow c T₂ 2
    have h1 : d ^ 2 ≤ 4 * δ * T₂ := by
      have hT : T₂ ^ 2 ≤ δ * T₂ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hT₂_lt.le hT₂_pos.le
      calc d ^ 2 ≤ c ^ 2 * T₂ ^ 2 := hd2
        _ ≤ 4 * (δ * T₂) := mul_le_mul hc2_lt4.le hT (sq_nonneg T₂) (by norm_num)
        _ = 4 * δ * T₂ := by ring
    have h2 : 0 < (1 - z ^ 2) / v := div_pos h1z2 hv
    calc d ^ 2 * (1 - z ^ 2) / v = d ^ 2 * ((1 - z ^ 2) / v) := by ring
      _ ≤ (4 * δ * T₂) * ((1 - z ^ 2) / v) := mul_le_mul_of_nonneg_right h1 h2.le
      _ = 4 * ((1 - z ^ 2) / v) * δ * T₂ := by ring
  have hterm3 : w ^ 2 * (1 + 3 * z ^ 2 - w ^ 2 / v) ≤ 4 * (1 + 3 * z ^ 2) * δ * T₂ := by
    have hwv : 0 ≤ w ^ 2 / v := div_nonneg (sq_nonneg w) hv.le
    have h1 : w ^ 2 * (1 + 3 * z ^ 2 - w ^ 2 / v) ≤ w ^ 2 * (1 + 3 * z ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg w)
    have h2 : w ^ 2 * (1 + 3 * z ^ 2) ≤ (4 * δ * T₂) * (1 + 3 * z ^ 2) :=
      mul_le_mul_of_nonneg_right hw2_le_4dT2 (by positivity)
    exact h1.trans (h2.trans_eq (by ring))
  refine ⟨hm00_pos, ?_⟩
  rw [← sub_pos, detMOfMoments_sub_rct v z w d hv.ne']
  have hKB : B * δ ≤ K / 2 := by
    have := (le_div_iff₀ (mul_pos two_pos hB)).mp hδ_le_KB
    linarith
  have hK_pos : 0 < K := by
    dsimp [K]; have : 0 < -z := neg_pos.mpr hz.2; positivity
  have hlower : T₂ * (K - B * δ) ≤
      d * (2 * (-z) * (1 - z ^ 2) - 2 * z * w ^ 2 / v) - d ^ 2 * (1 - z ^ 2) / v -
        w ^ 2 * (1 + 3 * z ^ 2 - w ^ 2 / v) := by
    dsimp [B]; linarith
  exact lt_of_lt_of_le (mul_pos hT₂_pos (by linarith)) hlower

/-- Non-symmetric Cauchy–Schwarz monotone inadmissibility for `zBar ∈ (-1, 0)` under a
second-moment tail domination hypothesis (`htail`). -/
theorem exists_monotone_dominating_rct_neg_of_tail {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0)
    (htail : ∃ t₀ : ℝ, 0 < t₀ ∧ ∫ x, x ^ 2 ∂μ < t₀ ^ 2 ∧
      ∀ δ > 0, ∃ t ≥ t₀, cdf μ t ∈ Ioo (1 - δ) 1 ∧ ∫ x in Ici t, x ^ 2 ∂μ < δ) :
    ∃ p₂ ∈ monotoneDesigns, ez μ p₂ = zBar ∧
      eff μ (fun _ ↦ (1 + zBar) / 2) < eff μ p₂ ∧ 0 < exz μ p₂ := by
  have _ := hμ.isProbabilityMeasure
  obtain ⟨t₀, ht₀, hv_lt, hδ_spec⟩ := htail
  set v := ∫ x, x ^ 2 ∂μ
  have hv_pos : 0 < v := hμ.integral_sq_pos
  have hz_full : zBar ∈ Ioo (-1 : ℝ) 1 := ⟨hz.1, hz.2.trans zero_lt_one⟩
  have h1z2 : 0 < 1 - zBar ^ 2 := by nlinarith [hz_full.1, hz_full.2]
  have h1z : 0 < 1 - zBar := by linarith [hz.2]
  have h1vt : 0 < 1 - v / t₀ ^ 2 := sub_pos.mpr ((div_lt_one (sq_pos_of_pos ht₀)).mpr hv_lt)
  let K : ℝ := 2 * (-zBar) * (1 - zBar ^ 2) * (1 - zBar) * (1 - v / t₀ ^ 2)
  have hK : 0 < K := by dsimp [K]; have : 0 < -zBar := neg_pos.mpr hz.2; positivity
  let B : ℝ := 4 * ((1 - zBar ^ 2) / v + (1 + 3 * zBar ^ 2))
  have hB : 0 < B := by positivity
  let δ : ℝ := min ((1 + zBar) / 2) (min (K / (2 * B)) (min 1 (v * (1 - zBar ^ 2) / 8)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith [hz.1]) (lt_min (div_pos hK (mul_pos two_pos hB))
      (lt_min zero_lt_one (div_pos (mul_pos hv_pos h1z2) (by norm_num))))
  obtain ⟨t, ht₀t, hcdf_mem, hT₂_lt⟩ := hδ_spec δ hδ_pos
  have hδ_le_half : δ ≤ (1 + zBar) / 2 := min_le_left _ _
  have hδ_le_KB : δ ≤ K / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_1 : δ ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_v : δ ≤ v * (1 - zBar ^ 2) / 8 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hF_lo : (1 - zBar) / 2 < cdf μ t := by linarith [hcdf_mem.1]
  have hF_pos : 0 < cdf μ t := by linarith [hz.2]
  have hq_eq : μ.real (Ici t) = 1 - cdf μ t := by
    rw [← measureReal_congr Ioi_ae_eq_Ici, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hq_pos : 0 < μ.real (Ici t) := by linarith [hcdf_mem.2]
  have hq_lt : μ.real (Ici t) < δ := by linarith [hcdf_mem.1]
  have hc_gt : 1 - zBar < (1 - zBar) / cdf μ t :=
    (lt_div_iff₀ hF_pos).mpr (by nlinarith [hcdf_mem.2])
  have hc_lt2 : (1 - zBar) / cdf μ t < 2 := (div_lt_iff₀ hF_pos).mpr (by linarith [hz.2])
  have hc_pos : 0 < (1 - zBar) / cdf μ t := lt_trans h1z hc_gt
  obtain ⟨hp₂_mem, hp₂_ez, hp₂_exz, hp₂_ex2z⟩ :=
    twoLevelDesign_upper_moments hμ hz_full hF_lo
  have hT₁_ge : t₀ * μ.real (Ici t) ≤ ∫ x in Ici t, x ∂μ := by
    have hle := setIntegral_mono_on (integrableOn_const (C := t₀))
      (hμ.integrable_id : Integrable (fun x : ℝ ↦ x) μ).integrableOn
      measurableSet_Ici fun x (hx : t ≤ x) ↦ ht₀t.trans hx
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have hT₂_ge : t₀ ^ 2 * μ.real (Ici t) ≤ ∫ x in Ici t, x ^ 2 ∂μ := by
    have hle := setIntegral_mono_on (integrableOn_const (C := t₀ ^ 2))
      hμ.integrable_sq.integrableOn measurableSet_Ici
      fun x (hx : t ≤ x) ↦ by nlinarith [ht₀t.trans hx]
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have hw_pos : 0 < exz μ (twoLevelDesign (1 - (1 - zBar) / (2 * cdf μ t)) 1 (t : EReal)) := by
    rw [hp₂_exz]
    exact mul_pos hc_pos (lt_of_lt_of_le (mul_pos ht₀ hq_pos) hT₁_ge)
  have hcs : (∫ x in Ici t, x ∂μ) ^ 2 ≤ μ.real (Ici t) * ∫ x in Ici t, x ^ 2 ∂μ :=
    integral_Ici_id_sq_le hμ.integrable_id hμ.integrable_sq t
  obtain ⟨hm00_pos, hdet_lt⟩ := rct_domination_ineq hv_pos hz ht₀ hv_lt hq_pos hq_lt hT₂_ge hT₂_lt
    hcs hc_gt hc_lt2 hδ_le_1 hδ_le_v hδ_le_KB
  refine ⟨_, hp₂_mem, hp₂_ez, ?_, hw_pos⟩
  rw [eff_const_design hμ hz_full, eff_eq_effOfMoments hμ _, hp₂_ez, hp₂_exz, hp₂_ex2z,
    effOfMoments_def]
  exact (lt_div_iff₀ hm00_pos).mpr hdet_lt

/-- The unbounded-support tail hypothesis (`tail_condition_of_unbounded`) for `centeredWeibull`
and other right-unbounded centered laws. -/
theorem tail_condition_of_unbounded {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hv : ∫ x, x ^ 2 ∂μ < t₀ ^ 2) (hcdf : ∀ t : ℝ, cdf μ t < 1) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∫ x, x ^ 2 ∂μ < t₁ ^ 2 ∧
      ∀ δ > 0, ∃ t ≥ t₁, cdf μ t ∈ Ioo (1 - δ) 1 ∧ ∫ x in Ici t, x ^ 2 ∂μ < δ := by
  have _ := hμ.isProbabilityMeasure
  refine ⟨t₀, ht₀, hv, fun δ hδ ↦ ?_⟩
  have htail_lim : Tendsto (fun t : ℝ ↦ ∫ x in Ici t, x ^ 2 ∂μ) atTop (𝓝 0) := by
    have hEq : (fun t : ℝ ↦ ∫ x in Ici t, x ^ 2 ∂μ) =
        fun t ↦ (∫ x, x ^ 2 ∂μ) - ∫ x in Iio t, x ^ 2 ∂μ := by
      ext t
      have hdisj : Disjoint (Iio t) (Ici t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (mem_Iio.mp h1) (mem_Ici.mp h2)
      have hsum := setIntegral_union hdisj measurableSet_Ici hμ.integrable_sq.integrableOn
        hμ.integrable_sq.integrableOn
      rw [Set.Iio_union_Ici, setIntegral_univ] at hsum
      linarith
    have hIio_lim : Tendsto (fun t : ℝ ↦ ∫ x in Iio t, x ^ 2 ∂μ) atTop (𝓝 (∫ x, x ^ 2 ∂μ)) := by
      have hlo : ∀ t : ℝ, ∫ x in Iic (t - 1), x ^ 2 ∂μ ≤ ∫ x in Iio t, x ^ 2 ∂μ := fun t ↦
        setIntegral_mono_set hμ.integrable_sq.integrableOn
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hx ↦ lt_of_le_of_lt hx (by linarith))
      have hhi : ∀ t : ℝ, ∫ x in Iio t, x ^ 2 ∂μ ≤ ∫ x, x ^ 2 ∂μ := fun t ↦ by
        rw [← setIntegral_univ (f := fun x : ℝ ↦ x ^ 2) (μ := μ)]
        exact setIntegral_mono_set (s := Iio t) (t := univ) hμ.integrable_sq.integrableOn
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ _ ↦ mem_univ _)
      have hsub : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        ((tendsto_integral_Iic_atTop hμ.integrable_sq).comp hsub) tendsto_const_nhds hlo hhi
    rw [hEq]
    have hsub := (tendsto_const_nhds (x := ∫ x, x ^ 2 ∂μ)).sub hIio_lim
    rwa [sub_self] at hsub
  have hev : ∀ᶠ t : ℝ in atTop,
      t₀ ≤ t ∧ 1 - δ < cdf μ t ∧ ∫ x in Ici t, x ^ 2 ∂μ < δ :=
    (eventually_ge_atTop t₀).and
      (((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds (by linarith))).and
        (htail_lim.eventually (eventually_lt_nhds hδ)))
  obtain ⟨t, ht_ge, hcdf_gt, hT_lt⟩ := hev.exists
  exact ⟨t, ht_ge, ⟨hcdf_gt, hcdf t⟩, hT_lt⟩

/-- The tail domination hypothesis derived from `IsSymmetricPositiveDensity` and the upper
support variance condition. -/
theorem tail_condition_of_symmetricPositiveDensity {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I)
    (hb_pos : BddAbove I → ∫ x, x ^ 2 ∂μ < (sSup I) ^ 2) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∫ x, x ^ 2 ∂μ < t₀ ^ 2 ∧
      ∀ δ > 0, ∃ t ≥ t₀, cdf μ t ∈ Ioo (1 - δ) 1 ∧ ∫ x in Ici t, x ^ 2 ∂μ < δ := by
  have _ := h.isProbabilityMeasure
  have _ := h.noAtoms
  have hμ := h.isCenteredFiniteVar
  by_cases hb : BddAbove I
  · set R := sSup I
    have hR : 0 < R := h.sSup_pos hb
    have hv_lt : ∫ x, x ^ 2 ∂μ < R ^ 2 := hb_pos hb
    have hIoo_0R : ∀ᶠ t : ℝ in 𝓝[<] R, t ∈ Ioo 0 R := Ioo_mem_nhdsLT hR
    have ht₀_ev : ∀ᶠ t : ℝ in 𝓝[<] R, (∫ x, x ^ 2 ∂μ) < t ^ 2 ∧ t ∈ Ioo 0 R :=
      (((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (eventually_gt_nhds hv_lt)).and hIoo_0R
    obtain ⟨t₀, hv_t₀, ht₀_mem⟩ := ht₀_ev.exists
    refine ⟨t₀, ht₀_mem.1, hv_t₀, fun δ hδ ↦ ?_⟩
    have hcdf_lim : Tendsto (cdf μ) (𝓝[<] R) (𝓝 1) := by
      rw [← (h.cdf_interval_bounds hb).2.1 R le_rfl]
      exact h.continuous_cdf.continuousWithinAt
    have htail_lim : Tendsto (fun t : ℝ ↦ ∫ x in Ici t, x ^ 2 ∂μ) (𝓝[<] R) (𝓝 0) := by
      have hEq : (fun t : ℝ ↦ ∫ x in Ici t, x ^ 2 ∂μ) =
          fun t ↦ (∫ x, x ^ 2 ∂μ) - ∫ x in Iio t, x ^ 2 ∂μ := by
        ext t
        have hdisj : Disjoint (Iio t) (Ici t) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (mem_Iio.mp h1) (mem_Ici.mp h2)
        have hsum := setIntegral_union hdisj measurableSet_Ici hμ.integrable_sq.integrableOn
          hμ.integrable_sq.integrableOn
        rw [Set.Iio_union_Ici, setIntegral_univ] at hsum
        linarith
      rw [hEq]
      have hsub :=
        (tendsto_const_nhds (x := ∫ x, x ^ 2 ∂μ)).sub (h.tendsto_integral_Iio_sq_nhdsLT_sSup hb)
      rwa [sub_self] at hsub
    have hIoo_t0R : ∀ᶠ t : ℝ in 𝓝[<] R, t ∈ Ioo t₀ R := Ioo_mem_nhdsLT ht₀_mem.2
    have hev : ∀ᶠ t : ℝ in 𝓝[<] R,
        t ∈ Ioo t₀ R ∧ 1 - δ < cdf μ t ∧ ∫ x in Ici t, x ^ 2 ∂μ < δ :=
      hIoo_t0R.and
        ((hcdf_lim.eventually (eventually_gt_nhds (by linarith))).and
          (htail_lim.eventually (eventually_lt_nhds hδ)))
    obtain ⟨t, ht_mem, hcdf_gt, hT_lt⟩ := hev.exists
    have hcdf_lt : cdf μ t < 1 :=
      ((h.cdf_interval_bounds hb).2.2 t ⟨by linarith [ht₀_mem.1, ht_mem.1], ht_mem.2⟩).2
    exact ⟨t, ht_mem.1.le, ⟨hcdf_gt, hcdf_lt⟩, hT_lt⟩
  · have hI : I = univ := h.eq_univ_of_not_bddAbove hb
    have hcdf_lt : ∀ t : ℝ, cdf μ t < 1 := fun t ↦
      (h.cdf_mem_Ioo_of_mem (hI ▸ mem_univ t)).2
    have hv_pos : 0 < ∫ x, x ^ 2 ∂μ := hμ.integral_sq_pos
    exact tail_condition_of_unbounded hμ (by positivity : 0 < 1 + ∫ x, x ^ 2 ∂μ)
      (by nlinarith) hcdf_lt

end RCTAndCauchySchwarzInadmissibility

/-! ### 3. Theorem 4: Monotone Inadmissibility of the RCT -/

section Theorem4

private lemma reflectDesign_eff_and_moments {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [μ.IsNegInvariant] {q : ℝ → ℝ} (hq : q ∈ monotoneDesigns) :
    let p : ℝ → ℝ := fun x ↦ 1 - q (-x)
    p ∈ monotoneDesigns ∧ ez μ p = -ez μ q ∧ exz μ p = exz μ q ∧
      ex2z μ p = -ex2z μ q ∧ eff μ p = eff μ q := by
  have _ := hμ.isProbabilityMeasure
  have hid' : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable_id
  have hqM := mem_monotoneDesigns_iff.mp hq
  have hqR := hqM.isRandomizedTest
  set p : ℝ → ℝ := fun x ↦ 1 - q (-x)
  have hp_meas : Measurable p := measurable_const.sub (hqR.measurable.comp measurable_neg)
  have hpR : IsRandomizedTest p := isRandomizedTest_iff.mpr
    ⟨hp_meas, fun x ↦ ⟨sub_nonneg.mpr (hqR.le_one (-x)), by linarith [hqR.nonneg (-x)]⟩⟩
  have hp_mem : p ∈ monotoneDesigns := mem_monotoneDesigns_iff.mpr
    (isMonotoneRandomizedTest_iff.mpr
      ⟨hpR, fun _ _ hxy ↦ sub_le_sub_left (hqM.monotone (neg_le_neg hxy)) 1⟩)
  have hneg : μ.map Neg.neg = μ := by
    rw [← Measure.neg_def]; exact Measure.IsNegInvariant.neg_eq_self
  have hp_ez : ez μ p = -ez μ q := by
    rw [ez_def, ez_def]
    have hint : ∫ x, p x ∂μ = 1 - ∫ x, q x ∂μ := by
      conv_lhs => rw [← hneg]
      rw [integral_map measurable_neg.aemeasurable
        (by rw [hneg]; exact (hpR.integrable μ).aestronglyMeasurable)]
      have hrew : (fun x : ℝ ↦ p (-x)) = fun x ↦ 1 - q x := by ext x; simp [p]
      rw [hrew, integral_sub (integrable_const 1) (hqR.integrable μ), integral_const,
        probReal_univ, smul_eq_mul, mul_one]
    rw [hint]; ring
  have hp_exz : exz μ p = exz μ q := by
    rw [exz_eq_two_mul_integral hμ, exz_eq_two_mul_integral hμ]
    have hint : ∫ x, x * p x ∂μ = ∫ x, x * q x ∂μ := by
      conv_lhs => rw [← hneg]
      rw [integral_map measurable_neg.aemeasurable
        (by rw [hneg]; exact (exz_integrable hμ hpR).aestronglyMeasurable)]
      have hrew : (fun x : ℝ ↦ (-x) * p (-x)) = fun x ↦ -x + x * q x := by
        ext x; dsimp [p]; rw [neg_neg]; ring
      have hid_neg : Integrable (fun x : ℝ ↦ -x) μ := hid'.neg
      rw [hrew, integral_add hid_neg (exz_integrable hμ hqR),
        show (∫ x : ℝ, -x ∂μ) = -∫ x : ℝ, x ∂μ from integral_neg _,
        show ∫ x : ℝ, x ∂μ = 0 from hμ.integral_id_eq_zero, neg_zero, zero_add]
    rw [hint]
  have hp_ex2z : ex2z μ p = -ex2z μ q := by
    rw [ex2z_def, ex2z_def]
    have hint : ∫ x, x ^ 2 * p x ∂μ = (∫ x, x ^ 2 ∂μ) - ∫ x, x ^ 2 * q x ∂μ := by
      conv_lhs => rw [← hneg]
      rw [integral_map measurable_neg.aemeasurable
        (by rw [hneg]; exact (ex2z_integrable hμ hpR).aestronglyMeasurable)]
      have hrew : (fun x : ℝ ↦ (-x) ^ 2 * p (-x)) = fun x ↦ x ^ 2 - x ^ 2 * q x := by
        ext x; dsimp [p]; rw [neg_neg]; ring
      rw [hrew, integral_sub hμ.integrable_sq (ex2z_integrable hμ hqR)]
    rw [hint]; ring
  have hp_eff : eff μ p = eff μ q := by
    rw [eff_eq_effOfMoments hμ p, eff_eq_effOfMoments hμ q, hp_ez, hp_exz, hp_ex2z,
      effOfMoments_def, effOfMoments_def, detMOfMoments_def, detMOfMoments_def]
    congr 1 <;> ring
  exact ⟨hp_mem, hp_ez, hp_exz, hp_ex2z, hp_eff⟩

/-- **Theorem 4 (`\label{thm:inadmissibility}`, `rev2.tex:1761-1773`)**:
under a symmetric positive density with `zBar ∈ (-1, 1) \ {0}` and variance strictly below the
relevant support endpoint squared, the constant RCT `p₁ = twoLevelDesign θ θ 0` with
`θ = (1 + zBar) / 2` is inadmissible among monotone designs for `(eff, exz)`. -/
theorem exists_monotone_dominating_rct {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hz0 : zBar ≠ 0)
    (hb_pos : zBar < 0 → BddAbove I → ∫ x, x ^ 2 ∂μ < (sSup I) ^ 2)
    (hb_neg : 0 < zBar → BddBelow I → ∫ x, x ^ 2 ∂μ < (sInf I) ^ 2) :
    let θ := (1 + zBar) / 2
    let p₁ := twoLevelDesign θ θ 0
    ∃ p₂ ∈ monotoneDesigns, ez μ p₂ = zBar ∧ eff μ p₁ < eff μ p₂ ∧ 0 < exz μ p₂ := by
  have _ := h.noAtoms
  have _ := h.isNegInvariant
  have hμ := h.isCenteredFiniteVar
  dsimp only
  rw [twoLevelDesign_const]
  rcases lt_or_gt_of_ne hz0 with hz_neg | hz_pos
  · exact exists_monotone_dominating_rct_neg_of_tail hμ ⟨hz.1, hz_neg⟩
      (tail_condition_of_symmetricPositiveDensity h (hb_pos hz_neg))
  · have hneg_bnd : BddAbove I → ∫ x, x ^ 2 ∂μ < (sSup I) ^ 2 := fun hb ↦ by
      rw [← neg_sq (sSup I), ← h.sInf_eq_neg_sSup]
      exact hb_neg hz_pos (h.bddBelow_iff_bddAbove.mpr hb)
    have hz_neg' : -zBar ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hz.2], neg_lt_zero.mpr hz_pos⟩
    obtain ⟨q, hq_mem, hq_ez, hq_eff, hq_exz⟩ :=
      exists_monotone_dominating_rct_neg_of_tail hμ hz_neg'
        (tail_condition_of_symmetricPositiveDensity h hneg_bnd)
    obtain ⟨hp₂_mem, hp₂_ez, hp₂_exz, _, hp₂_eff⟩ := reflectDesign_eff_and_moments hμ hq_mem
    have heff_rct : eff μ (fun _ ↦ (1 + zBar) / 2) = eff μ (fun _ ↦ (1 + -zBar) / 2) := by
      rw [eff_const_design hμ hz, eff_const_design hμ ⟨hz_neg'.1, hz_neg'.2.trans zero_lt_one⟩]
      ring
    exact ⟨fun x ↦ 1 - q (-x), hp₂_mem, by linarith, by linarith, by linarith⟩

/-- **Theorem 4 (`\label{thm:inadmissibility}`) without explicit endpoint variance hypothesis**:
under `IsSymmetricPositiveDensity μ f I`, the endpoint variance bound follows automatically from
`IsSymmetricPositiveDensity.integral_sq_lt_sSup_sq`. -/
theorem exists_monotone_dominating_rct_of_symmetricPositiveDensity {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I)
    {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) (hz0 : zBar ≠ 0) :
    let θ := (1 + zBar) / 2
    let p₁ := twoLevelDesign θ θ 0
    ∃ p₂ ∈ monotoneDesigns, ez μ p₂ = zBar ∧ eff μ p₁ < eff μ p₂ ∧ 0 < exz μ p₂ :=
  exists_monotone_dominating_rct h hz hz0
    (fun _ hb ↦ h.integral_sq_lt_sSup_sq hb)
    (fun _ hbb ↦ by
      rw [h.sInf_eq_neg_sSup, neg_sq]
      exact h.integral_sq_lt_sSup_sq (h.bddBelow_iff_bddAbove.mp hbb))

end Theorem4

end Papers.arxiv_2202_12511
