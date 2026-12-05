module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.AnnularEstimates
public import Papers.arxiv_2212_13493.RadialBarrier
public import Papers.arxiv_2212_13493.RadialCutoffSol

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for Section 3 Literal Hypotheses (`l3.4` and `l3.8`)

Standard-Lean-axioms counterexamples demonstrating why the repaired hypotheses added in
`Papers.«arxiv-2212.13493».lemma_3_4` and `Papers.«arxiv-2212.13493».lemma_3_8` are necessary:

* `Papers.«arxiv-2212.13493».not_lemma_3_4_without_r0_lower_bound`: refutes the literal lower
  endpoint `r ∈ [r₂ / σ, σ * r₁]` in Lemma 3.4 (`\label{l3.4}`, `main.tex:1854`) when
  `r₂ / σ < r₀`, showing why `max r₀ (r₂ / σ) ≤ r` is required.
* `Papers.«arxiv-2212.13493».not_lemma_3_8_without_sqrt_sigma_mul_r0`: refutes a uniform
  `M(r_*)`-dependent constant in Lemma 3.8 (`\label{l3.8}`, `main.tex:2368-2370`) when
  `r_* < σ^(1/2) * r₀`, showing why `σ^(1/2) * r₀ ≤ r_*` is required.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_13493

open TauCeti

section Section3Errata

private lemma phiLaplaceVec_id {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    phiLaplaceVec id ξ = ξ := by
  by_cases h : ξ = 0
  · subst h; simp
  · rw [phiLaplaceVec_def, id_eq, div_self (norm_ne_zero_iff.mpr h), one_smul]

private lemma isPhiProfile_id_R2 : IsPhiProfile 2 id := by
  refine ⟨fun _ _ _ _ h ↦ h, bijOn_id _, fun ξ ζ hne ↦ ?_⟩
  rw [phiLaplaceVec_id, phiLaplaceVec_id, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))

private lemma phiInv_id_of_nonneg {t : ℝ} (ht : 0 ≤ t) : phiInv id t = t :=
  phiInv_phi_of_nonneg isPhiProfile_id_R2 ht

private lemma etaTransform_id_of_pos {t : ℝ} (ht : 0 < t) : etaTransform id t = t ^ 2 := by
  rw [etaTransform_def, Subadditive.conjScaleTransform_def,
    phiInv_id_of_nonneg (one_div_pos.mpr ht).le, one_div, div_inv_eq_mul, sq]

private lemma etaInv_id_of_nonneg {y : ℝ} (hy : 0 ≤ y) : etaInv id y = Real.sqrt y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [etaInv_def, Subadditive.conjScaleInv_of_nonpos]
  · have ht_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hη : etaTransform id (Real.sqrt y) = y := by
      rw [etaTransform_def, Subadditive.conjScaleTransform_def,
        phiInv_id_of_nonneg (one_div_pos.mpr ht_pos).le,
        one_div, div_inv_eq_mul, Real.mul_self_sqrt hy]
    calc etaInv id y = etaInv id (etaTransform id (Real.sqrt y)) := by rw [hη]
      _ = Real.sqrt y := by
          rw [etaInv_def, etaTransform_def]
          exact Subadditive.conjScaleInv_conjScaleTransform
            (bijOn_phiInv isPhiProfile_id_R2) (strictMonoOn_phiInv isPhiProfile_id_R2) ht_pos

private lemma phiInv_id_almostSemiMult : Subadditive.IsAlmostSemiMultiplicative (phiInv id) := by
  refine ⟨1, zero_lt_one, ⟨fun t ht ↦ phiInv_pos isPhiProfile_id_R2 ht, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
  rw [phiInv_id_of_nonneg (mul_pos ht₁ ht₂).le, phiInv_id_of_nonneg ht₁.le,
    phiInv_id_of_nonneg ht₂.le, one_mul]

private lemma linear_pos_almostSemiMult :
    Subadditive.IsAlmostSemiMultiplicative (fun t : ℝ ↦ if 0 < t then t else 0) := by
  refine ⟨1, zero_lt_one, ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
  · dsimp only; rwa [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  · dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos ht₁ ht₂) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h, one_mul]

private lemma memLploc_inv_max_norm_sq :
    MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (⊤ : ENNReal)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (max ‖x‖ 1) ^ (-2 : ℝ)) := by
  intro R _
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (max ‖x‖ 1) ^ (-2 : ℝ)
  have hcont : Continuous c :=
    (continuous_norm.max continuous_const).rpow_const fun _ ↦ Or.inl (by positivity)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).exists_bound_of_continuousOn
      hcont.continuousOn
  refine memLp_top_of_bound hcont.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem
    ((omegaBall (n := 2) (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) R).isOpen.measurableSet)]
    with x hx
  exact hM x (Metric.ball_subset_closedBall hx.2)

private lemma isWeakPhiSuperSol_linear_cutoff :
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (max ‖x‖ 1) ^ (-2 : ℝ)
    let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ c x * |t| ^ ((2 : ℝ) - 1)
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 1 < ‖x‖ then ‖x‖ - 1 else 0
    let gradU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ if 1 < ‖x‖ then (1 : ℝ) • (‖x‖⁻¹ • x) else 0
    IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) id F u gradU ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ u x) ∧
      VanishesOnBoundary (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u ∧
      LeOnBoundary (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u 0 := by
  intro c F u gradU
  obtain ⟨hsup, hunn, _⟩ := isWeakPhiSuperSol_radial_of_cutoff (n := 2) (p := 2) (by norm_num)
    isPhiProfile_id_R2 zero_lt_one (fun r ↦ r - 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
    (sub_self 1) (continuous_id.sub continuous_const).continuousOn
    (fun r _ ↦ by simpa using (hasDerivAt_id r).sub_const (1 : ℝ))
    continuousOn_const (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ rfl)
    (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ ⟨0, fun _ _ ↦ by norm_num⟩)
    memLploc_inv_max_norm_sq (fun _ ↦ by positivity) fun r hr x hxr ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans hr
      have hmax : max ‖x‖ 1 = r := by rw [hxr]; exact max_eq_left hr.le
      rw [hmax]
      have hpow : (r - 1) ^ ((2 : ℝ) - 1) ≤ r := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; linarith
      calc r ^ (-2 : ℝ) * (r - 1) ^ ((2 : ℝ) - 1)
          ≤ r ^ (-2 : ℝ) * r := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = r⁻¹ := by rw [show (-2 : ℝ) = -1 - 1 by norm_num, Real.rpow_sub hr_pos,
            Real.rpow_neg_one, Real.rpow_one]; field_simp [hr_pos.ne']
        _ = 0 + ((2 : ℝ) - 1) / r * 1 := by ring
  have hbdry : VanishesOnBoundary (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u :=
    vanishesOnBoundary_top hsup.1
  have hle0 : LeOnBoundary (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u 0 := by
    intro γ hγ hcpt
    obtain ⟨w, hw⟩ := hbdry γ hγ hcpt
    refine ⟨w, ?_⟩
    filter_upwards [hw] with x hwx
    rw [hwx, Pi.zero_apply, sub_zero, max_eq_left (hunn x)]
  exact ⟨hsup, hunn, hbdry, hle0⟩

private lemma essSupBall_linear_cutoff {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_mem : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (⊤ : ENNReal) u)
    (hu_def : ∀ x, u x = if 1 < ‖x‖ then ‖x‖ - 1 else 0)
    {r : ℝ} (hr : 1 < r) :
    essSupBall (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u r = r - 1 := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hne : (omegaBall (n := 2) ⊤ r : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, Set.mem_univ _, by simp [coe_openBallOpens, hr_pos]⟩
  have hvol : volume (omegaBall (n := 2) ⊤ r : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
    (omegaBall ⊤ r).isOpen.measure_ne_zero volume hne
  refine le_antisymm (TauCeti.PDE.essSupOnReal_le_of_ae_le hvol ?_) ?_
  · filter_upwards [ae_restrict_mem (omegaBall (n := 2) ⊤ r).isOpen.measurableSet] with x hx
    rw [coe_omegaBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right] at hx
    rw [hu_def x]
    split_ifs <;> exact max_le (by linarith) (by linarith)
  · by_contra! hlt
    set M := essSupBall (n := 2) ⊤ u r
    have hM_nn : 0 ≤ M := essSupBall_nonneg u hne
    set t_mid := (1 + M + r) / 2
    have ht_lo : 1 + M < t_mid := by dsimp [t_mid]; linarith
    have ht_hi : t_mid < r := by dsimp [t_mid]; linarith
    set x₀ : EuclideanSpace ℝ (Fin 2) := t_mid • EuclideanSpace.single 0 1
    have hx₀_norm : ‖x₀‖ = t_mid := by
      dsimp only [x₀]
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by linarith)]
    set U : Set (EuclideanSpace ℝ (Fin 2)) :=
      (omegaBall (n := 2) ⊤ r : Set _) ∩ {y | 1 + M < ‖y‖}
    have hU_open : IsOpen U :=
      (omegaBall ⊤ r).isOpen.inter (isOpen_lt continuous_const continuous_norm)
    have hx₀_U : x₀ ∈ U := by
      refine ⟨⟨Set.mem_univ _, ?_⟩, ?_⟩
      · rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right, hx₀_norm]; exact ht_hi
      · change 1 + M < ‖x₀‖; rw [hx₀_norm]; exact ht_lo
    have hU_vol : volume U ≠ 0 := hU_open.measure_ne_zero volume ⟨x₀, hx₀_U⟩
    have hae_le := ae_le_essSupBall hu_mem hr_pos
    have hsub_ae : ∀ᵐ y ∂volume, y ∈ U → u y ≤ M := by
      have h1 := (ae_restrict_iff' (omegaBall (n := 2) ⊤ r).isOpen.measurableSet).mp hae_le
      filter_upwards [h1] with y hy hyU
      exact hy hyU.1
    have hU_sub : U ⊆ {y | ¬ (y ∈ U → u y ≤ M)} := fun y hyU ↦ by
      have hy1 : 1 < ‖y‖ := by linarith [show 1 + M < ‖y‖ from hyU.2]
      change ¬ (y ∈ U → u y ≤ M)
      rw [not_imp, hu_def y, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]
      exact ⟨hyU, not_le.mpr (by linarith [show 1 + M < ‖y‖ from hyU.2])⟩
    exact hU_vol (measure_mono_null hU_sub (ae_iff.mp hsub_ae))

/-- Counterexample refuting the literal lower endpoint $r \in [r_2 / \sigma, \sigma r_1]$ in
Lemma 3.4 (`\label{l3.4}`, `main.tex:1854`) when $r_2 / \sigma < r_0$: for $n = 2$,
$\varphi = \mathrm{id}$ ($2$-Laplacian), $\Omega = \mathbb{R}^2$, $r_0 = 2$, $\sigma = 2$,
$r_* = r_1 = 3$, $r_2 = 7/2$, $u(x) = \max(|x| - 1, 0)$, and
$f(r) = (2r)^{-2}$ ($r \ge 2$), $f(r) = (2 - r)^{-1}$ ($r < 2$), all standing hypotheses of
Section 1 and Lemma 3.4 hold, yet no $C_0 > 0$ satisfies `(l3.4.1)` for all
$r \in [r_2/\sigma, \sigma r_1]$. -/
theorem not_lemma_3_4_without_r0_lower_bound :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (r₀ σ : ℝ) (f g : ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (rstar r₁ r₂ : ℝ),
      IsKonkovSystem 2 ⊤ id F r₀ σ f g ∧
      IsWeakPhiSuperSol ⊤ id F u gradU ∧
      VanishesOnBoundary ⊤ u ∧
      LeOnBoundary ⊤ u 0 ∧
      (∀ x, 0 ≤ u x) ∧
      r₀ < rstar ∧ 0 < essSupBall ⊤ u rstar ∧
      rstar ≤ r₁ ∧ r₁ < r₂ ∧ r₂ ≤ σ * r₁ ∧
      essSupBall ⊤ u r₂ ≤ 2 * essSupBall ⊤ u r₁ ∧
      ¬ ∃ C₀ > 0, ∀ r ∈ Icc (r₂ / σ) (σ * r₁),
        ∀ τ ∈ Icc (essSupBall ⊤ u r₁ / 2) (2 * essSupBall ⊤ u r₂),
          C₀ * etaTransform id (r₂ - r₁) / phiInv id (1 / f r) ≤
            (essSupBall ⊤ u r₂ - essSupBall ⊤ u r₁) / phiInv id (g τ) := by
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (max ‖x‖ 1) ^ (-2 : ℝ)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ c x * |t| ^ ((2 : ℝ) - 1)
  let f : ℝ → ℝ := fun r ↦ if 2 ≤ r then (2 * r) ^ (-2 : ℝ) else (2 - r)⁻¹
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t else 0
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 1 < ‖x‖ then ‖x‖ - 1 else 0
  let gradU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if 1 < ‖x‖ then (1 : ℝ) • (‖x‖⁻¹ • x) else 0
  obtain ⟨hsup, hunn, hbdry, hle0⟩ := isWeakPhiSuperSol_linear_cutoff
  have hsys : IsKonkovSystem 2 ⊤ id F 2 2 f g := by
    refine ⟨isUnboundedOpen_top, isPhiProfile_id_R2, phiInv_id_almostSemiMult,
      fun x _ t _ ↦ by dsimp [F, c]; positivity,
      zero_lt_two, fun r hr ↦ ?_, one_lt_two, fun r hr t ht x hx ↦ ?_, fun r hr ↦ ?_, ?_,
      fun R _ ↦ ?_, linear_pos_almostSemiMult,
      Measurable.ite measurableSet_Ioi measurable_id measurable_const,
      fun a b ha _ ↦ ⟨a, b, ha, fun t ht ↦ ?_⟩⟩
    · refine ⟨r • EuclideanSpace.single 0 1, Set.mem_univ _, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (zero_le_two.trans hr)]
    · rw [mem_omegaAnnulus_iff] at hx
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans (by linarith [hx.2.2])
      have hmax : max ‖x‖ 1 = ‖x‖ := max_eq_left (by linarith [hx.2.2])
      have hfr_eq : f r = (2 * r) ^ (-2 : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd hr h
      have hle : f r ≤ c x := by
        rw [hfr_eq]; dsimp only [c]; rw [hmax]
        exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2.1.le (by norm_num)
      dsimp only [F, g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_of_pos ht,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hle ht.le
    · dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]; positivity
    · have heq : EqOn (fun r : ℝ ↦ (2 * r) ^ (-2 : ℝ)) f (Ioi 2) := fun r hr ↦ by
        dsimp only [f]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hr.le h).symm
      exact ((((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id).rpow_const fun r hr ↦
        Or.inl (mul_pos zero_lt_two (zero_lt_two.trans hr)).ne').aestronglyMeasurable
        measurableSet_Ioi).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun r hr ↦ heq hr))
    · refine ⟨(2 * 2 : ℝ) ^ (-2 : ℝ), ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Icc.mp hr).1 h]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left (mem_Icc.mp hr).1 zero_le_two) (by norm_num)
    · dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_le ht.1) h]; exact ht
  have hM3 : essSupBall ⊤ u 3 = 2 :=
    (essSupBall_linear_cutoff hsup.2.1 (fun _ ↦ rfl) (r := 3) (by norm_num)).trans (by norm_num)
  have hM72 : essSupBall ⊤ u (7 / 2) = 5 / 2 :=
    (essSupBall_linear_cutoff hsup.2.1 (fun _ ↦ rfl) (r := 7 / 2) (by norm_num)).trans (by norm_num)
  refine ⟨F, 2, 2, f, g, u, gradU, 3, 3, 7 / 2, hsys, hsup, hbdry, hle0, hunn, by norm_num,
    by rw [hM3]; norm_num, le_rfl, by norm_num, by norm_num, by rw [hM3, hM72]; norm_num, ?_⟩
  rintro ⟨C₀, hC₀, hbound⟩
  let r : ℝ := 2 - min (1 / 4) (C₀ / 2)
  have hr_ge : 7 / 4 ≤ r := by dsimp [r]; linarith [min_le_left (1 / 4 : ℝ) (C₀ / 2)]
  have hr_lt2 : r < 2 := by
    have hmin_pos : 0 < min (1 / 4 : ℝ) (C₀ / 2) := lt_min (by norm_num) (half_pos hC₀)
    dsimp [r]; linarith
  have hr_mem : r ∈ Icc ((7 / 2 : ℝ) / 2) (2 * 3) := ⟨by linarith, by linarith⟩
  have hτ_mem : (2 : ℝ) ∈ Icc (essSupBall ⊤ u 3 / 2) (2 * essSupBall ⊤ u (7 / 2)) := by
    rw [hM3, hM72]; norm_num
  have hineq := hbound r hr_mem 2 hτ_mem
  have hfr_eq : f r = (2 - r)⁻¹ := by
    dsimp only [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr_lt2)
  have hphi_fr : phiInv id (1 / f r) = 2 - r := by
    rw [hfr_eq, one_div, inv_inv, phiInv_id_of_nonneg (sub_pos.mpr hr_lt2).le]
  have hphi_g2 : phiInv id (g 2) = 2 := by
    have hg2 : g 2 = 2 := ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_two h
    rw [hg2, phiInv_id_of_nonneg zero_le_two]
  have heta : etaTransform id (7 / 2 - 3) = 1 / 4 := by
    rw [show (7 / 2 : ℝ) - 3 = 1 / 2 by norm_num, etaTransform_id_of_pos (by norm_num)]
    norm_num
  rw [hM3, hM72, hphi_fr, hphi_g2, heta] at hineq
  have h2mr_pos : 0 < 2 - r := sub_pos.mpr hr_lt2
  have h2mr_le : 2 - r ≤ C₀ / 2 := by
    dsimp [r]; linarith [min_le_right (1 / 4 : ℝ) (C₀ / 2)]
  have h12_le : 1 / 2 ≤ C₀ * (1 / 4) / (2 - r) := by
    rw [le_div_iff₀ h2mr_pos]; linarith
  norm_num at hineq
  linarith

/-- Uniform-constant counterexample to literal Lemma 3.8 (`\label{l3.8}`, `main.tex:2368-2370`)
without the lower bound $\sigma^{1/2} r_0 \le r_*$: fixing $n = 2$, $\Omega = \mathbb{R}^2$,
$\varphi = \mathrm{id}$, $F(x, t) = \max(|x|, 1)^{-2} |t|$, $r_0 = 4$, $\sigma = 4$, $r_* = 5$,
$r_1 = 5$, $r_2 = 10 = \sigma^{1/2} r_1$, $g(t) = t \mathbf{1}_{t > 0}$, and
$u(x) = \max(|x| - 1, 0)$ (so $2 M(r_1) = 8 \le 9 = M(r_2)$), no constant $C > 0$ depending
only on $\sigma, g, \varphi, n, M(r_*)$ (`main.tex:1325`) holds uniformly across bounded positive
functions $f(r) = (16r)^{-2}\mathbf{1}_{r \ge 4} + K\mathbf{1}_{r < 4}$ satisfying
`IsKonkovSystem`. -/
theorem not_lemma_3_8_without_sqrt_sigma_mul_r0 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (r₀ σ : ℝ) (g : ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (rstar r₁ r₂ : ℝ),
      IsWeakPhiSuperSol ⊤ id F u gradU ∧ VanishesOnBoundary ⊤ u ∧ LeOnBoundary ⊤ u 0 ∧
      (∀ x, 0 ≤ u x) ∧ r₀ < rstar ∧ rstar < Real.sqrt σ * r₀ ∧
      0 < essSupBall ⊤ u rstar ∧ rstar ≤ r₁ ∧ r₁ < r₂ ∧ r₂ = Real.sqrt σ * r₁ ∧
      2 * essSupBall ⊤ u r₁ ≤ essSupBall ⊤ u r₂ ∧
      ¬ ∃ C > 0, ∀ f : ℝ → ℝ, IsKonkovSystem 2 ⊤ id F r₀ σ f g →
        C * ∫ r in r₁..r₂, phiSupFun σ id f r / r ≤
          ∫ t in (essSupBall ⊤ u r₁)..(essSupBall ⊤ u r₂), targetIntegrand21 id g t := by
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (max ‖x‖ 1) ^ (-2 : ℝ)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ c x * |t| ^ ((2 : ℝ) - 1)
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t else 0
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 1 < ‖x‖ then ‖x‖ - 1 else 0
  let gradU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if 1 < ‖x‖ then (1 : ℝ) • (‖x‖⁻¹ • x) else 0
  obtain ⟨hsup, hunn, hbdry, hle0⟩ := isWeakPhiSuperSol_linear_cutoff
  have hM5 : essSupBall ⊤ u 5 = 4 :=
    (essSupBall_linear_cutoff hsup.2.1 (fun _ ↦ rfl) (r := 5) (by norm_num)).trans (by norm_num)
  have hM10 : essSupBall ⊤ u 10 = 9 :=
    (essSupBall_linear_cutoff hsup.2.1 (fun _ ↦ rfl) (r := 10) (by norm_num)).trans (by norm_num)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine ⟨F, 4, 4, g, u, gradU, 5, 5, 10, hsup, hbdry, hle0, hunn, by norm_num,
    by rw [hsqrt4]; norm_num, by rw [hM5]; norm_num, le_rfl, by norm_num,
    by rw [hsqrt4]; norm_num, by rw [hM5, hM10]; norm_num, ?_⟩
  rintro ⟨C, hC, hbound⟩
  have hlog85 : 0 < Real.log (8 / 5) := Real.log_pos (by norm_num)
  set K : ℝ := max 1 ((Real.log (9 / 4) + 1) / (C * 4 * Real.log (8 / 5))) ^ 2
  have hK_ge1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ max 1 ((Real.log (9 / 4) + 1) / (C * 4 * Real.log (8 / 5))) :=
      le_max_left _ _
    have hsq := sq_le_sq' (by linarith) h1
    simpa [K] using hsq
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  let f : ℝ → ℝ := fun r ↦ if 4 ≤ r then (16 * r) ^ (-2 : ℝ) else K
  have hsys : IsKonkovSystem 2 ⊤ id F 4 4 f g := by
    refine ⟨isUnboundedOpen_top, isPhiProfile_id_R2, phiInv_id_almostSemiMult,
      fun x _ t _ ↦ by dsimp [F, c]; positivity,
      by norm_num, fun r hr ↦ ?_, by norm_num, fun r hr t ht x hx ↦ ?_, fun r hr ↦ ?_, ?_,
      fun R _ ↦ ?_, linear_pos_almostSemiMult,
      Measurable.ite measurableSet_Ioi measurable_id measurable_const,
      fun a b ha _ ↦ ⟨a, b, ha, fun t ht ↦ ?_⟩⟩
    · refine ⟨r • EuclideanSpace.single 0 1, Set.mem_univ _, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (by linarith)]
    · rw [mem_omegaAnnulus_iff] at hx
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans (by linarith [hx.2.2])
      have hmax : max ‖x‖ 1 = ‖x‖ := max_eq_left (by linarith [hx.2.2])
      have hfr_eq : f r = (16 * r) ^ (-2 : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd hr h
      have hle : f r ≤ c x := by
        rw [hfr_eq]; dsimp only [c]; rw [hmax]
        exact Real.rpow_le_rpow_of_nonpos hx_pos (by linarith [hx.2.1]) (by norm_num)
      dsimp only [F, g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_of_pos ht,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hle ht.le
    · dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]; positivity
    · have heq : EqOn (fun r : ℝ ↦ (16 * r) ^ (-2 : ℝ)) f (Ioi 4) := fun r hr ↦ by
        dsimp only [f]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hr.le h).symm
      exact ((((continuousOn_const (c := (16 : ℝ))).mul continuousOn_id).rpow_const fun r hr ↦
        Or.inl (mul_pos (by norm_num) (show 0 < id r by
          dsimp; linarith [mem_Ioi.mp hr])).ne').aestronglyMeasurable
        measurableSet_Ioi).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun r hr ↦ heq hr))
    · refine ⟨(16 * 4 : ℝ) ^ (-2 : ℝ), ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Icc.mp hr).1 h]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left (mem_Icc.mp hr).1 (by norm_num)) (by norm_num)
    · dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_le ht.1) h]; exact ht
  have hineq := hbound f hsys
  have hRHS_eq :
      ∫ t in (essSupBall ⊤ u 5)..(essSupBall ⊤ u 10), targetIntegrand21 id g t =
        Real.log (9 / 4) := by
    rw [hM5, hM10]
    have hcongr : EqOn (targetIntegrand21 id g) (fun t : ℝ ↦ t⁻¹) (uIcc 4 9) := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      rw [targetIntegrand21_def]
      have hg_eq : g t = t := ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h
      rw [hg_eq, phiInv_id_of_nonneg ht_pos.le,
        div_self ht_pos.ne', etaInv_id_of_nonneg zero_le_one, Real.sqrt_one, one_div]
    rw [intervalIntegral.integral_congr hcongr, integral_inv_of_pos (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
  have hPhi_eq : ∀ r ∈ Icc (5 : ℝ) 10,
      phiSupFun 4 id f r = if r < 8 then 4 * Real.sqrt K else 1 / 16 := fun r hr ↦ by
    have hval_s : ∀ s : ℝ, 0 < s → s / etaInv id (phiInv id (1 / f s)) =
        if 4 ≤ s then 1 / 16 else s * Real.sqrt K := fun s hs ↦ by
      by_cases hs4 : 4 ≤ s
      · have hf_eq : f s = (16 * s) ^ (-2 : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd hs4 h
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs4 h, hf_eq, one_div,
          Real.rpow_neg (by positivity), inv_inv, Real.rpow_two,
          phiInv_id_of_nonneg (by positivity),
          etaInv_id_of_nonneg (by positivity), Real.sqrt_sq (by positivity)]
        field_simp [hs.ne']
      · have hf_eq : f s = K := ite_eq_right_iff.mpr fun h ↦ absurd h hs4
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs4, hf_eq,
          phiInv_id_of_nonneg (one_div_pos.mpr hK_pos).le,
          etaInv_id_of_nonneg (one_div_pos.mpr hK_pos).le, Real.sqrt_div zero_le_one,
          Real.sqrt_one, div_div_eq_mul_div, div_one]
    have hbdd_val : BddAbove ((fun s ↦ s / etaInv id (phiInv id (1 / f s))) ''
        Ioo (r / Real.sqrt 4) (r * Real.sqrt 4)) := by
      refine ⟨max (1 / 16) (4 * Real.sqrt K), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs_pos : 0 < s := (div_pos (by linarith [hr.1]) (by positivity)).trans hs.1
      dsimp only; rw [hval_s s hs_pos]
      split_ifs with hs4
      · exact le_max_left _ _
      · exact (mul_le_mul_of_nonneg_right (not_le.mp hs4).le (Real.sqrt_nonneg K)).trans
          (le_max_right _ _)
    rw [phiSupFun_def]
    split_ifs with hr8
    · refine le_antisymm (csSup_le ⟨r / etaInv id (phiInv id (1 / f r)),
        ⟨r, ⟨div_lt_self (by linarith [hr.1]) (by rw [hsqrt4]; norm_num),
          lt_mul_of_one_lt_right (by linarith [hr.1]) (by rw [hsqrt4]; norm_num)⟩, rfl⟩⟩ ?_) ?_
      · rintro _ ⟨s, hs, rfl⟩
        have hs_pos : 0 < s := (div_pos (by linarith [hr.1]) (by positivity)).trans hs.1
        dsimp only; rw [hval_s s hs_pos]
        split_ifs with hs4
        · have hsqrtK : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hK_ge1
          linarith
        · exact mul_le_mul_of_nonneg_right (not_le.mp hs4).le (Real.sqrt_nonneg K)
      · by_contra! hlt
        set S := sSup ((fun s ↦ s / etaInv id (phiInv id (1 / f s))) ''
          Ioo (r / Real.sqrt 4) (r * Real.sqrt 4))
        set δ := min ((4 - r / 2) / 2) ((4 * Real.sqrt K - S) / (2 * Real.sqrt K))
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
        set s₀ : ℝ := 4 - δ
        have hs₀_lt4 : s₀ < 4 := by dsimp [s₀]; linarith
        have hs₀_in : s₀ ∈ Ioo (r / Real.sqrt 4) (r * Real.sqrt 4) := by
          rw [hsqrt4]; refine ⟨?_, ?_⟩
          · dsimp [s₀]
            linarith [min_le_left ((4 - r / 2) / 2) ((4 * Real.sqrt K - S) / (2 * Real.sqrt K))]
          · linarith [hr.1, hs₀_lt4]
        have hs₀_pos : 0 < s₀ := (div_pos (by linarith [hr.1]) (by positivity)).trans hs₀_in.1
        have hle_S := le_csSup hbdd_val ⟨s₀, hs₀_in, rfl⟩
        dsimp only at hle_S
        rw [hval_s s₀ hs₀_pos, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs₀_lt4)] at hle_S
        have hδ_le : δ ≤ (4 * Real.sqrt K - S) / (2 * Real.sqrt K) := min_le_right _ _
        have hmul : δ * Real.sqrt K ≤ (4 * Real.sqrt K - S) / 2 := by
          have h1 := mul_le_mul_of_nonneg_right hδ_le (Real.sqrt_nonneg K)
          have hsqk_ne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
          calc δ * Real.sqrt K
              ≤ (4 * Real.sqrt K - S) / (2 * Real.sqrt K) * Real.sqrt K := h1
            _ = (4 * Real.sqrt K - S) / 2 := by field_simp [hsqk_ne]
        dsimp only [s₀] at hle_S
        linarith
    · refine le_antisymm (csSup_le ⟨r / etaInv id (phiInv id (1 / f r)),
        ⟨r, ⟨div_lt_self (by linarith [hr.1]) (by rw [hsqrt4]; norm_num),
          lt_mul_of_one_lt_right (by linarith [hr.1]) (by rw [hsqrt4]; norm_num)⟩, rfl⟩⟩ ?_) ?_
      · rintro _ ⟨s, hs, rfl⟩
        have hs_ge4 : 4 ≤ s := by
          have h1 := hs.1; rw [hsqrt4] at h1; linarith [not_lt.mp hr8]
        dsimp only; rw [hval_s s (by linarith), ite_eq_left_iff.mpr fun h ↦ absurd hs_ge4 h]
      · have hle_S := le_csSup hbdd_val ⟨r, ⟨div_lt_self (by linarith [hr.1])
          (by rw [hsqrt4]; norm_num), lt_mul_of_one_lt_right (by linarith [hr.1])
          (by rw [hsqrt4]; norm_num)⟩, rfl⟩
        dsimp only at hle_S
        rw [hval_s r (by linarith [hr.1]),
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [not_lt.mp hr8] : 4 ≤ r) h] at hle_S
        exact hle_S
  have hint_58 : IntervalIntegrable (fun r ↦ phiSupFun 4 id f r / r) volume 5 8 := by
    have hint0 : IntervalIntegrable (fun r : ℝ ↦ (4 * Real.sqrt K) / r) volume 5 8 :=
      ((continuousOn_const.div continuousOn_id fun r hr ↦ by
        rw [uIcc_of_le (by norm_num)] at hr; dsimp; linarith [hr.1]).intervalIntegrable)
    refine hint0.congr_ae ?_
    rw [uIoc_of_le (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
      dsimp only
      rw [hPhi_eq r ⟨hr.1.le, hr.2.le.trans (by norm_num)⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h]
  have hint_810 : IntervalIntegrable (fun r ↦ phiSupFun 4 id f r / r) volume 8 10 := by
    have hint0 : IntervalIntegrable (fun r : ℝ ↦ (1 / 16 : ℝ) / r) volume 8 10 :=
      ((continuousOn_const.div continuousOn_id fun r hr ↦ by
        rw [uIcc_of_le (by norm_num)] at hr; dsimp; linarith [hr.1]).intervalIntegrable)
    refine hint0.congr_ae ?_
    rw [uIoc_of_le (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
      dsimp only
      rw [hPhi_eq r ⟨(by norm_num : (5 : ℝ) ≤ 8).trans hr.1.le, hr.2.le⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr.1.le)]
  have h58_eq :
      ∫ r in (5 : ℝ)..8, phiSupFun 4 id f r / r = 4 * Real.sqrt K * Real.log (8 / 5) := by
    have hcongr : ∫ r in (5 : ℝ)..8, phiSupFun 4 id f r / r =
        ∫ r in (5 : ℝ)..8, (4 * Real.sqrt K) * r⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ r ∂volume, r ∈ Ioc (5 : ℝ) 8 →
          phiSupFun 4 id f r / r = (4 * Real.sqrt K) * r⁻¹ := by
        have hne8 : ∀ᵐ r ∂volume, r ≠ (8 : ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hne8] with r hr8 hrm
        have hlt8 : r < 8 := lt_of_le_of_ne hrm.2 hr8
        rw [hPhi_eq r ⟨hrm.1.le, hrm.2.trans (by norm_num)⟩,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt8 h, div_eq_mul_inv]
      rw [uIoc_of_le (by norm_num)]; exact hae
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have h810_nn : 0 ≤ ∫ r in (8 : ℝ)..10, phiSupFun 4 id f r / r :=
    intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦
      div_nonneg (phiSupFun_nonneg isPhiProfile_id_R2 (by norm_num) f (by linarith [hr.1]))
        (by linarith [hr.1])
  have h510_ge :
      4 * Real.sqrt K * Real.log (8 / 5) ≤ ∫ r in (5 : ℝ)..10, phiSupFun 4 id f r / r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_58 hint_810, h58_eq]
    linarith
  have hsqrtK_ge : (Real.log (9 / 4) + 1) / (C * 4 * Real.log (8 / 5)) ≤ Real.sqrt K := by
    have h1 := le_max_right (1 : ℝ) ((Real.log (9 / 4) + 1) / (C * 4 * Real.log (8 / 5)))
    have hnn : 0 ≤ (Real.log (9 / 4) + 1) / (C * 4 * Real.log (8 / 5)) :=
      div_nonneg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 9 / 4)]) (by positivity)
    exact h1.trans_eq (Real.sqrt_sq (le_trans hnn h1)).symm
  have hLHS_gt : Real.log (9 / 4) + 1 ≤ C * (4 * Real.sqrt K * Real.log (8 / 5)) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrtK_ge (show 0 ≤ C * 4 * Real.log (8 / 5) by positivity)
    calc Real.log (9 / 4) + 1
        = (C * 4 * Real.log (8 / 5)) * ((Real.log (9 / 4) + 1) / (C * 4 * Real.log (8 / 5))) := by
          field_simp [hC.ne', hlog85.ne']
      _ ≤ (C * 4 * Real.log (8 / 5)) * Real.sqrt K := h1
      _ = C * (4 * Real.sqrt K * Real.log (8 / 5)) := by ring
  rw [hRHS_eq] at hineq
  have hC_ge := mul_le_mul_of_nonneg_left h510_ge hC.le
  linarith

end Section3Errata

end Papers.arxiv_2212_13493
