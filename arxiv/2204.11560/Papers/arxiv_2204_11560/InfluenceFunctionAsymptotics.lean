module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11560.InfluenceFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_11560.ModelAndDivergence
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# General-Plan Influence Function Minimality and Leverage Asymptotics

Extends `Papers.arxiv_2204_11560.InfluenceFunction` with:
1. Strict local and local `dpdLoss` minimality of `contaminatedMdpdeCurve` for all
   $\beta \ge 0$ (`arXiv:2204.11560v1`, Section 4, L350).
2. General-plan inspection-time leverage asymptotics ($t_L \to \infty$) for arbitrary $k \ge 2$
   SSALT plans (unconditional $\beta = 0$ divergence; $\beta > 0$ boundedness under
   $\tau_1 < t_{L-1}$, and rank-$1$ singularity of the limit matrix when $t_{L-1} \le \tau_1$).
3. General-plan stress-level leverage asymptotics ($x_k \to \infty$) of the full influence
   function `mdpdeInfluenceFun` for arbitrary plans with $k \ge 3$ ($\theta_1 > 0$ and
   $\theta_1 < 0$, both $\beta = 0$ and $\beta > 0$).
-/

open scoped Matrix RealInnerProductSpace Topology
open Filter Real Set

namespace Papers.arxiv_2204_11560

/-! ### Private Helpers -/

private lemma exists_pos_mul_sq_le_inner_toEuclideanCLM {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : J.PosDef) : ∃ c₀ > 0, ∀ h : EuclideanSpace ℝ (Fin 2),
      c₀ * ‖h‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) J h, h⟫ := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) J u, u⟫
  have hq_cont : Continuous q := (Matrix.toEuclideanCLM (𝕜 := ℝ) J).continuous.inner continuous_id
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨WithLp.toLp 2 ![1, 0], by simp [EuclideanSpace.norm_eq]⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_isMinOn hS_ne hq_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by
    have : u₀ = 0 := WithLp.ofLp_injective 2 h
    simp [this] at hu₀_norm
  have hq_pos : 0 < q u₀ := by
    have hpd := hJ.dotProduct_mulVec_pos hu₀_ne
    simpa [q, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply,
      dotProduct_comm] using hpd
  refine ⟨q u₀, hq_pos, fun h ↦ ?_⟩
  by_cases hh : h = 0
  · simp [hh, q]
  · let u : EuclideanSpace ℝ (Fin 2) := (‖h‖⁻¹) • h
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]
    have hle : q u₀ ≤ q u := hu₀_min hu_mem
    have hqu : q u = (‖h‖⁻¹) ^ 2 * q h := by
      simp [q, u, map_smul, inner_smul_left, inner_smul_right]; ring
    rw [hqu] at hle
    have hsq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
    calc q u₀ * ‖h‖ ^ 2 ≤ ((‖h‖⁻¹) ^ 2 * q h) * ‖h‖ ^ 2 := by gcongr
      _ = q h := by field_simp [(norm_ne_zero_iff.mpr hh)]

private lemma tendsto_euclidean2_iff' {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} :
    Tendsto f l (𝓝 v) ↔ ∀ r : Fin 2, Tendsto (fun x ↦ f x r) l (𝓝 (v r)) :=
  ⟨fun h r ↦ (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.tendsto v |>.comp h, fun h ↦
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr h)).congr fun _ ↦ rfl⟩

private lemma exists_norm_le_of_continuousOn_of_tendsto_atTop' {E : Type*}
    [SeminormedAddCommGroup E] {f : ℝ → E} {t₀ : ℝ} {y : E} (hcont : ContinuousOn f (Ici t₀))
    (hlim : Tendsto f atTop (𝓝 y)) :
    ∃ B ≥ 0, ∀ t ≥ t₀, ‖f t‖ ≤ B := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let T := max t₀ M
  obtain ⟨t₁, _, ht₁_max⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_isMaxOn
    ⟨t₀, left_mem_Icc.mpr (le_max_left _ _)⟩ (hcont.mono Icc_subset_Ici_self).norm
  refine ⟨max ‖f t₁‖ (‖y‖ + 1), le_trans (norm_nonneg _) (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t T with hle | hgt
  · exact (ht₁_max ⟨ht, hle⟩).trans (le_max_left _ _)
  · have hlt := hM t (le_trans (le_max_right t₀ M) hgt.le)
    rw [dist_eq_norm] at hlt
    exact ((norm_le_norm_sub_add (f t) y).trans (by linarith)).trans (le_max_right _ _)

private lemma continuousAt_toEuclideanCLM_inv' {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    ContinuousAt (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) N⁻¹) M :=
  (Matrix.continuous_toEuclideanCLM.continuousAt.comp ((continuous_id.matrix_det.continuousAt.inv₀
    hM).smul continuous_id.matrix_adjugate.continuousAt)).congr <| Eventually.of_forall fun N ↦ by
      congr 1; ext; simp [Matrix.inv_def, Ring.inverse_eq_inv']

private lemma zVec_apply_eq' {k L : ℕ} (P : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (m : Fin (L + 1)) (r : Fin 2) :
    zVec P θ m r = Real.exp (-cumHazard P θ (P.inspect m)) *
      ∑ i : Fin k, stageExposure P i (P.inspect m) *
        (if r = 0 then Real.exp (θ 1 * P.stress i) else rate θ (P.stress i) * P.stress i) := by
  fin_cases r <;> simp [stageRate_def, rate_def, mul_assoc]

private lemma infoJ_apply' {k L : ℕ} (P : StepStressPlan k L) (β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (r c : Fin 2) :
    infoJ P β θ₀ r c = ∑ m : Fin (L + 1),
      (cellProb P θ₀ m ^ (β - 1) • cellGrad P θ₀ m) r * cellGrad P θ₀ m c := by
  simp only [infoJ_def, Matrix.mul_apply, Matrix.transpose_apply, diagProbPow_def,
    Matrix.diagonal_apply, jacobianW_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma zVec_dot_eq_zero_of_cellGrad {k L : ℕ} (plan : StepStressPlan k L)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (v : Fin 2 → ℝ) {M : ℕ} (hM : M ≤ L)
    (hw : ∀ j : Fin L, j.val < M →
      cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1 = 0) :
    ∀ (m : ℕ) (hm : m ≤ M),
      zVec plan θ₀ ⟨m, Nat.lt_succ_of_le (hm.trans hM)⟩ 0 * v 0 +
        zVec plan θ₀ ⟨m, Nat.lt_succ_of_le (hm.trans hM)⟩ 1 * v 1 = 0 := by
  intro m hm; induction m with
  | zero =>
    change zVec plan θ₀ 0 0 * v 0 + zVec plan θ₀ 0 1 * v 1 = 0
    simp [zVec_zero]
  | succ m ih =>
    let j : Fin L := ⟨m, Nat.lt_of_succ_le (hm.trans hM)⟩
    have hstep := hw j (Nat.lt_of_succ_le hm)
    rw [cellGrad_castSucc] at hstep
    have hprev := ih (Nat.le_of_lt hm)
    have hprev' : zVec plan θ₀ j.castSucc 0 * v 0 + zVec plan θ₀ j.castSucc 1 * v 1 = 0 := hprev
    have hsucc_eq : (⟨m + 1, Nat.lt_succ_of_le (hm.trans hM)⟩ : Fin (L + 1)) = j.succ := rfl
    rw [hsucc_eq]
    simp only [PiLp.sub_apply] at hstep
    linarith

private lemma eq_zero_of_zVec_dot_two_stages {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (v : Fin 2 → ℝ)
    {m₁ m₂ : Fin (L + 1)} (hm₁ : plan.inspect m₁ = plan.stressChange ⟨1, by omega⟩)
    (hm₂_lo : plan.stressChange ⟨1, by omega⟩ < plan.inspect m₂)
    (hm₂_hi : plan.inspect m₂ ≤ plan.stressChange ⟨2, by omega⟩)
    (hz₁ : zVec plan θ₀ m₁ 0 * v 0 + zVec plan θ₀ m₁ 1 * v 1 = 0)
    (hz₂ : zVec plan θ₀ m₂ 0 * v 0 + zVec plan θ₀ m₂ 1 * v 1 = 0) :
    v = 0 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let w : Fin k → ℝ := fun r ↦
    Real.exp (θ₀ 1 * plan.stress r) * (v 0 + θ₀ 0 * plan.stress r * v 1)
  have hsum : ∀ m : Fin (L + 1),
      (zVec plan θ₀ m 0 * v 0 + zVec plan θ₀ m 1 * v 1 = 0) →
      ∑ r : Fin k, stageExposure plan r (plan.inspect m) * w r = 0 := fun m hz ↦ by
    have hadd : Real.exp (-cumHazard plan θ₀ (plan.inspect m)) *
        ∑ r : Fin k, stageExposure plan r (plan.inspect m) * w r =
        zVec plan θ₀ m 0 * v 0 + zVec plan θ₀ m 1 * v 1 := by
      have h0 : ((0 : Fin 2) = 0) := rfl
      have h1 : ((1 : Fin 2) ≠ 0) := by decide
      simp only [zVec_apply_eq', h1, ↓reduceIte, rate_def, w, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (mul_eq_zero.mp (hadd.trans hz)).resolve_left (Real.exp_pos _).ne'
  have hsum₁ := hsum m₁ hz₁
  have hsum₂ := hsum m₂ hz₂
  have hw_exp : ∀ {t : ℝ} {i : Fin k}, plan.stressChange i.castSucc ≤ t →
      (i.val + 1 = k ∨ t ≤ plan.stressChange i.succ) →
      ∑ r : Fin k, stageExposure plan r t * w r =
        (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
          (plan.stressChange l.succ - plan.stressChange l.castSucc) * w l) +
          (t - plan.stressChange i.castSucc) * w i := by
    intro t i hlo hhi
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun l : Fin k ↦ l < i)]
    have hlt_part : ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
        stageExposure plan l t * w l =
        ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
          (plan.stressChange l.succ - plan.stressChange l.castSucc) * w l :=
      Finset.sum_congr rfl fun l hl ↦ by
        have hli : l < i := (Finset.mem_filter.mp hl).2
        have hl_ne : l.val + 1 ≠ k := by omega
        have hl_le : plan.stressChange l.succ ≤ t :=
          (plan.stressChange_strictMono.monotone (show l.succ ≤ i.castSucc from hli)).trans hlo
        rw [stageExposure_eq_duration_of_ge plan hl_ne hl_le]
    have hge_part : ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ ¬ l < i),
        stageExposure plan l t * w l = (t - plan.stressChange i.castSucc) * w i := by
      have hi_mem : i ∈ Finset.univ.filter (fun l : Fin k ↦ ¬ l < i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, stageExposure_eq_sub_of_mem plan hlo hhi,
        Finset.sum_eq_zero (fun l hl ↦ ?_), add_zero]
      have hne := (Finset.mem_erase.mp hl).1
      have hnlt := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
      have hilt : i < l := lt_of_le_of_ne (not_lt.mp hnlt) hne.symm
      have htle : t ≤ plan.stressChange l.castSucc := by
        rcases hhi with hk1 | htle
        · exfalso; omega
        · exact htle.trans (plan.stressChange_strictMono.monotone (show i.succ ≤ l.castSucc from
            hilt))
      rw [stageExposure_eq_zero_of_le plan htle, zero_mul]
    rw [hlt_part, hge_part]
  have hw₀ : w i₀ = 0 := by
    have hs₀ : i₀.succ = ⟨1, by omega⟩ := rfl
    have hle₀ : plan.stressChange i₀.castSucc ≤ plan.stressChange i₀.succ := by
      rw [show i₀.castSucc = 0 by rfl, plan.stressChange_zero]
      exact (plan.stressChange_succ_pos i₀).le
    rw [hm₁, ← hs₀, hw_exp (i := i₀) hle₀ (Or.inr le_rfl),
      show Finset.univ.filter (fun l : Fin k ↦ l < i₀) = ∅ by ext l; simp [i₀, Fin.lt_def],
      Finset.sum_empty, zero_add, show i₀.castSucc = 0 by rfl, plan.stressChange_zero,
      sub_zero] at hsum₁
    exact (mul_eq_zero.mp hsum₁).resolve_left (plan.stressChange_succ_pos i₀).ne'
  have hw₁ : w i₁ = 0 := by
    have hs₁ : i₁.succ = ⟨2, by omega⟩ := rfl
    have hhi₁ : i₁.val + 1 = k ∨ plan.inspect m₂ ≤ plan.stressChange i₁.succ :=
      Or.inr (by simpa [hs₁] using hm₂_hi)
    rw [hw_exp (i := i₁) (by simpa [i₁] using hm₂_lo.le) hhi₁,
      show Finset.univ.filter (fun l : Fin k ↦ l < i₁) = {i₀} by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.lt_def, Fin.ext_iff, i₀, i₁]; omega,
      Finset.sum_singleton, hw₀, mul_zero, zero_add] at hsum₂
    exact (mul_eq_zero.mp hsum₂).resolve_left (sub_ne_zero.mpr (by simpa [i₁] using hm₂_lo.ne'))
  have heq₀ := (mul_eq_zero.mp hw₀).resolve_left (Real.exp_pos _).ne'
  have heq₁ := (mul_eq_zero.mp hw₁).resolve_left (Real.exp_pos _).ne'
  have hx : plan.stress i₁ - plan.stress i₀ ≠ 0 :=
    sub_ne_zero.mpr (plan.stress_strictMono (Fin.lt_def.mpr (by simp [i₀, i₁]))).ne'
  have hv₁ : v 1 = 0 := (mul_eq_zero.mp
    (by linarith : θ₀ 0 * (plan.stress i₁ - plan.stress i₀) * v 1 = 0)).resolve_left
      (mul_ne_zero hθ₀.ne' hx)
  have hv₀ : v 0 = 0 := by rw [hv₁, mul_zero, add_zero] at heq₀; exact heq₀
  funext r; fin_cases r <;> assumption

private lemma continuous_parametric_plan' {k L : ℕ} (P : ℝ → StepStressPlan k L) (hk : 0 < k)
    (hs : ∀ i, Continuous (fun s ↦ (P s).stress i))
    (hsc : ∀ i, Continuous (fun s ↦ (P s).stressChange i))
    (hin : ∀ j, Continuous (fun s ↦ (P s).inspect j)) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    (∀ m, Continuous (fun s ↦ cellProb (P s) θ₀ m ^ (β - 1) • cellGrad (P s) θ₀ m)) ∧
    Continuous (fun s ↦ infoJ (P s) β θ₀) := by
  have hexp : ∀ i j, Continuous (fun s ↦ stageExposure (P s) i ((P s).inspect j)) := by
    intro i j; by_cases hi : i.val + 1 = k <;> simp only [stageExposure_def, hi, ↓reduceIte] <;>
      fun_prop
  have hcdf : ∀ j, Continuous (fun s ↦ cumExpCdf (P s) θ₀ ((P s).inspect j)) := by
    intro j; simp only [cumExpCdf_def, cumHazard_def, stageRate_def]; fun_prop
  have hp : ∀ m, Continuous (fun s ↦ cellProb (P s) θ₀ m) := Fin.lastCases
    ((continuous_const.sub (hcdf _)).congr fun s ↦ (cellProb_last (P s) θ₀).symm)
    fun j ↦ ((hcdf _).sub (hcdf _)).congr fun s ↦ (cellProb_castSucc (P s) θ₀ j).symm
  have hz : ∀ m, Continuous (fun s ↦ zVec (P s) θ₀ m) := fun m ↦
    continuous_iff_continuousAt.mpr fun _ ↦ tendsto_euclidean2_iff'.mpr fun r ↦
      Continuous.continuousAt <| by
        simp_rw [zVec_apply_eq', cumHazard_def, stageRate_def]; fin_cases r
        · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]; fun_prop
        · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, rate_def]; fun_prop
  have hg : ∀ m, Continuous (fun s ↦ cellGrad (P s) θ₀ m) := Fin.lastCases
    ((hz _).neg.congr fun s ↦ (cellGrad_last (P s) θ₀).symm)
    fun j ↦ ((hz _).sub (hz _)).congr fun s ↦ (cellGrad_castSucc (P s) θ₀ j).symm
  have hc : ∀ m, Continuous (fun s ↦ cellProb (P s) θ₀ m ^ (β - 1) • cellGrad (P s) θ₀ m) :=
    fun m ↦ (continuous_iff_continuousAt.mpr fun s₀ ↦
      (hp m).continuousAt.rpow_const (Or.inl (cellProb_pos (P s₀) hk hθ₀ m).ne')).smul (hg m)
  refine ⟨hc, continuous_pi fun r ↦ continuous_pi fun c ↦ ?_⟩
  exact (continuous_finsetSum _ fun m _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp (hc m)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (hg m))).congr fun s ↦
        (infoJ_apply' (P s) β θ₀ r c).symm

private lemma exists_opNorm_inv_le_of_lower_bound {J : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpd : ∀ s, (J s).PosDef)
    (hlb : ∀ s (u : EuclideanSpace ℝ (Fin 2)),
      c₀ * ‖u‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (J s) u, u⟫) :
    ∀ s, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((J s)⁻¹)‖ ≤ c₀⁻¹ := by
  intro s
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc₀.le) fun y ↦ ?_
  let u := Matrix.toEuclideanCLM (𝕜 := ℝ) ((J s)⁻¹) y
  have hJu : Matrix.toEuclideanCLM (𝕜 := ℝ) (J s) u = y := by
    dsimp only [u]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hpd s).isUnit),
      map_one]
    rfl
  have hsq : c₀ * ‖u‖ ^ 2 ≤ ‖y‖ * ‖u‖ := by
    calc c₀ * ‖u‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (J s) u, u⟫ := hlb s u
      _ = ⟪y, u⟫ := by rw [hJu]
      _ ≤ ‖y‖ * ‖u‖ := real_inner_le_norm y u
  by_cases hu : u = 0
  · simp only [u] at hu; rw [hu, norm_zero]; positivity
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmul : c₀ * ‖u‖ ≤ ‖y‖ := by
      have : (c₀ * ‖u‖) * ‖u‖ ≤ ‖y‖ * ‖u‖ := by
        linarith [show c₀ * ‖u‖ ^ 2 = c₀ * ‖u‖ * ‖u‖ by ring]
      exact le_of_mul_le_mul_right this hpos
    calc ‖u‖ = c₀⁻¹ * (c₀ * ‖u‖) := by field_simp [hc₀.ne']
      _ ≤ c₀⁻¹ * ‖y‖ := by gcongr

private lemma stageExposure_extendTerminalTimePlan' {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) (i : Fin k) (t : ℝ) :
    stageExposure (extendTerminalTimePlan plan hk T) i t = stageExposure plan i t := by
  rw [stageExposure_def, stageExposure_def, extendTerminalTimePlan_stressChange_castSucc]
  split_ifs
  · rfl
  · rw [show i.succ = (⟨i.val + 1, by omega⟩ : Fin k).castSucc from Fin.ext rfl,
      extendTerminalTimePlan_stressChange_castSucc]

private lemma cumExpCdf_extendTerminalTimePlan' {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cumExpCdf (extendTerminalTimePlan plan hk T) θ t = cumExpCdf plan θ t := by
  simp [cumExpCdf_def, cumHazard_def, stageRate_def, stageExposure_extendTerminalTimePlan']

private lemma zVec_extendTerminalTimePlan_castSucc' {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (T : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin L) :
    zVec (extendTerminalTimePlan plan hk T) θ j.castSucc = zVec plan θ j.castSucc := by
  ext r; simp [zVec_apply_eq', cumHazard_def, stageRate_def, stageExposure_extendTerminalTimePlan']

public section

/-! ### Section 1: Optimality of `contaminatedMdpdeCurve` for `dpdLoss` ($\beta \ge 0$) -/

/-- For $\beta \ge 0$ and $k \ge 2$, near $\varepsilon = 0$ `contaminatedMdpdeCurve` is a strict
local minimizer of the $\varepsilon$-contaminated DPD loss `dpdLoss β ((1 - ε) • π(θ₀) + ε • δ)
(π ·)`. -/
theorem eventually_isStrictLocalMin_dpdLoss_contaminatedMdpdeCurve {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    ∀ᶠ ε in 𝓝 0, ∃ r > 0, ∀ θ ∈ Metric.ball (contaminatedMdpdeCurve plan hk β hθ₀ δ ε) r,
      θ ≠ contaminatedMdpdeCurve plan hk β hθ₀ δ ε →
      dpdLoss β ((1 - ε) • cellProb plan θ₀ + ε • δ)
          (cellProb plan (contaminatedMdpdeCurve plan hk β hθ₀ δ ε)) <
        dpdLoss β ((1 - ε) • cellProb plan θ₀ + ε • δ) (cellProb plan θ) := by
  let T := contaminatedMdpdeCurve plan hk β hθ₀ δ
  let pMix := fun ε : ℝ ↦ (1 - ε) • cellProb plan θ₀ + ε • δ
  obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_mul_sq_le_inner_toEuclideanCLM (infoJ_posDef plan hk β hθ₀)
  have hst := hasStrictFDerivAt_dpdEstimatingVec_contaminated plan (by omega) β δ hθ₀
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp hst) (half_pos hc₀))
  obtain ⟨r₃, hr₃, hpos_ball⟩ := Metric.mem_nhds_iff.mp
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.tendsto θ₀).eventually (Ioi_mem_nhds hθ₀))
  let r₀ : ℝ := min r₁ r₃
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₃
  have hT_cont : ContinuousAt T 0 :=
    (hasDerivAt_contaminatedMdpdeCurve plan hk β hθ₀ δ).continuousAt
  have hT_zero : T 0 = θ₀ := contaminatedMdpdeCurve_zero plan hk β hθ₀ δ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀,
    (hT_zero ▸ hT_cont.tendsto).eventually (Metric.ball_mem_nhds θ₀ (half_pos hr₀)),
    eventually_contaminatedMdpdeCurve_pos_and_eq_zero plan hk β hθ₀ δ] with ε hε hTε hroot
  refine ⟨r₀ / 2, half_pos hr₀, fun θ hθ_ball hθ_ne ↦ ?_⟩
  let h : EuclideanSpace ℝ (Fin 2) := θ - T ε
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hθ_ne
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, T ε + t • h ∈ Metric.ball θ₀ r₀ := fun t ht ↦ by
    have hd : dist (T ε + t • h) (T ε) = |t| * ‖h‖ := by simp [dist_eq_norm, norm_smul]
    calc dist (T ε + t • h) θ₀ ≤ dist (T ε + t • h) (T ε) + dist (T ε) θ₀ := dist_triangle _ _ _
      _ < 1 * (r₀ / 2) + r₀ / 2 := by
        rw [hd, abs_of_nonneg ht.1]
        exact add_lt_add_of_le_of_lt (mul_le_mul ht.2 (mem_ball_iff_norm.mp hθ_ball).le
          (norm_nonneg _) zero_le_one) hTε
      _ = r₀ := by ring
  let φ : ℝ → ℝ := fun t ↦ dpdLoss β (pMix ε) (cellProb plan (T ε + t • h))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (-(β + 1) * ⟪dpdEstimatingVec plan β (pMix ε) (T ε + t • h), h⟫) t :=
    fun t ht ↦ by
      have hp : 0 < (T ε + t • h) 0 := by
        have hmem : T ε + t • h ∈ Metric.ball θ₀ r₃ :=
          Metric.ball_subset_ball (min_le_right r₁ r₃) (hseg t ht)
        simpa using hpos_ball hmem
      have hd := (hasFDerivAt_dpdLoss_cellProb plan (by omega) β (pMix ε) hp).comp_hasDerivAt t
        ((hasDerivAt_id' t |>.smul_const h).const_add (T ε))
      dsimp only [Function.comp_def] at hd
      convert hd using 1
      simp only [innerSL_apply_apply, one_smul, real_inner_smul_left]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht)
  have hp₁ : (ε, T ε + c • h) ∈ Metric.ball ((0 : ℝ), θ₀) r₁ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hε) (min_le_left _ _),
      lt_of_lt_of_le (hseg c (Ioo_subset_Icc_self hc)) (min_le_left _ _)⟩
  have hp₂ : (ε, T ε) ∈ Metric.ball ((0 : ℝ), θ₀) r₁ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hε) (min_le_left _ _),
      lt_of_lt_of_le (by linarith [hTε] : dist (T ε) θ₀ < r₀) (min_le_left _ _)⟩
  have hpair : ((ε, T ε + c • h), (ε, T ε)) ∈
      Metric.ball (((0 : ℝ), θ₀), ((0 : ℝ), θ₀)) r₁ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hp₁, hp₂⟩
  have hest := hball hpair
  dsimp only [Set.mem_ofPred_eq] at hest
  have hdiff : (ε, T ε + c • h) - (ε, T ε) = ((0 : ℝ), c • h) := by ext <;> simp
  have hnorm_diff : ‖((0 : ℝ), c • h)‖ = c * ‖h‖ := by
    simp [Prod.norm_def, norm_smul, abs_of_pos hc.1,
      max_eq_right (mul_nonneg hc.1.le (norm_nonneg h))]
  have hL0 : ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).smulRight
        (dpdEstimatingVec plan β δ θ₀) - (Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ plan β θ₀)).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) ((0 : ℝ), c • h) =
      -(c • Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ plan β θ₀) h) := by simp
  rw [hdiff, hL0, hnorm_diff] at hest
  rw [show dpdEstimatingVec plan β (pMix ε) (T ε) = 0 from hroot.2, sub_zero,
    sub_neg_eq_add] at hest
  have hcs : |⟪dpdEstimatingVec plan β (pMix ε) (T ε + c • h) +
      c • Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ plan β θ₀) h, h⟫| ≤
      (c₀ / 2) * (c * ‖h‖) * ‖h‖ :=
    (abs_real_inner_le_norm _ h).trans (mul_le_mul_of_nonneg_right hest (norm_nonneg h))
  rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial] at hcs
  have hineq : c * (c₀ / 2) * ‖h‖ ^ 2 ≤
      -⟪dpdEstimatingVec plan β (pMix ε) (T ε + c • h), h⟫ := by
    have h1 := (abs_le.mp hcs).2
    have h2 := mul_le_mul_of_nonneg_left (hc₀_le h) hc.1.le
    linarith [show (c₀ / 2) * (c * ‖h‖) * ‖h‖ = c * (c₀ / 2) * ‖h‖ ^ 2 by ring]
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
  have hpos_lhs : 0 < c * (c₀ / 2) * ‖h‖ ^ 2 :=
    mul_pos (mul_pos hc.1 (half_pos hc₀)) (sq_pos_of_pos hh_pos)
  have hpos : 0 < φ 1 - φ 0 := by
    have h1 : (φ 1 - φ 0) / (1 - 0) =
        (β + 1) * -⟪dpdEstimatingVec plan β (pMix ε) (T ε + c • h), h⟫ := by
      rw [← hslope]; ring
    rw [sub_zero, div_one] at h1; rw [h1]
    exact mul_pos (by linarith) (lt_of_lt_of_le hpos_lhs hineq)
  simpa [φ, h] using hpos

/-- For $\beta \ge 0$ and $k \ge 2$, near $\varepsilon = 0$ `contaminatedMdpdeCurve` is a local
minimizer of the $\varepsilon$-contaminated DPD loss. -/
theorem eventually_isLocalMin_dpdLoss_contaminatedMdpdeCurve {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (δ : Fin (L + 1) → ℝ) :
    ∀ᶠ ε in 𝓝 0, IsLocalMin (fun θ ↦ dpdLoss β ((1 - ε) • cellProb plan θ₀ + ε • δ)
      (cellProb plan θ)) (contaminatedMdpdeCurve plan hk β hθ₀ δ ε) := by
  filter_upwards [eventually_isStrictLocalMin_dpdLoss_contaminatedMdpdeCurve
    plan hk hβ hθ₀ δ] with ε ⟨r, hr, hlt⟩
  exact eventually_of_mem (Metric.ball_mem_nhds _ hr) fun θ hθ ↦ by
    rcases eq_or_ne θ (contaminatedMdpdeCurve plan hk β hθ₀ δ ε) with rfl | hne
    · exact le_rfl
    · exact (hlt θ hθ hne).le

/-! ### Section 2: General-Plan Inspection-Time Leverage ($t_L \to \infty$) -/

/-- **Sign of `shiftDeriv` (`Remark 6`, L423)**: for every SSALT plan, $\theta_0 > 0$, and
stress stage $i \ge 1$ (1-based $i \ge 2$), $a_{i-1}^\ast(\boldsymbol{\theta}) < 0$ (whereas
L423 describes it as positive). -/
theorem shiftDeriv_neg {k L : ℕ} (plan : StepStressPlan k L) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) {i : Fin k} (hi : 0 < i.val) :
    shiftDeriv plan θ i < 0 := by
  rw [shiftDeriv_def]
  refine div_neg_of_neg_of_pos ?_ (stageRate_pos plan hθ i)
  have hmem : (⟨0, lt_trans hi i.isLt⟩ : Fin k) ∈
      Finset.univ.filter (fun l : Fin k ↦ l < i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hi⟩
  have hle : ∀ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
      stageRate plan θ l * (plan.stressChange l.succ - plan.stressChange l.castSucc) *
        (-plan.stress i + plan.stress l) ≤ 0 := fun l hl ↦ by
    have hlt : plan.stress l < plan.stress i :=
      plan.stress_strictMono (Finset.mem_filter.mp hl).2
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (stageRate_pos plan hθ l).le (plan.stageDuration_pos l).le) (by linarith)
  have hlt0 : stageRate plan θ ⟨0, lt_trans hi i.isLt⟩ *
      (plan.stressChange (⟨0, lt_trans hi i.isLt⟩ : Fin k).succ -
        plan.stressChange (⟨0, lt_trans hi i.isLt⟩ : Fin k).castSucc) *
      (-plan.stress i + plan.stress ⟨0, lt_trans hi i.isLt⟩) < 0 := by
    have hlt : plan.stress ⟨0, lt_trans hi i.isLt⟩ < plan.stress i :=
      plan.stress_strictMono (Fin.lt_def.mpr hi)
    exact mul_neg_of_pos_of_neg
      (mul_pos (stageRate_pos plan hθ _) (plan.stageDuration_pos _)) (by linarith)
  have hsum_eq := (Finset.add_sum_erase (Finset.univ.filter (fun l : Fin k ↦ l < i))
    (fun l ↦ stageRate plan θ l * (plan.stressChange l.succ - plan.stressChange l.castSucc) *
      (-plan.stress i + plan.stress l)) hmem).symm
  have hrest : ∑ l ∈ (Finset.univ.filter (fun l : Fin k ↦ l < i)).erase ⟨0, lt_trans hi i.isLt⟩,
      stageRate plan θ l * (plan.stressChange l.succ - plan.stressChange l.castSucc) *
        (-plan.stress i + plan.stress l) ≤ 0 :=
    Finset.sum_nonpos fun l hl ↦ hle l (Finset.mem_of_mem_erase hl)
  linarith

/-- Limiting matrix $\boldsymbol{J}_{\beta,\infty}(\boldsymbol{\theta}_0)$ of
`infoJ (extendTerminalTimePlan plan hk T) β θ₀` as $T \to \infty$ (for $\beta > -1$). -/
@[expose] noncomputable def extendTerminalTimeLimitInfoJ {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let jLast : Fin L := ⟨L - 1, Nat.sub_lt (plan.pos_inspect_of_pos hk) Nat.one_pos⟩
  Matrix.of fun r s ↦
    (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
      cellProb plan θ₀ j.castSucc ^ (β - 1) *
        cellGrad plan θ₀ j.castSucc r * cellGrad plan θ₀ j.castSucc s) +
    (1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc)) ^ (β - 1) *
      zVec plan θ₀ jLast.castSucc r * zVec plan θ₀ jLast.castSucc s

/-- **Positive definiteness of `extendTerminalTimeLimitInfoJ`** whenever $k \ge 2$ and at least one
non-terminal inspection time occurs strictly after $\tau_1$ ($\tau_1 < t_{L-1}$). -/
theorem extendTerminalTimeLimitInfoJ_posDef {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (hτ : plan.stressChange ⟨1, by omega⟩ <
      plan.inspect (⟨L - 1, Nat.sub_lt (plan.pos_inspect_of_pos (by omega))
        Nat.one_pos⟩ : Fin L).castSucc)
    (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    (extendTerminalTimeLimitInfoJ plan (by omega) β θ₀).PosDef := by
  have hk_pos : 0 < k := by omega
  have hL_pos : 0 < L := plan.pos_inspect_of_pos hk_pos
  let jLast : Fin L := ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos⟩
  have hsymm : (extendTerminalTimeLimitInfoJ plan hk_pos β θ₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext r s; simp only [Matrix.transpose_apply, extendTerminalTimeLimitInfoJ, Matrix.of_apply]
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
        cellProb plan θ₀ j.castSucc ^ (β - 1) *
          cellGrad plan θ₀ j.castSucc s * cellGrad plan θ₀ j.castSucc r =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
          cellProb plan θ₀ j.castSucc ^ (β - 1) *
            cellGrad plan θ₀ j.castSucc r * cellGrad plan θ₀ j.castSucc s :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hquad : v ⬝ᵥ (extendTerminalTimeLimitInfoJ plan hk_pos β θ₀).mulVec v =
      (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
        cellProb plan θ₀ j.castSucc ^ (β - 1) *
          (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2) +
      (1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc)) ^ (β - 1) *
        (zVec plan θ₀ jLast.castSucc 0 * v 0 + zVec plan θ₀ jLast.castSucc 1 * v 1) ^ 2 := by
    let S := Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L)
    have hsum : ∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
          (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2 =
        v 0 * ((∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
            cellGrad plan θ₀ j.castSucc 0 * cellGrad plan θ₀ j.castSucc 0) * v 0 +
          (∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
            cellGrad plan θ₀ j.castSucc 0 * cellGrad plan θ₀ j.castSucc 1) * v 1) +
        v 1 * ((∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
            cellGrad plan θ₀ j.castSucc 1 * cellGrad plan θ₀ j.castSucc 0) * v 0 +
          (∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
            cellGrad plan θ₀ j.castSucc 1 * cellGrad plan θ₀ j.castSucc 1) * v 1) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [dotProduct, Matrix.mulVec, extendTerminalTimeLimitInfoJ, Matrix.of_apply,
      Fin.sum_univ_two]
    change _ = _ + _; rw [show (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
        cellProb plan θ₀ j.castSucc ^ (β - 1) *
          (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2) =
      v 0 * ((∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
          cellGrad plan θ₀ j.castSucc 0 * cellGrad plan θ₀ j.castSucc 0) * v 0 +
        (∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
          cellGrad plan θ₀ j.castSucc 0 * cellGrad plan θ₀ j.castSucc 1) * v 1) +
      v 1 * ((∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
          cellGrad plan θ₀ j.castSucc 1 * cellGrad plan θ₀ j.castSucc 0) * v 0 +
        (∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
          cellGrad plan θ₀ j.castSucc 1 * cellGrad plan θ₀ j.castSucc 1) * v 1) from hsum]
    ring
  have h1_pos : 0 < 1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc) := by
    rw [cumExpCdf_def, sub_sub_cancel]; exact Real.exp_pos _
  have hterm_nonneg : ∀ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
      0 ≤ cellProb plan θ₀ j.castSucc ^ (β - 1) *
        (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2 :=
    fun j _ ↦ mul_nonneg (Real.rpow_pos_of_pos (cellProb_pos plan hk_pos hθ₀ _) _).le (sq_nonneg _)
  have hlast_nonneg : 0 ≤ (1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc)) ^ (β - 1) *
      (zVec plan θ₀ jLast.castSucc 0 * v 0 + zVec plan θ₀ jLast.castSucc 1 * v 1) ^ 2 :=
    mul_nonneg (Real.rpow_pos_of_pos h1_pos _).le (sq_nonneg _)
  have hnonneg : 0 ≤ v ⬝ᵥ (extendTerminalTimeLimitInfoJ plan hk_pos β θ₀).mulVec v := by
    rw [hquad]; exact add_nonneg (Finset.sum_nonneg hterm_nonneg) hlast_nonneg
  rw [star_trivial]
  refine lt_of_le_of_ne hnonneg fun heq0 ↦ hv ?_
  have hq0 : v ⬝ᵥ (extendTerminalTimeLimitInfoJ plan hk_pos β θ₀).mulVec v = 0 := heq0.symm
  rw [hquad] at hq0
  have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
      cellProb plan θ₀ j.castSucc ^ (β - 1) *
        (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2 = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg hterm_nonneg, hlast_nonneg])
      (Finset.sum_nonneg hterm_nonneg)
  have hw0 : ∀ j : Fin L, j.val < L - 1 →
      cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1 = 0 := fun j hj ↦ by
    have hmem : j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hle := Finset.single_le_sum hterm_nonneg hmem
    have hsq0 : (cellGrad plan θ₀ j.castSucc 0 * v 0 +
        cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2 = 0 := by
      have hp := Real.rpow_pos_of_pos (cellProb_pos plan hk_pos hθ₀ j.castSucc) (β - 1)
      nlinarith
    exact sq_eq_zero_iff.mp hsq0
  have hz_all := zVec_dot_eq_zero_of_cellGrad plan (θ₀ := θ₀) v (M := L - 1) (by omega) hw0
  obtain ⟨j₀, hj₀⟩ := plan.stressChange_mem_inspect ⟨0, by omega⟩
  have hs₀ : (⟨0, by omega⟩ : Fin (k - 1)).succ = ⟨1, by omega⟩ := rfl
  have hj₀' : plan.inspect j₀.succ = plan.stressChange ⟨1, by omega⟩ := by
    simpa [hs₀] using hj₀
  have hj₀_lt : j₀.val + 1 < L - 1 := by
    by_contra hge
    have hle : jLast.castSucc ≤ j₀.succ := Fin.le_def.mpr (by dsimp [jLast]; omega)
    have ht_le : plan.inspect jLast.castSucc ≤ plan.stressChange ⟨1, by omega⟩ := by
      rw [← hj₀']; exact plan.inspect_strictMono.monotone hle
    exact (not_lt_of_ge ht_le) hτ
  let m₁ : Fin (L + 1) := j₀.succ
  have hm₁_eq : plan.inspect m₁ = plan.stressChange ⟨1, by omega⟩ := hj₀'
  by_cases hle2 : plan.inspect jLast.castSucc ≤ plan.stressChange ⟨2, by omega⟩
  · exact eq_zero_of_zVec_dot_two_stages plan hk hθ₀ v (m₁ := m₁) (m₂ := jLast.castSucc)
      hm₁_eq hτ hle2 (hz_all j₀.succ.val (by dsimp; omega))
      (hz_all jLast.castSucc.val (by dsimp [jLast]; omega))
  · have hk3 : 3 ≤ k := by
      by_contra hlt2
      have hk2 : k = 2 := by omega
      have hlast2 : (⟨2, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hk2.symm
      apply hle2
      rw [hlast2, ← plan.inspect_last]
      exact plan.inspect_strictMono.monotone (Fin.le_last _)
    obtain ⟨j₁, hj₁⟩ := plan.stressChange_mem_inspect ⟨1, by omega⟩
    have hs₁ : (⟨1, by omega⟩ : Fin (k - 1)).succ = ⟨2, by omega⟩ := rfl
    have hj₁' : plan.inspect j₁.succ = plan.stressChange ⟨2, by omega⟩ := by
      simpa [hs₁] using hj₁
    have hlt_last : j₁.succ < jLast.castSucc := by
      by_contra hge
      exact hle2 ((plan.inspect_strictMono.monotone (not_lt.mp hge)).trans hj₁'.le)
    have hm₂_lo : plan.stressChange ⟨1, by omega⟩ < plan.inspect j₁.succ := by
      rw [hj₁']
      exact plan.stressChange_strictMono (Fin.lt_def.mpr (by norm_num : (1 : ℕ) < 2))
    exact eq_zero_of_zVec_dot_two_stages plan hk hθ₀ v (m₁ := m₁) (m₂ := j₁.succ)
      hm₁_eq hm₂_lo hj₁'.le (hz_all j₀.succ.val (by dsimp; omega))
      (hz_all j₁.succ.val (Nat.le_of_lt (by
        simpa [jLast] using Fin.lt_def.mp hlt_last)))

/-- **Necessity of $\tau_1 < t_{L-1}$**: if $t_{L-1} \le \tau_1$ (in particular when $L = 2$),
`extendTerminalTimeLimitInfoJ` is singular ($\det = 0$, not `PosDef`). -/
theorem det_extendTerminalTimeLimitInfoJ_eq_zero_of_le {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k)
    (hle : plan.inspect (⟨L - 1, Nat.sub_lt (plan.pos_inspect_of_pos (by omega))
        Nat.one_pos⟩ : Fin L).castSucc ≤
      plan.stressChange ⟨1, by omega⟩)
    (β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    ¬ (extendTerminalTimeLimitInfoJ plan (by omega) β θ₀).PosDef ∧
      (extendTerminalTimeLimitInfoJ plan (by omega) β θ₀).det = 0 := by
  have hk_pos : 0 < k := by omega
  have hL_pos : 0 < L := plan.pos_inspect_of_pos hk_pos
  let jLast : Fin L := ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos⟩
  let v : Fin 2 → ℝ := ![-(θ₀ 0 * plan.stress ⟨0, hk_pos⟩), 1]
  have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 1
  have hz_le : ∀ m : Fin (L + 1), plan.inspect m ≤ plan.stressChange ⟨1, by omega⟩ →
      zVec plan θ₀ m 1 = (θ₀ 0 * plan.stress ⟨0, hk_pos⟩) * zVec plan θ₀ m 0 := fun m hm ↦ by
    rw [zVec_apply_eq', zVec_apply_eq']
    have hsum_eq : ∀ r : Fin 2,
        ∑ i : Fin k, stageExposure plan i (plan.inspect m) *
          (if r = 0 then Real.exp (θ₀ 1 * plan.stress i)
          else rate θ₀ (plan.stress i) * plan.stress i) =
        stageExposure plan ⟨0, hk_pos⟩ (plan.inspect m) *
          (if r = 0 then Real.exp (θ₀ 1 * plan.stress ⟨0, hk_pos⟩)
          else rate θ₀ (plan.stress ⟨0, hk_pos⟩) * plan.stress ⟨0, hk_pos⟩) := fun r ↦ by
      refine Finset.sum_eq_single (⟨0, hk_pos⟩ : Fin k) (fun i _ hi ↦ ?_)
        (fun h0 ↦ absurd (Finset.mem_univ _) h0)
      have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
      have hm_le : plan.inspect m ≤ plan.stressChange i.castSucc :=
        hm.trans (plan.stressChange_strictMono.monotone (Fin.le_def.mpr hi_pos))
      rw [stageExposure_eq_zero_of_le plan hm_le, zero_mul]
    rw [hsum_eq 1, hsum_eq 0]
    have h1 : ((1 : Fin 2) ≠ 0) := by decide
    simp only [h1, ↓reduceIte, rate_def]; ring
  have hzm : ∀ m : Fin (L + 1), m.val ≤ L - 1 →
      zVec plan θ₀ m 0 * v 0 + zVec plan θ₀ m 1 * v 1 = 0 := fun m hm ↦ by
    have hm_le : plan.inspect m ≤ plan.stressChange ⟨1, by omega⟩ :=
      (plan.inspect_strictMono.monotone (Fin.le_def.mpr (by dsimp [jLast]; exact hm))).trans hle
    rw [hz_le m hm_le]; simp [v]; ring
  have hw_dot : ∀ j : Fin L, j.val + 1 < L →
      cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1 = 0 := fun j hj ↦ by
    rw [cellGrad_castSucc]; simp only [PiLp.sub_apply]
    have h1 := hzm j.succ (by dsimp; omega)
    have h0 := hzm j.castSucc (by dsimp; omega)
    linarith
  have hMv : (extendTerminalTimeLimitInfoJ plan hk_pos β θ₀).mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, extendTerminalTimeLimitInfoJ, Matrix.of_apply,
      Fin.sum_univ_two, Pi.zero_apply]
    have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
          cellProb plan θ₀ j.castSucc ^ (β - 1) *
            cellGrad plan θ₀ j.castSucc r * cellGrad plan θ₀ j.castSucc 0) * v 0 +
        (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
          cellProb plan θ₀ j.castSucc ^ (β - 1) *
            cellGrad plan θ₀ j.castSucc r * cellGrad plan θ₀ j.castSucc 1) * v 1 = 0 := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hj_lt := (Finset.mem_filter.mp hj).2
        calc cellProb plan θ₀ j.castSucc ^ (β - 1) * cellGrad plan θ₀ j.castSucc r *
              cellGrad plan θ₀ j.castSucc 0 * v 0 +
            cellProb plan θ₀ j.castSucc ^ (β - 1) * cellGrad plan θ₀ j.castSucc r *
              cellGrad plan θ₀ j.castSucc 1 * v 1
            = cellProb plan θ₀ j.castSucc ^ (β - 1) * cellGrad plan θ₀ j.castSucc r *
                (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) := by
              ring
          _ = 0 := by rw [hw_dot j hj_lt, mul_zero]
    have h2 : (1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc)) ^ (β - 1) *
          zVec plan θ₀ jLast.castSucc r * zVec plan θ₀ jLast.castSucc 0 * v 0 +
        (1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc)) ^ (β - 1) *
          zVec plan θ₀ jLast.castSucc r * zVec plan θ₀ jLast.castSucc 1 * v 1 = 0 := by
      calc _ = (1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc)) ^ (β - 1) *
            zVec plan θ₀ jLast.castSucc r *
            (zVec plan θ₀ jLast.castSucc 0 * v 0 + zVec plan θ₀ jLast.castSucc 1 * v 1) := by ring
        _ = 0 := by rw [hzm jLast.castSucc le_rfl, mul_zero]
    linarith
  refine ⟨fun hpd ↦ ?_, Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMv⟩⟩
  have h := hpd.dotProduct_mulVec_pos hv_ne
  rw [hMv, dotProduct_zero] at h
  exact lt_irrefl 0 h

/-- For **every** SSALT plan ($k > 0$) and $\beta > -1$, as $T \to \infty$,
`infoJ (extendTerminalTimePlan plan hk T) β θ₀` converges to `extendTerminalTimeLimitInfoJ`. -/
theorem tendsto_infoJ_extendTerminalTimePlan {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {β : ℝ} (hβ : -1 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    Tendsto (fun T ↦ infoJ (extendTerminalTimePlan plan hk T) β θ₀) atTop
      (𝓝 (extendTerminalTimeLimitInfoJ plan hk β θ₀)) := by
  have hL_pos : 0 < L := plan.pos_inspect_of_pos hk
  let jLast : Fin L := ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos⟩
  let pT := extendTerminalTimePlan plan hk
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
  have hfixed : ∀ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L), ∀ T : ℝ,
      (cellProb (pT T) θ₀ j.castSucc ^ (β - 1) • cellGrad (pT T) θ₀ j.castSucc) r *
        cellGrad (pT T) θ₀ j.castSucc s =
      cellProb plan θ₀ j.castSucc ^ (β - 1) *
        cellGrad plan θ₀ j.castSucc r * cellGrad plan θ₀ j.castSucc s := by
    intro j hj T
    have hj_lt := (Finset.mem_filter.mp hj).2
    have hsucc : j.succ = (⟨j.val + 1, hj_lt⟩ : Fin L).castSucc := Fin.ext rfl
    dsimp only [pT]
    simp only [PiLp.smul_apply, smul_eq_mul, cellProb_castSucc, cellGrad_castSucc, hsucc,
      extendTerminalTimePlan_inspect_castSucc, cumExpCdf_extendTerminalTimePlan',
      zVec_extendTerminalTimePlan_castSucc', PiLp.sub_apply]
  have hterm : Tendsto (fun T ↦ (cellProb (pT T) θ₀ jLast.castSucc ^ (β - 1) •
        cellGrad (pT T) θ₀ jLast.castSucc) r * cellGrad (pT T) θ₀ jLast.castSucc s)
      atTop (𝓝 ((1 - cumExpCdf plan θ₀ (plan.inspect jLast.castSucc)) ^ (β - 1) *
        zVec plan θ₀ jLast.castSucc r * zVec plan θ₀ jLast.castSucc s)) := by
    have hz_last : Tendsto (fun T ↦ zVec (pT T) θ₀ (Fin.last L) s) atTop (𝓝 0) := by
      have hlast : Tendsto (fun T ↦ cellProb (pT T) θ₀ (Fin.last L) ^ ((1 : ℝ) - 1) •
          cellGrad (pT T) θ₀ (Fin.last L)) atTop (𝓝 0) :=
        tendsto_survivalCell_pos_extendTerminalTimePlan_zero plan hk zero_lt_one hθ₀
      have hlast_s := (tendsto_euclidean2_iff'.mp hlast s).neg
      simp only [PiLp.zero_apply, neg_zero] at hlast_s
      refine Tendsto.congr (fun T ↦ ?_) hlast_s
      simp [cellGrad_last]
    have hg : Tendsto (fun T ↦ cellGrad (pT T) θ₀ jLast.castSucc s) atTop
        (𝓝 (-zVec plan θ₀ jLast.castSucc s)) := by
      have hsucc : jLast.succ = Fin.last L := Fin.ext (Nat.sub_add_cancel hL_pos)
      have hsub := hz_last.sub (tendsto_const_nhds (x := zVec plan θ₀ jLast.castSucc s))
      rw [zero_sub] at hsub
      refine Tendsto.congr (fun T ↦ ?_) hsub
      dsimp only [pT]
      simp only [cellGrad_castSucc, hsucc, zVec_extendTerminalTimePlan_castSucc', PiLp.sub_apply]
    have hcell := tendsto_euclidean2_iff'.mp
      (tendsto_terminalFailureCell_extendTerminalTimePlan plan hk β hθ₀) r
    have hmul := hcell.mul hg
    simpa only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, neg_mul, mul_neg, neg_neg,
      mul_assoc] using hmul
  have hsurv : Tendsto (fun T ↦ (cellProb (pT T) θ₀ (Fin.last L) ^ (β - 1) •
        cellGrad (pT T) θ₀ (Fin.last L)) r * cellGrad (pT T) θ₀ (Fin.last L) s)
      atTop (𝓝 0) := by
    have hsv := tendsto_euclidean2_iff'.mp (tendsto_survivalCell_pos_extendTerminalTimePlan_zero
      plan hk (by linarith : 0 < (β + 1) / 2) hθ₀)
    refine Tendsto.congr (fun T ↦ ?_) (mul_zero (0 : ℝ) ▸ (hsv r).mul (hsv s))
    have hp := (Real.rpow_add (cellProb_pos (pT T) hk hθ₀ (Fin.last L))
      ((β + 1) / 2 - 1) ((β + 1) / 2 - 1)).symm
    rw [show (β + 1) / 2 - 1 + ((β + 1) / 2 - 1) = β - 1 by ring] at hp
    change _ * _ = (cellProb (pT T) θ₀ (Fin.last L) ^ (β - 1) •
      cellGrad (pT T) θ₀ (Fin.last L)) r * cellGrad (pT T) θ₀ (Fin.last L) s
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination
      cellGrad (pT T) θ₀ (Fin.last L) r * cellGrad (pT T) θ₀ (Fin.last L) s * hp
  have hsplit : ∀ T : ℝ, infoJ (pT T) β θ₀ r s =
      (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
        cellProb plan θ₀ j.castSucc ^ (β - 1) *
          cellGrad plan θ₀ j.castSucc r * cellGrad plan θ₀ j.castSucc s) +
      (cellProb (pT T) θ₀ jLast.castSucc ^ (β - 1) •
        cellGrad (pT T) θ₀ jLast.castSucc) r * cellGrad (pT T) θ₀ jLast.castSucc s +
      (cellProb (pT T) θ₀ (Fin.last L) ^ (β - 1) •
        cellGrad (pT T) θ₀ (Fin.last L)) r * cellGrad (pT T) θ₀ (Fin.last L) s := fun T ↦ by
    rw [infoJ_apply', Fin.sum_univ_castSucc]
    have hjLast_nmem : jLast ∉ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L) := by
      simp [jLast]; omega
    have hsplit_L : (Finset.univ : Finset (Fin L)) =
        insert jLast (Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
        true_iff]
      change j.val = L - 1 ∨ j.val + 1 < L
      have hj := j.isLt
      omega
    conv_lhs =>
      arg 1; rw [hsplit_L, Finset.sum_insert hjLast_nmem]
    have hcong : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
        (cellProb (pT T) θ₀ j.castSucc ^ (β - 1) • cellGrad (pT T) θ₀ j.castSucc) r *
          cellGrad (pT T) θ₀ j.castSucc s =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L),
          cellProb plan θ₀ j.castSucc ^ (β - 1) *
            cellGrad plan θ₀ j.castSucc r * cellGrad plan θ₀ j.castSucc s :=
      Finset.sum_congr rfl fun j hj ↦ hfixed j hj T
    rw [hcong]; ring
  refine Tendsto.congr (fun T ↦ (hsplit T).symm) ?_
  simpa [extendTerminalTimeLimitInfoJ, jLast, add_zero] using
    (tendsto_const_nhds.add hterm).add hsurv

/-- **General-plan MLE influence-function divergence as $t_L \to \infty$**: for every SSALT plan
with $k \ge 2$ and survival contamination $\boldsymbol{\delta} = \boldsymbol{e}_{L+1}$, at
$\beta = 0$ we have `‖mdpdeInfluenceFun (extendTerminalTimePlan plan hk T) 0 θ₀ δ‖ → +∞` as
$T \to \infty$. -/
theorem tendsto_norm_mdpdeInfluenceFun_zero_survival_extendTerminalTimePlan_atTop {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 2 ≤ k)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    Tendsto (fun T ↦ ‖mdpdeInfluenceFun (extendTerminalTimePlan plan (by omega) T) 0 θ₀
      (Pi.single (Fin.last L) (1 : ℝ))‖) atTop atTop := by
  let pT := extendTerminalTimePlan plan (by omega)
  let Jlim := extendTerminalTimeLimitInfoJ plan (by omega) 0 θ₀
  let C := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Jlim‖ + 1
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_norm_dpdEstimatingVec_zero_survival_atTop
    plan (by omega) hθ₀).atTop_mul_const (inv_pos.mpr (by positivity : 0 < C)))
  filter_upwards [((Matrix.continuous_toEuclideanCLM.tendsto _ |>.comp
    (tendsto_infoJ_extendTerminalTimePlan plan (by omega)
      (β := 0) (by norm_num) hθ₀)).norm).eventually (ge_mem_nhds (lt_add_one _))] with T hT_op
  have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (pT T) 0 θ₀) (mdpdeInfluenceFun (pT T) 0 θ₀
      (Pi.single (Fin.last L) 1)) = dpdEstimatingVec (pT T) 0 (Pi.single (Fin.last L) 1) θ₀ := by
    rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
        (infoJ_posDef (pT T) hk 0 hθ₀).det_pos.ne']
  have hle := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (pT T) 0 θ₀)).le_opNorm
    (mdpdeInfluenceFun (pT T) 0 θ₀ (Pi.single (Fin.last L) (1 : ℝ)))).trans
    (mul_le_mul_of_nonneg_right hT_op (norm_nonneg _))
  rw [hid] at hle
  exact (div_le_iff₀' (by positivity : 0 < C)).mpr hle |>.trans_eq'
    (by rw [mul_comm, div_eq_inv_mul])

/-- **General-plan MDPDE influence-function boundedness as $t_L \to \infty$**: for every SSALT
plan with $k \ge 2$ and $\tau_1 < t_{L-1}$, and every $\beta > 0$ and $\boldsymbol{\delta}$,
`‖mdpdeInfluenceFun (extendTerminalTimePlan plan hk T) β θ₀ δ‖` stays uniformly bounded for all
$T \ge t_L$. -/
theorem exists_norm_mdpdeInfluenceFun_pos_extendTerminalTimePlan_le {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (hτ : plan.stressChange ⟨1, by omega⟩ <
      plan.inspect (⟨L - 1, Nat.sub_lt (plan.pos_inspect_of_pos (by omega))
        Nat.one_pos⟩ : Fin L).castSucc)
    {β : ℝ} (hβ : 0 < β) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (δ : Fin (L + 1) → ℝ) :
    ∃ B ≥ 0, ∀ T ≥ plan.inspect (Fin.last L),
      ‖mdpdeInfluenceFun (extendTerminalTimePlan plan (by omega) T) β θ₀ δ‖ ≤ B := by
  let pT := extendTerminalTimePlan plan (by omega)
  have hcont_J : Continuous (fun T ↦ infoJ (pT T) β θ₀) :=
    (continuous_parametric_plan' pT (by omega) (fun _ ↦ continuous_const)
      (Fin.lastCases ((continuous_const.max continuous_id).congr fun _ ↦
        (Fin.lastCases_last (motive := fun _ ↦ ℝ)).symm) fun i ↦ continuous_const.congr fun T ↦
          (extendTerminalTimePlan_stressChange_castSucc plan (by omega) T i).symm)
      (Fin.lastCases ((continuous_const.max continuous_id).congr fun T ↦
        (extendTerminalTimePlan_inspect_last plan (by omega) T).symm) fun j ↦
          continuous_const.congr fun T ↦
            (extendTerminalTimePlan_inspect_castSucc plan (by omega) T j).symm)
      β hθ₀).2
  have hdet_lim : (extendTerminalTimeLimitInfoJ plan (by omega) β θ₀).det ≠ 0 :=
    (extendTerminalTimeLimitInfoJ_posDef plan hk hτ β hθ₀).det_pos.ne'
  obtain ⟨B₁, hB₁₀, hB₁⟩ := exists_norm_le_of_continuousOn_of_tendsto_atTop'
    (t₀ := plan.inspect (Fin.last L))
    (continuous_iff_continuousAt.mpr fun T ↦ (continuousAt_toEuclideanCLM_inv'
      (infoJ_posDef (pT T) hk β hθ₀).det_pos.ne').tendsto.comp hcont_J.continuousAt).continuousOn
    ((continuousAt_toEuclideanCLM_inv' hdet_lim).tendsto.comp
      (tendsto_infoJ_extendTerminalTimePlan plan (by omega) (by linarith : -1 < β) hθ₀))
  obtain ⟨B₂, hB₂₀, hB₂⟩ := exists_norm_dpdEstimatingVec_pos_extendTerminalTimePlan_le
    plan (by omega) hβ hθ₀ δ
  refine ⟨B₁ * B₂, mul_nonneg hB₁₀ hB₂₀, fun T hT ↦ ?_⟩
  rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) ((infoJ (pT T) β θ₀)⁻¹)).le_opNorm _).trans
    (mul_le_mul (hB₁ T hT) (hB₂ T hT) (norm_nonneg _) hB₁₀)

/-! ### Section 3: General-Plan Stress-Level Leverage ($x_k \to \infty$, $k \ge 3$) -/

private noncomputable def fixedEarlyInfoJ {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦
        plan.inspect j.succ ≤
          plan.stressChange (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).castSucc),
      cellProb plan θ₀ j.castSucc ^ (β - 1) *
        cellGrad plan θ₀ j.castSucc r * cellGrad plan θ₀ j.castSucc s

private lemma fixedEarlyInfoJ_posDef {k L : ℕ} (plan : StepStressPlan k L) (hk : 3 ≤ k)
    (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    (fixedEarlyInfoJ plan (by omega) β θ₀).PosDef := by
  have hk_pos : 0 < k := by omega
  let S := Finset.univ.filter (fun j : Fin L ↦
    plan.inspect j.succ ≤
      plan.stressChange (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc)
  have hsymm : (fixedEarlyInfoJ plan hk_pos β θ₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext r s; simp only [Matrix.transpose_apply, fixedEarlyInfoJ, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hquad : v ⬝ᵥ (fixedEarlyInfoJ plan hk_pos β θ₀).mulVec v =
      ∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
        (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, fixedEarlyInfoJ, Matrix.of_apply, Fin.sum_univ_two,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_nonneg : ∀ j ∈ S, 0 ≤ cellProb plan θ₀ j.castSucc ^ (β - 1) *
      (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2 :=
    fun j _ ↦ mul_nonneg (Real.rpow_pos_of_pos (cellProb_pos plan hk_pos hθ₀ _) _).le (sq_nonneg _)
  have hnonneg : 0 ≤ v ⬝ᵥ (fixedEarlyInfoJ plan hk_pos β θ₀).mulVec v := by
    rw [hquad]; exact Finset.sum_nonneg hterm_nonneg
  rw [star_trivial]
  refine lt_of_le_of_ne hnonneg fun heq0 ↦ hv ?_
  have hq0 : ∑ j ∈ S, cellProb plan θ₀ j.castSucc ^ (β - 1) *
      (cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1) ^ 2 = 0 := by
    rw [← hquad, heq0]
  obtain ⟨j₀, hj₀⟩ := plan.stressChange_mem_inspect ⟨0, by omega⟩
  obtain ⟨j₁, hj₁⟩ := plan.stressChange_mem_inspect ⟨1, by omega⟩
  have hs₀ : (⟨0, by omega⟩ : Fin (k - 1)).succ = ⟨1, by omega⟩ := rfl
  have hs₁ : (⟨1, by omega⟩ : Fin (k - 1)).succ = ⟨2, by omega⟩ := rfl
  have hj₀' : plan.inspect j₀.succ = plan.stressChange ⟨1, by omega⟩ := by
    simpa [hs₀] using hj₀
  have hj₁' : plan.inspect j₁.succ = plan.stressChange ⟨2, by omega⟩ := by
    simpa [hs₁] using hj₁
  have hj₁_mem : j₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by
    rw [hj₁']
    exact plan.stressChange_strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))⟩
  have hw0 : ∀ j : Fin L, j.val < j₁.val + 1 →
      cellGrad plan θ₀ j.castSucc 0 * v 0 + cellGrad plan θ₀ j.castSucc 1 * v 1 = 0 := fun j hj ↦ by
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      have hle : j.succ ≤ j₁.succ := Fin.le_def.mpr (by dsimp; omega)
      exact (plan.inspect_strictMono.monotone hle).trans (Finset.mem_filter.mp hj₁_mem).2⟩
    have hle := Finset.single_le_sum hterm_nonneg hj_mem
    have hp := Real.rpow_pos_of_pos (cellProb_pos plan hk_pos hθ₀ j.castSucc) (β - 1)
    exact sq_eq_zero_iff.mp (by nlinarith)
  have hz_all := zVec_dot_eq_zero_of_cellGrad plan (θ₀ := θ₀) v (M := j₁.val + 1) (by omega) hw0
  have hj₀_lt : j₀.val + 1 < j₁.val + 1 := by
    by_contra hge
    have hle : j₁.succ ≤ j₀.succ := Fin.le_def.mpr (by dsimp; omega)
    have ht_le : plan.stressChange ⟨2, by omega⟩ ≤ plan.stressChange ⟨1, by omega⟩ := by
      rw [← hj₀', ← hj₁']; exact plan.inspect_strictMono.monotone hle
    exact (plan.stressChange_strictMono (Fin.lt_def.mpr (by norm_num : (1 : ℕ) < 2))).not_ge ht_le
  exact eq_zero_of_zVec_dot_two_stages plan (by omega) hθ₀ v (m₁ := j₀.succ) (m₂ := j₁.succ)
    hj₀' (by
      rw [hj₁']
      exact plan.stressChange_strictMono (Fin.lt_def.mpr (by norm_num : (1 : ℕ) < 2)))
    hj₁'.le (hz_all j₀.succ.val (by dsimp; omega)) (hz_all j₁.succ.val (by dsimp; omega))

private lemma exists_opNorm_inv_infoJ_replaceLastStressPlan_le {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 3 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) :
    ∃ C ≥ 0, ∀ X : ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((infoJ (replaceLastStressPlan plan X) β θ₀)⁻¹)‖ ≤ C := by
  obtain ⟨c₀, hc₀, hc₀_le⟩ :=
    exists_pos_mul_sq_le_inner_toEuclideanCLM (fixedEarlyInfoJ_posDef plan hk β hθ₀)
  refine ⟨c₀⁻¹, inv_nonneg.mpr hc₀.le, exists_opNorm_inv_le_of_lower_bound hc₀
    (fun X ↦ infoJ_posDef (replaceLastStressPlan plan X) (by omega) β hθ₀) fun X u ↦ ?_⟩
  refine (hc₀_le u).trans ?_
  let pX := replaceLastStressPlan plan X
  have hk_pos : 0 < k := by omega
  have hle_terms : ∀ j ∈ Finset.univ.filter (fun j : Fin L ↦
      plan.inspect j.succ ≤
        plan.stressChange (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc),
      cellProb pX θ₀ j.castSucc ^ (β - 1) *
        (cellGrad pX θ₀ j.castSucc 0 * u 0 + cellGrad pX θ₀ j.castSucc 1 * u 1) ^ 2 =
      cellProb plan θ₀ j.castSucc ^ (β - 1) *
        (cellGrad plan θ₀ j.castSucc 0 * u 0 + cellGrad plan θ₀ j.castSucc 1 * u 1) ^ 2 := by
    intro j hj
    have hle := (Finset.mem_filter.mp hj).2
    have hlo : plan.inspect j.castSucc ≤
        plan.stressChange (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc :=
      (plan.inspect_strictMono Fin.castSucc_lt_succ).le.trans hle
    have hH : ∀ {t : ℝ},
        t ≤ plan.stressChange (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc →
        cumHazard pX θ₀ t = cumHazard plan θ₀ t := fun {t} ht ↦ by
      simp only [cumHazard_def, stageRate_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val + 1 = k
      · have h_eq : i.castSucc = (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc :=
          Fin.ext (by simp; omega)
        have htau : t ≤ plan.stressChange i.castSucc := h_eq ▸ ht
        have htauX : t ≤ pX.stressChange i.castSucc := htau
        rw [stageExposure_eq_zero_of_le pX htauX, stageExposure_eq_zero_of_le plan htau,
          zero_mul, zero_mul]
      · rw [show stageExposure pX i t = stageExposure plan i t by
            simp [stageExposure_def, pX],
          replaceLastStressPlan_stress_of_ne plan X hi]
    have hZ : ∀ {t : ℝ},
        t ≤ plan.stressChange (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc →
        ∀ m : Fin (L + 1), plan.inspect m = t → zVec pX θ₀ m = zVec plan θ₀ m := by
      intro t ht m hm
      ext r; simp only [zVec_apply_eq', pX, replaceLastStressPlan_inspect, hm, hH ht]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val + 1 = k
      · have h_eq : i.castSucc = (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc :=
          Fin.ext (by simp; omega)
        have htau : t ≤ plan.stressChange i.castSucc := h_eq ▸ ht
        have htauX : t ≤ pX.stressChange i.castSucc := htau
        rw [stageExposure_eq_zero_of_le pX htauX, stageExposure_eq_zero_of_le plan htau,
          zero_mul, zero_mul]
      · rw [show stageExposure pX i t = stageExposure plan i t by
            simp [stageExposure_def, pX],
          replaceLastStressPlan_stress_of_ne plan X hi]
    have hcdf : ∀ {t : ℝ},
        t ≤ plan.stressChange (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc →
        cumExpCdf pX θ₀ t = cumExpCdf plan θ₀ t := fun {t} ht ↦ by
      rw [cumExpCdf_def, cumExpCdf_def, hH ht]
    simp only [cellProb_castSucc, cellGrad_castSucc, pX, replaceLastStressPlan_inspect,
      hcdf hle, hcdf hlo, hZ hle j.succ rfl, hZ hlo j.castSucc rfl]
  have hinner : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ),
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M u, u⟫ = u.ofLp ⬝ᵥ M.mulVec u.ofLp := fun M ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply]
  rw [hinner, hinner]
  have hJ_quad : u.ofLp ⬝ᵥ (infoJ pX β θ₀).mulVec u.ofLp =
      ∑ m : Fin (L + 1), cellProb pX θ₀ m ^ (β - 1) *
        (cellGrad pX θ₀ m 0 * u 0 + cellGrad pX θ₀ m 1 * u 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, infoJ_apply', Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hF_quad : u.ofLp ⬝ᵥ (fixedEarlyInfoJ plan hk_pos β θ₀).mulVec u.ofLp =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦
          plan.inspect j.succ ≤
            plan.stressChange (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc),
        cellProb plan θ₀ j.castSucc ^ (β - 1) *
          (cellGrad plan θ₀ j.castSucc 0 * u 0 + cellGrad plan θ₀ j.castSucc 1 * u 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, fixedEarlyInfoJ, Matrix.of_apply, Fin.sum_univ_two,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hJ_quad, hF_quad, Fin.sum_univ_castSucc]
  have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦
        plan.inspect j.succ ≤
          plan.stressChange (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc),
      cellProb pX θ₀ j.castSucc ^ (β - 1) *
        (cellGrad pX θ₀ j.castSucc 0 * u 0 + cellGrad pX θ₀ j.castSucc 1 * u 1) ^ 2 ≤
      ∑ j : Fin L, cellProb pX θ₀ j.castSucc ^ (β - 1) *
        (cellGrad pX θ₀ j.castSucc 0 * u 0 + cellGrad pX θ₀ j.castSucc 1 * u 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
      mul_nonneg (Real.rpow_pos_of_pos (cellProb_pos pX (by omega) hθ₀ _) _).le (sq_nonneg _)
  have hlast_nonneg : 0 ≤ cellProb pX θ₀ (Fin.last L) ^ (β - 1) *
      (cellGrad pX θ₀ (Fin.last L) 0 * u 0 + cellGrad pX θ₀ (Fin.last L) 1 * u 1) ^ 2 :=
    mul_nonneg (Real.rpow_pos_of_pos (cellProb_pos pX (by omega) hθ₀ _) _).le (sq_nonneg _)
  rw [← Finset.sum_congr rfl hle_terms]; linarith

/-- **General-plan boundedness of `mdpdeInfluenceFun` as $x_k \to \infty$ ($k \ge 3$, $\beta > 0$,
$\theta_1 > 0$)**: `‖mdpdeInfluenceFun (replaceLastStressPlan plan X) β θ₀ δ‖` stays uniformly
bounded for all $X \ge x_k$. -/
theorem exists_norm_mdpdeInfluenceFun_pos_replaceLastStressPlan_pos_theta1_le {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 3 ≤ k) {β : ℝ} (hβ : 0 < β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : 0 < θ₀ 1) (δ : Fin (L + 1) → ℝ) :
    let iLast : Fin k := ⟨k - 1, by omega⟩
    ∃ B ≥ 0, ∀ X ≥ plan.stress iLast,
      ‖mdpdeInfluenceFun (replaceLastStressPlan plan X) β θ₀ δ‖ ≤ B := by
  obtain ⟨C, hC₀, hC⟩ := exists_opNorm_inv_infoJ_replaceLastStressPlan_le plan hk β hθ₀
  obtain ⟨B, hB₀, hB⟩ :=
    exists_norm_dpdEstimatingVec_pos_beta_pos_theta1_le plan (by omega) hβ hθ₀ hθ₁ δ
  refine ⟨C * B, mul_nonneg hC₀ hB₀, fun X hX ↦ ?_⟩
  rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ)
    ((infoJ (replaceLastStressPlan plan X) β θ₀)⁻¹)).le_opNorm _).trans
    (mul_le_mul (hC X) (hB X hX) (norm_nonneg _) hC₀)

/-- **General-plan boundedness of `mdpdeInfluenceFun` as $x_k \to \infty$ ($k \ge 3$, $\beta > 0$,
$\theta_1 < 0$)**: `‖mdpdeInfluenceFun (replaceLastStressPlan plan X) β θ₀ δ‖` stays uniformly
bounded for all $X \ge x_k$. -/
theorem exists_norm_mdpdeInfluenceFun_pos_replaceLastStressPlan_neg_theta1_le {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 3 ≤ k) {β : ℝ} (hβ : 0 < β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (hθ₁ : θ₀ 1 < 0) (δ : Fin (L + 1) → ℝ) :
    let iLast : Fin k := ⟨k - 1, by omega⟩
    ∃ B ≥ 0, ∀ X ≥ plan.stress iLast,
      ‖mdpdeInfluenceFun (replaceLastStressPlan plan X) β θ₀ δ‖ ≤ B := by
  obtain ⟨C, hC₀, hC⟩ := exists_opNorm_inv_infoJ_replaceLastStressPlan_le plan hk β hθ₀
  obtain ⟨B, hB₀, hB⟩ :=
    exists_norm_dpdEstimatingVec_pos_beta_neg_theta1_le plan (by omega) hβ hθ₀ hθ₁ δ
  refine ⟨C * B, mul_nonneg hC₀ hB₀, fun X hX ↦ ?_⟩
  rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ)
    ((infoJ (replaceLastStressPlan plan X) β θ₀)⁻¹)).le_opNorm _).trans
    (mul_le_mul (hC X) (hB X hX) (norm_nonneg _) hC₀)

private lemma exists_norm_infoJ_replaceLastStressPlan_zero_le {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hcell : ∀ m, ∃ v : EuclideanSpace ℝ (Fin 2), Tendsto (fun X ↦
      cellProb (replaceLastStressPlan plan X) θ₀ m ^ ((1 / 2 : ℝ) - 1) •
        cellGrad (replaceLastStressPlan plan X) θ₀ m) atTop (𝓝 v)) :
    let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    ∃ C ≥ 0, ∀ X ≥ plan.stress iLast,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (replaceLastStressPlan plan X) 0 θ₀)‖ ≤ C := by
  let pX := replaceLastStressPlan plan
  have hcont_J : Continuous (fun X ↦ infoJ (pX X) 0 θ₀) :=
    (continuous_parametric_plan' pX hk (fun i ↦ by
      by_cases hi : i.val + 1 = k
      · exact (continuous_const.max continuous_id).congr fun X ↦
          (replaceLastStressPlan_stress_of_eq plan X hi).symm
      · exact continuous_const.congr fun X ↦ (replaceLastStressPlan_stress_of_ne plan X hi).symm)
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) 0 hθ₀).2
  choose v hv using hcell
  let Jlim : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r s ↦ ∑ m : Fin (L + 1), v m r * v m s
  have hlim : Tendsto (fun X ↦ infoJ (pX X) 0 θ₀) atTop (𝓝 Jlim) := by
    refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
    simp only [infoJ_apply', Jlim, Matrix.of_apply]
    refine tendsto_finsetSum _ fun m _ ↦ Tendsto.congr (fun X ↦ ?_)
      ((tendsto_euclidean2_iff'.mp (hv m) r).mul (tendsto_euclidean2_iff'.mp (hv m) s))
    have hp := (Real.rpow_add (cellProb_pos (pX X) hk hθ₀ m)
      ((1 / 2 : ℝ) - 1) ((1 / 2 : ℝ) - 1)).symm
    rw [show (1 / 2 : ℝ) - 1 + ((1 / 2 : ℝ) - 1) = 0 - 1 by ring] at hp
    change _ * _ = (cellProb (pX X) θ₀ m ^ ((0 : ℝ) - 1) • cellGrad (pX X) θ₀ m) r *
      cellGrad (pX X) θ₀ m s
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination cellGrad (pX X) θ₀ m r * cellGrad (pX X) θ₀ m s * hp
  exact exists_norm_le_of_continuousOn_of_tendsto_atTop'
    (t₀ := plan.stress ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
    (Matrix.continuous_toEuclideanCLM.continuousOn.comp hcont_J.continuousOn (mapsTo_univ _ _))
    (Matrix.continuous_toEuclideanCLM.tendsto _ |>.comp hlim)

/-- **General-plan MLE influence-function divergence as $x_k \to \infty$ ($k \ge 3$,
$\theta_1 > 0$)**: under survival contamination $\boldsymbol{\delta} = \boldsymbol{e}_{L+1}$,
`‖mdpdeInfluenceFun (replaceLastStressPlan plan X) 0 θ₀ δ‖ → +∞`. -/
theorem tendsto_norm_mdpdeInfluenceFun_zero_replaceLastStressPlan_pos_theta1_atTop {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 3 ≤ k) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) (hθ₁ : 0 < θ₀ 1) :
    Tendsto (fun X ↦ ‖mdpdeInfluenceFun (replaceLastStressPlan plan X) 0 θ₀
      (Pi.single (Fin.last L) (1 : ℝ))‖) atTop atTop := by
  let pX := replaceLastStressPlan plan
  obtain ⟨C, hC₀, hC⟩ := exists_norm_infoJ_replaceLastStressPlan_zero_le plan (by omega) hθ₀
    (exists_tendsto_cell_pos_beta_pos_theta1 plan (by omega) (by norm_num) hθ₀ hθ₁)
  let C' := C + 1
  have hC'_pos : 0 < C' := by positivity
  have hnorm_div : Tendsto (fun X ↦ ‖dpdEstimatingVec (pX X) 0
      (Pi.single (Fin.last L) (1 : ℝ)) θ₀‖) atTop atTop := by
    have hbot := tendsto_survivalCell_zero_pos_theta1_atBot plan (by omega) hθ₀ hθ₁ 0
    have habs : Tendsto (fun X ↦ |cellGrad (pX X) θ₀ (Fin.last L) 0 *
        cellProb (pX X) θ₀ (Fin.last L) ^ ((0 : ℝ) - 1)|) atTop atTop :=
      tendsto_abs_atBot_atTop.comp hbot
    refine tendsto_atTop_mono (fun X ↦ ?_) habs
    rw [dpdEstimatingVec_zero_single_eq (pX X) (by omega) hθ₀ (Fin.last L)]
    simpa [logScoreVec_apply, Real.rpow_neg_one, mul_comm] using
      PiLp.norm_apply_le (logScoreVec (pX X) θ₀ (Fin.last L)) 0
  refine tendsto_atTop_mono' atTop ?_ (hnorm_div.atTop_mul_const (inv_pos.mpr hC'_pos))
  filter_upwards [eventually_ge_atTop (plan.stress ⟨k - 1, by omega⟩)] with X hX
  have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (pX X) 0 θ₀) (mdpdeInfluenceFun (pX X) 0 θ₀
      (Pi.single (Fin.last L) 1)) = dpdEstimatingVec (pX X) 0 (Pi.single (Fin.last L) 1) θ₀ := by
    rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
        (infoJ_posDef (pX X) (by omega) 0 hθ₀).det_pos.ne']
  have hle := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (pX X) 0 θ₀)).le_opNorm
    (mdpdeInfluenceFun (pX X) 0 θ₀ (Pi.single (Fin.last L) (1 : ℝ)))).trans
    (mul_le_mul_of_nonneg_right ((hC X hX).trans (lt_add_one C).le) (norm_nonneg _))
  rw [hid] at hle
  exact (div_le_iff₀' hC'_pos).mpr hle |>.trans_eq' (by rw [mul_comm, div_eq_inv_mul])

/-- **General-plan MLE influence-function divergence as $x_k \to \infty$ ($k \ge 3$,
$\theta_1 < 0$)**: under contamination on any stage-$k$ failure interval ($\tau_{k-1} \le t_{j-1}$),
`‖mdpdeInfluenceFun (replaceLastStressPlan plan X) 0 θ₀ (Pi.single j.castSucc 1)‖ → +∞`. -/
theorem tendsto_norm_mdpdeInfluenceFun_zero_replaceLastStressPlan_neg_theta1_atTop {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 3 ≤ k) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) (hθ₁ : θ₀ 1 < 0) {j : Fin L}
    (hj : plan.stressChange (⟨k - 1, by omega⟩ : Fin k).castSucc ≤ plan.inspect j.castSucc) :
    Tendsto (fun X ↦ ‖mdpdeInfluenceFun (replaceLastStressPlan plan X) 0 θ₀
      (Pi.single j.castSucc (1 : ℝ))‖) atTop atTop := by
  let pX := replaceLastStressPlan plan
  obtain ⟨C, hC₀, hC⟩ := exists_norm_infoJ_replaceLastStressPlan_zero_le plan (by omega) hθ₀
    (exists_tendsto_cell_pos_beta_neg_theta1 plan (by omega) (by norm_num) hθ₀ hθ₁)
  let C' := C + 1
  have hC'_pos : 0 < C' := by positivity
  have hnorm_div : Tendsto (fun X ↦ ‖dpdEstimatingVec (pX X) 0
      (Pi.single j.castSucc (1 : ℝ)) θ₀‖) atTop atTop := by
    have htop := tendsto_stageLast_failureCell_coord1_zero_neg_theta1_atTop
      plan (by omega) hθ₀ hθ₁ hj
    have habs : Tendsto (fun X ↦ |cellGrad (pX X) θ₀ j.castSucc 1 *
        cellProb (pX X) θ₀ j.castSucc ^ ((0 : ℝ) - 1)|) atTop atTop :=
      tendsto_abs_atTop_atTop.comp htop
    refine tendsto_atTop_mono (fun X ↦ ?_) habs
    rw [dpdEstimatingVec_zero_single_eq (pX X) (by omega) hθ₀ j.castSucc]
    simpa [logScoreVec_apply, Real.rpow_neg_one, mul_comm] using
      PiLp.norm_apply_le (logScoreVec (pX X) θ₀ j.castSucc) 1
  refine tendsto_atTop_mono' atTop ?_ (hnorm_div.atTop_mul_const (inv_pos.mpr hC'_pos))
  filter_upwards [eventually_ge_atTop (plan.stress ⟨k - 1, by omega⟩)] with X hX
  have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (pX X) 0 θ₀) (mdpdeInfluenceFun (pX X) 0 θ₀
      (Pi.single j.castSucc 1)) = dpdEstimatingVec (pX X) 0 (Pi.single j.castSucc 1) θ₀ := by
    rw [mdpdeInfluenceFun_def, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
        (infoJ_posDef (pX X) (by omega) 0 hθ₀).det_pos.ne']
  have hle := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ (pX X) 0 θ₀)).le_opNorm
    (mdpdeInfluenceFun (pX X) 0 θ₀ (Pi.single j.castSucc (1 : ℝ)))).trans
    (mul_le_mul_of_nonneg_right ((hC X hX).trans (lt_add_one C).le) (norm_nonneg _))
  rw [hid] at hle
  exact (div_le_iff₀' hC'_pos).mpr hle |>.trans_eq' (by rw [mul_comm, div_eq_inv_mul])

end

end Papers.arxiv_2204_11560
