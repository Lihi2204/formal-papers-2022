module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Bo Li, Kun Xu, Ze-Chun Hu, "A study on
   the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture",
   arXiv:2210.16515, https://arxiv.org/abs/2210.16515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16515.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Geometric Distribution (Section 3 of `arXiv:2210.16515`)

Formalization of Section 3 of Li, Xu, and Hu, *A study on the Poisson, geometric and Pascal
distributions motivated by Chv\'{a}tal's conjecture* (`arXiv:2210.16515`), proving under standard
Lean axioms that `f(p) = P(Y_p ≤ 1 / p) = 1 - (1 - p)^{⌊1 / p⌋₊}` attains no minimum on `(0, 1]`
while `inf_{p ∈ (0, 1]} f(p) = lim_{p ↓ 1 / 2} f(p) = 1 / 2`.

## Main declarations

- `Papers.«arxiv-2210.16515».shiftedGeometricMeasure_real_singleton`:
  `P(Y_p = k) = p (1 - p)^{k - 1}` for `k ≥ 1`.
- `Papers.«arxiv-2210.16515».integral_id_map_cast_shiftedGeometricMeasure`:
  `E[Y_p] = 1 / p` for `p ≠ 0`.
- `Papers.«arxiv-2210.16515».shiftedGeometricMeasure_real_le_mean_eq`:
  `P(Y_p ≤ 1 / p) = geomProbLeMean p` (`\label{sec-3-a}`).
- `Papers.«arxiv-2210.16515».geomProbLeMean_eq_on_Ioc_inv` and
  `Papers.«arxiv-2210.16515».strictMonoOn_geomProbLeMean_Ioc_inv`:
  piecewise formula `f(p) = 1 - (1 - p)^x` and strict monotonicity on `(1 / (x + 1), 1 / x]`.
- `Papers.«arxiv-2210.16515».geomEndpointSeq`,
  `Papers.«arxiv-2210.16515».strictMono_geomEndpointSeq`, and
  `Papers.«arxiv-2210.16515».one_half_lt_geomProbLeMean`:
  right-hand endpoint sequence `a_n = 1 - (1 - 1 / (n + 1))^n`, its strict monotonicity for
  `n ≥ 1`, and the strict lower bound `1 / 2 < f(p)` for `p ∈ (0, 1]`.
- `Papers.«arxiv-2210.16515».not_exists_isMinOn_geomProbLeMean`,
  `Papers.«arxiv-2210.16515».sInf_geomProbLeMean`, and
  `Papers.«arxiv-2210.16515».proposition_3_1`:
  Proposition 3.1 (`\label{pro-3.1}`, `\label{pro-3.1-a}`).

## Source correspondence

- `main.tex:149-160` (`\label{sec-3-a}`)
- `main.tex:163-201` (`\label{pro-3.1}`, `\label{pro-3.1-a}`)
-/

public section

namespace Papers.arxiv_2210_16515

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

/-- Point mass of the shifted 1-indexed geometric distribution `Y_p` on `{1, 2, ...}`
(`main.tex:149-155`): `P(Y_p = k) = p (1 - p)^{k - 1}` for `p ≠ 0` and `k ≥ 1`. -/
theorem shiftedGeometricMeasure_real_singleton {p : I} (hp : p ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (shiftedGeometricMeasure p).real {k} = (p : ℝ) * (1 - (p : ℝ)) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [shiftedGeometricMeasure_def, ← ProbabilityTheory.shiftedGeometricMeasure_def,
    ProbabilityTheory.shiftedGeometricMeasure_real_singleton hp m]
  simp [mul_comm]

/-- Expectation of the shifted 1-indexed geometric distribution `Y_p` (`main.tex:149-151`):
`E[Y_p] = 1 / p` for `p ≠ 0`. -/
theorem integral_id_map_cast_shiftedGeometricMeasure {p : I} (hp : p ≠ 0) :
    ∫ x, x ∂((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) = 1 / (p : ℝ) :=
  ProbabilityTheory.integral_id_map_cast_shiftedGeometricMeasure hp

/-- Cumulative probability `P(Y_p ≤ 1 / p) = 1 - (1 - p)^{⌊1 / p⌋₊}` (`main.tex:150-160`,
`\label{sec-3-a}`). -/
theorem shiftedGeometricMeasure_real_le_mean_eq {p : I} (hp : p ≠ 0) :
    (shiftedGeometricMeasure p).real {k : ℕ | (k : ℝ) ≤ 1 / (p : ℝ)} =
      geomProbLeMean (p : ℝ) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have h1p : (1 : ℝ) ≤ 1 / (p : ℝ) := (one_le_div hp_pos).mpr p.2.2
  have hfl_pos : 1 ≤ ⌊1 / (p : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h1p)
  have hset : {k : ℕ | (k : ℝ) ≤ 1 / (p : ℝ)} =
      {k : ℕ | k ≤ (⌊1 / (p : ℝ)⌋₊ - 1) + 1} := by
    ext k
    simp only [mem_ofPred_eq]
    rw [← Nat.le_floor_iff (by positivity), Nat.sub_add_cancel hfl_pos]
  rw [hset, shiftedGeometricMeasure_def, ← ProbabilityTheory.shiftedGeometricMeasure_def,
    ProbabilityTheory.shiftedGeometricMeasure_real_Iic hp (⌊1 / (p : ℝ)⌋₊ - 1),
    Nat.sub_add_cancel hfl_pos, geomProbLeMean_apply]

/-- Piecewise formula `f(p) = 1 - (1 - p)^x` on `(1 / (x + 1), 1 / x]` (`main.tex:171-174`). -/
theorem geomProbLeMean_eq_on_Ioc_inv {x : ℕ} (hx : 1 ≤ x) {p : ℝ}
    (hp : p ∈ Ioc (1 / ((x : ℝ) + 1)) (1 / (x : ℝ))) :
    geomProbLeMean p = 1 - (1 - p) ^ x := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hx1_pos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hp_pos : 0 < p := lt_trans (div_pos one_pos hx1_pos) hp.1
  have hlow : (x : ℝ) ≤ 1 / p := by
    rw [le_div_iff₀ hp_pos, mul_comm]
    exact (le_div_iff₀ hx_pos).mp hp.2
  have hhigh : 1 / p < (x : ℝ) + 1 := by
    rw [div_lt_iff₀ hp_pos, mul_comm]
    exact (div_lt_iff₀ hx1_pos).mp hp.1
  have hfl : ⌊1 / p⌋₊ = x := (Nat.floor_eq_iff (by positivity)).mpr ⟨hlow, hhigh⟩
  rw [geomProbLeMean_apply, hfl]

/-- Derivative `f'(p) = x (1 - p)^{x - 1} > 0` on `(1 / (x + 1), 1 / x)` (`main.tex:175-178`). -/
theorem hasDerivAt_geomProbLeMean {x : ℕ} (hx : 1 ≤ x) {p : ℝ}
    (hp : p ∈ Ioo (1 / ((x : ℝ) + 1)) (1 / (x : ℝ))) :
    HasDerivAt geomProbLeMean ((x : ℝ) * (1 - p) ^ (x - 1)) p := by
  have hmem : Ioo (1 / ((x : ℝ) + 1)) (1 / (x : ℝ)) ∈ nhds p :=
    Ioo_mem_nhds hp.1 hp.2
  have heq : geomProbLeMean =ᶠ[nhds p] fun q : ℝ ↦ 1 - (1 - q) ^ x := by
    filter_upwards [hmem] with q hq
    exact geomProbLeMean_eq_on_Ioc_inv hx ⟨hq.1, hq.2.le⟩
  have h1 : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun q : ℝ ↦ 1 - (1 - q) ^ x) ((x : ℝ) * (1 - p) ^ (x - 1)) p := by
    convert (h1.pow x).const_sub (1 : ℝ) using 1
    ring
  exact h2.congr_of_eventuallyEq heq

/-- Strict monotonicity of `f(p)` on each interval `(1 / (x + 1), 1 / x]` (`main.tex:179`). -/
theorem strictMonoOn_geomProbLeMean_Ioc_inv {x : ℕ} (hx : 1 ≤ x) :
    StrictMonoOn geomProbLeMean (Ioc (1 / ((x : ℝ) + 1)) (1 / (x : ℝ))) := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun q ↦ 1 - (1 - q) ^ x
  have hcont : ContinuousOn g (Icc (1 / ((x : ℝ) + 1)) (1 / (x : ℝ))) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).pow x)).continuousOn
  have hmono_g : StrictMonoOn g (Icc (1 / ((x : ℝ) + 1)) (1 / (x : ℝ))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont ?_
    intro q hq
    rw [interior_Icc] at hq
    have hd : HasDerivAt g ((x : ℝ) * (1 - q) ^ (x - 1)) q := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) q := by
        simpa using (hasDerivAt_id q).const_sub (1 : ℝ)
      convert (h1.pow x).const_sub (1 : ℝ) using 1
      ring
    rw [hd.deriv]
    have hq_lt_one : q < 1 := lt_of_lt_of_le hq.2 ((div_le_one hx_pos).mpr (Nat.one_le_cast.mpr hx))
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt_one
    positivity
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rw [geomProbLeMean_eq_on_Ioc_inv hx hp₁, geomProbLeMean_eq_on_Ioc_inv hx hp₂]
  exact hmono_g ⟨hp₁.1.le, hp₁.2⟩ ⟨hp₂.1.le, hp₂.2⟩ hp₁₂

/-- Right-hand limit sequence `a_n := 1 - (1 - 1 / (n + 1))^n` at the jump endpoints
`1 / (n + 1)` (`main.tex:186-188`). -/
noncomputable def geomEndpointSeq (n : ℕ) : ℝ :=
  1 - (1 - 1 / ((n : ℝ) + 1)) ^ n

lemma geomEndpointSeq_def (n : ℕ) :
    geomEndpointSeq n = 1 - (1 - 1 / ((n : ℝ) + 1)) ^ n := by
  rfl

@[simp]
lemma geomEndpointSeq_apply (n : ℕ) :
    geomEndpointSeq n = 1 - (1 - 1 / ((n : ℝ) + 1)) ^ n := by
  rfl

/-- Right-hand limit `lim_{p ↓ 1 / (x + 1)} f(p) = a_x` (`main.tex:179-183`). -/
theorem tendsto_geomProbLeMean_nhdsWithin_inv_succ {x : ℕ} (hx : 1 ≤ x) :
    Tendsto geomProbLeMean (nhdsWithin (1 / ((x : ℝ) + 1)) (Ioi (1 / ((x : ℝ) + 1))))
      (nhds (geomEndpointSeq x)) := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hx1_pos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hlt : 1 / ((x : ℝ) + 1) < 1 / (x : ℝ) :=
    one_div_lt_one_div_of_lt hx_pos (by linarith)
  have hmem : Ioo (1 / ((x : ℝ) + 1)) (1 / (x : ℝ)) ∈
      nhdsWithin (1 / ((x : ℝ) + 1)) (Ioi (1 / ((x : ℝ) + 1))) :=
    Ioo_mem_nhdsGT hlt
  have heq : geomProbLeMean =ᶠ[nhdsWithin (1 / ((x : ℝ) + 1)) (Ioi (1 / ((x : ℝ) + 1)))]
      fun p : ℝ ↦ 1 - (1 - p) ^ x := by
    filter_upwards [hmem] with p hp
    exact geomProbLeMean_eq_on_Ioc_inv hx ⟨hp.1, hp.2.le⟩
  have hcont : ContinuousAt (fun p : ℝ ↦ 1 - (1 - p) ^ x) (1 / ((x : ℝ) + 1)) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).pow x)).continuousAt
  rw [tendsto_congr' heq, geomEndpointSeq_apply]
  exact hcont.continuousWithinAt

private lemma geomEndpointSeq_eq_one_sub_inv {n : ℕ} (hn : 1 ≤ n) :
    geomEndpointSeq n = 1 - ((1 + 1 / (n : ℝ)) ^ n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbase : 1 - 1 / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ := by
    field_simp
    ring
  rw [geomEndpointSeq_apply, hbase, inv_pow]

private lemma one_add_inv_pow_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA_pos : 0 < (1 + 1 / (n : ℝ)) ^ n := by positivity
  have hfac_pos : 0 < 1 + 1 / ((n : ℝ) + 1) := by positivity
  have hbern : 1 + (n : ℝ) * (-(1 / (((n : ℝ) + 1) ^ 2))) ≤
      (1 + -(1 / (((n : ℝ) + 1) ^ 2))) ^ n := by
    refine one_add_mul_le_pow ?_ n
    have hsq : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hle : 1 / (((n : ℝ) + 1) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hsq
    linarith
  have hstep1 : 1 < (1 + 1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * (-(1 / (((n : ℝ) + 1) ^ 2)))) := by
    have hdiff : (1 + 1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * (-(1 / (((n : ℝ) + 1) ^ 2)))) - 1 =
        1 / (((n : ℝ) + 1) ^ 3) := by
      field_simp
      ring
    have hpos : 0 < 1 / (((n : ℝ) + 1) ^ 3) := by positivity
    linarith
  have hstep2 : (1 + 1 / ((n : ℝ) + 1)) * (1 + -(1 / (((n : ℝ) + 1) ^ 2))) ^ n =
      (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) / (1 + 1 / (n : ℝ)) ^ n := by
    have hquot : 1 + -(1 / (((n : ℝ) + 1) ^ 2)) =
        (1 + 1 / ((n + 1 : ℕ) : ℝ)) / (1 + 1 / (n : ℝ)) := by
      push_cast
      field_simp
      ring
    rw [hquot, div_pow, mul_div_assoc']
    push_cast
    rw [← pow_succ']
  have hmul : (1 + 1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * (-(1 / (((n : ℝ) + 1) ^ 2)))) ≤
      (1 + 1 / ((n : ℝ) + 1)) * (1 + -(1 / (((n : ℝ) + 1) ^ 2))) ^ n :=
    mul_le_mul_of_nonneg_left hbern hfac_pos.le
  rw [hstep2] at hmul
  exact (one_lt_div hA_pos).mp (lt_of_lt_of_le hstep1 hmul)

private lemma one_add_inv_pow_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (1 + 1 / (m : ℝ)) ^ m < (1 + 1 / (n : ℝ)) ^ n := by
  induction n, hmn using Nat.le_induction with
  | base => exact one_add_inv_pow_lt_succ hm
  | succ k hmk ih =>
    exact lt_trans ih (one_add_inv_pow_lt_succ (by omega))

/-- Strict monotonicity of the endpoint sequence `a_n` for `n ≥ 1` (`main.tex:191-195`). -/
theorem strictMono_geomEndpointSeq {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    geomEndpointSeq m < geomEndpointSeq n := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpow_pos : 0 < (1 + 1 / (m : ℝ)) ^ m := by positivity
  rw [geomEndpointSeq_eq_one_sub_inv hm, geomEndpointSeq_eq_one_sub_inv (by omega)]
  have hlt := one_add_inv_pow_strictMono hm hmn
  have hinv : ((1 + 1 / (n : ℝ)) ^ n)⁻¹ < ((1 + 1 / (m : ℝ)) ^ m)⁻¹ :=
    inv_strictAnti₀ hpow_pos hlt
  linarith

/-- Initial endpoint value `a_1 = 1 / 2` (`main.tex:195`). -/
theorem geomEndpointSeq_one : geomEndpointSeq 1 = 1 / 2 := by
  rw [geomEndpointSeq_apply]
  norm_num

/-- Strict lower bound `1 / 2 < f(p)` for every `p ∈ (0, 1]` (`main.tex:179-200`). -/
theorem one_half_lt_geomProbLeMean {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    1 / 2 < geomProbLeMean p := by
  have hp_pos : 0 < p := hp.1
  have h1p : (1 : ℝ) ≤ 1 / p := (one_le_div hp_pos).mpr hp.2
  set x : ℕ := ⌊1 / p⌋₊
  have hx : 1 ≤ x := Nat.le_floor (by exact_mod_cast h1p)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hx1_pos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hlow : (x : ℝ) ≤ 1 / p := Nat.floor_le (by positivity)
  have hhigh : 1 / p < (x : ℝ) + 1 := Nat.lt_floor_add_one (1 / p)
  have hp_mem : p ∈ Ioc (1 / ((x : ℝ) + 1)) (1 / (x : ℝ)) := by
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hx1_pos, mul_comm]
      exact (div_lt_iff₀ hp_pos).mp hhigh
    · rw [le_div_iff₀ hx_pos, mul_comm]
      exact (le_div_iff₀ hp_pos).mp hlow
  have hge_ax : geomEndpointSeq x < geomProbLeMean p := by
    rw [geomEndpointSeq_apply, geomProbLeMean_eq_on_Ioc_inv hx hp_mem]
    have h1p_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have h1p_lt : 1 - p < 1 - 1 / ((x : ℝ) + 1) := sub_lt_sub_left hp_mem.1 1
    have hpow_lt : (1 - p) ^ x < (1 - 1 / ((x : ℝ) + 1)) ^ x :=
      pow_lt_pow_left₀ h1p_lt h1p_nonneg (by omega)
    linarith
  rcases eq_or_lt_of_le hx with hx1 | hx_gt
  · rw [← geomEndpointSeq_one, hx1]
    exact hge_ax
  · calc
      (1 : ℝ) / 2 = geomEndpointSeq 1 := geomEndpointSeq_one.symm
      _ < geomEndpointSeq x := strictMono_geomEndpointSeq le_rfl hx_gt
      _ < geomProbLeMean p := hge_ax

private lemma tendsto_geomProbLeMean_nhdsWithin_half :
    Tendsto geomProbLeMean (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (1 / 2)) := by
  convert tendsto_geomProbLeMean_nhdsWithin_inv_succ (x := 1) le_rfl using 2
  · norm_num
  · norm_num
  · exact geomEndpointSeq_one.symm

/-- The function `f(p)` attains no minimum on `(0, 1]` (`main.tex:164`, `197`). -/
theorem not_exists_isMinOn_geomProbLeMean :
    ¬ ∃ p₀ ∈ Ioc (0 : ℝ) 1, IsMinOn geomProbLeMean (Ioc 0 1) p₀ := by
  rintro ⟨p₀, hp₀, hmin⟩
  have hgt : 1 / 2 < geomProbLeMean p₀ := one_half_lt_geomProbLeMean hp₀
  have hev1 : ∀ᶠ p in nhdsWithin (1 / 2) (Ioi (1 / 2)), geomProbLeMean p < geomProbLeMean p₀ :=
    tendsto_geomProbLeMean_nhdsWithin_half.eventually (gt_mem_nhds hgt)
  have hev2 : Ioo (1 / 2 : ℝ) 1 ∈ nhdsWithin (1 / 2) (Ioi (1 / 2)) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hne : (nhdsWithin (1 / 2 : ℝ) (Ioi (1 / 2))).NeBot :=
    nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨p, hp_lt, hp_Ioo⟩ := (hev1.and hev2).exists
  have hp_Ioc : p ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hp_Ioo.1], hp_Ioo.2.le⟩
  exact not_lt_of_ge (hmin hp_Ioc) hp_lt

/-- The infimum of `f(p)` on `(0, 1]` equals `1 / 2` (`main.tex:165-167`, `198-200`). -/
theorem sInf_geomProbLeMean : sInf (geomProbLeMean '' Ioc (0 : ℝ) 1) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev1 : ∀ᶠ p in nhdsWithin (1 / 2) (Ioi (1 / 2)), geomProbLeMean p < 1 / 2 + ε :=
      tendsto_geomProbLeMean_nhdsWithin_half.eventually (gt_mem_nhds (by linarith))
    have hev2 : Ioo (1 / 2 : ℝ) 1 ∈ nhdsWithin (1 / 2) (Ioi (1 / 2)) :=
      Ioo_mem_nhdsGT (by norm_num)
    have hne : (nhdsWithin (1 / 2 : ℝ) (Ioi (1 / 2))).NeBot :=
      nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨p, hp_lt, hp_Ioo⟩ := (hev1.and hev2).exists
    have hp_Ioc : p ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hp_Ioo.1], hp_Ioo.2.le⟩
    have hbdd : BddBelow (geomProbLeMean '' Ioc (0 : ℝ) 1) := by
      refine ⟨1 / 2, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact (one_half_lt_geomProbLeMean hq).le
    exact (csInf_le hbdd (mem_image_of_mem geomProbLeMean hp_Ioc)).trans hp_lt.le
  · refine le_csInf ⟨geomProbLeMean 1, mem_image_of_mem geomProbLeMean ⟨zero_lt_one, le_rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (one_half_lt_geomProbLeMean hp).le

/-- Proposition 3.1 (`main.tex:163-168`, `\label{pro-3.1}`, `\label{pro-3.1-a}`):
`f(p)` has no minimum value on `(0, 1]`, while
`inf_{p ∈ (0, 1]} f(p) = lim_{p ↓ 1 / 2} f(p) = 1 / 2`. -/
theorem proposition_3_1 :
    (¬ ∃ p₀ ∈ Ioc (0 : ℝ) 1, IsMinOn geomProbLeMean (Ioc 0 1) p₀) ∧
      sInf (geomProbLeMean '' Ioc (0 : ℝ) 1) = 1 / 2 ∧
      Tendsto geomProbLeMean (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (1 / 2)) :=
  ⟨not_exists_isMinOn_geomProbLeMean, sInf_geomProbLeMean, tendsto_geomProbLeMean_nhdsWithin_half⟩

end Papers.arxiv_2210_16515
