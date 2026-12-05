module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kreer, Ayse Kizilersu, Jake Guscott,
   Lukas Christopher Schmitz, Anthony W. Thomas, "Maximum likelihood estimation for
   left-truncated log-logistic distributions with a given truncation point", arXiv:2210.15155
   (v1), https://arxiv.org/abs/2210.15155. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Papers.arxiv_2210_15155.Likelihood

import Mathlib.Analysis.Convex.Jensen

/-!
# Boundary Asymptotics, Jensen Bounds, and Coercivity of the Log-Logistic Objective

Formalizes the analytical estimates underlying existence of the maximum likelihood estimator
(Theorem `thm:exist`) in Kreer, Kizilersu, Guscott, Schmitz, and Thomas (`arXiv:2210.15155v1`),
namely:

1. A singularity-free representation of the normalized objective $\varphi(\lambda, \beta)$ on
   $[0, \infty) \times (0, \infty)$ and its joint continuity.
2. The first-order boundary expansion of $\varphi(\lambda, \beta)$ as $\lambda \to 0^+$
   (Lemma `thm:asympt`, Eqs. `eq:lambda_expansion` and `eq:varphi_lambda_is_0`), together with
   its sign behavior above and below the critical threshold $\beta_C$.
3. Auxiliary convexity and absolute-value inequalities (Propositions `thm:trivial` and
   `thm:Jensen`).
4. Coercivity of $\varphi(\lambda, \beta) < -M$ outside a compact box
   $[0, \lambda_1] \times [\beta_1, \beta_2]$ when at least two observations are distinct
   (Lemma `thm:bounds` (1)–(3) and Appendix `sec:ineq2`).

## Main declarations

- `objectivePhi_eq_log_one_add`: singularity-free form of $\varphi(\lambda, \beta)$ for
  $\lambda \ge 0$
- `continuousOn_objectivePhi`, `continuousWithinAt_objectivePhi`, `continuousAt_objectivePhi`:
  joint continuity on $[0, \infty) \times (0, \infty)$
- `objectivePhi_zero_eq_sum`, `tendsto_objectivePhi_right_zero`,
  `hasDerivWithinAt_objectivePhi_lambda_zero`, `exists_lambda_asympt_bound`,
  `objectivePhi_sub_zero_isBigO_sq`: boundary behavior and $\mathcal{O}(\lambda^2)$ remainder
  at $\lambda = 0$ (Lemma `thm:asympt`)
- `exists_objectivePhi_gt_zero_of_betaCrit_lt`,
  `exists_objectivePhi_lt_zero_of_lt_betaCrit`: local comparison with $\varphi(0, \beta)$
- `le_neg_mul_abs_of_le_mul_of_le_neg_mul`: Proposition `thm:trivial`
- `convexOn_log_one_add_exp`, `mean_le_log_one_add_exp_mean`,
  `log_one_add_exp_mean_le_mean_log_one_add_exp`: Proposition `thm:Jensen`
- `exists_beta_low_bound_objectivePhi`, `exists_beta_high_bound_objectivePhi`,
  `exists_lam_high_bound_objectivePhi`, `exists_compact_box_objectivePhi_lt`: coercivity bounds
  (Lemma `thm:bounds` (1)–(3))

## Source correspondence

- `loglogistic_paper_final.tex`, Section 4.1, Lemma `thm:asympt`
  (Eqs. `eq:lambda_expansion`, `eq:varphi_lambda_is_0`) and Lemma `thm:bounds` (1), (3),
  lines 564–661.
- `loglogistic_paper_final.tex`, Appendix `sec:ineq2`,
  Propositions `thm:trivial`, `thm:Jensen`, and proof of Lemma `thm:bounds` (2),
  lines 1384–1534. Note: the covering claim on line 1485 with $\varepsilon_0 = s_{i_0} - S/N$
  omits $[S/N, s_{i_0}]$; the formalization splits at the midpoint
  $\varepsilon_1 = (s_{i_0} - S/N) / 2 > 0$ so $(-\infty, s_{i_0} - \varepsilon_1]$ and
  $[S/N + \varepsilon_1, \infty)$ cover $\mathbb{R}$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15155

open Asymptotics Filter Set Topology

public section

/-! ### Cleaned Formula and Joint Continuity of `objectivePhi` -/

/-- Singularity-free representation of `objectivePhi X lam β` for $\lambda \ge 0$ when
$X_i > 0$ for all $i$:
$\varphi(\lambda, \beta) = N \ln(1 + \lambda) + N \ln \beta + \beta S
  - 2 \sum_{i=1}^N \ln(\lambda + X_i^\beta)$. -/
theorem objectivePhi_eq_log_one_add {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) :
    objectivePhi X lam β =
      (N : ℝ) * Real.log (1 + lam) + (N : ℝ) * Real.log β + β * sampleLogSum X -
        2 * ∑ i : Fin N, Real.log (lam + (X i) ^ β) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hlog : ∑ i : Fin N, Real.log (0 + (X i) ^ β) = β * sampleLogSum X := by
      simp_rw [zero_add]
      have hterm : ∀ i : Fin N, Real.log ((X i) ^ β) = β * Real.log (X i) :=
        fun i ↦ Real.log_rpow (hX i) β
      simp_rw [hterm, ← Finset.mul_sum, sampleLogSum_def]
    rw [objectivePhi_zero, add_zero, Real.log_one, mul_zero, zero_add, hlog]
    ring
  · have h1 : Real.log (1 + 1 / lam) = Real.log (1 + lam) - Real.log lam := by
      have h_eq : 1 + 1 / lam = (1 + lam) / lam := by
        field_simp [hlam_pos.ne']
        ring
      rw [h_eq, Real.log_div (by linarith) hlam_pos.ne']
    have hterm : ∀ i : Fin N,
        Real.log (1 + (X i) ^ β / lam) = Real.log (lam + (X i) ^ β) - Real.log lam := by
      intro i
      have hXiβ : 0 < (X i) ^ β := Real.rpow_pos_of_pos (hX i) β
      have h_eq : 1 + (X i) ^ β / lam = (lam + (X i) ^ β) / lam := by
        field_simp [hlam_pos.ne']
      rw [h_eq, Real.log_div (by linarith) hlam_pos.ne']
    rw [objectivePhi_of_pos X hlam_pos, h1]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Joint continuity of $(\lambda, \beta) \mapsto \varphi(\lambda, \beta)$ on
$[0, \infty) \times (0, \infty)$ when $X_i > 0$ for all $i$. -/
theorem continuousOn_objectivePhi {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) :
    ContinuousOn (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  let s : Set (ℝ × ℝ) := Ici 0 ×ˢ Ioi 0
  have h_eq : EqOn (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2)
      (fun p : ℝ × ℝ ↦
        (N : ℝ) * Real.log (1 + p.1) + (N : ℝ) * Real.log p.2 + p.2 * sampleLogSum X -
          2 * ∑ i : Fin N, Real.log (p.1 + (X i) ^ p.2)) s :=
    fun p hp ↦ objectivePhi_eq_log_one_add hX hp.1 p.2
  refine ContinuousOn.congr ?_ h_eq
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (N : ℝ) * Real.log (1 + p.1)) s := by
    refine ContinuousOn.const_mul ?_ (N : ℝ)
    exact (continuous_const.add continuous_fst).continuousOn.log fun p hp ↦ by
      have hp1 : 0 ≤ p.1 := hp.1
      change 1 + p.1 ≠ 0
      linarith
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (N : ℝ) * Real.log p.2) s := by
    refine ContinuousOn.const_mul ?_ (N : ℝ)
    exact continuous_snd.continuousOn.log fun _ hp ↦ hp.2.ne'
  have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * sampleLogSum X) s :=
    (continuous_snd.mul continuous_const).continuousOn
  have h4 : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * ∑ i : Fin N, Real.log (p.1 + (X i) ^ p.2)) s := by
    refine ContinuousOn.const_mul ?_ 2
    classical
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => simp [continuousOn_const]
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hrpow : Continuous (fun p : ℝ × ℝ ↦ (X a) ^ p.2) :=
        Continuous.rpow continuous_const continuous_snd fun _ ↦ Or.inl (hX a).ne'
      have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (p.1 + (X a) ^ p.2)) s := by
        refine (continuous_fst.add hrpow).continuousOn.log fun p hp ↦ ?_
        have hp1 : 0 ≤ p.1 := hp.1
        have hXiβ : 0 < (X a) ^ p.2 := Real.rpow_pos_of_pos (hX a) p.2
        change p.1 + (X a) ^ p.2 ≠ 0
        linarith
      exact hlog.add ih
  exact ((h1.add h2).add h3).sub h4

/-- Joint continuity within $[0, \infty) \times (0, \infty)$ at any point
$(\lambda, \beta) \in [0, \infty) \times (0, \infty)$. -/
theorem continuousWithinAt_objectivePhi {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2) (Ici 0 ×ˢ Ioi 0) (lam, β) :=
  continuousOn_objectivePhi hX (lam, β) ⟨hlam, hβ⟩

/-- Joint continuity of $(\lambda, \beta) \mapsto \varphi(\lambda, \beta)$ at any interior point
$(\lambda, \beta) \in (0, \infty) \times (0, \infty)$. -/
theorem continuousAt_objectivePhi {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    ContinuousAt (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2) (lam, β) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hmem : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (lam, β) := hopen.mem_nhds ⟨hlam, hβ⟩
  have hsub : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    Set.prod_mono Ioi_subset_Ici_self le_rfl
  exact (continuousOn_objectivePhi hX).continuousAt (mem_of_superset hmem hsub)

/-! ### Boundary Asymptotics at $\lambda \to 0^+$ (Lemma `thm:asympt`) -/

/-- Boundary formula $\varphi(0, \beta) = \sum_{i=1}^N (-\beta \ln X_i + \ln \beta)$
(Eq. `eq:varphi_lambda_is_0`). -/
theorem objectivePhi_zero_eq_sum {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    objectivePhi X 0 β = ∑ i : Fin N, (-β * Real.log (X i) + Real.log β) := by
  rw [objectivePhi_zero, sampleLogSum_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Right-hand derivative of $\lambda \mapsto \varphi(\lambda, \beta)$ at $\lambda = 0$ on
$[0, \infty)$, equal to $N (1 - 2 q(\beta))$. -/
theorem hasDerivWithinAt_objectivePhi_lambda_zero {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) (β : ℝ) :
    HasDerivWithinAt (fun lam ↦ objectivePhi X lam β)
      ((N : ℝ) * (1 - 2 * sampleInvPowerMean X β)) (Ici 0) 0 := by
  have hd1 : HasDerivAt (fun lam : ℝ ↦ (N : ℝ) * Real.log (1 + lam)) (N : ℝ) 0 := by
    have hlog := ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
    simpa using hlog.const_mul (N : ℝ)
  have hd2a : HasDerivAt (fun _ : ℝ ↦ (N : ℝ) * Real.log β) 0 0 := hasDerivAt_const 0 _
  have hd2b : HasDerivAt (fun _ : ℝ ↦ β * sampleLogSum X) 0 0 := hasDerivAt_const 0 _
  have hd3 : HasDerivAt (fun lam : ℝ ↦ 2 * ∑ i : Fin N, Real.log (lam + (X i) ^ β))
      (2 * ∑ i : Fin N, (X i) ^ (-β)) 0 := by
    have hsum : HasDerivAt (fun lam : ℝ ↦ ∑ i : Fin N, Real.log (lam + (X i) ^ β))
        (∑ i : Fin N, (X i) ^ (-β)) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hpos : 0 < (X i) ^ β := Real.rpow_pos_of_pos (hX i) β
      have hterm := ((hasDerivAt_id' (0 : ℝ)).add_const ((X i) ^ β)).log (by linarith)
      convert hterm using 1
      rw [zero_add, one_div, Real.rpow_neg (hX i).le]
    exact hsum.const_mul 2
  have hd_ext := ((hd1.fun_add hd2a).fun_add hd2b).fun_sub hd3
  have hd_val :
      (N : ℝ) + 0 + 0 - 2 * ∑ i : Fin N, (X i) ^ (-β) =
        (N : ℝ) * (1 - 2 * sampleInvPowerMean X β) := by
    rw [sampleInvPowerMean_def]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      field_simp [hN0]
      ring
  rw [hd_val] at hd_ext
  exact hd_ext.hasDerivWithinAt.congr (fun lam hlam ↦ objectivePhi_eq_log_one_add hX hlam β)
    (objectivePhi_eq_log_one_add hX le_rfl β)

/-- **Lemma `thm:asympt` (boundary limit)**:
$\lim_{\lambda \to 0^+} \varphi(\lambda, \beta) = \varphi(0, \beta)$. -/
theorem tendsto_objectivePhi_right_zero {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) (β : ℝ) :
    Tendsto (fun lam ↦ objectivePhi X lam β) (𝓝[>] 0) (𝓝 (objectivePhi X 0 β)) :=
  (hasDerivWithinAt_objectivePhi_lambda_zero hX β).continuousWithinAt.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma abs_log_one_add_sub_self_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have habs : |-t| < 1 := by
    rw [abs_neg, abs_of_nonneg ht0]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
    abs_neg, abs_of_nonneg ht0] at h
  have hden : (1 / 2 : ℝ) ≤ 1 - t := by linarith
  calc
    |Real.log (1 + t) - t| = |-t + Real.log (1 + t)| := by ring_nf
    _ ≤ t ^ 2 / (1 - t) := h
    _ ≤ t ^ 2 / (1 / 2) := by gcongr
    _ = 2 * t ^ 2 := by ring

private lemma objectivePhi_sub_zero_sub_deriv_eq {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) :
    objectivePhi X lam β - objectivePhi X 0 β -
        (N : ℝ) * (1 - 2 * sampleInvPowerMean X β) * lam =
      (N : ℝ) * (Real.log (1 + lam) - lam) -
        2 * ∑ i : Fin N, (Real.log (1 + lam * (X i) ^ (-β)) - lam * (X i) ^ (-β)) := by
  have hterm : ∀ i : Fin N,
      Real.log (lam + (X i) ^ β) =
        Real.log (1 + lam * (X i) ^ (-β)) + β * Real.log (X i) := by
    intro i
    have hXiβ : 0 < (X i) ^ β := Real.rpow_pos_of_pos (hX i) β
    have hneg : (X i) ^ (-β) = ((X i) ^ β)⁻¹ := Real.rpow_neg (hX i).le β
    have hmul : lam + (X i) ^ β = (1 + lam * (X i) ^ (-β)) * (X i) ^ β := by
      rw [hneg]
      field_simp [hXiβ.ne']
      ring
    have hpos1 : 0 < 1 + lam * (X i) ^ (-β) := by
      have : 0 ≤ lam * (X i) ^ (-β) := mul_nonneg hlam (Real.rpow_pos_of_pos (hX i) (-β)).le
      linarith
    rw [hmul, Real.log_mul hpos1.ne' hXiβ.ne', Real.log_rpow (hX i)]
  rw [objectivePhi_eq_log_one_add hX hlam β, objectivePhi_zero, sampleInvPowerMean_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sampleLogSum_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hN0]
    ring

/-- **Lemma `thm:asympt` (explicit neighborhood bound, Eq. `eq:lambda_expansion`)**:
for any $\beta \in \mathbb{R}$, there exist $\lambda_0 > 0$ and $C \ge 0$ such that for all
$\lambda \in [0, \lambda_0)$,
$|\varphi(\lambda, \beta) - \varphi(0, \beta) - N(1 - 2q(\beta))\lambda| \le C\lambda^2$. -/
theorem exists_lambda_asympt_bound {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) (β : ℝ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ lam ∈ Ico 0 lam₀,
      |objectivePhi X lam β - objectivePhi X 0 β -
        (N : ℝ) * (1 - 2 * sampleInvPowerMean X β) * lam| ≤ C * lam ^ 2 := by
  let S_inv : ℝ := ∑ i : Fin N, (X i) ^ (-β)
  have hS_inv : 0 ≤ S_inv :=
    Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hX i) (-β)).le
  let lam₀ : ℝ := 1 / (2 * (1 + S_inv))
  let C : ℝ := 2 * (N : ℝ) + 4 * ∑ i : Fin N, ((X i) ^ (-β)) ^ 2
  refine ⟨lam₀, by positivity, C, by positivity, fun lam ⟨hlam_nonneg, hlam_lt⟩ ↦ ?_⟩
  have hlam_half : lam ≤ 1 / 2 := by
    have h1 : 2 ≤ 2 * (1 + S_inv) := by linarith
    have h2 : lam₀ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h1
    exact hlam_lt.le.trans h2
  have hterm_half : ∀ i : Fin N, lam * (X i) ^ (-β) ≤ 1 / 2 := by
    intro i
    have hXi_pos : 0 ≤ (X i) ^ (-β) := (Real.rpow_pos_of_pos (hX i) (-β)).le
    have hsingle : (X i) ^ (-β) ≤ S_inv :=
      Finset.single_le_sum (fun j _ ↦ (Real.rpow_pos_of_pos (hX j) (-β)).le)
        (Finset.mem_univ i)
    calc
      lam * (X i) ^ (-β) ≤ lam₀ * (1 + S_inv) :=
        mul_le_mul hlam_lt.le (by linarith) hXi_pos (by positivity)
      _ = 1 / 2 := by
        dsimp [lam₀]
        have hden : 1 + S_inv ≠ 0 := by linarith
        field_simp [hden]
  have hbound1 := abs_log_one_add_sub_self_le hlam_nonneg hlam_half
  have hbound2 : ∀ i : Fin N,
      |Real.log (1 + lam * (X i) ^ (-β)) - lam * (X i) ^ (-β)| ≤
        2 * (lam * (X i) ^ (-β)) ^ 2 := fun i ↦
    abs_log_one_add_sub_self_le
      (mul_nonneg hlam_nonneg (Real.rpow_pos_of_pos (hX i) (-β)).le) (hterm_half i)
  have h2abs : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
  rw [objectivePhi_sub_zero_sub_deriv_eq hX hlam_nonneg β]
  calc
    |(N : ℝ) * (Real.log (1 + lam) - lam) -
        2 * ∑ i : Fin N, (Real.log (1 + lam * (X i) ^ (-β)) - lam * (X i) ^ (-β))|
      ≤ |(N : ℝ) * (Real.log (1 + lam) - lam)| +
          |2 * ∑ i : Fin N, (Real.log (1 + lam * (X i) ^ (-β)) - lam * (X i) ^ (-β))| :=
        abs_sub _ _
    _ = (N : ℝ) * |Real.log (1 + lam) - lam| +
          2 * |∑ i : Fin N, (Real.log (1 + lam * (X i) ^ (-β)) - lam * (X i) ^ (-β))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), h2abs]
    _ ≤ (N : ℝ) * (2 * lam ^ 2) +
          2 * ∑ i : Fin N, |Real.log (1 + lam * (X i) ^ (-β)) - lam * (X i) ^ (-β)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (N : ℝ) * (2 * lam ^ 2) + 2 * ∑ i : Fin N, (2 * (lam * (X i) ^ (-β)) ^ 2) := by
        gcongr with i
        exact hbound2 i
    _ = C * lam ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        dsimp [C]
        ring

/-- **Lemma `thm:asympt` (asymptotic expansion, Eq. `eq:lambda_expansion`)**:
$\varphi(\lambda, \beta) - \varphi(0, \beta) - N(1 - 2q(\beta))\lambda = \mathcal{O}(\lambda^2)$
as $\lambda \to 0^+$. -/
theorem objectivePhi_sub_zero_isBigO_sq {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) (β : ℝ) :
    (fun lam ↦ objectivePhi X lam β - objectivePhi X 0 β -
      (N : ℝ) * (1 - 2 * sampleInvPowerMean X β) * lam) =O[𝓝[≥] 0] (fun lam ↦ lam ^ 2) := by
  obtain ⟨lam₀, hlam₀, C, _, hbound⟩ := exists_lambda_asympt_bound hX β
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Ico_mem_nhdsGE hlam₀] with lam hlam
  simpa only [Real.norm_eq_abs, abs_sq] using hbound lam hlam

/-- When $\beta > \beta_C$, the linear coefficient at $\lambda = 0$ is positive, so
$\varphi(0, \beta) < \varphi(\lambda, \beta)$ for all sufficiently small $\lambda > 0$. -/
theorem exists_objectivePhi_gt_zero_of_betaCrit_lt {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam ∈ Ioo 0 lam₀, objectivePhi X 0 β < objectivePhi X lam β := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  obtain ⟨lam₁, hlam₁, C, hC, hbound⟩ := exists_lambda_asympt_bound hXpos β
  have hq : sampleInvPowerMean X β < 1 / 2 := (betaCrit_lt_iff hN hX β).mp hβ
  let D : ℝ := (N : ℝ) * (1 - 2 * sampleInvPowerMean X β)
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr hN) (by linarith)
  have hC1 : 0 < C + 1 := by linarith
  have hden : 0 < 2 * (C + 1) := mul_pos (by norm_num) hC1
  let lam₀ : ℝ := min lam₁ (D / (2 * (C + 1)))
  refine ⟨lam₀, lt_min hlam₁ (div_pos hD hden), fun lam ⟨hlam_pos, hlam_lt⟩ ↦ ?_⟩
  have hb := (abs_le.mp (hbound lam ⟨hlam_pos.le, hlam_lt.trans_le (min_le_left _ _)⟩)).1
  have hClam : C * lam < D / 2 := by
    have hlt : lam < D / (2 * (C + 1)) := hlam_lt.trans_le (min_le_right _ _)
    have h1 : C * lam ≤ C * (D / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hlt.le hC
    have h2 : C * (D / (2 * (C + 1))) < (C + 1) * (D / (2 * (C + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (div_pos hD hden)
    have h3 : (C + 1) * (D / (2 * (C + 1))) = D / 2 := by field_simp [hC1.ne']
    linarith
  have hsq : C * lam ^ 2 < D * lam := by nlinarith
  linarith

/-- When $\beta < \beta_C$, the linear coefficient at $\lambda = 0$ is negative, so
$\varphi(\lambda, \beta) < \varphi(0, \beta)$ for all sufficiently small $\lambda > 0$. -/
theorem exists_objectivePhi_lt_zero_of_lt_betaCrit {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : β < betaCrit X) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam ∈ Ioo 0 lam₀, objectivePhi X lam β < objectivePhi X 0 β := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  obtain ⟨lam₁, hlam₁, C, hC, hbound⟩ := exists_lambda_asympt_bound hXpos β
  have hq : 1 / 2 < sampleInvPowerMean X β := (lt_betaCrit_iff hN hX β).mp hβ
  let D : ℝ := (N : ℝ) * (1 - 2 * sampleInvPowerMean X β)
  have hD : D < 0 := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN) (by linarith)
  have hDneg : 0 < -D := neg_pos.mpr hD
  have hC1 : 0 < C + 1 := by linarith
  have hden : 0 < 2 * (C + 1) := mul_pos (by norm_num) hC1
  let lam₀ : ℝ := min lam₁ ((-D) / (2 * (C + 1)))
  refine ⟨lam₀, lt_min hlam₁ (div_pos hDneg hden), fun lam ⟨hlam_pos, hlam_lt⟩ ↦ ?_⟩
  have hb := (abs_le.mp (hbound lam ⟨hlam_pos.le, hlam_lt.trans_le (min_le_left _ _)⟩)).2
  have hClam : C * lam < (-D) / 2 := by
    have hlt : lam < (-D) / (2 * (C + 1)) := hlam_lt.trans_le (min_le_right _ _)
    have h1 : C * lam ≤ C * ((-D) / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hlt.le hC
    have h2 : C * ((-D) / (2 * (C + 1))) < (C + 1) * ((-D) / (2 * (C + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (div_pos hDneg hden)
    have h3 : (C + 1) * ((-D) / (2 * (C + 1))) = (-D) / 2 := by field_simp [hC1.ne']
    linarith
  have hsq : D * lam + C * lam ^ 2 < 0 := by nlinarith
  linarith

/-! ### Auxiliary Inequalities (Propositions `thm:trivial` and `thm:Jensen`) -/

/-- **Proposition `thm:trivial`**: if $A \le m c$ and $A \le -m c$, then $A \le -m |c|$. -/
theorem le_neg_mul_abs_of_le_mul_of_le_neg_mul {m c A : ℝ}
    (h1 : A ≤ m * c) (h2 : A ≤ -m * c) : A ≤ -m * |c| := by
  rcases le_total 0 c with hc | hc
  · rwa [abs_of_nonneg hc]
  · rw [abs_of_nonpos hc]
    linarith

/-- Convexity of $z \mapsto \ln(1 + e^z)$ on $\mathbb{R}$, proved via its positive second
derivative $e^z / (1 + e^z)^2 > 0$. -/
theorem convexOn_log_one_add_exp :
    ConvexOn ℝ univ (fun z : ℝ ↦ Real.log (1 + Real.exp z)) := by
  let f : ℝ → ℝ := fun z ↦ Real.log (1 + Real.exp z)
  let f' : ℝ → ℝ := fun z ↦ Real.exp z / (1 + Real.exp z)
  let f'' : ℝ → ℝ := fun z ↦ Real.exp z / (1 + Real.exp z) ^ 2
  have hf_cont : ContinuousOn f univ :=
    (Continuous.log (continuous_const.add Real.continuous_exp) fun z ↦ by
      change 1 + Real.exp z ≠ 0
      linarith [Real.exp_pos z]).continuousOn
  have hf' : ∀ z ∈ interior (univ : Set ℝ),
      HasDerivWithinAt f (f' z) (interior univ) z := fun z _ ↦
    (((Real.hasDerivAt_exp z).const_add 1).log (by linarith [Real.exp_pos z])).hasDerivWithinAt
  have hf'' : ∀ z ∈ interior (univ : Set ℝ),
      HasDerivWithinAt f' (f'' z) (interior univ) z := by
    intro z _
    have hden : 1 + Real.exp z ≠ 0 := by linarith [Real.exp_pos z]
    have hd := (Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1) hden
    have hd' : HasDerivAt f' (f'' z) z := by
      convert hd using 1
      dsimp [f'']
      ring
    exact hd'.hasDerivWithinAt
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ hf_cont hf' hf''
    fun z _ ↦ by dsimp [f'']; positivity

/-- **Proposition `thm:Jensen` (left-hand inequality)**:
$\frac{1}{N} \sum_{i=1}^N z_i \le
  \ln\left(1 + \exp\left(\frac{1}{N} \sum_{i=1}^N z_i\right)\right)$. -/
theorem mean_le_log_one_add_exp_mean {N : ℕ} (z : Fin N → ℝ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, z i ≤
      Real.log (1 + Real.exp ((1 / (N : ℝ)) * ∑ i : Fin N, z i)) := by
  let u : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, z i
  calc
    u = Real.log (Real.exp u) := (Real.log_exp u).symm
    _ ≤ Real.log (1 + Real.exp u) := Real.log_le_log (Real.exp_pos u) (by linarith)

/-- **Proposition `thm:Jensen` (right-hand inequality)**:
for $N \ge 1$,
$\ln\left(1 + \exp\left(\frac{1}{N} \sum_{i=1}^N z_i\right)\right)
  \le \frac{1}{N} \sum_{i=1}^N \ln(1 + e^{z_i})$. -/
theorem log_one_add_exp_mean_le_mean_log_one_add_exp {N : ℕ} (hN : 0 < N) (z : Fin N → ℝ) :
    Real.log (1 + Real.exp ((1 / (N : ℝ)) * ∑ i : Fin N, z i)) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (z i)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_w : ∑ _i ∈ (Finset.univ : Finset (Fin N)), (1 / (N : ℝ)) = 1 := by simp [hN0]
  have h := convexOn_log_one_add_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin N ↦ 1 / (N : ℝ)) (p := z)
    (fun _ _ ↦ by positivity) hsum_w (fun _ _ ↦ trivial)
  simpa only [smul_eq_mul, ← Finset.mul_sum] using h

/-! ### Coercivity Bounds (Lemma `thm:bounds`) -/

/-- **Lemma `thm:bounds` (1)**: when $N \ge 1$ and $X_i > 1$ for all $i$, for every
$M \in \mathbb{R}$ there exists $\beta_1 > 0$ such that $\varphi(\lambda, \beta) < -M$ for all
$\beta \in (0, \beta_1)$ and all $\lambda \ge 0$. -/
theorem exists_beta_low_bound_objectivePhi {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) (M : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β ∈ Ioo 0 β₁, ∀ lam ≥ 0, objectivePhi X lam β < -M := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hS : 0 < sampleLogSum X := sampleLogSum_pos hN hX
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let β₁ : ℝ := min 1 (Real.exp ((-M - sampleLogSum X) / N))
  refine ⟨β₁, lt_min zero_lt_one (Real.exp_pos _), fun β ⟨hβ_pos, hβ_lt⟩ lam hlam ↦ ?_⟩
  have h_sum_le :
      (N : ℝ) * Real.log (1 + lam) - 2 * ∑ i : Fin N, Real.log (lam + (X i) ^ β) ≤ 0 := by
    have hterm : ∀ i : Fin N, Real.log (1 + lam) ≤ 2 * Real.log (lam + (X i) ^ β) := by
      intro i
      have hXiβ : 1 < (X i) ^ β := Real.one_lt_rpow (hX i) hβ_pos
      have hle1 : Real.log (1 + lam) ≤ Real.log (lam + (X i) ^ β) :=
        Real.log_le_log (by linarith) (by linarith)
      have hpos2 : 0 ≤ Real.log (lam + (X i) ^ β) := Real.log_nonneg (by linarith)
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    linarith
  have hphi_le : objectivePhi X lam β ≤ (N : ℝ) * Real.log β + β * sampleLogSum X := by
    rw [objectivePhi_eq_log_one_add hXpos hlam β]
    linarith
  have hβ_le_one : β ≤ 1 := hβ_lt.le.trans (min_le_left _ _)
  have hβ_exp : β < Real.exp ((-M - sampleLogSum X) / N) :=
    hβ_lt.trans_le (min_le_right _ _)
  have hlog_lt : Real.log β < (-M - sampleLogSum X) / N := by
    have := Real.log_lt_log hβ_pos hβ_exp
    rwa [Real.log_exp] at this
  have hNlog_lt : (N : ℝ) * Real.log β < -M - sampleLogSum X := by
    have := mul_lt_mul_of_pos_left hlog_lt hNpos
    rwa [mul_div_cancel₀ _ hNpos.ne'] at this
  have hβS_le : β * sampleLogSum X ≤ sampleLogSum X := by nlinarith
  linarith

private lemma two_le_of_exists_ne {N : ℕ} {X : Fin N → ℝ}
    (hdiff : ∃ i j : Fin N, X i ≠ X j) : 2 ≤ N := by
  obtain ⟨i, j, hij⟩ := hdiff
  have hij_idx : i ≠ j := fun h ↦ hij (congrArg X h)
  have h1 : 1 < Fintype.card (Fin N) := Fintype.one_lt_card_iff.mpr ⟨i, j, hij_idx⟩
  rw [Fintype.card_fin] at h1
  exact h1

private lemma linear_sum_le_sum_log_one_add_exp {N : ℕ} (hN : 0 < N)
    (X : Fin N → ℝ) (a β : ℝ) :
    (N : ℝ) * a + β * sampleLogSum X ≤
      ∑ i : Fin N, Real.log (1 + Real.exp (a + β * Real.log (X i))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let z : Fin N → ℝ := fun i ↦ a + β * Real.log (X i)
  have hz_mean : (1 / (N : ℝ)) * ∑ i : Fin N, z i = a + β * sampleLogSum X / N := by
    simp only [z, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sampleLogSum_def]
    field_simp [hN0]
  have h1 := (mean_le_log_one_add_exp_mean z).trans
    (log_one_add_exp_mean_le_mean_log_one_add_exp hN z)
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
  rw [hz_mean] at h2
  have h_lhs : (N : ℝ) * (a + β * sampleLogSum X / N) = (N : ℝ) * a + β * sampleLogSum X := by
    field_simp [hN0]
  have h_rhs : (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (z i))) =
      ∑ i : Fin N, Real.log (1 + Real.exp (z i)) := by
    field_simp [hN0]
  linarith

private lemma objectivePhi_eq_exp_form {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    objectivePhi X lam β =
      (N : ℝ) * Real.log (1 + Real.exp (-Real.log lam)) + (N : ℝ) * Real.log β +
        (N : ℝ) * (-Real.log lam) + β * sampleLogSum X -
        2 * ∑ i : Fin N, Real.log (1 + Real.exp (-Real.log lam + β * Real.log (X i))) := by
  have hexp : Real.exp (-Real.log lam) = 1 / lam := by
    rw [Real.exp_neg, Real.exp_log hlam, one_div]
  have hterm : ∀ i : Fin N,
      Real.exp (-Real.log lam + β * Real.log (X i)) = (X i) ^ β / lam := by
    intro i
    rw [Real.exp_add, hexp, Real.rpow_def_of_pos (hX i), mul_comm (Real.log (X i)) β]
    ring
  rw [objectivePhi_of_pos X hlam β, hexp]
  simp_rw [hterm]
  ring

private lemma objectivePhi_exp_bound_nonneg {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (β : ℝ) :
    objectivePhi X lam β ≤ (N : ℝ) * Real.log 2 + (N : ℝ) * Real.log β - β * sampleLogSum X := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · rw [objectivePhi_zero]
    have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num))
    linarith
  · let a : ℝ := -Real.log lam
    have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos hlam_pos.le hlam1)
    have hjensen := linear_sum_le_sum_log_one_add_exp hN X a β
    have hlog_exp : Real.log (1 + Real.exp a) ≤ Real.log 2 + a := by
      have h_le : 1 + Real.exp a ≤ 2 * Real.exp a := by
        have : 1 ≤ Real.exp a := Real.one_le_exp ha
        linarith
      calc
        Real.log (1 + Real.exp a) ≤ Real.log (2 * Real.exp a) :=
          Real.log_le_log (by linarith [Real.exp_pos a]) h_le
        _ = Real.log 2 + a := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp]
    have hNlog : (N : ℝ) * Real.log (1 + Real.exp a) ≤ (N : ℝ) * (Real.log 2 + a) :=
      mul_le_mul_of_nonneg_left hlog_exp (Nat.cast_nonneg N)
    rw [objectivePhi_eq_exp_form hX hlam_pos β]
    change (N : ℝ) * Real.log (1 + Real.exp a) + (N : ℝ) * Real.log β +
        (N : ℝ) * a + β * sampleLogSum X -
        2 * ∑ i : Fin N, Real.log (1 + Real.exp (a + β * Real.log (X i))) ≤ _
    linarith

private lemma objectivePhi_exp_bound_neg {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (hdiff : ∃ i j : Fin N, X i ≠ X j) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {lam β : ℝ}, 1 < lam → 0 < β →
      objectivePhi X lam β ≤ (N : ℝ) * Real.log 2 + (N : ℝ) * Real.log β - β * ε₁ := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let s : Fin N → ℝ := fun i ↦ Real.log (X i)
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have h_s_lt : sampleLogSum X / N < s i₀ := by
    obtain ⟨i, j, hij⟩ := hdiff
    have hs_ne : s i ≠ s j := fun heq ↦ hij ((Real.log_injOn_pos (hXpos i) (hXpos j)) heq)
    have h_exists_lt : ∃ k ∈ (Finset.univ : Finset (Fin N)), s k < s i₀ := by
      by_contra hnone
      push Not at hnone
      have hsi : s i = s i₀ :=
        le_antisymm (hi₀ i (Finset.mem_univ i)) (hnone i (Finset.mem_univ i))
      have hsj : s j = s i₀ :=
        le_antisymm (hi₀ j (Finset.mem_univ j)) (hnone j (Finset.mem_univ j))
      exact hs_ne (hsi.trans hsj.symm)
    have hsum_lt : ∑ k : Fin N, s k < ∑ _k : Fin N, s i₀ :=
      Finset.sum_lt_sum (fun k _ ↦ hi₀ k (Finset.mem_univ k)) h_exists_lt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    rw [div_lt_iff₀ hNpos]
    simpa only [sampleLogSum_def, s, mul_comm] using hsum_lt
  let ε₁ : ℝ := (s i₀ - sampleLogSum X / N) / 2
  refine ⟨ε₁, by dsimp [ε₁]; linarith, fun {lam β} hlam hβ ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  let a : ℝ := -Real.log lam
  have ha : a < 0 := neg_lt_zero.mpr (Real.log_pos hlam)
  have hlog_exp : Real.log (1 + Real.exp a) ≤ Real.log 2 :=
    Real.log_le_log (by linarith [Real.exp_pos a]) (by linarith [Real.exp_lt_one_iff.mpr ha])
  have hNlog : (N : ℝ) * Real.log (1 + Real.exp a) ≤ (N : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog_exp hNpos.le
  have h_sum_pos : ∀ i : Fin N, 0 ≤ Real.log (1 + Real.exp (a + β * s i)) :=
    fun i ↦ Real.log_nonneg (by linarith [Real.exp_pos (a + β * s i)])
  have hjensen := linear_sum_le_sum_log_one_add_exp hN X a β
  have h_phi_form : objectivePhi X lam β =
      (N : ℝ) * Real.log (1 + Real.exp a) + (N : ℝ) * Real.log β +
        (N : ℝ) * a + β * sampleLogSum X -
        2 * ∑ i : Fin N, Real.log (1 + Real.exp (a + β * s i)) :=
    objectivePhi_eq_exp_form hXpos hlam_pos β
  have hineq1 : objectivePhi X lam β ≤
      (N : ℝ) * Real.log (1 + Real.exp a) + (N : ℝ) * Real.log β +
        (N : ℝ) * a + β * sampleLogSum X := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, Real.log (1 + Real.exp (a + β * s i)) :=
      Finset.sum_nonneg fun i _ ↦ h_sum_pos i
    linarith
  have hineq2 : objectivePhi X lam β ≤
      (N : ℝ) * Real.log (1 + Real.exp a) + (N : ℝ) * Real.log β -
        ((N : ℝ) * a + β * sampleLogSum X) := by
    change _ ≤ _ at hjensen
    linarith
  have hineq3 : objectivePhi X lam β ≤
      (N : ℝ) * Real.log 2 + (N : ℝ) * Real.log β -
        β * (N : ℝ) * |a / β + sampleLogSum X / N| := by
    let B : ℝ := (N : ℝ) * Real.log (1 + Real.exp a) + (N : ℝ) * Real.log β
    have hA1 : objectivePhi X lam β - B ≤ (β * N) * (a / β + sampleLogSum X / N) := by
      have : (β * N) * (a / β + sampleLogSum X / N) = (N : ℝ) * a + β * sampleLogSum X := by
        field_simp [hβ.ne', hNpos.ne']
      linarith
    have hA2 : objectivePhi X lam β - B ≤ -(β * N) * (a / β + sampleLogSum X / N) := by
      have : -(β * N) * (a / β + sampleLogSum X / N) = -((N : ℝ) * a + β * sampleLogSum X) := by
        field_simp [hβ.ne', hNpos.ne']
      linarith
    have hA := le_neg_mul_abs_of_le_mul_of_le_neg_mul hA1 hA2
    dsimp [B] at hA
    linarith
  have hineq4 : objectivePhi X lam β ≤
      (N : ℝ) * Real.log 2 + (N : ℝ) * Real.log β - β * (a / β + s i₀) := by
    have hsingle : a + β * s i₀ ≤ ∑ i : Fin N, Real.log (1 + Real.exp (a + β * s i)) := by
      have h1 : a + β * s i₀ ≤ Real.log (1 + Real.exp (a + β * s i₀)) := by
        calc
          a + β * s i₀ = Real.log (Real.exp (a + β * s i₀)) := (Real.log_exp _).symm
          _ ≤ Real.log (1 + Real.exp (a + β * s i₀)) :=
            Real.log_le_log (Real.exp_pos _) (by linarith)
      exact h1.trans (Finset.single_le_sum (fun i _ ↦ h_sum_pos i) (Finset.mem_univ i₀))
    have hba : β * (a / β + s i₀) = a + β * s i₀ := by field_simp [hβ.ne']
    change _ ≤ _ at hjensen
    linarith
  have ha_neg : -a / β = -(a / β) := by ring
  rcases le_total (-a / β) (sampleLogSum X / N + ε₁) with hsub | hsub
  · rw [ha_neg] at hsub
    have hlower : ε₁ ≤ a / β + s i₀ := by dsimp [ε₁] at hsub ⊢; linarith
    have hle : β * ε₁ ≤ β * (a / β + s i₀) := mul_le_mul_of_nonneg_left hlower hβ.le
    linarith
  · rw [ha_neg] at hsub
    have hlower : ε₁ ≤ -(a / β + sampleLogSum X / N) := by linarith
    have habs : ε₁ ≤ |a / β + sampleLogSum X / N| := hlower.trans (neg_le_abs _)
    have hNge : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hmul : β * ε₁ ≤ β * (N : ℝ) * |a / β + sampleLogSum X / N| := by
      have h1 : β * ε₁ ≤ β * |a / β + sampleLogSum X / N| := mul_le_mul_of_nonneg_left habs hβ.le
      have h2 : β * |a / β + sampleLogSum X / N| ≤ (N : ℝ) * (β * |a / β + sampleLogSum X / N|) :=
        le_mul_of_one_le_left (mul_nonneg hβ.le (abs_nonneg _)) hNge
      linarith
    linarith

/-- **Lemma `thm:bounds` (2)**: when $X_i > 1$ for all $i$ and at least two observations are
distinct, for any $\beta_1 \in \mathbb{R}$ and $M \in \mathbb{R}$ there exists $\beta_2 > \beta_1$
such that $\varphi(\lambda, \beta) < -M$ for all $\beta > \beta_2$ and all $\lambda \ge 0$. -/
theorem exists_beta_high_bound_objectivePhi {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (hdiff : ∃ i j : Fin N, X i ≠ X j) (β₁ M : ℝ) :
    ∃ β₂ : ℝ, β₁ < β₂ ∧ ∀ β > β₂, ∀ lam ≥ 0, objectivePhi X lam β < -M := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) (two_le_of_exists_ne hdiff)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hS : 0 < sampleLogSum X := sampleLogSum_pos hN hX
  obtain ⟨ε₁, hε₁, hneg_bound⟩ := objectivePhi_exp_bound_neg hN hX hdiff
  let c : ℝ := min (sampleLogSum X) ε₁
  have hc : 0 < c := lt_min hS hε₁
  let B : ℝ := ((N : ℝ) * Real.log 2 + (N : ℝ) * Real.log (2 * N / c) + M) / (c / 2)
  let β₂ : ℝ := max (max β₁ 0) B + 1
  have hβ₂_gt : β₁ < β₂ := by linarith [le_max_left β₁ 0, le_max_left (max β₁ 0) B]
  refine ⟨β₂, hβ₂_gt, fun β hβ lam hlam ↦ ?_⟩
  have hβ_pos : 0 < β := by linarith [le_max_right β₁ 0, le_max_left (max β₁ 0) B]
  have hB_lt : B < β := by linarith [le_max_right (max β₁ 0) B]
  have hphi_bound :
      objectivePhi X lam β ≤ (N : ℝ) * Real.log 2 + (N : ℝ) * Real.log β - β * c := by
    rcases le_or_gt lam 1 with hlam1 | hlam1
    · have hb := objectivePhi_exp_bound_nonneg hN hXpos hlam hlam1 β
      have hc_le : β * c ≤ β * sampleLogSum X :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hβ_pos.le
      linarith
    · have hb := hneg_bound hlam1 hβ_pos
      have hc_le : β * c ≤ β * ε₁ := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ_pos.le
      linarith
  have hratio_pos : 0 < c * β / (2 * N) := by positivity
  have hinv_pos : 0 < 2 * (N : ℝ) / c := by positivity
  have hlog_split : Real.log β = Real.log (c * β / (2 * N)) + Real.log (2 * N / c) := by
    have hmul : (c * β / (2 * N)) * (2 * N / c) = β := by field_simp [hc.ne', hNpos.ne']
    conv_lhs => rw [← hmul]
    exact Real.log_mul hratio_pos.ne' hinv_pos.ne'
  have hlog_le : Real.log (c * β / (2 * N)) ≤ c * β / (2 * N) - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hNlog_le : (N : ℝ) * Real.log β ≤ (c / 2) * β + (N : ℝ) * Real.log (2 * N / c) := by
    have h1 : (N : ℝ) * Real.log β ≤ (N : ℝ) * (c * β / (2 * N) + Real.log (2 * N / c)) := by
      rw [hlog_split]
      exact mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    have h2 : (N : ℝ) * (c * β / (2 * N) + Real.log (2 * N / c)) =
        (c / 2) * β + (N : ℝ) * Real.log (2 * N / c) := by
      field_simp [hNpos.ne']
    linarith
  have hc2 : 0 < c / 2 := by positivity
  have hlin_lt : (N : ℝ) * Real.log 2 + (N : ℝ) * Real.log (2 * N / c) + M < (c / 2) * β := by
    have := mul_lt_mul_of_pos_left hB_lt hc2
    dsimp [B] at this
    rwa [mul_div_cancel₀ _ hc2.ne'] at this
  linarith

/-- **Lemma `thm:bounds` (3)**: when $N \ge 1$, $X_i > 1$ for all $i$, and $\beta_1 > 0$, for
every $\beta_2, M \in \mathbb{R}$ there exists $\lambda_1 > 0$ such that
$\varphi(\lambda, \beta) < -M$ for all $\beta \in [\beta_1, \beta_2]$ and all
$\lambda > \lambda_1$. -/
theorem exists_lam_high_bound_objectivePhi {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ M : ℝ) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∀ β ∈ Icc β₁ β₂, ∀ lam > lam₁, objectivePhi X lam β < -M := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS : 0 < sampleLogSum X := sampleLogSum_pos hN hX
  let C : ℝ := (N : ℝ) * Real.log 2 + (N : ℝ) * Real.log β₂ + β₂ * sampleLogSum X
  let lam₁ : ℝ := max 1 (Real.exp ((C + M) / N))
  refine ⟨lam₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun β ⟨hβ_ge, hβ_le⟩ lam hlam ↦ ?_⟩
  have hlam_gt1 : 1 < lam := lt_of_le_of_lt (le_max_left _ _) hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₁ hβ_ge
  have hlog_inv : Real.log (1 + 1 / lam) ≤ Real.log 2 := by
    refine Real.log_le_log (by positivity) ?_
    have : 1 / lam < 1 := (div_lt_one hlam_pos).mpr hlam_gt1
    linarith
  have hlog_β : Real.log β ≤ Real.log β₂ := Real.log_le_log hβ_pos hβ_le
  have hsum_nonneg : 0 ≤ 2 * ∑ i : Fin N, Real.log (1 + (X i) ^ β / lam) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hXi_pos : 0 < (X i) ^ β := Real.rpow_pos_of_pos (zero_lt_one.trans (hX i)) β
    exact Real.log_nonneg (by linarith [div_pos hXi_pos hlam_pos])
  have hphi_le : objectivePhi X lam β ≤ C - (N : ℝ) * Real.log lam := by
    rw [objectivePhi_of_pos X hlam_pos β]
    have h1 : (N : ℝ) * Real.log (1 + 1 / lam) ≤ (N : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog_inv hNpos.le
    have h2 : (N : ℝ) * Real.log β ≤ (N : ℝ) * Real.log β₂ :=
      mul_le_mul_of_nonneg_left hlog_β hNpos.le
    have h3 : β * sampleLogSum X ≤ β₂ * sampleLogSum X :=
      mul_le_mul_of_nonneg_right hβ_le hS.le
    dsimp [C]
    linarith
  have hlam_exp : Real.exp ((C + M) / N) < lam := lt_of_le_of_lt (le_max_right _ _) hlam
  have hlog_lam : (C + M) / N < Real.log lam := by
    have := Real.log_lt_log (Real.exp_pos _) hlam_exp
    rwa [Real.log_exp] at this
  have hNlog_lam : C + M < (N : ℝ) * Real.log lam := by
    have := mul_lt_mul_of_pos_left hlog_lam hNpos
    rwa [mul_div_cancel₀ _ hNpos.ne'] at this
  linarith

/-- **Lemma `thm:bounds` (combined box bound)**: when $X_i > 1$ for all $i$ and at least two
observations are distinct, for any $M \in \mathbb{R}$ there exists a compact rectangle
$[0, \lambda_1] \times [\beta_1, \beta_2] \subset [0, \infty) \times (0, \infty)$ outside which
$\varphi(\lambda, \beta) < -M$. -/
theorem exists_compact_box_objectivePhi_lt {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (hdiff : ∃ i j : Fin N, X i ≠ X j) (M : ℝ) :
    ∃ β₁ β₂ lam₁ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧ 0 < lam₁ ∧
      ∀ lam ≥ 0, ∀ β > 0, (lam, β) ∉ Icc 0 lam₁ ×ˢ Icc β₁ β₂ →
        objectivePhi X lam β < -M := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) (two_le_of_exists_ne hdiff)
  obtain ⟨β₁, hβ₁, hlow⟩ := exists_beta_low_bound_objectivePhi hN hX M
  obtain ⟨β₂, hβ₁₂, hhigh⟩ := exists_beta_high_bound_objectivePhi hX hdiff β₁ M
  obtain ⟨lam₁, hlam₁, hlam⟩ := exists_lam_high_bound_objectivePhi hN hX hβ₁ β₂ M
  refine ⟨β₁, β₂, lam₁, hβ₁, hβ₁₂, hlam₁, fun lam hlam_nonneg β hβ_pos hnot ↦ ?_⟩
  rcases lt_or_ge β β₁ with hlt1 | hge1
  · exact hlow β ⟨hβ_pos, hlt1⟩ lam hlam_nonneg
  · rcases lt_or_ge β₂ β with hgt2 | hle2
    · exact hhigh β hgt2 lam hlam_nonneg
    · have hβ_mem : β ∈ Icc β₁ β₂ := ⟨hge1, hle2⟩
      have hlam_not : lam ∉ Icc 0 lam₁ := fun hm ↦ hnot ⟨hm, hβ_mem⟩
      have hlam_gt : lam₁ < lam := by
        by_contra hle
        push Not at hle
        exact hlam_not ⟨hlam_nonneg, hle⟩
      exact hlam β hβ_mem lam hlam_gt

end

end Papers.arxiv_2210_15155
