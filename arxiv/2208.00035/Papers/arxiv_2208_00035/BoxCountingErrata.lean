module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00035.BoxDimension
public import Papers.arxiv_2208_00035.SampleLaws

/-!
# Genuine-Carrier Counterexamples to Un-Repaired Stopping-Set Box-Counting Bounds

This module constructs explicit statistically self-affine function models (`IsStatSelfAffine` on
canonical `TreeSampleSpace` probability spaces) disproving both un-repaired stopping-set
box-counting inequalities on line 1020 of `arXiv:2208.00035` (`\label{counting of boxes}`):
* **Lower-bound counterexample ($m = 2$, dyadic uniform partition, i.i.d. $\mathrm{Uniform}[0, 1]$
  vertex heights)**: Here $\delta = 1 / 2$, $s = 1$, every realization $F_\theta$ is monotone on
  $[0, 1]$ with $X_n(\theta) = 1$ for all $n \in \mathbb{N}$, so the staircase covering bound yields
  $N_{2^{-n}}(G_\theta) \le 2 \cdot 2^n - 1 < 2 \cdot 2^n = (\delta^{-ns} / \delta)\, X_n(\theta)$
  for every $n \in \mathbb{N}$ and every $\theta$ (hence almost surely).
* **Upper-bound counterexample ($m = 5$, non-uniform partition $0 < 13/45 < 16/45 < 29/45 < 32/45
  < 1$, discrete two-atom law on $(0, 1)^4$)**: Here $\delta = 1 / 15$ and $s > 5 / 3$. At scale
  $n = 3$, a finite-cylinder event of strictly positive probability concentrates vertical variation
  on $3^5 = 243$ words $w = u \mathbin{+\!+} [1] \in Q_3$ ($u \in \{0, 2, 4\}^5$) whose closed basic
  intervals are pairwise separated by more than $\delta^3 = 1 / 3375$ and satisfy
  $l_w / \delta^3 < 0.453$, forcing
  $\delta^{-3s} X_3(\theta) + 2 \delta^{-4} < N_{\delta^3}(G_\theta)$ with positive probability
  (disproving both the deterministic and almost-sure un-repaired upper bounds).

The sharp repaired two-sided bounds $(\delta^{-1} + 2)^{-1} \delta^{-ns} X_n \le N_{\delta^n}(G) \le
\delta^{1 - s} \delta^{-ns} X_n + \delta^{-(n+1)}$ are proved in
`Papers.«arxiv-2208.00035».BoxDimension`.

## Main declarations

* `Papers.«arxiv-2208.00035».dyadicPartition`,
  `Papers.«arxiv-2208.00035».instIsStatSelfAffineDyadicIidUniform`,
  `Papers.«arxiv-2208.00035».boxDimExp_dyadicPartition_iidUniform`,
  `Papers.«arxiv-2208.00035».scaleSum_dyadicPartition_iidUniform`,
  `Papers.«arxiv-2208.00035».monotoneOn_statSelfAffineFun_dyadicPartition_iidUniform`,
  `Papers.«arxiv-2208.00035».squareCoveringNumber_dyadicPartition_iidUniform_lt`,
  `Papers.«arxiv-2208.00035».ae_squareCoveringNumber_dyadicPartition_iidUniform_lt`,
  `Papers.«arxiv-2208.00035».not_ae_unrepaired_lower_bound_dyadicPartition_iidUniform`,
  `Papers.«arxiv-2208.00035».exists_statSelfAffine_counterexample_lower_bound`:
  genuine-carrier counterexample to $(\delta^{-ns} / \delta) X_n \le N_{\delta^n}(G)$ for all
  $n \in \mathbb{N}$.
* `Papers.«arxiv-2208.00035».fivePiecePartition`,
  `Papers.«arxiv-2208.00035».fivePieceAtomLeft`,
  `Papers.«arxiv-2208.00035».fivePieceAtomRight`,
  `Papers.«arxiv-2208.00035».fivePieceSingleLaw`,
  `Papers.«arxiv-2208.00035».fivePieceMeasure`,
  `Papers.«arxiv-2208.00035».fivePieceCoord`,
  `Papers.«arxiv-2208.00035».instIsStatSelfAffineFivePiece`,
  `Papers.«arxiv-2208.00035».five_div_three_lt_boxDimExp_fivePiece`,
  `Papers.«arxiv-2208.00035».measure_unrepaired_upper_bound_lt_pos_fivePiece`,
  `Papers.«arxiv-2208.00035».not_ae_unrepaired_upper_bound_fivePiece`,
  `Papers.«arxiv-2208.00035».exists_statSelfAffine_counterexample_upper_bound`:
  genuine-carrier counterexample to $N_{\delta^n}(G) \le \delta^{-ns} X_n + 2 \delta^{-(n+1)}$.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{counting of boxes}` (lines 1018--1036):
    `ae_squareCoveringNumber_dyadicPartition_iidUniform_lt`,
    `not_ae_unrepaired_lower_bound_dyadicPartition_iidUniform`,
    `exists_statSelfAffine_counterexample_lower_bound`,
    `measure_unrepaired_upper_bound_lt_pos_fivePiece`,
    `not_ae_unrepaired_upper_bound_fivePiece`,
    `exists_statSelfAffine_counterexample_upper_bound`.

## Formalization notes

* On line 1020 (`\label{counting of boxes}`), both un-repaired constants fail on genuine
  `IsStatSelfAffine` processes: $(\delta^{-ns} / \delta) X_n \le N_{\delta^n}(G)$ fails almost
  surely for every $n \in \mathbb{N}$ on `dyadicPartition` with `iidUniformMeasure 2`, and
  $N_{\delta^n}(G) \le \delta^{-ns} X_n + 2 \delta^{-(n+1)}$ fails with strictly positive
  probability at $n = 3$ on `fivePiecePartition` with `fivePieceMeasure`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Section 1: Genuine-carrier counterexample to the un-repaired lower bound -/

section LowerBoundCounterexample

private lemma wordSignedHeight_nonneg_of_stepSignedRatio_nonneg {m : ℕ} {Θ : Type*}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ}
    (hstep : ∀ w i, 0 ≤ stepSignedRatio Y w i θ) (w : List (Fin m)) :
    0 ≤ wordSignedHeight Y w θ := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    rw [wordSignedHeight_append_singleton]
    exact mul_nonneg ih (hstep u i)

private lemma rectBot_eq_wordLeftY_of_stepSignedRatio_nonneg {m : ℕ} {Θ : Type*}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ}
    (hstep : ∀ w i, 0 ≤ stepSignedRatio Y w i θ) (w : List (Fin m)) :
    rectBot Y w θ = wordLeftY Y w θ := by
  rw [rectBot_def, wordRightY_def]
  exact min_eq_left (le_add_of_nonneg_right (wordSignedHeight_nonneg_of_stepSignedRatio_nonneg
    hstep w))

private lemma rectTop_eq_wordRightY_of_stepSignedRatio_nonneg {m : ℕ} {Θ : Type*}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ}
    (hstep : ∀ w i, 0 ≤ stepSignedRatio Y w i θ) (w : List (Fin m)) :
    rectTop Y w θ = wordRightY Y w θ := by
  rw [rectTop_def, wordRightY_def]
  exact max_eq_right (le_add_of_nonneg_right (wordSignedHeight_nonneg_of_stepSignedRatio_nonneg
    hstep w))

private lemma extCoord_mono_of_stepSignedRatio_nonneg {m : ℕ} {Θ : Type*}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} {w : List (Fin m)}
    (hw : ∀ i, 0 ≤ stepSignedRatio Y w i θ) : Monotone (extCoord Y w θ) := by
  have hadd : ∀ (a : Fin (m + 1)) (d : ℕ) (hd : a.1 + d < m + 1),
      extCoord Y w θ a ≤ extCoord Y w θ ⟨a.1 + d, hd⟩ := by
    intro a d
    induction d with
    | zero => intro hd; simp
    | succ d ih =>
      intro hd
      let c : Fin m := ⟨a.1 + d, by omega⟩
      have h1 : extCoord Y w θ a ≤ extCoord Y w θ c.castSucc := ih (by omega)
      have h2 : 0 ≤ extCoord Y w θ c.succ - extCoord Y w θ c.castSucc := hw c
      have hc : (⟨a.1 + (d + 1), hd⟩ : Fin (m + 1)) = c.succ := Fin.ext (by simp [c]; omega)
      rw [hc]
      linarith
  intro a b hab
  have hba : a.1 ≤ b.1 := Fin.le_iff_val_le_val.mp hab
  have hb : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by simp; omega)
  rw [hb]
  exact hadd a (b.1 - a.1) (by omega)

private lemma wordRightY_le_wordLeftY_of_append_cons_lt {m : ℕ} (P : UnitPartition m) {Θ : Type*}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ}
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ w i, 0 ≤ stepSignedRatio Y w i θ)
    (g u' v' : List (Fin m)) {i j : Fin m} (hij : i < j) :
    wordRightY Y (g ++ i :: u') θ ≤ wordLeftY Y (g ++ j :: v') θ := by
  have hu : g ++ [i] <+: g ++ i :: u' := ⟨u', by simp⟩
  have hv : g ++ [j] <+: g ++ j :: v' := ⟨v', by simp⟩
  have hext : extCoord Y g θ i.succ ≤ extCoord Y g θ j.castSucc :=
    extCoord_mono_of_stepSignedRatio_nonneg (hstep g) (show i.succ ≤ j.castSucc from hij)
  calc wordRightY Y (g ++ i :: u') θ
      = rectTop Y (g ++ i :: u') θ :=
        (rectTop_eq_wordRightY_of_stepSignedRatio_nonneg hstep _).symm
    _ ≤ rectTop Y (g ++ [i]) θ := rectTop_anti_of_isPrefix P Y θ hY hu
    _ = wordRightY Y (g ++ [i]) θ := rectTop_eq_wordRightY_of_stepSignedRatio_nonneg hstep _
    _ = wordLeftY Y g θ + wordSignedHeight Y g θ * extCoord Y g θ i.succ :=
        wordRightY_append_singleton Y g i θ
    _ ≤ wordLeftY Y g θ + wordSignedHeight Y g θ * extCoord Y g θ j.castSucc := by
        gcongr
        exact wordSignedHeight_nonneg_of_stepSignedRatio_nonneg hstep g
    _ = wordLeftY Y (g ++ [j]) θ := (wordLeftY_append_singleton Y g j θ).symm
    _ = rectBot Y (g ++ [j]) θ := (rectBot_eq_wordLeftY_of_stepSignedRatio_nonneg hstep _).symm
    _ ≤ rectBot Y (g ++ j :: v') θ := rectBot_mono_of_isPrefix P Y θ hY hv
    _ = wordLeftY Y (g ++ j :: v') θ := rectBot_eq_wordLeftY_of_stepSignedRatio_nonneg hstep _

private lemma wordRightY_le_wordLeftY_of_lt_longestCommonPrefix {m : ℕ} (P : UnitPartition m)
    {Θ : Type*} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ}
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ w i, 0 ≤ stepSignedRatio Y w i θ) {u v : List (Fin m)}
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u)
    (hlt : u[(longestCommonPrefix u v).length]'(length_longestCommonPrefix_lt_left huv) <
      v[(longestCommonPrefix u v).length]'(length_longestCommonPrefix_lt_right hvu)) :
    wordRightY Y u θ ≤ wordLeftY Y v θ := by
  set k := (longestCommonPrefix u v).length
  have hpu : longestCommonPrefix u v ++ [u[k]'(length_longestCommonPrefix_lt_left huv)] <+: u :=
    take_length_longestCommonPrefix_succ_left huv ▸ List.take_prefix _ u
  have hpv : longestCommonPrefix u v ++ [v[k]'(length_longestCommonPrefix_lt_right hvu)] <+: v :=
    take_length_longestCommonPrefix_succ_right hvu ▸ List.take_prefix _ v
  rcases hpu with ⟨u', hu'⟩
  rcases hpv with ⟨v', hv'⟩
  rw [List.append_assoc, List.singleton_append] at hu' hv'
  calc wordRightY Y u θ
      = wordRightY Y (longestCommonPrefix u v ++
          u[k]'(length_longestCommonPrefix_lt_left huv) :: u') θ := by rw [hu']
    _ ≤ wordLeftY Y (longestCommonPrefix u v ++
          v[k]'(length_longestCommonPrefix_lt_right hvu) :: v') θ :=
        wordRightY_le_wordLeftY_of_append_cons_lt P hY hstep _ u' v' hlt
    _ = wordLeftY Y v θ := by rw [hv']

private lemma monotoneOn_statSelfAffineFun_of_stepSignedRatio_nonneg {m : ℕ} (P : UnitPartition m)
    {Θ : Type*} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ}
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ w i, 0 ≤ stepSignedRatio Y w i θ) :
    MonotoneOn (statSelfAffineFun P Y θ) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [statSelfAffineFun_one]
    exact (statSelfAffineFun_mem_Icc P Y θ hY x).2
  have hx0 : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1, hlt.trans hy1⟩
  have hy0 : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1, hy1⟩
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one P.maxLen_nonneg
    P.maxLen_lt_one).eventually (gt_mem_nhds (sub_pos.mpr hlt))).exists
  set u := infPrefix (P.digitCode x) k
  set v := infPrefix (P.digitCode y) k
  have hxu := P.mem_wordIcc_infPrefix hx k
  have hyv := P.mem_wordIcc_infPrefix hy k
  have huv_ne : u ≠ v := fun heq ↦ by
    have h1 : y - x ≤ P.wordRightPt u - P.wordLeftPt u := by
      have hyv' : y ∈ Icc (P.wordLeftPt u) (P.wordRightPt u) := heq ▸ hyv
      linarith [hxu.1, hyv'.2]
    have h2 : P.wordLen u ≤ P.maxLen ^ k := by
      simpa [u] using P.wordLen_le_pow_maxLen u
    linarith [P.wordRightPt_sub_wordLeftPt u]
  have huv : ¬ u <+: v := not_isPrefix_of_length_eq_of_ne (by simp [u, v]) huv_ne
  have hvu : ¬ v <+: u := not_isPrefix_of_length_eq_of_ne (by simp [u, v]) huv_ne.symm
  rcases lt_or_gt_of_ne (getElem_length_longestCommonPrefix_ne huv hvu) with hlt_dig | hgt_dig
  · have hfx := (statSelfAffineFun_mem_rect_infPrefix P Y θ hY hx0 k).2
    have hfy := (statSelfAffineFun_mem_rect_infPrefix P Y θ hY hy0 k).1
    rw [rectTop_eq_wordRightY_of_stepSignedRatio_nonneg hstep] at hfx
    rw [rectBot_eq_wordLeftY_of_stepSignedRatio_nonneg hstep] at hfy
    exact hfx.trans ((wordRightY_le_wordLeftY_of_lt_longestCommonPrefix P hY hstep huv hvu
      hlt_dig).trans hfy)
  · have hgt' : v[(longestCommonPrefix v u).length]'(length_longestCommonPrefix_lt_left hvu) <
        u[(longestCommonPrefix v u).length]'(length_longestCommonPrefix_lt_right huv) := by
      simpa [longestCommonPrefix_comm] using hgt_dig
    linarith [hxu.1, hyv.2, P.wordRightPt_le_wordLeftPt_of_lt_longestCommonPrefix hvu huv hgt']

/-- The dyadic uniform partition $0 < 1/2 < 1$ of $[0, 1]$ into $m = 2$ equal subintervals. -/
noncomputable def dyadicPartition : UnitPartition 2 :=
  uniformPartition 2 (by decide)

theorem dyadicPartition_def : dyadicPartition = uniformPartition 2 (by decide) := rfl

@[simp, grind =]
theorem dyadicPartition_minLen : dyadicPartition.minLen = 1 / 2 := by
  simp [dyadicPartition_def]

@[simp, grind =]
theorem dyadicPartition_scaleStoppingSet (n : ℕ) :
    dyadicPartition.scaleStoppingSet n = wordsOfLength 2 n := by
  simp [dyadicPartition_def]

/-- `iidUniformMeasure 2` and `iidUniformCoord 2` satisfy `IsStatSelfAffine` on `dyadicPartition`.
-/
instance instIsStatSelfAffineDyadicIidUniform :
    IsStatSelfAffine dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2) := by
  rw [dyadicPartition_def]
  exact isStatSelfAffine_iidUniform (by decide)

/-- The box-dimension exponent of the $m = 2$ i.i.d. uniform model on `dyadicPartition` equals
$1$. -/
@[simp, grind =]
theorem boxDimExp_dyadicPartition_iidUniform :
    boxDimExp dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2) = 1 := by
  symm
  refine eq_boxDimExp_of_dimPressure_eq_one dyadicPartition ?_
  rw [dimPressure_eq_sum dyadicPartition 1, dyadicPartition_def,
    sum_integral_baseRatio_mul_len_rpow_iidUniform (by decide) 1]
  norm_num

private lemma stepSignedRatio_iidUniform_two_nonneg (w : List (Fin 2)) (i : Fin 2)
    (θ : TreeSampleSpace 2) :
    0 ≤ stepSignedRatio (iidUniformCoord 2) w i θ := by
  rw [iidUniformCoord_def, stepSignedRatio_treeCoord]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, vecSignedRatio_zero (m := 2) (by decide)]
    exact (θ w 0).2.1
  · rw [show (1 : Fin 2) = ⟨2 - 1, by decide⟩ from rfl, vecSignedRatio_last (m := 2) (by decide)]
    exact sub_nonneg.mpr (θ w 0).2.2

private lemma sum_wordHeight_iidUniform_two (n : ℕ) (θ : TreeSampleSpace 2) :
    ∑ w ∈ wordsOfLength 2 n, wordHeight (iidUniformCoord 2) w θ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_wordsOfLength_succ]
    have hstep_sum : ∀ w : List (Fin 2),
        ∑ i : Fin 2, stepRatio (iidUniformCoord 2) w i θ = 1 := fun w ↦ by
      have hcongr : ∀ i : Fin 2, stepRatio (iidUniformCoord 2) w i θ =
          stepSignedRatio (iidUniformCoord 2) w i θ := fun i ↦
        abs_of_nonneg (stepSignedRatio_iidUniform_two_nonneg w i θ)
      simp_rw [hcongr]
      exact sum_stepSignedRatio (iidUniformCoord 2) w θ (by decide)
    simp_rw [wordHeight_append_singleton, ← Finset.mul_sum, hstep_sum, mul_one]
    exact ih

/-- Every realization $\theta$ of the $m = 2$ i.i.d. uniform model on `dyadicPartition` satisfies
$X_n(\theta) = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem scaleSum_dyadicPartition_iidUniform (n : ℕ) (θ : TreeSampleSpace 2) :
    scaleSum dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2) n θ = 1 := by
  rw [scaleSum_def, dyadicPartition_scaleStoppingSet]
  have hcongr : ∀ w ∈ wordsOfLength 2 n,
      wordWeight dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2) w θ =
        wordHeight (iidUniformCoord 2) w θ := fun w _ ↦ by
    rw [wordWeight_def, boxDimExp_dyadicPartition_iidUniform, sub_self, Real.rpow_zero, mul_one]
  rw [Finset.sum_congr rfl hcongr]
  exact sum_wordHeight_iidUniform_two n θ

/-- Every realization $F_\theta$ of the $m = 2$ i.i.d. uniform model on `dyadicPartition` is
monotone nondecreasing on $[0, 1]$. -/
theorem monotoneOn_statSelfAffineFun_dyadicPartition_iidUniform (θ : TreeSampleSpace 2) :
    MonotoneOn (statSelfAffineFun dyadicPartition (iidUniformCoord 2) θ) (Icc 0 1) :=
  monotoneOn_statSelfAffineFun_of_stepSignedRatio_nonneg dyadicPartition
    (fun w j ↦ IsStatSelfAffineProcess.mem_Icc (μ := iidUniformMeasure 2) w θ j)
    (fun w i ↦ stepSignedRatio_iidUniform_two_nonneg w i θ)

/-- Deterministic disproof of the un-repaired lower bound on `dyadicPartition`: for every scale
$n \in \mathbb{N}$ and every sample point $\theta \in \mathrm{TreeSampleSpace}\, 2$,
$N_{\delta^n}(G_\theta) \le 2 \cdot 2^n - 1 < 2 \cdot 2^n =
(\delta^{-ns} / \delta)\, X_n(\theta)$. -/
theorem squareCoveringNumber_dyadicPartition_iidUniform_lt (n : ℕ) (θ : TreeSampleSpace 2) :
    (squareCoveringNumber (dyadicPartition.minLen ^ n)
        (statAffineGraph dyadicPartition (iidUniformCoord 2) θ) : ℝ) <
      (dyadicPartition.minLen ^
          (-(n : ℝ) * boxDimExp dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2)) /
        dyadicPartition.minLen) *
      scaleSum dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2) n θ := by
  have hK : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hscale : dyadicPartition.minLen ^ n = 1 / ((2 ^ n : ℕ) : ℝ) := by
    rw [dyadicPartition_minLen, one_div_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hcov_nat : squareCoveringNumber (dyadicPartition.minLen ^ n)
      (statAffineGraph dyadicPartition (iidUniformCoord 2) θ) ≤ 2 * 2 ^ n - 1 := by
    rw [hscale, statAffineGraph_def]
    exact squareCoveringNumber_monotoneOn_le
      (monotoneOn_statSelfAffineFun_dyadicPartition_iidUniform θ)
      (fun x _ ↦ statSelfAffineFun_mem_Icc dyadicPartition (iidUniformCoord 2) θ
        (fun w j ↦ IsStatSelfAffineProcess.mem_Icc (μ := iidUniformMeasure 2) w θ j) x) hK
  have hcov_real : (squareCoveringNumber (dyadicPartition.minLen ^ n)
      (statAffineGraph dyadicPartition (iidUniformCoord 2) θ) : ℝ) ≤ 2 * (2 : ℝ) ^ n - 1 := by
    have hle : (squareCoveringNumber (dyadicPartition.minLen ^ n)
        (statAffineGraph dyadicPartition (iidUniformCoord 2) θ) : ℝ) ≤
        ((2 * 2 ^ n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcov_nat
    have hcast : ((2 * 2 ^ n - 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    exact hle.trans_eq hcast
  have hrhs : (dyadicPartition.minLen ^
        (-(n : ℝ) * boxDimExp dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2)) /
      dyadicPartition.minLen) *
      scaleSum dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2) n θ =
      2 * (2 : ℝ) ^ n := by
    rw [dyadicPartition_minLen, boxDimExp_dyadicPartition_iidUniform,
      scaleSum_dyadicPartition_iidUniform, mul_one, mul_one, one_div,
      Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, Real.rpow_natCast]
    ring
  linarith

/-- Almost-sure disproof of the un-repaired lower bound $(\delta^{-ns} / \delta) X_n \le
N_{\delta^n}(G)$ on `dyadicPartition` across all scales $n \in \mathbb{N}$ simultaneously. -/
theorem ae_squareCoveringNumber_dyadicPartition_iidUniform_lt :
    ∀ᵐ θ ∂iidUniformMeasure 2, ∀ n : ℕ,
      (squareCoveringNumber (dyadicPartition.minLen ^ n)
          (statAffineGraph dyadicPartition (iidUniformCoord 2) θ) : ℝ) <
        (dyadicPartition.minLen ^
            (-(n : ℝ) * boxDimExp dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2)) /
          dyadicPartition.minLen) *
        scaleSum dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2) n θ :=
  Eventually.of_forall fun θ n ↦ squareCoveringNumber_dyadicPartition_iidUniform_lt n θ

/-- For every scale $n \in \mathbb{N}$, the un-repaired almost-sure lower bound
$(\delta^{-ns} / \delta) X_n \le N_{\delta^n}(G)$ is false on `dyadicPartition` with
`iidUniformMeasure 2`. -/
theorem not_ae_unrepaired_lower_bound_dyadicPartition_iidUniform (n : ℕ) :
    ¬ ∀ᵐ θ ∂iidUniformMeasure 2,
      (dyadicPartition.minLen ^
          (-(n : ℝ) * boxDimExp dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2)) /
        dyadicPartition.minLen) *
      scaleSum dyadicPartition (iidUniformMeasure 2) (iidUniformCoord 2) n θ ≤
        (squareCoveringNumber (dyadicPartition.minLen ^ n)
          (statAffineGraph dyadicPartition (iidUniformCoord 2) θ) : ℝ) := by
  intro hae
  have hfalse : ∀ᵐ _θ ∂iidUniformMeasure 2, False := by
    filter_upwards [hae, ae_squareCoveringNumber_dyadicPartition_iidUniform_lt] with θ hle hlt
    exact (hlt n).not_ge hle
  have huniv : iidUniformMeasure 2 univ = 0 :=
    measure_mono_null (fun _ _ ↦ not_false) (ae_iff.mp hfalse)
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

/-- Genuine-carrier counterexample to the un-repaired lower bound of `\label{counting of boxes}`:
there exists a probability model satisfying `IsStatSelfAffine` on which
$N_{\delta^n}(G_\theta) < (\delta^{-ns} / \delta)\, X_n(\theta)$ holds almost surely for all
$n \in \mathbb{N}$. -/
theorem exists_statSelfAffine_counterexample_lower_bound :
    ∃ (m : ℕ) (P : UnitPartition m) (μ : Measure (TreeSampleSpace m))
      (Y : List (Fin m) → TreeSampleSpace m → Fin (m - 1) → ℝ),
      IsProbabilityMeasure μ ∧ IsStatSelfAffine P μ Y ∧
        (∀ᵐ θ ∂μ, ∀ n : ℕ,
          (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) <
            (P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) / P.minLen) * scaleSum P μ Y n θ) ∧
        ∀ n : ℕ, ¬ ∀ᵐ θ ∂μ,
          (P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) / P.minLen) * scaleSum P μ Y n θ ≤
            (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) :=
  ⟨2, dyadicPartition, iidUniformMeasure 2, iidUniformCoord 2, inferInstance, inferInstance,
    ae_squareCoveringNumber_dyadicPartition_iidUniform_lt,
    not_ae_unrepaired_lower_bound_dyadicPartition_iidUniform⟩

end LowerBoundCounterexample

/-! ### Section 2: Genuine-carrier counterexample to the un-repaired upper bound -/

section UpperBoundCounterexample

/-- Five-piece non-uniform partition of $[0, 1]$ with endpoints
$0 < 13/45 < 16/45 < 29/45 < 32/45 < 1$, alternating piece lengths $13 / 45$ and $1 / 15$. -/
noncomputable def fivePiecePartition : UnitPartition 5 where
  pts := ![(0 : ℝ), 13 / 45, 16 / 45, 29 / 45, 32 / 45, 1]
  two_le := by decide
  pts_zero := rfl
  pts_last := rfl
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

theorem fivePiecePartition_def :
    fivePiecePartition.pts = ![(0 : ℝ), 13 / 45, 16 / 45, 29 / 45, 32 / 45, 1] := rfl

@[simp, grind =] theorem fivePiecePartition_len_zero : fivePiecePartition.len 0 = 13 / 45 := by
  rw [UnitPartition.len_def]; norm_num [fivePiecePartition_def]

@[simp, grind =] theorem fivePiecePartition_len_one : fivePiecePartition.len 1 = 1 / 15 := by
  rw [UnitPartition.len_def]; norm_num [fivePiecePartition_def]

@[simp, grind =] theorem fivePiecePartition_len_two : fivePiecePartition.len 2 = 13 / 45 := by
  rw [UnitPartition.len_def]; norm_num [fivePiecePartition_def]

@[simp, grind =] theorem fivePiecePartition_len_three : fivePiecePartition.len 3 = 1 / 15 := by
  rw [UnitPartition.len_def]; norm_num [fivePiecePartition_def]

@[simp, grind =] theorem fivePiecePartition_len_four : fivePiecePartition.len 4 = 13 / 45 := by
  rw [UnitPartition.len_def]; norm_num [fivePiecePartition_def]

@[simp, grind =] theorem fivePiecePartition_minLen : fivePiecePartition.minLen = 1 / 15 := by
  refine le_antisymm
    ((fivePiecePartition.minLen_le_len 1).trans_eq fivePiecePartition_len_one)
    (UnitPartition.le_minLen_iff _ |>.mpr fun i ↦ ?_)
  fin_cases i <;>
    norm_num [fivePiecePartition_len_zero, fivePiecePartition_len_one,
      fivePiecePartition_len_two, fivePiecePartition_len_three, fivePiecePartition_len_four]

@[simp, grind =] theorem fivePiecePartition_maxLen : fivePiecePartition.maxLen = 13 / 45 := by
  refine le_antisymm (UnitPartition.maxLen_le_iff _ |>.mpr fun i ↦ ?_)
    (fivePiecePartition_len_zero.symm.trans_le (fivePiecePartition.len_le_maxLen 0))
  fin_cases i <;>
    norm_num [fivePiecePartition_len_zero, fivePiecePartition_len_one,
      fivePiecePartition_len_two, fivePiecePartition_len_three, fivePiecePartition_len_four]

/-- First interior vertex-height atom in $(0, 1)^4$, placing vertical weight near $1$ on even
pieces $\{0, 2, 4\}$ and $10^{-6}$ on odd pieces $\{1, 3\}$. -/
noncomputable def fivePieceAtomLeft : Fin 4 → Icc (0 : ℝ) 1 :=
  ![clampUnit (999999 / 1000000), clampUnit (999998 / 1000000),
    clampUnit (1 / 1000000), clampUnit (2 / 1000000)]

theorem fivePieceAtomLeft_def :
    fivePieceAtomLeft =
      ![clampUnit (999999 / 1000000), clampUnit (999998 / 1000000),
        clampUnit (1 / 1000000), clampUnit (2 / 1000000)] := rfl

/-- Second interior vertex-height atom in $(0, 1)^4$, placing vertical weight $999996 / 1000000$
on piece $1$ and $10^{-6}$ on pieces $\{0, 2, 3, 4\}$. -/
noncomputable def fivePieceAtomRight : Fin 4 → Icc (0 : ℝ) 1 :=
  ![clampUnit (1 / 1000000), clampUnit (999997 / 1000000),
    clampUnit (999998 / 1000000), clampUnit (999999 / 1000000)]

theorem fivePieceAtomRight_def :
    fivePieceAtomRight =
      ![clampUnit (1 / 1000000), clampUnit (999997 / 1000000),
        clampUnit (999998 / 1000000), clampUnit (999999 / 1000000)] := rfl

/-- Single-step discrete law $(99 / 100)\, \delta_{v_1} + (1 / 100)\, \delta_{v_2}$ on
$\mathrm{Fin}\, 4 \to [0, 1]$. -/
noncomputable def fivePieceSingleLaw : Measure (Fin 4 → Icc (0 : ℝ) 1) :=
  twoAtomSingleLaw (m := 5) (99 / 100) fivePieceAtomLeft fivePieceAtomRight

theorem fivePieceSingleLaw_def :
    fivePieceSingleLaw =
      twoAtomSingleLaw (m := 5) (99 / 100) fivePieceAtomLeft fivePieceAtomRight := rfl

/-- `fivePieceSingleLaw` is a probability measure. -/
instance instIsProbabilityMeasureFivePieceSingleLaw :
    IsProbabilityMeasure fivePieceSingleLaw := by
  rw [fivePieceSingleLaw_def]
  exact isProbabilityMeasure_twoAtomSingleLaw (m := 5) (by norm_num) (by norm_num) _ _

/-- Infinite-tree product probability measure on `TreeSampleSpace 5` driven by
`fivePieceSingleLaw`. -/
noncomputable def fivePieceMeasure : Measure (TreeSampleSpace 5) :=
  treeMeasure (m := 5) fivePieceSingleLaw

theorem fivePieceMeasure_def : fivePieceMeasure = treeMeasure (m := 5) fivePieceSingleLaw := rfl

/-- `fivePieceMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFivePieceMeasure : IsProbabilityMeasure fivePieceMeasure := by
  rw [fivePieceMeasure_def]
  exact @instIsProbabilityMeasureTreeMeasure 5 fivePieceSingleLaw
    instIsProbabilityMeasureFivePieceSingleLaw

/-- Canonical coordinate family $Y_w(\theta, j)$ on `TreeSampleSpace 5` for the five-piece
counterexample model. -/
def fivePieceCoord : List (Fin 5) → TreeSampleSpace 5 → Fin 4 → ℝ :=
  treeCoord 5

theorem fivePieceCoord_def : fivePieceCoord = treeCoord 5 := rfl

private lemma coe_fivePieceAtomLeft :
    (fivePieceAtomLeft ⟨0, by decide⟩ : ℝ) = 999999 / 1000000 ∧
      (fivePieceAtomLeft ⟨1, by decide⟩ : ℝ) = 999998 / 1000000 ∧
      (fivePieceAtomLeft ⟨2, by decide⟩ : ℝ) = 1 / 1000000 ∧
      (fivePieceAtomLeft ⟨3, by decide⟩ : ℝ) = 2 / 1000000 :=
  ⟨coe_clampUnit_of_mem (by norm_num), coe_clampUnit_of_mem (by norm_num),
    coe_clampUnit_of_mem (by norm_num), coe_clampUnit_of_mem (by norm_num)⟩

private lemma coe_fivePieceAtomRight :
    (fivePieceAtomRight ⟨0, by decide⟩ : ℝ) = 1 / 1000000 ∧
      (fivePieceAtomRight ⟨1, by decide⟩ : ℝ) = 999997 / 1000000 ∧
      (fivePieceAtomRight ⟨2, by decide⟩ : ℝ) = 999998 / 1000000 ∧
      (fivePieceAtomRight ⟨3, by decide⟩ : ℝ) = 999999 / 1000000 :=
  ⟨coe_clampUnit_of_mem (by norm_num), coe_clampUnit_of_mem (by norm_num),
    coe_clampUnit_of_mem (by norm_num), coe_clampUnit_of_mem (by norm_num)⟩

private lemma fivePieceAtoms_mem_Ioo (j : Fin 4) :
    (fivePieceAtomLeft j : ℝ) ∈ Ioo 0 1 ∧ (fivePieceAtomRight j : ℝ) ∈ Ioo 0 1 := by
  obtain ⟨hl0, hl1, hl2, hl3⟩ := coe_fivePieceAtomLeft
  obtain ⟨hr0, hr1, hr2, hr3⟩ := coe_fivePieceAtomRight
  match j with
  | ⟨0, _⟩ => rw [hl0, hr0]; norm_num
  | ⟨1, _⟩ => rw [hl1, hr1]; norm_num
  | ⟨2, _⟩ => rw [hl2, hr2]; norm_num
  | ⟨3, _⟩ => rw [hl3, hr3]; norm_num

private lemma vecSignedRatio_fivePieceAtomLeft :
    vecSignedRatio 5 fivePieceAtomLeft 0 = 999999 / 1000000 ∧
      vecSignedRatio 5 fivePieceAtomLeft 1 = -1 / 1000000 ∧
      vecSignedRatio 5 fivePieceAtomLeft 2 = -999997 / 1000000 ∧
      vecSignedRatio 5 fivePieceAtomLeft 3 = 1 / 1000000 ∧
      vecSignedRatio 5 fivePieceAtomLeft 4 = 999998 / 1000000 := by
  obtain ⟨c0, c1, c2, c3⟩ := coe_fivePieceAtomLeft
  have h0 := vecSignedRatio_zero (m := 5) (by decide) fivePieceAtomLeft
  have h1 := vecSignedRatio_interior (m := 5) (i := 1) (by decide) (by decide) fivePieceAtomLeft
  have h2 := vecSignedRatio_interior (m := 5) (i := 2) (by decide) (by decide) fivePieceAtomLeft
  have h3 := vecSignedRatio_interior (m := 5) (i := 3) (by decide) (by decide) fivePieceAtomLeft
  have h4 := vecSignedRatio_last (m := 5) (by decide) fivePieceAtomLeft
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h0.trans c0
  · rw [h1]; change (fivePieceAtomLeft ⟨1, by decide⟩ : ℝ) -
      (fivePieceAtomLeft ⟨0, by decide⟩ : ℝ) = _; rw [c1, c0]; norm_num
  · rw [h2]; change (fivePieceAtomLeft ⟨2, by decide⟩ : ℝ) -
      (fivePieceAtomLeft ⟨1, by decide⟩ : ℝ) = _; rw [c2, c1]; norm_num
  · rw [h3]; change (fivePieceAtomLeft ⟨3, by decide⟩ : ℝ) -
      (fivePieceAtomLeft ⟨2, by decide⟩ : ℝ) = _; rw [c3, c2]; norm_num
  · change vecSignedRatio 5 fivePieceAtomLeft ⟨5 - 1, by decide⟩ = _
    rw [h4]; change 1 - (fivePieceAtomLeft ⟨3, by decide⟩ : ℝ) = _; rw [c3]; norm_num

private lemma vecRatio_fivePieceAtomLeft :
    vecRatio 5 fivePieceAtomLeft 0 = 999999 / 1000000 ∧
      vecRatio 5 fivePieceAtomLeft 1 = 1 / 1000000 ∧
      vecRatio 5 fivePieceAtomLeft 2 = 999997 / 1000000 ∧
      vecRatio 5 fivePieceAtomLeft 3 = 1 / 1000000 ∧
      vecRatio 5 fivePieceAtomLeft 4 = 999998 / 1000000 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := vecSignedRatio_fivePieceAtomLeft
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [vecRatio_def]
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num
  · rw [h4]; norm_num

private lemma vecRatio_fivePieceAtomRight :
    vecRatio 5 fivePieceAtomRight 0 = 1 / 1000000 ∧
      vecRatio 5 fivePieceAtomRight 1 = 999996 / 1000000 ∧
      vecRatio 5 fivePieceAtomRight 2 = 1 / 1000000 ∧
      vecRatio 5 fivePieceAtomRight 3 = 1 / 1000000 ∧
      vecRatio 5 fivePieceAtomRight 4 = 1 / 1000000 := by
  obtain ⟨c0, c1, c2, c3⟩ := coe_fivePieceAtomRight
  have h0 := vecSignedRatio_zero (m := 5) (by decide) fivePieceAtomRight
  have h1 := vecSignedRatio_interior (m := 5) (i := 1) (by decide) (by decide) fivePieceAtomRight
  have h2 := vecSignedRatio_interior (m := 5) (i := 2) (by decide) (by decide) fivePieceAtomRight
  have h3 := vecSignedRatio_interior (m := 5) (i := 3) (by decide) (by decide) fivePieceAtomRight
  have h4 := vecSignedRatio_last (m := 5) (by decide) fivePieceAtomRight
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [vecRatio_def]
  · change |vecSignedRatio 5 fivePieceAtomRight ⟨0, by decide⟩| = _
    rw [h0, c0]; norm_num
  · rw [h1]; change |(fivePieceAtomRight ⟨1, by decide⟩ : ℝ) -
      (fivePieceAtomRight ⟨0, by decide⟩ : ℝ)| = _; rw [c1, c0]; norm_num
  · rw [h2]; change |(fivePieceAtomRight ⟨2, by decide⟩ : ℝ) -
      (fivePieceAtomRight ⟨1, by decide⟩ : ℝ)| = _; rw [c2, c1]; norm_num
  · rw [h3]; change |(fivePieceAtomRight ⟨3, by decide⟩ : ℝ) -
      (fivePieceAtomRight ⟨2, by decide⟩ : ℝ)| = _; rw [c3, c2]; norm_num
  · change |vecSignedRatio 5 fivePieceAtomRight ⟨5 - 1, by decide⟩| = _
    rw [h4]; change |1 - (fivePieceAtomRight ⟨3, by decide⟩ : ℝ)| = _; rw [c3]; norm_num

/-- The five-piece two-atom model satisfies the full `IsStatSelfAffine` assumptions on
`fivePiecePartition`. -/
instance instIsStatSelfAffineFivePiece :
    IsStatSelfAffine fivePiecePartition fivePieceMeasure fivePieceCoord := by
  rw [fivePieceMeasure_def, fivePieceSingleLaw_def, fivePieceCoord_def]
  refine isStatSelfAffine_twoAtom fivePiecePartition (by norm_num) (by norm_num)
    fivePieceAtoms_mem_Ioo fun i hi0 ↦ Or.inl ?_
  obtain ⟨_, h1, h2, h3, h4⟩ := vecSignedRatio_fivePieceAtomLeft
  match i with
  | ⟨0, hlt⟩ => exact absurd rfl hi0
  | ⟨1, _⟩ =>
    change vecSignedRatio 5 fivePieceAtomLeft 1 ≠ fivePiecePartition.len 1
    rw [h1, fivePiecePartition_len_one]; norm_num
  | ⟨2, _⟩ =>
    change vecSignedRatio 5 fivePieceAtomLeft 2 ≠ fivePiecePartition.len 2
    rw [h2, fivePiecePartition_len_two]; norm_num
  | ⟨3, _⟩ =>
    change vecSignedRatio 5 fivePieceAtomLeft 3 ≠ fivePiecePartition.len 3
    rw [h3, fivePiecePartition_len_three]; norm_num
  | ⟨4, _⟩ =>
    change vecSignedRatio 5 fivePieceAtomLeft 4 ≠ fivePiecePartition.len 4
    rw [h4, fivePiecePartition_len_four]; norm_num

private lemma rpow_two_thirds_thirteen_div_fortyFive_ge :
    (43 / 100 : ℝ) ≤ (13 / 45 : ℝ) ^ (2 / 3 : ℝ) := by
  refine (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp ?_
  rw [← Real.rpow_mul (by positivity)]
  norm_num

/-- The box-dimension exponent $s$ of the five-piece two-atom model strictly exceeds $5 / 3$. -/
theorem five_div_three_lt_boxDimExp_fivePiece :
    5 / 3 < boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord := by
  by_contra! hle
  have hpress_le : dimPressure fivePiecePartition fivePieceMeasure fivePieceCoord (5 / 3) ≤ 1 := by
    calc dimPressure fivePiecePartition fivePieceMeasure fivePieceCoord (5 / 3)
        ≤ dimPressure fivePiecePartition fivePieceMeasure fivePieceCoord
            (boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) :=
          (strictAnti_dimPressure fivePiecePartition).antitone hle
      _ = 1 := boxDimExp_spec fivePiecePartition
  have hpress_gt : 1 < dimPressure fivePiecePartition fivePieceMeasure fivePieceCoord (5 / 3) := by
    rw [dimPressure_eq_sum, Fin.sum_univ_five]
    have hexp : ∀ i : Fin 5, ∫ θ, baseRatio fivePieceCoord i θ ∂fivePieceMeasure =
        (99 / 100) * vecRatio 5 fivePieceAtomLeft i +
          (1 - 99 / 100) * vecRatio 5 fivePieceAtomRight i := fun i ↦ by
      rw [fivePieceMeasure_def, fivePieceSingleLaw_def, fivePieceCoord_def]
      exact integral_baseRatio_twoAtom (m := 5) (by norm_num) (by norm_num) _ _ i
    simp_rw [hexp]
    obtain ⟨hl0, hl1, hl2, hl3, hl4⟩ := vecRatio_fivePieceAtomLeft
    obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := vecRatio_fivePieceAtomRight
    rw [hl0, hl1, hl2, hl3, hl4, hr0, hr1, hr2, hr3, hr4,
      fivePiecePartition_len_zero, fivePiecePartition_len_one, fivePiecePartition_len_two,
      fivePiecePartition_len_three, fivePiecePartition_len_four,
      show (5 / 3 : ℝ) - 1 = 2 / 3 by ring]
    have h1_nonneg : (0 : ℝ) ≤ (1 / 15 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
    have h43 := rpow_two_thirds_thirteen_div_fortyFive_ge
    nlinarith
  linarith

private def evenDigits5 : Finset (Fin 5) := {0, 2, 4}

private lemma mem_evenDigits5_iff {d : Fin 5} :
    d ∈ evenDigits5 ↔ d = 0 ∨ d = 2 ∨ d = 4 := by
  simp [evenDigits5]

private lemma vecRatio_fivePieceAtomLeft_ge_of_mem_evenDigits5 {d : Fin 5}
    (hd : d ∈ evenDigits5) :
    (999997 / 1000000 : ℝ) ≤ vecRatio 5 fivePieceAtomLeft d := by
  obtain ⟨hl0, _, hl2, _, hl4⟩ := vecRatio_fivePieceAtomLeft
  rcases mem_evenDigits5_iff.mp hd with rfl | rfl | rfl
  · rw [hl0]; norm_num
  · rw [hl2]
  · rw [hl4]; norm_num

private lemma vecRatio_fivePieceAtomLeft_of_notMem_evenDigits5 {d : Fin 5}
    (hd : d ∉ evenDigits5) :
    vecRatio 5 fivePieceAtomLeft d = 1 / 1000000 := by
  obtain ⟨_, hl1, _, hl3, _⟩ := vecRatio_fivePieceAtomLeft
  match d with
  | ⟨0, _⟩ => exact absurd (mem_evenDigits5_iff.mpr (Or.inl rfl)) hd
  | ⟨1, _⟩ => exact hl1
  | ⟨2, _⟩ => exact absurd (mem_evenDigits5_iff.mpr (Or.inr (Or.inl rfl))) hd
  | ⟨3, _⟩ => exact hl3
  | ⟨4, _⟩ => exact absurd (mem_evenDigits5_iff.mpr (Or.inr (Or.inr rfl))) hd

private lemma vecRatio_fivePieceAtomRight_of_ne_one {d : Fin 5} (hd : d ≠ 1) :
    vecRatio 5 fivePieceAtomRight d = 1 / 1000000 := by
  obtain ⟨hr0, _, hr2, hr3, hr4⟩ := vecRatio_fivePieceAtomRight
  match d with
  | ⟨0, _⟩ => exact hr0
  | ⟨1, _⟩ => exact absurd rfl hd
  | ⟨2, _⟩ => exact hr2
  | ⟨3, _⟩ => exact hr3
  | ⟨4, _⟩ => exact hr4

private def evenWords5 : ℕ → Finset (List (Fin 5))
  | 0 => {[]}
  | k + 1 => (evenWords5 k).biUnion fun u ↦ evenDigits5.image fun d ↦ u ++ [d]

private lemma evenWords5_succ (k : ℕ) :
    evenWords5 (k + 1) = (evenWords5 k).biUnion fun u ↦ evenDigits5.image fun d ↦ u ++ [d] := rfl

private lemma mem_evenWords5 {k : ℕ} {u : List (Fin 5)} :
    u ∈ evenWords5 k ↔ u.length = k ∧ ∀ d ∈ u, d ∈ evenDigits5 := by
  induction k generalizing u with
  | zero =>
    simp only [evenWords5, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun h ↦ h.1⟩
  | succ k ih =>
    simp only [evenWords5_succ, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, d, hd, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.mp hw
      refine ⟨by simp [hlen], fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with hxw | hxd
      · exact hmem x hxw
      · exact (List.mem_singleton.mp hxd) ▸ hd
    · rintro ⟨hlen, hmem⟩
      rcases u.eq_nil_or_concat with rfl | ⟨w, d, hconcat⟩
      · simp at hlen
      · rw [List.concat_eq_append] at hconcat
        subst hconcat
        refine ⟨w, ih.mpr ⟨by simp at hlen; omega,
            fun x hx ↦ hmem x (List.mem_append_left _ hx)⟩,
          d, hmem d (by simp), rfl⟩

private lemma card_evenWords5 (k : ℕ) : (evenWords5 k).card = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hdisj : (evenWords5 k : Set (List (Fin 5))).PairwiseDisjoint
        (fun u ↦ evenDigits5.image fun d ↦ u ++ [d]) := by
      intro u₁ _ u₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨d₁, _, rfl⟩ ⟨d₂, _, heq⟩
      exact hne (List.append_inj_left' heq.symm rfl)
    have hcard_d : evenDigits5.card = 3 := by decide
    rw [evenWords5_succ, Finset.card_biUnion hdisj]
    have hcongr : ∀ u ∈ evenWords5 k,
        (evenDigits5.image fun d ↦ u ++ [d]).card = 3 := fun u _ ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ by simpa using h, hcard_d]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ih, smul_eq_mul, pow_succ]

attribute [irreducible] evenWords5

private lemma wordLen_of_all_evenDigits5 {u : List (Fin 5)}
    (hu : ∀ d ∈ u, d ∈ evenDigits5) :
    fivePiecePartition.wordLen u = (13 / 45 : ℝ) ^ u.length := by
  induction u with
  | nil => simp
  | cons d w ih =>
    have hlen_d : fivePiecePartition.len d = 13 / 45 := by
      rcases mem_evenDigits5_iff.mp (hu d (by simp)) with rfl | rfl | rfl
      · exact fivePiecePartition_len_zero
      · exact fivePiecePartition_len_two
      · exact fivePiecePartition_len_four
    rw [UnitPartition.wordLen_cons, List.length_cons, pow_succ', hlen_d,
      ih fun x hx ↦ hu x (List.mem_cons_of_mem d hx)]

private def stopTargetWords : Finset (List (Fin 5)) :=
  (evenWords5 5).image fun u ↦ u ++ [1]

private lemma card_stopTargetWords : stopTargetWords.card = 243 := by
  rw [stopTargetWords, Finset.card_image_of_injective _ fun _ _ h ↦ List.append_inj_left' h rfl,
    card_evenWords5]
  norm_num

private lemma mem_stopTargetWords_iff {w : List (Fin 5)} :
    w ∈ stopTargetWords ↔ ∃ u ∈ evenWords5 5, u ++ [1] = w :=
  Finset.mem_image

attribute [irreducible] stopTargetWords

private lemma wordLen_mem_stopTargetWords {w : List (Fin 5)} (hw : w ∈ stopTargetWords) :
    fivePiecePartition.wordLen w = (13 / 45 : ℝ) ^ 5 * (1 / 15) := by
  rcases mem_stopTargetWords_iff.mp hw with ⟨u, hu, rfl⟩
  obtain ⟨hlen, hdig⟩ := mem_evenWords5.mp hu
  rw [UnitPartition.wordLen_append, UnitPartition.wordLen_singleton,
    wordLen_of_all_evenDigits5 hdig, hlen, fivePiecePartition_len_one]

private lemma stopTargetWords_subset_scaleStoppingSet :
    stopTargetWords ⊆ fivePiecePartition.scaleStoppingSet 3 := by
  intro w hw
  rcases mem_stopTargetWords_iff.mp hw with ⟨u, hu, rfl⟩
  obtain ⟨hlen, hdig⟩ := mem_evenWords5.mp hu
  rw [UnitPartition.mem_scaleStoppingSet_iff, fivePiecePartition_minLen]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [UnitPartition.wordLen_append, UnitPartition.wordLen_singleton,
      wordLen_of_all_evenDigits5 hdig, hlen, fivePiecePartition_len_one]
    norm_num
  · have hju : j ≤ u.length := by simp [hlen] at hj; omega
    rw [List.take_append_of_le_length hju,
      wordLen_of_all_evenDigits5 fun x hx ↦ hdig x (List.mem_of_mem_take hx),
      List.length_take_of_le hju]
    have hpow : (13 / 45 : ℝ) ^ 5 ≤ (13 / 45 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hlen ▸ hju)
    linarith [show (1 / 15 : ℝ) ^ 3 < (13 / 45 : ℝ) ^ 5 by norm_num]

private lemma exists_odd_between_of_evenDigits5 {a c : Fin 5}
    (ha : a ∈ evenDigits5) (hc : c ∈ evenDigits5) (hac : a < c) :
    ∃ d : Fin 5, a < d ∧ d < c ∧ fivePiecePartition.len d = 1 / 15 := by
  rcases mem_evenDigits5_iff.mp ha with rfl | rfl | rfl <;>
    rcases mem_evenDigits5_iff.mp hc with rfl | rfl | rfl
  · exact absurd hac (lt_irrefl _)
  · exact ⟨1, by decide, by decide, fivePiecePartition_len_one⟩
  · exact ⟨1, by decide, by decide, fivePiecePartition_len_one⟩
  · exact absurd hac (by decide)
  · exact absurd hac (lt_irrefl _)
  · exact ⟨3, by decide, by decide, fivePiecePartition_len_three⟩
  · exact absurd hac (by decide)
  · exact absurd hac (by decide)
  · exact absurd hac (lt_irrefl _)

private lemma separated_stopTargetWords :
    ∀ w₁ ∈ stopTargetWords, ∀ w₂ ∈ stopTargetWords, w₁ ≠ w₂ →
      ∀ x ∈ Icc (fivePiecePartition.wordLeftPt w₁) (fivePiecePartition.wordRightPt w₁),
        ∀ y ∈ Icc (fivePiecePartition.wordLeftPt w₂) (fivePiecePartition.wordRightPt w₂),
          fivePiecePartition.minLen ^ 3 < |x - y| := by
  have hord : ∀ {u₁ u₂ : List (Fin 5)} (hu₁ : u₁ ∈ evenWords5 5) (hu₂ : u₂ ∈ evenWords5 5)
      (huv : ¬ u₁ <+: u₂) (hvu : ¬ u₂ <+: u₁),
      u₁[(longestCommonPrefix u₁ u₂).length]'(length_longestCommonPrefix_lt_left huv) <
        u₂[(longestCommonPrefix u₁ u₂).length]'(length_longestCommonPrefix_lt_right hvu) →
      fivePiecePartition.minLen ^ 3 <
        fivePiecePartition.wordLeftPt u₂ - fivePiecePartition.wordRightPt u₁ := by
    intro u₁ u₂ hu₁ hu₂ huv hvu hlt
    obtain ⟨hlen₁, hdig₁⟩ := mem_evenWords5.mp hu₁
    obtain ⟨_, hdig₂⟩ := mem_evenWords5.mp hu₂
    set g := longestCommonPrefix u₁ u₂
    set k := g.length
    have hk_lt : k < 5 := hlen₁ ▸ length_longestCommonPrefix_lt_left huv
    let a := u₁[k]'(length_longestCommonPrefix_lt_left huv)
    let c := u₂[k]'(length_longestCommonPrefix_lt_right hvu)
    obtain ⟨d, had, hdc, hlen_d⟩ := exists_odd_between_of_evenDigits5
      (hdig₁ a (List.getElem_mem _)) (hdig₂ c (List.getElem_mem _)) hlt
    have hpu₁ : g ++ [a] <+: u₁ :=
      take_length_longestCommonPrefix_succ_left huv ▸ List.take_prefix _ u₁
    have hpu₂ : g ++ [c] <+: u₂ :=
      take_length_longestCommonPrefix_succ_right hvu ▸ List.take_prefix _ u₂
    rcases hpu₁ with ⟨t₁, ht₁⟩
    rcases hpu₂ with ⟨t₂, ht₂⟩
    rw [List.append_assoc, List.singleton_append] at ht₁ ht₂
    have hle₁ : fivePiecePartition.wordRightPt u₁ ≤ fivePiecePartition.wordLeftPt (g ++ [d]) := by
      rw [← ht₁]
      simpa using fivePiecePartition.wordRightPt_le_wordLeftPt_of_append_cons_lt g t₁ [] had
    have hle₂ : fivePiecePartition.wordRightPt (g ++ [d]) ≤ fivePiecePartition.wordLeftPt u₂ := by
      rw [← ht₂]
      simpa using fivePiecePartition.wordRightPt_le_wordLeftPt_of_append_cons_lt g [] t₂ hdc
    have hg_even : ∀ x ∈ g, x ∈ evenDigits5 := fun x hx ↦
      hdig₁ x ((longestCommonPrefix_isPrefix_left u₁ u₂).subset hx)
    have hgd_len : fivePiecePartition.wordLen (g ++ [d]) = (13 / 45 : ℝ) ^ k * (1 / 15) := by
      rw [UnitPartition.wordLen_append, UnitPartition.wordLen_singleton,
        wordLen_of_all_evenDigits5 hg_even, hlen_d]
    have hpow : (13 / 45 : ℝ) ^ 4 ≤ (13 / 45 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hgap : fivePiecePartition.minLen ^ 3 < fivePiecePartition.wordLen (g ++ [d]) := by
      rw [fivePiecePartition_minLen, hgd_len]
      nlinarith [show (1 / 15 : ℝ) ^ 3 < (13 / 45 : ℝ) ^ 4 * (1 / 15) by norm_num]
    linarith [fivePiecePartition.wordRightPt_sub_wordLeftPt (g ++ [d])]
  intro w₁ hw₁ w₂ hw₂ hne x hx y hy
  rcases mem_stopTargetWords_iff.mp hw₁ with ⟨u₁, hu₁, rfl⟩
  rcases mem_stopTargetWords_iff.mp hw₂ with ⟨u₂, hu₂, rfl⟩
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg (· ++ [1]) h)
  have hlen_eq : u₁.length = u₂.length := by
    rw [(mem_evenWords5.mp hu₁).1, (mem_evenWords5.mp hu₂).1]
  have huv : ¬ u₁ <+: u₂ := not_isPrefix_of_length_eq_of_ne hlen_eq hu_ne
  have hvu : ¬ u₂ <+: u₁ := not_isPrefix_of_length_eq_of_ne hlen_eq.symm hu_ne.symm
  have hx_u : x ∈ Icc (fivePiecePartition.wordLeftPt u₁) (fivePiecePartition.wordRightPt u₁) :=
    fivePiecePartition.wordIcc_subset_of_isPrefix ⟨[1], rfl⟩ hx
  have hy_u : y ∈ Icc (fivePiecePartition.wordLeftPt u₂) (fivePiecePartition.wordRightPt u₂) :=
    fivePiecePartition.wordIcc_subset_of_isPrefix ⟨[1], rfl⟩ hy
  rcases lt_or_gt_of_ne (getElem_length_longestCommonPrefix_ne huv hvu) with hlt | hgt
  · have hsep := hord hu₁ hu₂ huv hvu hlt
    have hxy_neg : x - y < 0 := by
      linarith [hx_u.2, hy_u.1, pow_pos fivePiecePartition.minLen_pos 3]
    rw [abs_of_neg hxy_neg]
    linarith [hx_u.2, hy_u.1]
  · have hgt' : u₂[(longestCommonPrefix u₂ u₁).length]'(length_longestCommonPrefix_lt_left hvu) <
        u₁[(longestCommonPrefix u₂ u₁).length]'(length_longestCommonPrefix_lt_right huv) := by
      simpa [longestCommonPrefix_comm] using hgt
    have hsep := hord hu₂ hu₁ hvu huv hgt'
    have hxy_pos : 0 < x - y := by
      linarith [hy_u.2, hx_u.1, pow_pos fivePiecePartition.minLen_pos 3]
    rw [abs_of_pos hxy_pos]
    linarith [hy_u.2, hx_u.1]

private def prefixWindow5 : Finset (List (Fin 5)) :=
  (Finset.range 6).biUnion (wordsOfLength 5)

private lemma mem_prefixWindow5_of_length_le {u : List (Fin 5)} (hu : u.length ≤ 5) :
    u ∈ prefixWindow5 :=
  Finset.mem_biUnion.mpr ⟨u.length, Finset.mem_range.mpr (by omega), mem_wordsOfLength.mpr rfl⟩

attribute [irreducible] prefixWindow5

private def atomChoice5 (w : List (Fin 5)) : Bool :=
  decide (w.length < 5 ∧ ∀ d ∈ w, d ∈ evenDigits5)

private lemma wordHeight_ge_of_evenWords5 {θ : TreeSampleSpace 5}
    (hcyl : ∀ w ∈ prefixWindow5,
      θ w = if atomChoice5 w then fivePieceAtomLeft else fivePieceAtomRight)
    {k : ℕ} (hk : k ≤ 5) {u : List (Fin 5)} (hu : u ∈ evenWords5 k) :
    (999997 / 1000000 : ℝ) ^ k ≤ wordHeight fivePieceCoord u θ := by
  induction k generalizing u with
  | zero =>
    obtain ⟨hlen, _⟩ := mem_evenWords5.mp hu
    rw [List.eq_nil_of_length_eq_zero hlen]
    simp
  | succ k ih =>
    rw [evenWords5_succ, Finset.mem_biUnion] at hu
    rcases hu with ⟨w, hw, hwd⟩
    rcases Finset.mem_image.mp hwd with ⟨d, hd, rfl⟩
    obtain ⟨hlen_w, hdig_w⟩ := mem_evenWords5.mp hw
    have hw_win : w ∈ prefixWindow5 := mem_prefixWindow5_of_length_le (by omega)
    have hb_true : atomChoice5 w = true :=
      decide_eq_true ⟨by omega, hdig_w⟩
    have hθw : θ w = fivePieceAtomLeft := by simpa [hb_true] using hcyl w hw_win
    have hstep_ge : (999997 / 1000000 : ℝ) ≤ stepRatio fivePieceCoord w d θ := by
      rw [fivePieceCoord_def, stepRatio_treeCoord, hθw]
      exact vecRatio_fivePieceAtomLeft_ge_of_mem_evenDigits5 hd
    rw [wordHeight_append_singleton, pow_succ]
    exact mul_le_mul (ih (by omega) hw) hstep_ge (by norm_num) (wordHeight_nonneg _ _ _)

private lemma wordHeight_ge_of_mem_stopTargetWords {θ : TreeSampleSpace 5}
    (hcyl : ∀ w ∈ prefixWindow5,
      θ w = if atomChoice5 w then fivePieceAtomLeft else fivePieceAtomRight)
    {w : List (Fin 5)} (hw : w ∈ stopTargetWords) :
    (98 / 100 : ℝ) ≤ wordHeight fivePieceCoord w θ := by
  rcases mem_stopTargetWords_iff.mp hw with ⟨u, hu, rfl⟩
  have hu_len : u.length = 5 := (mem_evenWords5.mp hu).1
  have hu_win : u ∈ prefixWindow5 := mem_prefixWindow5_of_length_le hu_len.le
  have hb_false : atomChoice5 u = false :=
    decide_eq_false fun h ↦ by omega
  have hθu : θ u = fivePieceAtomRight := by simpa [hb_false] using hcyl u hu_win
  have hstep : stepRatio fivePieceCoord u 1 θ = 999996 / 1000000 := by
    rw [fivePieceCoord_def, stepRatio_treeCoord, hθu, vecRatio_fivePieceAtomRight.2.1]
  have hu_ge := wordHeight_ge_of_evenWords5 hcyl le_rfl hu
  rw [wordHeight_append_singleton, hstep]
  nlinarith [show (98 / 100 : ℝ) ≤ (999997 / 1000000 : ℝ) ^ 5 * (999996 / 1000000) by norm_num]

private lemma wordHeight_le_of_mem_sdiff_stopTargetWords {θ : TreeSampleSpace 5}
    (hcyl : ∀ w ∈ prefixWindow5,
      θ w = if atomChoice5 w then fivePieceAtomLeft else fivePieceAtomRight)
    {w : List (Fin 5)} (hw : w ∈ fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords) :
    wordHeight fivePieceCoord w θ ≤ 1 / 1000000 := by
  classical
  obtain ⟨hwQ, hwF⟩ := Finset.mem_sdiff.mp hw
  have hY : ∀ u j, fivePieceCoord u θ j ∈ Icc (0 : ℝ) 1 := fun u j ↦ by
    rw [fivePieceCoord_def, treeCoord_def]; exact (θ u j).2
  by_cases hodd : ∃ k : ℕ, ∃ hk : k < min 5 w.length,
      w[k]'(Nat.lt_of_lt_of_le hk (min_le_right _ _)) ∉ evenDigits5
  · let j := Nat.find hodd
    obtain ⟨hj_min, hj_odd⟩ := Nat.find_spec hodd
    have hj5 : j < 5 := lt_of_lt_of_le hj_min (min_le_left _ _)
    have hjw : j < w.length := lt_of_lt_of_le hj_min (min_le_right _ _)
    let q := w.take j
    let d := w[j]'hjw
    have hq_even : ∀ x ∈ q, x ∈ evenDigits5 := by
      intro x hx
      obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hx
      have hij : i < j := by simpa [q, List.length_take_of_le hjw.le] using hi_len
      have hnot := Nat.find_min hodd hij
      push Not at hnot
      simpa [q, List.getElem_take] using hnot (lt_min (hij.trans hj5) (hij.trans hjw))
    have hq_len : q.length = j := List.length_take_of_le hjw.le
    have hq_win : q ∈ prefixWindow5 := mem_prefixWindow5_of_length_le (by omega)
    have hb_true : atomChoice5 q = true := decide_eq_true ⟨by omega, hq_even⟩
    have hθq : θ q = fivePieceAtomLeft := by simpa [hb_true] using hcyl q hq_win
    have hstep : stepRatio fivePieceCoord q d θ = 1 / 1000000 := by
      rw [fivePieceCoord_def, stepRatio_treeCoord, hθq]
      exact vecRatio_fivePieceAtomLeft_of_notMem_evenDigits5 hj_odd
    have hpre : q ++ [d] <+: w := by
      have htake : w.take (j + 1) = q ++ [d] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjw, Option.toList_some]
      exact htake ▸ List.take_prefix (j + 1) w
    calc wordHeight fivePieceCoord w θ
        ≤ wordHeight fivePieceCoord (q ++ [d]) θ := wordHeight_anti_of_isPrefix _ θ hY hpre
      _ = wordHeight fivePieceCoord q θ * stepRatio fivePieceCoord q d θ :=
          wordHeight_append_singleton _ q d θ
      _ ≤ 1 * (1 / 1000000) := by
          rw [hstep]
          exact mul_le_mul_of_nonneg_right (wordHeight_le_one _ q θ hY) (by norm_num)
      _ = 1 / 1000000 := one_mul _
  · push Not at hodd
    have hw_gt5 : 5 < w.length := by
      by_contra! hle5
      have hall : ∀ d ∈ w, d ∈ evenDigits5 := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
        exact hodd k (lt_min (lt_of_lt_of_le hk hle5) hk)
      have hw_len_val := wordLen_of_all_evenDigits5 hall
      have hpow : (13 / 45 : ℝ) ^ 5 ≤ (13 / 45 : ℝ) ^ w.length :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle5
      have hw_le := fivePiecePartition.wordLen_le_pow_minLen hwQ
      rw [hw_len_val, fivePiecePartition_minLen] at hw_le
      linarith [show (1 / 15 : ℝ) ^ 3 < (13 / 45 : ℝ) ^ 5 by norm_num]
    let u := w.take 5
    let d := w[5]'hw_gt5
    have hu_len : u.length = 5 := List.length_take_of_le hw_gt5.le
    have hu_even : u ∈ evenWords5 5 := by
      refine mem_evenWords5.mpr ⟨hu_len, fun x hx ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk5 : k < 5 := by simpa [hu_len] using hk
      simpa [u, List.getElem_take] using hodd k (lt_min hk5 (hk5.trans hw_gt5))
    have hpre : u ++ [d] <+: w := by
      have htake : w.take 6 = u ++ [d] := by
        rw [show (6 : ℕ) = 5 + 1 from rfl, List.take_add_one, List.getElem?_eq_getElem hw_gt5,
          Option.toList_some]
      exact htake ▸ List.take_prefix 6 w
    have hd_ne_one : d ≠ 1 := fun hd1 ↦ by
      have hu1_F : u ++ [1] ∈ stopTargetWords :=
        mem_stopTargetWords_iff.mpr ⟨u, hu_even, rfl⟩
      have hu1_Q : u ++ [1] ∈ fivePiecePartition.scaleStoppingSet 3 :=
        stopTargetWords_subset_scaleStoppingSet hu1_F
      have heq := (fivePiecePartition.isStoppingCut_scaleStoppingSet 3).eq_of_isPrefix
        fivePiecePartition.pos hu1_Q hwQ (hd1 ▸ hpre)
      exact hwF (heq ▸ hu1_F)
    have hu_win : u ∈ prefixWindow5 := mem_prefixWindow5_of_length_le hu_len.le
    have hb_false : atomChoice5 u = false := decide_eq_false fun h ↦ by omega
    have hθu : θ u = fivePieceAtomRight := by simpa [hb_false] using hcyl u hu_win
    have hstep : stepRatio fivePieceCoord u d θ = 1 / 1000000 := by
      rw [fivePieceCoord_def, stepRatio_treeCoord, hθu]
      exact vecRatio_fivePieceAtomRight_of_ne_one hd_ne_one
    calc wordHeight fivePieceCoord w θ
        ≤ wordHeight fivePieceCoord (u ++ [d]) θ := wordHeight_anti_of_isPrefix _ θ hY hpre
      _ = wordHeight fivePieceCoord u θ * stepRatio fivePieceCoord u d θ :=
          wordHeight_append_singleton _ u d θ
      _ ≤ 1 * (1 / 1000000) := by
          rw [hstep]
          exact mul_le_mul_of_nonneg_right (wordHeight_le_one _ u θ hY) (by norm_num)
      _ = 1 / 1000000 := one_mul _

private lemma rpow_two_thirds_ratio_le :
    (453 / 1000 : ℝ) ^ (2 / 3 : ℝ) ≤ 6 / 10 := by
  refine (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp ?_
  rw [← Real.rpow_mul (by positivity)]
  norm_num

private lemma unrepaired_upper_bound_lt_of_goodRealization_and_cyl {θ : TreeSampleSpace 5}
    (hθ : GoodRealization 5 fivePieceCoord θ)
    (hcyl : ∀ w ∈ prefixWindow5,
      θ w = if atomChoice5 w then fivePieceAtomLeft else fivePieceAtomRight) :
    fivePiecePartition.minLen ^
        (-(3 : ℝ) * boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) *
      scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ +
      2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ <
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
        (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ) := by
  set s := boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord
  have hs_gt : 5 / 3 < s := five_div_three_lt_boxDimExp_fivePiece
  have hs_sub : 2 / 3 ≤ s - 1 := by linarith
  have hs_nonneg : 0 ≤ s - 1 := by linarith
  have hcov_ge : 243 * (98 / 100) * 3375 ≤
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
        (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ) := by
    have hsep_bound := sum_osc_div_le_squareCoveringNumber_of_separated fivePiecePartition
      stopTargetWords (continuousOn_statSelfAffineFun_of_goodRealization fivePiecePartition hθ)
      (pow_pos fivePiecePartition.minLen_pos 3) separated_stopTargetWords
    rw [← statAffineGraph_def] at hsep_bound
    have hsum_ge : 243 * (98 / 100) * 3375 ≤
        ∑ w ∈ stopTargetWords,
          |statSelfAffineFun fivePiecePartition fivePieceCoord θ
              (fivePiecePartition.wordRightPt w) -
            statSelfAffineFun fivePiecePartition fivePieceCoord θ
              (fivePiecePartition.wordLeftPt w)| /
            fivePiecePartition.minLen ^ 3 := by
      have hterm : ∀ w ∈ stopTargetWords, (98 / 100 : ℝ) * 3375 ≤
          |statSelfAffineFun fivePiecePartition fivePieceCoord θ
              (fivePiecePartition.wordRightPt w) -
            statSelfAffineFun fivePiecePartition fivePieceCoord θ
              (fivePiecePartition.wordLeftPt w)| /
            fivePiecePartition.minLen ^ 3 := fun w hw ↦ by
        rw [abs_statSelfAffineFun_wordRightPt_sub_wordLeftPt fivePiecePartition hθ w,
          fivePiecePartition_minLen, show (1 / 15 : ℝ) ^ 3 = 1 / 3375 by norm_num]
        linarith [wordHeight_ge_of_mem_stopTargetWords hcyl hw]
      calc (243 : ℝ) * (98 / 100) * 3375
          = ∑ _w ∈ stopTargetWords, (98 / 100 : ℝ) * 3375 := by
            rw [Finset.sum_const, card_stopTargetWords, nsmul_eq_mul]; norm_num
        _ ≤ _ := Finset.sum_le_sum hterm
    exact hsum_ge.trans hsep_bound
  have hterm_eq : ∀ w : List (Fin 5),
      fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
          wordWeight fivePiecePartition fivePieceMeasure fivePieceCoord w θ =
        3375 * wordHeight fivePieceCoord w θ *
          (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) := fun w ↦ by
    have hδ0 : (0 : ℝ) < fivePiecePartition.minLen := fivePiecePartition.minLen_pos
    have hsplit : fivePiecePartition.wordLen w =
        (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) *
          fivePiecePartition.minLen ^ 3 :=
      (div_mul_cancel₀ _ (pow_pos hδ0 3).ne').symm
    have hrpow : fivePiecePartition.wordLen w ^ (s - 1) =
        (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) *
          fivePiecePartition.minLen ^ (3 * (s - 1)) := by
      conv_lhs => rw [hsplit]
      rw [Real.mul_rpow (div_nonneg (fivePiecePartition.wordLen_nonneg w) (pow_nonneg hδ0.le 3))
          (pow_nonneg hδ0.le 3),
        ← Real.rpow_natCast fivePiecePartition.minLen 3, ← Real.rpow_mul hδ0.le, Nat.cast_ofNat]
    have hexp : fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
        fivePiecePartition.minLen ^ (3 * (s - 1)) = 3375 := by
      rw [← Real.rpow_add hδ0, show -(3 : ℝ) * s + 3 * (s - 1) = -(3 : ℝ) by ring,
        fivePiecePartition_minLen, one_div, Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity), inv_inv]
      norm_num
    rw [wordWeight_def, show boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord = s
      from rfl, hrpow]
    calc fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
          (wordHeight fivePieceCoord w θ *
            ((fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) *
              fivePiecePartition.minLen ^ (3 * (s - 1))))
        = (fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
            fivePiecePartition.minLen ^ (3 * (s - 1))) *
          wordHeight fivePieceCoord w θ *
          (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) := by ring
      _ = 3375 * wordHeight fivePieceCoord w θ *
          (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) := by rw [hexp]
  have hsum_F : ∑ w ∈ stopTargetWords,
      fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
        wordWeight fivePiecePartition fivePieceMeasure fivePieceCoord w θ ≤
      243 * (3375 * (6 / 10)) := by
    have hw_le : ∀ w ∈ stopTargetWords,
        fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
          wordWeight fivePiecePartition fivePieceMeasure fivePieceCoord w θ ≤
        3375 * (6 / 10) := fun w hw ↦ by
      rw [hterm_eq]
      have hrat_eq : fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3 =
          371293 / 820125 := by
        rw [wordLen_mem_stopTargetWords hw, fivePiecePartition_minLen]; norm_num
      have hrpow_le :
          (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) ≤ 6 / 10 := by
        rw [hrat_eq]
        calc (371293 / 820125 : ℝ) ^ (s - 1)
            ≤ (371293 / 820125 : ℝ) ^ (2 / 3 : ℝ) :=
              (Real.strictAnti_rpow_of_base_lt_one (by norm_num) (by norm_num)).antitone hs_sub
          _ ≤ (453 / 1000 : ℝ) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ ≤ 6 / 10 := rpow_two_thirds_ratio_le
      have hh_le : wordHeight fivePieceCoord w θ ≤ 1 := wordHeight_le_one _ w θ hθ.1
      have hh_nonneg : 0 ≤ wordHeight fivePieceCoord w θ := wordHeight_nonneg _ w θ
      have hr_nonneg :
          0 ≤ (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) :=
        Real.rpow_nonneg (by rw [hrat_eq]; positivity) _
      nlinarith
    calc ∑ w ∈ stopTargetWords, _
        ≤ ∑ _w ∈ stopTargetWords, (3375 * (6 / 10) : ℝ) := Finset.sum_le_sum hw_le
      _ = 243 * (3375 * (6 / 10)) := by
          rw [Finset.sum_const, card_stopTargetWords, nsmul_eq_mul]; norm_num
  have hsum_rest : ∑ w ∈ fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords,
      fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
        wordWeight fivePiecePartition fivePieceMeasure fivePieceCoord w θ ≤
      50625 * (3375 * (1 / 1000000)) := by
    have hw_le : ∀ w ∈ fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords,
        fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
          wordWeight fivePiecePartition fivePieceMeasure fivePieceCoord w θ ≤
        3375 * (1 / 1000000) := fun w hw ↦ by
      rw [hterm_eq]
      have hwQ : w ∈ fivePiecePartition.scaleStoppingSet 3 := (Finset.mem_sdiff.mp hw).1
      have hrat_le : fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3 ≤ 1 :=
        (div_le_one (pow_pos fivePiecePartition.minLen_pos 3)).mpr
          (fivePiecePartition.wordLen_le_pow_minLen hwQ)
      have hrat_nonneg : 0 ≤ fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3 :=
        div_nonneg (fivePiecePartition.wordLen_nonneg w)
          (pow_nonneg fivePiecePartition.minLen_nonneg 3)
      have hrpow_le :
          (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) ≤ 1 :=
        Real.rpow_le_one hrat_nonneg hrat_le hs_nonneg
      have hrpow_nonneg :
          0 ≤ (fivePiecePartition.wordLen w / fivePiecePartition.minLen ^ 3) ^ (s - 1) :=
        Real.rpow_nonneg hrat_nonneg _
      have hh_le := wordHeight_le_of_mem_sdiff_stopTargetWords hcyl hw
      nlinarith
    have hcard_rest :
        ((fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords).card : ℝ) ≤ 50625 := by
      calc ((fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords).card : ℝ)
          ≤ ((fivePiecePartition.scaleStoppingSet 3).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
        _ ≤ (fivePiecePartition.minLen ^ (3 + 1))⁻¹ := fivePiecePartition.card_scaleStoppingSet_le 3
        _ = 50625 := by rw [fivePiecePartition_minLen]; norm_num
    calc ∑ w ∈ fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords, _
        ≤ ∑ _w ∈ fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords,
            (3375 * (1 / 1000000) : ℝ) := Finset.sum_le_sum hw_le
      _ = ((fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords).card : ℝ) *
            (3375 * (1 / 1000000)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 50625 * (3375 * (1 / 1000000)) := by nlinarith
  have hscale_sum : fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
      scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ =
      (∑ w ∈ fivePiecePartition.scaleStoppingSet 3 \ stopTargetWords,
        fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
          wordWeight fivePiecePartition fivePieceMeasure fivePieceCoord w θ) +
      ∑ w ∈ stopTargetWords,
        fivePiecePartition.minLen ^ (-(3 : ℝ) * s) *
          wordWeight fivePiecePartition fivePieceMeasure fivePieceCoord w θ := by
    rw [scaleSum_def, Finset.mul_sum,
      ← Finset.sum_sdiff stopTargetWords_subset_scaleStoppingSet]
  have hadd_term : 2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ = 2 * 50625 := by
    rw [fivePiecePartition_minLen]; norm_num
  linarith

/-- On `fivePiecePartition` with `fivePieceMeasure`, the event where `GoodRealization` holds and the
un-repaired upper bound $\delta^{-3s} X_3(\theta) + 2 \delta^{-4} < N_{\delta^3}(G_\theta)$ fails at
scale $n = 3$ has strictly positive probability. -/
theorem measure_unrepaired_upper_bound_lt_pos_fivePiece :
    0 < fivePieceMeasure {θ | GoodRealization 5 fivePieceCoord θ ∧
      fivePiecePartition.minLen ^
          (-(3 : ℝ) * boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) *
        scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ +
        2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ <
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
        (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ)} := by
  let Cyl : Set (TreeSampleSpace 5) :=
    {θ | ∀ w ∈ prefixWindow5,
      θ w = if atomChoice5 w then fivePieceAtomLeft else fivePieceAtomRight}
  let E : Set (TreeSampleSpace 5) :=
    {θ | GoodRealization 5 fivePieceCoord θ ∧
      fivePiecePartition.minLen ^
          (-(3 : ℝ) * boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) *
        scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ +
        2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ <
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
        (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ)}
  have hcyl_pos : 0 < fivePieceMeasure Cyl := by
    rw [fivePieceMeasure_def, fivePieceSingleLaw_def]
    exact treeMeasure_twoAtom_cyl_pos (m := 5) (by norm_num) (by norm_num) _ _
      prefixWindow5 atomChoice5
  have hbad_null : fivePieceMeasure {θ | ¬ GoodRealization 5 fivePieceCoord θ} = 0 :=
    ae_iff.mp (ae_goodRealization (μ := fivePieceMeasure) (Y := fivePieceCoord) fivePiecePartition)
  have hsub : Cyl ⊆ E ∪ {θ | ¬ GoodRealization 5 fivePieceCoord θ} := fun θ hθ ↦ by
    by_cases hgood : GoodRealization 5 fivePieceCoord θ
    · exact Or.inl ⟨hgood, unrepaired_upper_bound_lt_of_goodRealization_and_cyl hgood hθ⟩
    · exact Or.inr hgood
  have hle : fivePieceMeasure Cyl ≤ fivePieceMeasure E := by
    calc fivePieceMeasure Cyl
        ≤ fivePieceMeasure (E ∪ {θ | ¬ GoodRealization 5 fivePieceCoord θ}) := measure_mono hsub
      _ ≤ fivePieceMeasure E + fivePieceMeasure {θ | ¬ GoodRealization 5 fivePieceCoord θ} :=
          measure_union_le _ _
      _ = fivePieceMeasure E := by rw [hbad_null, add_zero]
  exact lt_of_lt_of_le hcyl_pos hle

/-- The un-repaired almost-sure upper bound $N_{\delta^n}(G_\theta) \le \delta^{-ns} X_n(\theta) +
2 \delta^{-(n+1)}$ is false at scale $n = 3$ on `fivePiecePartition` with `fivePieceMeasure`. -/
theorem not_ae_unrepaired_upper_bound_fivePiece :
    ¬ ∀ᵐ θ ∂fivePieceMeasure,
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
          (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ) ≤
        fivePiecePartition.minLen ^
            (-(3 : ℝ) * boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) *
          scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ +
        2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ := by
  intro hae
  have hnull : fivePieceMeasure {θ |
      fivePiecePartition.minLen ^
          (-(3 : ℝ) * boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) *
        scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ +
        2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ <
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
        (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ)} = 0 := by
    simpa [not_le] using ae_iff.mp hae
  have hsub : {θ | GoodRealization 5 fivePieceCoord θ ∧
      fivePiecePartition.minLen ^
          (-(3 : ℝ) * boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) *
        scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ +
        2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ <
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
        (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ)} ⊆
      {θ | fivePiecePartition.minLen ^
          (-(3 : ℝ) * boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) *
        scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ +
        2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ <
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
        (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ)} :=
    fun _ h ↦ h.2
  have hle : fivePieceMeasure {θ | GoodRealization 5 fivePieceCoord θ ∧
      fivePiecePartition.minLen ^
          (-(3 : ℝ) * boxDimExp fivePiecePartition fivePieceMeasure fivePieceCoord) *
        scaleSum fivePiecePartition fivePieceMeasure fivePieceCoord 3 θ +
        2 * (fivePiecePartition.minLen ^ (3 + 1))⁻¹ <
      (squareCoveringNumber (fivePiecePartition.minLen ^ 3)
        (statAffineGraph fivePiecePartition fivePieceCoord θ) : ℝ)} ≤ 0 :=
    (measure_mono hsub).trans_eq hnull
  exact (not_lt_of_ge hle) measure_unrepaired_upper_bound_lt_pos_fivePiece

/-- Genuine-carrier counterexample to the un-repaired upper bound of `\label{counting of boxes}`:
there exist a probability model satisfying `IsStatSelfAffine` and a scale $n \in \mathbb{N}$ on
which $\delta^{-ns} X_n(\theta) + 2 \delta^{-(n+1)} < N_{\delta^n}(G_\theta)$ holds with strictly
positive probability (disproving both the deterministic good-realization upper bound and the
almost-sure upper bound). -/
theorem exists_statSelfAffine_counterexample_upper_bound :
    ∃ (m : ℕ) (P : UnitPartition m) (μ : Measure (TreeSampleSpace m))
      (Y : List (Fin m) → TreeSampleSpace m → Fin (m - 1) → ℝ) (n : ℕ),
      IsProbabilityMeasure μ ∧ IsStatSelfAffine P μ Y ∧
        0 < μ {θ | GoodRealization m Y θ ∧
          P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) * scaleSum P μ Y n θ +
            2 * (P.minLen ^ (n + 1))⁻¹ <
          (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ)} ∧
        ¬ ∀ᵐ θ ∂μ,
          (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) ≤
            P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) * scaleSum P μ Y n θ +
              2 * (P.minLen ^ (n + 1))⁻¹ :=
  ⟨5, fivePiecePartition, fivePieceMeasure, fivePieceCoord, 3, inferInstance, inferInstance,
    measure_unrepaired_upper_bound_lt_pos_fivePiece, not_ae_unrepaired_upper_bound_fivePiece⟩

end UpperBoundCounterexample

end Papers.arxiv_2208_00035
