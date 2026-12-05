module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcui Zhao, Lidong Wang, Nan Wang,
   "Devaney Chaos on a Set-valued Map and Its Inverse Limit", arXiv:2210.13719,
   https://arxiv.org/abs/2210.13719, DOI: https://doi.org/10.1016/j.chaos.2023.113454. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13719.StrongSensitivity

/-!
# Sensitivity, Set-Valued Banks Theorem, and Devaney Chaos Descent

This module formalizes Section 5 (*Sensitivity and Devaney chaos*, lines 358–440) of
`arXiv:2210.13719v1`:

1. **Definition 5.1 & hierarchy (`\label{defin5}`, lines 360–364)**: `SetValuedMap.IsSensitive` and
   `Papers.arxiv_2210_13719.strongSensitivity_implies_sensitivity` (strong sensitivity implies
   sensitivity).
2. **Independence of sensitivity of $F$ and $\varprojlim F$ (Examples 1 & 2, lines 366–387)**:
   - **Example 1 (lines 366–372)**: formalizes both (a) the compactified domain $[0, +\infty]$
     (`ENNReal`), showing that any continuous extension of $F(x) = \{2x, 3x\}$ maps $+\infty \mapsto
     \{+\infty\}$ and therefore fails sensitivity at $+\infty$ on $[0, +\infty]$
     (`Papers.arxiv_2210_13719.sec5_example1_compactified_not_sensitive_at_top`), (b) the
     non-compact domain $[0, +\infty)$ (`Set.Ici (0 : ℝ)`), where $F(x) = \{2x, 3x\}$ is sensitive
     while every point of $\varprojlim F$ has summable discounted distance to $0$ and
     $\rho(\sigma^n(0), \sigma^n(y)) \le \frac{4}{3 \cdot 2^n} y_0 \to 0$
     (`Papers.arxiv_2210_13719.sec5_example1_noncompact_Ici`), and (c) the compact-metric repair
     $G = F_{\text{exa3}}^{-1}$ on $[0, 1]$, which satisfies all standing assumptions
     (`IsSetValuedDynamicalSystem`), is sensitive on $[0, 1]$, and has non-sensitive $\varprojlim G$
     (`Papers.arxiv_2210_13719.sec5_example1_compact_Icc_repair`).
   - **Example 2 (lines 374–387)**: the piecewise map $F : [0, 1] \to 2^{[0, 1]}$
     (`sec5Example2Map`) is a set-valued dynamical system whose inverse fibers $F^{-1}(x)$ all have
     cardinality $\ge 2$, making $\varprojlim F$ sensitive via $\sigma$, while $F$ itself is not
     sensitive on $[0, 1]$
     (`Papers.arxiv_2210_13719.sec5_example2_shift_sensitive_and_map_not_sensitive`).
3. **Unlabelled all-periodic theorem (lines 390–395)**: proves the exact implication stated in the
   paper (`Papers.arxiv_2210_13719.sec5_all_periodic_sensitivity_implication`) together with the
   Baire-category vacuity analysis showing that for nonempty compact metric $X$, upper
   semicontinuous $F$ with nonempty closed values, and all orbits periodic, $\varprojlim F$ is never
   sensitive via $\sigma$ (`Papers.arxiv_2210_13719.sec5_all_periodic_hypothesis_vacuous`).
4. **Definition 5.3, Theorem 5.4 & Remark (`\label{thm123}`, lines 397–424)**:
   - `SetValuedMap.IsDevaneyChaotic` (lines 397–406).
   - Sharp repaired set-valued Banks theorem under lower semicontinuity and `[Infinite X]`
     (`Papers.arxiv_2210_13719.thm123_repaired` and
     `Papers.arxiv_2210_13719.thm123_repaired_of_dynamicalSystem` on set-valued dynamical
     systems).
   - Standing-assumption-compliant counterexample on `TwoPointSpace = ({0, 1} : Set ℝ)`
     (`Papers.arxiv_2210_13719.thm123_counterexample_finite_even_with_lsc`, swapping
     $F(0) = \{1\}$ and $F(1) = \{0\}$) showing that both Theorem 5.4 and its
     accompanying Remark (lines 422–424) require `[Infinite X]`, even when $F$ is both upper and
     lower semicontinuous.
5. **Theorem 5.5 (`\label{devaney}`, lines 426–431) and final Example (lines 434–440)**:
   - Unconditional proof of Theorem 5.5 (`Papers.arxiv_2210_13719.devaney` and
     `Papers.arxiv_2210_13719.isDevaneyChaotic_of_isDevaneyChaotic_shift_unconditional`): for
     every set-valued dynamical system $(X, F)$ on a compact metric space $X$ (whether infinite or
     finite, with no lower semicontinuity needed) satisfying $F(X) = X$, Devaney chaos of
     $\varprojlim F$ via $\sigma$ implies Devaney chaos of $F$ on $X$.
   - Final Example (lines 434–440): covered by `exatran_paperMap_analysis` (the two-point map
     $F(0) = \{0, 1\}, F(1) = \{0\}$ has $\varprojlim F$ positively Devaney chaotic, while $F$
     itself is also Devaney chaotic on $\{0, 1\}$:
     `Papers.arxiv_2210_13719.isDevaneyChaotic_exatranMap`) and
     `Papers.arxiv_2210_13719.sec5_final_example_repaired` (`sawtoothPairIcc` on $[0, 1]$ is
     Devaney chaotic while $\varprojlim F$ is not positively Devaney chaotic via $\sigma$).

## Main declarations

- `Papers.arxiv_2210_13719.strongSensitivity_implies_sensitivity`: line 364 implication.
- `Papers.arxiv_2210_13719.sec5_example1_compactified_not_sensitive_at_top`,
  `Papers.arxiv_2210_13719.sec5_example1_noncompact_Ici`,
  `Papers.arxiv_2210_13719.sec5_example1_compact_Icc_repair`: Section 5, Example 1 analysis and
  compact repair.
- `Papers.arxiv_2210_13719.sec5Example2Map`,
  `Papers.arxiv_2210_13719.sec5_example2_shift_sensitive_and_map_not_sensitive`: Section 5,
  Example 2.
- `Papers.arxiv_2210_13719.sec5_all_periodic_sensitivity_implication`,
  `Papers.arxiv_2210_13719.sec5_all_periodic_hypothesis_vacuous`: unlabelled theorem
  (lines 390–395) and Baire vacuity.
- `Papers.arxiv_2210_13719.thm123_repaired`,
  `Papers.arxiv_2210_13719.thm123_repaired_of_dynamicalSystem`,
  `thm123_counterexample_finite_even_with_lsc`: Theorem 5.4 and Remark repairs and counterexample.
- `Papers.arxiv_2210_13719.isDevaneyChaotic_of_isDevaneyChaotic_shift_unconditional`,
  `Papers.arxiv_2210_13719.devaney`, `Papers.arxiv_2210_13719.isDevaneyChaotic_exatranMap`,
  `Papers.arxiv_2210_13719.sec5_final_example_repaired`: Theorem 5.5 and
  final Example.

## Source correspondence

- `bjourdoc.tex` (Section 5, lines 358–440):
  - `\label{defin5}` & line 364 note (lines 360–364): `SetValuedMap.IsSensitive`,
    `Papers.arxiv_2210_13719.strongSensitivity_implies_sensitivity`.
  - Section 5, Example 1 (lines 366–372):
    `Papers.arxiv_2210_13719.sec5_example1_compactified_not_sensitive_at_top`,
    `Papers.arxiv_2210_13719.sec5_example1_noncompact_Ici`,
    `Papers.arxiv_2210_13719.sec5_example1_compact_Icc_repair`.
  - Section 5, Example 2 (lines 374–387): `Papers.arxiv_2210_13719.sec5Example2Map`,
    `Papers.arxiv_2210_13719.sec5_example2_shift_sensitive_and_map_not_sensitive`.
  - Unlabelled theorem (lines 390–395):
    `Papers.arxiv_2210_13719.sec5_all_periodic_sensitivity_implication`,
    `Papers.arxiv_2210_13719.sec5_all_periodic_hypothesis_vacuous`.
  - Devaney chaos definition (lines 397–406): `SetValuedMap.IsDevaneyChaotic`.
  - `\label{thm123}` & Remark (lines 408–424): `Papers.arxiv_2210_13719.thm123_repaired`,
    `Papers.arxiv_2210_13719.thm123_repaired_of_dynamicalSystem`,
    `Papers.arxiv_2210_13719.thm123_counterexample_finite_even_with_lsc`.
  - `\label{devaney}` (lines 426–431): `Papers.arxiv_2210_13719.devaney`,
    `Papers.arxiv_2210_13719.isDevaneyChaotic_of_isDevaneyChaotic_shift_unconditional`.
  - Final Example (lines 434–440): `Papers.arxiv_2210_13719.isDevaneyChaotic_exatranMap`,
    `Papers.arxiv_2210_13719.exatran_paperMap_analysis`,
    `Papers.arxiv_2210_13719.sec5_final_example_repaired`.

## Formalization Notes

Three statement/example discrepancies in Section 5 of `arXiv:2210.13719v1` are documented in
`README.md#formalization-notes` with standing-assumption-compliant counterexamples and sharp
repairs:
- Section 5, Example 1 (lines 366–372): $[0, +\infty]$ is not a metric space under Euclidean
  subtraction $|y_l - x_l|$ and fails sensitivity at $+\infty$ under compactification
  (`sec5_example1_compactified_not_sensitive_at_top`), while on $[0, +\infty)$ the discounted ball
  at $(0, 0, \dots)$ is not a singleton (`sec5_example1_noncompact_Ici`); repaired on compact
  $[0, 1]$ via `sec5_example1_compact_Icc_repair`.
- Theorem 5.4 & Remark (lines 408–424): requires lower semicontinuity (as noted
  in the paper's Remark) together with `[Infinite X]`
  (`thm123_counterexample_finite_even_with_lsc`, `thm123_repaired`).
- Final Example (lines 434–440): reuses the two-point map from `\label{exatran}`, whose inverse
  limit is in fact positively Devaney chaotic (`exatran_paperMap_analysis`); repaired on $[0, 1]$ by
  `sec5_final_example_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13719

open SetValuedMap Filter Topology
open Set hiding image

/-! ### Strong sensitivity implies sensitivity (line 364) -/

/-- Line 364: strong sensitivity of a set-valued map implies sensitivity. -/
theorem strongSensitivity_implies_sensitivity {X : Type*} [PseudoMetricSpace X] {F : X → Set X}
    (hstrong : IsStronglySensitive F) : IsSensitive F :=
  hstrong.isSensitive

/-! ### Section 5, Example 1 (lines 366–372) -/

/-- On any metric space $X$ with a fixed sink $p_\infty$ satisfying $F(p_\infty) = \{p_\infty\}$
(such as $+\infty$ in any metric compactification $[0, +\infty]$ of $F(x) = \{2x, 3x\}$ where
$2(+\infty) = 3(+\infty) = +\infty$ and $\mathrm{diam}(X)$ is finite), sensitivity fails at
$p_\infty$ whenever nearby points stay trapped near $p_\infty$: specifically, on `[0, 1]` conjugated
via $x \mapsto x / (1 + x)$ ($1 \leftrightarrow +\infty$), $F_{\mathrm{comp}}(u) =
\{2u/(1+u), 3u/(1+2u)\}$ satisfies $F_{\mathrm{comp}}(1) = \{1\}$ and is **not** sensitive at
$1$. -/
theorem sec5_example1_compactified_not_sensitive_at_top :
    let f₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u ↦
      ⟨2 * u.1 / (1 + u.1), div_nonneg (by linarith [u.2.1]) (by linarith [u.2.1]),
        (div_le_iff₀ (by linarith [u.2.1])).mpr (by linarith [u.2.2])⟩
    let f₃ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u ↦
      ⟨3 * u.1 / (1 + 2 * u.1), div_nonneg (by linarith [u.2.1]) (by linarith [u.2.1]),
        (div_le_iff₀ (by linarith [u.2.1])).mpr (by linarith [u.2.2])⟩
    let Fcomp : Icc (0 : ℝ) 1 → Set (Icc (0 : ℝ) 1) := fun u ↦ {f₂ u, f₃ u}
    IsSetValuedDynamicalSystem Fcomp ∧
      Fcomp ⟨1, zero_le_one, le_rfl⟩ = {⟨1, zero_le_one, le_rfl⟩} ∧
      ¬ IsSensitive Fcomp := by
  intro f₂ f₃ Fcomp
  have hf₂_cont : Continuous f₂ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtype_val).div
      (continuous_const.add continuous_subtype_val) fun u ↦ by linarith [u.2.1]
  have hf₃_cont : Continuous f₃ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtype_val).div
      (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun u ↦ by
        linarith [u.2.1]
  have hsys : IsSetValuedDynamicalSystem Fcomp :=
    ⟨fun u ↦ ⟨f₂ u, Or.inl rfl⟩,
      fun _ ↦ ((Set.finite_singleton _).insert _).isClosed,
      upperHemicontinuous_pair hf₂_cont hf₃_cont⟩
  let topPt : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have htop : Fcomp topPt = {topPt} := by
    ext y
    simp only [Fcomp, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h2 : f₂ topPt = topPt := by ext; simp [f₂, topPt]; norm_num
    have h3 : f₃ topPt = topPt := by ext; simp [f₃, topPt]; norm_num
    rw [h2, h3, or_self]
  have hmono : ∀ u : Icc (0 : ℝ) 1, ∀ z ∈ Fcomp u, u.1 ≤ z.1 := fun u z hz ↦ by
    rcases hz with rfl | hz3
    · dsimp only [f₂]
      rw [le_div_iff₀ (by linarith [u.2.1])]
      nlinarith [u.2.1, u.2.2]
    · rw [Set.mem_singleton_iff.mp hz3]
      dsimp only [f₃]
      rw [le_div_iff₀ (by linarith [u.2.1])]
      nlinarith [u.2.1, u.2.2]
  refine ⟨hsys, htop, ?_⟩
  rintro ⟨δ, hδ, hsens⟩
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have htop_orb : IsOrbit Fcomp topPt (fun _ ↦ topPt) :=
    ⟨rfl, fun _ ↦ by rw [htop]; rfl⟩
  obtain ⟨y, hy_ball, t, ht_orb, n, _, hdist⟩ := hsens topPt ε hε _ htop_orb
  have hmono_orb : ∀ k : ℕ, y.1 ≤ (t k).1 := fun k ↦ by
    induction k with
    | zero => rw [ht_orb.1]
    | succ k ih => exact ih.trans (hmono (t k) (t (k + 1)) (ht_orb.2 k))
  have hy_close : 1 - y.1 < ε := by
    have hd : dist y topPt < ε := Metric.mem_ball.mp hy_ball
    rw [Subtype.dist_eq, Real.dist_eq] at hd
    have htop1 : topPt.1 = 1 := rfl
    rw [htop1] at hd
    linarith [(abs_lt.mp hd).1]
  have htn_dist : dist topPt (t n) ≤ δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have htop1 : topPt.1 = 1 := rfl
    rw [htop1, abs_of_nonneg (by linarith [(t n).2.2])]
    have hle1 : 1 - (t n).1 ≤ 1 - y.1 := by linarith [hmono_orb n]
    have hle2 : ε ≤ δ / 2 := min_le_left _ _
    linarith
  linarith

/-- Non-compact interpretation of Section 5, Example 1 (lines 366–372) on $[0, +\infty)$
(`Set.Ici (0 : ℝ)`): $F(x) = \{2x, 3x\}$ is sensitive on $[0, +\infty)$, while every thread
$y \in \varprojlim F$ satisfies $y_i \le y_0 / 2^i$, so $\rho(\sigma^n(0), \sigma^n(y)) \le
\frac{4}{3 \cdot 2^n} y_0$ and the discounted distance $\rho$ on $\varprojlim F$ fails sensitivity
at $(0, 0, \dots)$ (even though $\rho(0, y) < 1/3$ does **not** force $y_0 = 0$). -/
theorem sec5_example1_noncompact_Ici :
    let F : Ici (0 : ℝ) → Set (Ici (0 : ℝ)) := fun x ↦
      {(⟨2 * x.1, mul_nonneg zero_le_two x.2⟩ : Ici (0 : ℝ)),
       (⟨3 * x.1, mul_nonneg (by norm_num) x.2⟩ : Ici (0 : ℝ))}
    let zeroSeq : InverseLimit F := ⟨fun _ ↦ ⟨0, le_rfl⟩, fun _ ↦ by
      refine Or.inl ?_
      ext
      simp⟩
    IsSensitive F ∧
      (∃ y : InverseLimit F, discountedDist zeroSeq.val y.val < 1 / 3 ∧ (y 0).1 ≠ 0) ∧
      ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ y : InverseLimit F,
        discountedDist zeroSeq.val y.val < ε →
        ∀ n : ℕ, 1 ≤ n →
          discountedDist ((shift F)^[n] zeroSeq).val ((shift F)^[n] y).val ≤ δ := by
  intro F zeroSeq
  have hsens : IsSensitive F := by
    refine isSensitive_iff.mpr ⟨1, zero_lt_one, fun x ε hε s hs ↦ ?_⟩
    let y : Ici (0 : ℝ) := ⟨x.1 + ε / 2, add_nonneg x.2 (half_pos hε).le⟩
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show y.1 - x.1 = ε / 2 by dsimp [y]; ring, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    let stepMul : ℕ → ℝ := fun i ↦
      if s (i + 1) = (⟨2 * (s i).1, mul_nonneg zero_le_two (s i).2⟩ : Ici (0 : ℝ)) then 2 else 3
    have hs_rec : ∀ i : ℕ, (s (i + 1)).1 = stepMul i * (s i).1 := fun i ↦ by
      have hmem := hs.2 i
      dsimp only [F] at hmem
      rcases hmem with h2 | h3
      · dsimp only [stepMul]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        exact congrArg Subtype.val h2
      · rw [Set.mem_singleton_iff] at h3
        dsimp only [stepMul]
        split_ifs with h2
        · exact congrArg Subtype.val h2
        · exact congrArg Subtype.val h3
    let tval : ℕ → ℝ := Nat.rec y.1 fun i prev ↦ stepMul i * prev
    have ht_nonneg : ∀ i : ℕ, 0 ≤ tval i := fun i ↦ by
      induction i with
      | zero => exact y.2
      | succ i ih =>
        change 0 ≤ stepMul i * tval i
        have hpos : (0 : ℝ) ≤ stepMul i := by dsimp [stepMul]; split_ifs <;> norm_num
        exact mul_nonneg hpos ih
    let t : ℕ → Ici (0 : ℝ) := fun i ↦ ⟨tval i, ht_nonneg i⟩
    have ht_orb : IsOrbit F y t := by
      refine ⟨rfl, fun i ↦ ?_⟩
      dsimp only [F, t, tval, stepMul]
      split_ifs
      · left; ext; rfl
      · right; ext; rfl
    have hdiff_ge : ∀ k : ℕ, (2 : ℝ) ^ k * (ε / 2) ≤ (t k).1 - (s k).1 := fun k ↦ by
      induction k with
      | zero =>
        have hs0 : (s 0).1 = x.1 := congrArg Subtype.val hs.1
        change (2 : ℝ) ^ 0 * (ε / 2) ≤ y.1 - (s 0).1
        rw [hs0]
        dsimp [y]
        linarith
      | succ k ih =>
        have hts : (t (k + 1)).1 - (s (k + 1)).1 = stepMul k * ((t k).1 - (s k).1) := by
          change stepMul k * (t k).1 - (s (k + 1)).1 = _
          rw [hs_rec k]
          ring
        have h2le : (2 : ℝ) ≤ stepMul k := by dsimp [stepMul]; split_ifs <;> norm_num
        have hdiff_nn : 0 ≤ (t k).1 - (s k).1 :=
          le_trans (by positivity) ih
        calc
          (2 : ℝ) ^ (k + 1) * (ε / 2) = 2 * ((2 : ℝ) ^ k * (ε / 2)) := by rw [pow_succ']; ring
          _ ≤ 2 * ((t k).1 - (s k).1) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ stepMul k * ((t k).1 - (s k).1) := mul_le_mul_of_nonneg_right h2le hdiff_nn
          _ = (t (k + 1)).1 - (s (k + 1)).1 := hts.symm
    obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (4 / ε) (by norm_num : (1 : ℝ) < 2)
    let n : ℕ := max N₀ 1
    have hn1 : 1 ≤ n := le_max_right N₀ 1
    refine ⟨y, hy_ball, t, ht_orb, n, hn1, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have hge := hdiff_ge n
    have hpow : 4 / ε < (2 : ℝ) ^ n :=
      hN₀.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left N₀ 1))
    have hmul := mul_lt_mul_of_pos_right hpow (half_pos hε)
    have h4 : (4 / ε) * (ε / 2) = 2 := by field_simp [hε.ne']; ring
    rw [h4] at hmul
    have habs : (t n).1 - (s n).1 ≤ |(s n).1 - (t n).1| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have hy_bound : ∀ y : InverseLimit F, ∀ i : ℕ, (y i).1 ≤ (y 0).1 / (2 : ℝ) ^ i := fun y i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      have hcoh := y.coherent i
      have hstep : 2 * (y (i + 1)).1 ≤ (y i).1 := by
        rcases hcoh with h2 | h3
        · have hv : (y i).1 = 2 * (y (i + 1)).1 := congrArg Subtype.val h2
          linarith
        · have hv : (y i).1 = 3 * (y (i + 1)).1 :=
            congrArg Subtype.val (Set.mem_singleton_iff.mp h3)
          have hnn : (0 : ℝ) ≤ (y (i + 1)).1 := (y (i + 1)).2
          linarith
      calc
        (y (i + 1)).1 ≤ (y i).1 / 2 := by linarith
        _ ≤ ((y 0).1 / (2 : ℝ) ^ i) / 2 := div_le_div_of_nonneg_right ih zero_le_two
        _ = (y 0).1 / (2 : ℝ) ^ (i + 1) := by rw [div_div, pow_succ]
  have htsum_bound : ∀ y : InverseLimit F, ∀ n : ℕ,
      discountedDist ((shift F)^[n] zeroSeq).val ((shift F)^[n] y).val ≤
        (4 / 3) * ((y 0).1 / (2 : ℝ) ^ n) := fun y n ↦ by
    have hdom : ∀ i : ℕ,
        dist (((shift F)^[n] zeroSeq) i) (((shift F)^[n] y) i) / (2 : ℝ) ^ i ≤
          ((y 0).1 / (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ i := fun i ↦ by
      rw [shift_iterate_apply, shift_iterate_apply, Subtype.dist_eq, Real.dist_eq]
      have hz0 : (zeroSeq (i + n)).1 = 0 := rfl
      rw [hz0, zero_sub, abs_neg, abs_of_nonneg (y (i + n)).2]
      have hbi := hy_bound y (i + n)
      calc
        (y (i + n)).1 / (2 : ℝ) ^ i ≤ ((y 0).1 / (2 : ℝ) ^ (i + n)) / (2 : ℝ) ^ i := by
          gcongr
        _ = ((y 0).1 / (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ i := by
          rw [pow_add, div_div, one_div_pow]
          have h4 : (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i := by
            rw [← mul_pow]
            norm_num
          rw [h4]
          ring
    have hsum_rhs : Summable fun i : ℕ ↦ ((y 0).1 / (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ i :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hsum_lhs : Summable fun i : ℕ ↦
        dist (((shift F)^[n] zeroSeq) i) (((shift F)^[n] y) i) / (2 : ℝ) ^ i :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom hsum_rhs
    calc
      discountedDist ((shift F)^[n] zeroSeq).val ((shift F)^[n] y).val
          ≤ ∑' i : ℕ, ((y 0).1 / (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ i :=
            hsum_lhs.tsum_le_tsum hdom hsum_rhs
      _ = ((y 0).1 / (2 : ℝ) ^ n) * (∑' i : ℕ, (1 / 4 : ℝ) ^ i) := tsum_mul_left
      _ = (4 / 3) * ((y 0).1 / (2 : ℝ) ^ n) := by
            rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
            ring
  have hnon_zero_near : ∃ y : InverseLimit F,
      discountedDist zeroSeq.val y.val < 1 / 3 ∧ (y 0).1 ≠ 0 := by
    let y : InverseLimit F :=
      ⟨fun i ↦ ⟨(1 / 5 : ℝ) / (2 : ℝ) ^ i, div_nonneg (by norm_num) (by positivity)⟩, fun i ↦ by
        refine Or.inl ?_
        ext
        change (1 / 5 : ℝ) / (2 : ℝ) ^ i = 2 * ((1 / 5 : ℝ) / (2 : ℝ) ^ (i + 1))
        rw [pow_succ']
        ring⟩
    refine ⟨y, ?_, by change (1 / 5 : ℝ) / (2 : ℝ) ^ 0 ≠ 0; norm_num⟩
    have hle := htsum_bound y 0
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at hle
    have hy0 : (y 0).1 = 1 / 5 := by change (1 / 5 : ℝ) / (2 : ℝ) ^ 0 = 1 / 5; norm_num
    rw [hy0] at hle
    linarith
  refine ⟨hsens, hnon_zero_near, fun δ hδ ↦ ⟨δ, hδ, fun y hy n hn ↦ ?_⟩⟩
  have hsum_y : Summable fun i : ℕ ↦ dist (zeroSeq i) (y i) / (2 : ℝ) ^ i := by
    have hdom0 : ∀ i : ℕ, dist (zeroSeq i) (y i) / (2 : ℝ) ^ i ≤ (y 0).1 * (1 / 4 : ℝ) ^ i := by
      intro i
      rw [Subtype.dist_eq, Real.dist_eq, show (zeroSeq i).1 = 0 from rfl, zero_sub, abs_neg,
        abs_of_nonneg (y i).2]
      calc
        (y i).1 / (2 : ℝ) ^ i ≤ ((y 0).1 / (2 : ℝ) ^ i) / (2 : ℝ) ^ i := by
          gcongr; exact hy_bound y i
        _ = (y 0).1 * (1 / 4 : ℝ) ^ i := by
          rw [div_div, one_div_pow, show (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i by
            rw [← mul_pow]; norm_num]
          ring
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom0
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)
  have hy0_le : (y 0).1 ≤ discountedDist zeroSeq.val y.val := by
    have hle0 := hsum_y.le_tsum 0 fun _ _ ↦ by positivity
    rw [discountedDist_def]
    have h0 : dist (zeroSeq 0) (y 0) / (2 : ℝ) ^ 0 = (y 0).1 := by
      rw [pow_zero, div_one, Subtype.dist_eq, Real.dist_eq, show (zeroSeq 0).1 = 0 from rfl,
        zero_sub, abs_neg, abs_of_nonneg (y 0).2]
    linarith
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide) hn : 2 ^ 1 ≤ 2 ^ n)
  have h1 := htsum_bound y n
  have h2 : (y 0).1 / (2 : ℝ) ^ n ≤ (y 0).1 / 2 :=
    div_le_div_of_nonneg_left (y 0).2 (by norm_num) hpow_ge2
  linarith

/-- **Compact-metric repair of Section 5, Example 1** on `Set.Icc (0 : ℝ) 1`: the map
$G = F_{\text{exa3}}^{-1}$ (`inv tentZeroMap`, where $G(0) = [0, 1]$ and $G(x) = \{x/2, 1 - x/2\}$
for $0 < x \le 1$) satisfies all standing assumptions (`IsSetValuedDynamicalSystem G`) and is
sensitive on `[0, 1]`, while $\varprojlim G$ is **not** sensitive via $\sigma$. -/
theorem sec5_example1_compact_Icc_repair :
    let G := inv tentZeroMap
    IsSetValuedDynamicalSystem G ∧
      IsSensitive G ∧
      ¬ Dynamics.IsSensitive (shift G) := by
  intro G
  obtain ⟨hsys_G, _, _, _⟩ := exa3_part2_inv_formula_and_not_stronglySensitive
  refine ⟨hsys_G, ?_, exa3_part3_not_isSensitive_shift_inv⟩
  refine ⟨1 / 8, by norm_num, fun x ε hε s hs ↦ ?_⟩
  let r : ℝ := min (ε / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  let y : Icc (0 : ℝ) 1 :=
    if hx0 : x.1 = 0 then ⟨r, hr_pos.le, (min_le_right _ _).trans (by norm_num)⟩
    else ⟨x.1, x.2⟩
  have hy_ball : y ∈ Metric.ball x ε := by
    dsimp only [y]
    split_ifs with hx0
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx0, sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact Metric.mem_ball_self hε
  have hy_pos : 0 < y.1 := by
    dsimp only [y]
    split_ifs with hx0
    · exact hr_pos
    · exact lt_of_le_of_ne x.2.1 (Ne.symm hx0)
  have hleft : ∀ z : Icc (0 : ℝ) 1,
      ⟨z.1 / 2, by linarith [z.2.1], by linarith [z.2.2]⟩ ∈ G z := by
    intro z
    rw [mem_inv_iff]
    refine Or.inl ?_
    ext
    simp only [Dynamics.coe_tentMapIcc]
    rw [Dynamics.tentMap_of_le_half (by linarith [z.2.2])]
    ring
  have hright : ∀ z : Icc (0 : ℝ) 1,
      ⟨1 - z.1 / 2, by linarith [z.2.2], by linarith [z.2.1]⟩ ∈ G z := by
    intro z
    rw [mem_inv_iff]
    refine Or.inl ?_
    ext
    simp only [Dynamics.coe_tentMapIcc]
    rw [Dynamics.tentMap_of_half_le (by linarith [z.2.2])]
    ring
  -- Step 1 from y goes to y₁ = ⟨y.1 / 2, ...⟩ ∈ (0, 1/2].
  -- Step 2 from y₁ branches to b₁ = ⟨y.1 / 4, ...⟩ ≤ 1/4 and b₂ = ⟨1 - y.1 / 4, ...⟩ ≥ 3/4!
  -- Distance between b₁ and b₂ is (1 - y.1 / 2) ≥ 1/2 > 2 * (1/8)!
  let y₁ : Icc (0 : ℝ) 1 := ⟨y.1 / 2, by linarith [y.2.1], by linarith [y.2.2]⟩
  let b₁ : Icc (0 : ℝ) 1 := ⟨y₁.1 / 2, by linarith [y₁.2.1], by linarith [y₁.2.2]⟩
  let b₂ : Icc (0 : ℝ) 1 := ⟨1 - y₁.1 / 2, by linarith [y₁.2.2], by linarith [y₁.2.1]⟩
  let mkOrb : Icc (0 : ℝ) 1 → (ℕ → Icc (0 : ℝ) 1) := fun b ↦
    Nat.rec y fun i prev ↦ if i = 0 then y₁ else if i = 1 then b else ⟨prev.1 / 2,
      by linarith [prev.2.1], by linarith [prev.2.2]⟩
  have hmkOrb : ∀ b ∈ G y₁, IsOrbit G y (mkOrb b) ∧ mkOrb b 2 = b := fun b hb ↦ by
    refine ⟨⟨rfl, fun i ↦ ?_⟩, rfl⟩
    rcases i with _ | _ | i
    · exact hleft y
    · exact hb
    · exact hleft (mkOrb b (i + 2))
  have hb₁_mem : b₁ ∈ G y₁ := hleft y₁
  have hb₂_mem : b₂ ∈ G y₁ := hright y₁
  have hgap : (1 / 2 : ℝ) ≤ dist b₁ b₂ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hdiff : b₂.1 - b₁.1 = 1 - y.1 / 2 := by dsimp [b₁, b₂, y₁]; ring
    rw [abs_sub_comm, hdiff, abs_of_nonneg (by linarith [y.2.2])]
    linarith [y.2.2]
  have htri : dist b₁ b₂ ≤ dist (s 2) b₁ + dist (s 2) b₂ := by
    rw [dist_comm (s 2) b₁]
    exact dist_triangle b₁ (s 2) b₂
  by_cases h1 : (1 / 8 : ℝ) < dist (s 2) b₁
  · exact ⟨y, hy_ball, mkOrb b₁, (hmkOrb b₁ hb₁_mem).1, 2, by decide,
      by rwa [(hmkOrb b₁ hb₁_mem).2]⟩
  · have h2 : (1 / 8 : ℝ) < dist (s 2) b₂ := by linarith
    exact ⟨y, hy_ball, mkOrb b₂, (hmkOrb b₂ hb₂_mem).1, 2, by decide,
      by rwa [(hmkOrb b₂ hb₂_mem).2]⟩

/-! ### Section 5, Example 2 (lines 374–387) -/

/-- Unit element `⟨1, ...⟩` of `Set.Icc (0 : ℝ) 1`. -/
def unitOne : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

/-- Midpoint `⟨1 / 2, ...⟩` of `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitHalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] lemma coe_unitOne : (unitOne : ℝ) = 1 := rfl
@[simp] lemma coe_unitHalf : (unitHalf : ℝ) = 1 / 2 := rfl

/-- The piecewise set-valued map $F : [0, 1] \to 2^{[0, 1]}$ from Section 5, Example 2
(lines 374–382): $F(x) = \{x\}$ on $[0, 1/2)$, $[0, 1]$ at $x = 1/2$, $\{0, x, 1\}$ on
$(1/2, 1)$, and $[0, 1]$ at $x = 1$. -/
noncomputable def sec5Example2Map (x : Icc (0 : ℝ) 1) : Set (Icc (0 : ℝ) 1) :=
  if x.1 < 1 / 2 then {x}
  else if x = unitHalf ∨ x = unitOne then Set.univ
  else {unitZero, x, unitOne}

/-- **Section 5, Example 2 (lines 374–387)**: `sec5Example2Map` satisfies all standing assumptions
(`IsSetValuedDynamicalSystem`), every inverse fiber $F^{-1}(x)$ is non-singleton (in fact contains
both $1/2$ and $1$ at distance $1/2$), $\varprojlim F$ is sensitive via $\sigma$, and $F$ itself is
not sensitive on `[0, 1]`. -/
theorem sec5_example2_shift_sensitive_and_map_not_sensitive :
    IsSetValuedDynamicalSystem sec5Example2Map ∧
      (∀ x : Icc (0 : ℝ) 1, (inv sec5Example2Map x).Nontrivial) ∧
      Dynamics.IsSensitive (shift sec5Example2Map) ∧
      ¬ IsSensitive sec5Example2Map := by
  have hne : ∀ x : Icc (0 : ℝ) 1, (sec5Example2Map x).Nonempty := fun x ↦ by
    dsimp only [sec5Example2Map]
    split_ifs
    · exact ⟨x, rfl⟩
    · exact ⟨x, Set.mem_univ x⟩
    · exact ⟨unitZero, Or.inl rfl⟩
  have hcl : ∀ x : Icc (0 : ℝ) 1, IsClosed (sec5Example2Map x) := fun x ↦ by
    dsimp only [sec5Example2Map]
    split_ifs
    · exact isClosed_singleton
    · exact isClosed_univ
    · exact (((Set.finite_singleton unitOne).insert x).insert unitZero).isClosed
  have husc : UpperHemicontinuous sec5Example2Map := by
    rw [upperHemicontinuous_iff_forall_isOpen]
    intro x V hVo hFV
    by_cases hx_lt : x.1 < 1 / 2
    · have hxx : x ∈ V := by
        apply hFV
        dsimp only [sec5Example2Map]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_lt h)]
        rfl
      have hopen_lt : IsOpen { t : Icc (0 : ℝ) 1 | t.1 < 1 / 2 } :=
        isOpen_Iio.preimage continuous_subtype_val
      filter_upwards [hVo.mem_nhds hxx, hopen_lt.mem_nhds hx_lt] with t htV ht_lt
      simp only [sec5Example2Map, ite_eq_left_iff.mpr (fun h ↦ absurd ht_lt h)]
      exact Set.singleton_subset_iff.mpr htV
    · by_cases hx_spec : x = unitHalf ∨ x = unitOne
      · have hVu : V = Set.univ := by
          refine Set.Subset.antisymm (Set.subset_univ _) ?_
          have heq : sec5Example2Map x = Set.univ := by
            dsimp only [sec5Example2Map]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_lt),
              ite_eq_left_iff.mpr (fun h ↦ absurd hx_spec h)]
          rwa [← heq]
        subst hVu
        exact Eventually.of_forall fun _ _ _ ↦ Set.mem_univ _
      · have hx_ge : 1 / 2 ≤ x.1 := not_lt.mp hx_lt
        push Not at hx_spec
        have hx_gt : 1 / 2 < x.1 := lt_of_le_of_ne hx_ge fun h ↦ hx_spec.1 (by ext; exact h.symm)
        have hx_lt1 : x.1 < 1 := lt_of_le_of_ne x.2.2 fun h ↦ hx_spec.2 (by ext; exact h)
        have hsub3 : ({unitZero, x, unitOne} : Set (Icc (0 : ℝ) 1)) ⊆ V := by
          have heq : sec5Example2Map x = {unitZero, x, unitOne} := by
            dsimp only [sec5Example2Map]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_lt),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr hx_spec))]
          rwa [← heq]
        have h0V : unitZero ∈ V := hsub3 (Or.inl rfl)
        have hxV : x ∈ V := hsub3 (Or.inr (Or.inl rfl))
        have h1V : unitOne ∈ V := hsub3 (Or.inr (Or.inr rfl))
        have hIoo : IsOpen { t : Icc (0 : ℝ) 1 | 1 / 2 < t.1 ∧ t.1 < 1 } :=
          isOpen_Ioo.preimage continuous_subtype_val
        filter_upwards [hVo.mem_nhds hxV, hIoo.mem_nhds ⟨hx_gt, hx_lt1⟩] with t htV ⟨ht_gt, ht_lt1⟩
        have ht_not_lt : ¬ (t.1 < 1 / 2) := not_lt_of_ge ht_gt.le
        have ht_not_spec : ¬ (t = unitHalf ∨ t = unitOne) := by
          rintro (rfl | rfl)
          · norm_num at ht_gt
          · norm_num at ht_lt1
        simp only [sec5Example2Map, ite_eq_right_iff.mpr (fun h ↦ absurd h ht_not_lt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ht_not_spec)]
        rintro y (rfl | rfl | hy1)
        · exact h0V
        · exact htV
        · rw [Set.mem_singleton_iff.mp hy1]
          exact h1V
  have hsys : IsSetValuedDynamicalSystem sec5Example2Map := ⟨hne, hcl, husc⟩
  have hhalf_univ : sec5Example2Map unitHalf = Set.univ := by
    have hnlt : ¬ (unitHalf.1 < 1 / 2) := by norm_num
    dsimp only [sec5Example2Map]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
  have hone_univ : sec5Example2Map unitOne = Set.univ := by
    have hnlt : ¬ (unitOne.1 < 1 / 2) := by norm_num
    dsimp only [sec5Example2Map]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h)]
  have hinv_nt : ∀ x : Icc (0 : ℝ) 1, (inv sec5Example2Map x).Nontrivial := fun x ↦
    ⟨unitHalf, by rw [mem_inv_iff, hhalf_univ]; trivial,
      unitOne, by rw [mem_inv_iff, hone_univ]; trivial,
      fun h ↦ by
        have hv : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
        norm_num at hv⟩
  have hshift_sens : Dynamics.IsSensitive (shift sec5Example2Map) := by
    refine ⟨1 / 8, by norm_num, fun x ε hε ↦ ?_⟩
    obtain ⟨N, hN_gt⟩ := pow_unbounded_of_one_lt (4 / ε) (by norm_num : (1 : ℝ) < 2)
    let k : ℕ := max N 1
    have hpow_gt : 4 / ε < (2 : ℝ) ^ k :=
      hN_gt.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left N 1))
    let choicePt : Icc (0 : ℝ) 1 :=
      if dist (x k) unitHalf ≤ 1 / 5 then unitOne else unitHalf
    have hchoice_univ : sec5Example2Map choicePt = Set.univ := by
      dsimp only [choicePt]
      split_ifs
      · exact hone_univ
      · exact hhalf_univ
    have hchoice_dist : (1 / 8 : ℝ) < dist (x k) choicePt := by
      dsimp only [choicePt]
      split_ifs with hclose
      · have htri : dist unitHalf unitOne ≤ dist unitHalf (x k) + dist (x k) unitOne :=
          dist_triangle _ _ _
        have hd_half_one : dist unitHalf unitOne = 1 / 2 := by
          rw [Subtype.dist_eq, Real.dist_eq]
          norm_num
        rw [dist_comm unitHalf (x k)] at htri
        linarith
      · push Not at hclose
        linarith
    let yseq : ℕ → Icc (0 : ℝ) 1 := fun i ↦ if i < k then x i else choicePt
    have hycoh : ∀ i : ℕ, yseq i ∈ sec5Example2Map (yseq (i + 1)) := fun i ↦ by
      by_cases hi1 : i + 1 < k
      · have hi : i < k := Nat.lt_of_succ_lt hi1
        dsimp only [yseq]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h)]
        exact x.coherent i
      · dsimp only [yseq]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1), hchoice_univ]
        exact Set.mem_univ _
    let y : InverseLimit sec5Example2Map := ⟨yseq, hycoh⟩
    have hy_ball : dist y x < ε := by
      rw [dist_comm, inverseLimit_dist_def]
      have hsplit := (summable_discountedDist x.val y.val).sum_add_tsum_nat_add k
      have hhead0 : (∑ i ∈ Finset.range k, dist (x i) (y i) / (2 : ℝ) ^ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hyi : y i = x i := by
          change yseq i = x i
          dsimp only [yseq]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hik h
        simp [hyi]
      rw [← hsplit, hhead0, zero_add]
      have hdom : ∀ i : ℕ, dist (x (i + k)) (y (i + k)) / (2 : ℝ) ^ (i + k) ≤
          (1 / (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ i := fun i ↦ by
        have hd_le1 : dist (x (i + k)) (y (i + k)) ≤ 1 := by
          rw [Subtype.dist_eq, Real.dist_eq]
          exact abs_le.mpr ⟨by linarith [(x (i + k)).2.1, (y (i + k)).2.2],
            by linarith [(x (i + k)).2.2, (y (i + k)).2.1]⟩
        rw [pow_add, mul_comm ((2 : ℝ) ^ i), ← div_div, div_eq_mul_one_div, one_div_pow]
        gcongr
      have hsum_tail : Summable fun i : ℕ ↦
          dist (x (i + k)) (y (i + k)) / (2 : ℝ) ^ (i + k) :=
        (summable_discountedDist x.val y.val).comp_injective (add_left_injective k)
      have hsum_rhs : Summable fun i : ℕ ↦ (1 / (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ i :=
        summable_geometric_two.mul_left _
      have htsum_le : (∑' i : ℕ, dist (x (i + k)) (y (i + k)) / (2 : ℝ) ^ (i + k)) ≤
          2 / (2 : ℝ) ^ k := by
        calc
          (∑' i : ℕ, dist (x (i + k)) (y (i + k)) / (2 : ℝ) ^ (i + k))
              ≤ ∑' i : ℕ, (1 / (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ i :=
                hsum_tail.tsum_le_tsum hdom hsum_rhs
          _ = (1 / (2 : ℝ) ^ k) * 2 := by rw [tsum_mul_left, tsum_geometric_two]
          _ = 2 / (2 : ℝ) ^ k := by ring
      have h2_lt : 2 / (2 : ℝ) ^ k < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_right hpow_gt hε
        rw [div_mul_cancel₀ 4 hε.ne'] at hmul
        linarith
      exact htsum_le.trans_lt h2_lt
    refine ⟨y, hy_ball, k, ?_⟩
    have hcoord := dist_proj_le_mul_pow ((shift sec5Example2Map)^[k] x)
      ((shift sec5Example2Map)^[k] y) 0
    simp only [pow_zero, one_mul, shift_iterate_apply, zero_add] at hcoord
    have hyk : y k = choicePt := by
      change yseq k = choicePt
      dsimp only [yseq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl k)
    rw [hyk] at hcoord
    exact hchoice_dist.trans_le hcoord
  have hnot_sens : ¬ IsSensitive sec5Example2Map := by
    rintro ⟨δ, hδ, hsens⟩
    let ε : ℝ := min (1 / 4) (δ / 2)
    have hε : 0 < ε := lt_min (by norm_num) (half_pos hδ)
    have hz_orb : IsOrbit sec5Example2Map unitZero (fun _ ↦ unitZero) :=
      ⟨rfl, fun _ ↦ by
        have hlt0 : unitZero.1 < 1 / 2 := by norm_num
        dsimp only [sec5Example2Map]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt0 h)]
        rfl⟩
    obtain ⟨y, hy_ball, t, ht_orb, n, _, hdist⟩ := hsens unitZero ε hε _ hz_orb
    have hy_lt_quarter : y.1 < 1 / 4 := by
      have hd : dist y unitZero < ε := Metric.mem_ball.mp hy_ball
      rw [Subtype.dist_eq, Real.dist_eq, coe_unitZero, sub_zero, abs_of_nonneg y.2.1] at hd
      exact hd.trans_le (min_le_left _ _)
    have ht_const : ∀ k : ℕ, t k = y := fun k ↦ by
      induction k with
      | zero => exact ht_orb.1
      | succ k ih =>
        have hmem := ht_orb.2 k
        rw [ih] at hmem
        have hlt_half : y.1 < 1 / 2 := by linarith
        simp only [sec5Example2Map, ite_eq_left_iff.mpr (fun h ↦ absurd hlt_half h),
          Set.mem_singleton_iff] at hmem
        exact hmem
    rw [ht_const n, dist_comm] at hdist
    have hd_lt : dist y unitZero < δ :=
      (Metric.mem_ball.mp hy_ball).trans_le ((min_le_right _ _).trans (half_le_self hδ.le))
    linarith
  exact ⟨hsys, hinv_nt, hshift_sens, hnot_sens⟩

/-! ### Unlabelled all-periodic theorem (lines 390–395) -/

/-- **Unlabelled theorem of Section 5 (lines 390–392)**: for any set-valued dynamical system
$(X, F)$ on a compact metric space $X$, if every orbit of every point is a periodic orbit and
$\varprojlim F$ is sensitive via $\sigma$, then $F$ is sensitive. -/
theorem sec5_all_periodic_sensitivity_implication {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hF : IsSetValuedDynamicalSystem F)
    (hper : ∀ (x : X) (s : ℕ → X), IsOrbit F x s → IsPeriodicOrbit F s)
    (hshift : Dynamics.IsSensitive (shift F)) :
    IsSensitive F := by
  rcases isEmpty_or_nonempty X with hempty | hne
  · exact ⟨1, zero_lt_one, fun x ↦ IsEmpty.elim hempty x⟩
  · exfalso
    exact not_isSensitive_shift_of_forall_isOrbit_isPeriodicOrbit hF.nonempty_apply
      hF.upperSemicontinuous hF.isClosed_apply hper hshift

/-- **Vacuity analysis of the Section 5 all-periodic theorem**: on any nonempty compact metric
space $X$, if $(X, F)$ is a set-valued dynamical system whose forward orbits are all periodic, then
every fiber $F(x)$ is a singleton and $\varprojlim F$ is **never** sensitive via $\sigma$. -/
theorem sec5_all_periodic_hypothesis_vacuous {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {F : X → Set X} (hF : IsSetValuedDynamicalSystem F)
    (hper : ∀ (x : X) (s : ℕ → X), IsOrbit F x s → IsPeriodicOrbit F s) :
    (∀ x : X, (F x).Subsingleton) ∧ ¬ Dynamics.IsSensitive (shift F) :=
  ⟨subsingleton_of_forall_isOrbit_isPeriodicOrbit hF.nonempty_apply hper,
    not_isSensitive_shift_of_forall_isOrbit_isPeriodicOrbit hF.nonempty_apply
      hF.upperSemicontinuous hF.isClosed_apply hper⟩

/-! ### Theorem 5.4, Remark, and Theorem 5.5 -/

/-- Repaired set-valued Banks theorem (`\label{thm123}`, lines 408–424): on an infinite metric
space `X`, if `F : X → Set X` has nonempty values, is lower hemicontinuous, is transitive, and
satisfies $\overline{P(F)} = X$, then `F` is sensitive. -/
theorem thm123_repaired {X : Type*} [MetricSpace X] [Infinite X] {F : X → Set X}
    (hF_ne : ∀ x : X, (F x).Nonempty)
    (hF_lsc : LowerHemicontinuous F)
    (htr : IsTransitive F)
    (hdense : closure (periodicPts F) = Set.univ) :
    IsSensitive F :=
  isSensitive_of_lowerHemicontinuous hF_ne hF_lsc htr (dense_iff_closure_eq.mpr hdense)

/-- Repaired set-valued Banks theorem specialized to set-valued dynamical systems (`\label{thm123}`,
lines 408–424): on an infinite metric space `X`, any set-valued dynamical system `F` that is lower
hemicontinuous, transitive, and satisfies $\overline{P(F)} = X$ is sensitive (and hence Devaney
chaotic). -/
theorem thm123_repaired_of_dynamicalSystem {X : Type*} [MetricSpace X] [Infinite X] {F : X → Set X}
    (hF : IsSetValuedDynamicalSystem F)
    (hF_lsc : LowerHemicontinuous F)
    (htr : IsTransitive F)
    (hdense : closure (periodicPts F) = Set.univ) :
    IsSensitive F ∧ IsDevaneyChaotic F := by
  have hsens : IsSensitive F := thm123_repaired hF.nonempty_apply hF_lsc htr hdense
  exact ⟨hsens, htr, dense_iff_closure_eq.mpr hdense, hsens⟩

/-- Counterexample on the compact metric space `TwoPointSpace = ({0, 1} : Set ℝ)` of diameter `1`
showing that both `\label{thm123}` and its accompanying Remark (lines 408–424 of
`arXiv:2210.13719v1`) require `[Infinite X]`: the swap $F(0) = \{1\}$, $F(1) = \{0\}$
(`fun x ↦ {Dynamics.twoPointSwap x}`) satisfies `IsSetValuedDynamicalSystem F`, is lower
hemicontinuous everywhere, is transitive, and satisfies $\overline{P(F)} = X$, yet is neither
sensitive nor Devaney chaotic. -/
theorem thm123_counterexample_finite_even_with_lsc :
    let F : TwoPointSpace → Set TwoPointSpace := fun x ↦ {Dynamics.twoPointSwap x}
    IsSetValuedDynamicalSystem F ∧
      LowerHemicontinuous F ∧
      IsTransitive F ∧
      closure (periodicPts F) = Set.univ ∧
      ¬ IsSensitive F ∧
      ¬ IsDevaneyChaotic F := by
  intro F
  obtain ⟨husc, hlsc, htr, hdense, hnot_sens, _⟩ := exists_twoPoint_not_isSensitive
  have hsys : IsSetValuedDynamicalSystem F :=
    ⟨fun x ↦ ⟨Dynamics.twoPointSwap x, rfl⟩, fun _ ↦ isClosed_singleton, husc⟩
  exact ⟨hsys, hlsc, htr, hdense.closure_eq, hnot_sens, fun hdev ↦ hnot_sens hdev.2.2⟩

/-! ### Unconditional proof of Theorem 5.5 (`\label{devaney}`, lines 426–431) -/

private lemma isSensitive_shift_disjoint_case {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hF_ne : ∀ x : X, (F x).Nonempty)
    (hsurj : image F Set.univ = Set.univ)
    (hchaos : Dynamics.IsPositivelyDevaneyChaotic (shift F))
    {q₁ q₂ : InverseLimit F} {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hq₁ : Function.IsPeriodicPt (shift F) m₁ q₁)
    (hm₂ : 1 ≤ m₂) (hq₂ : Function.IsPeriodicPt (shift F) m₂ q₂)
    (hdisj : ∀ i j : ℕ, q₁ i ≠ q₂ j) :
    IsSensitive F := by
  let S : Finset (ℕ × ℕ) := Finset.range m₁ ×ˢ Finset.range m₂
  have hSne : S.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hm₁, Finset.mem_range.mpr hm₂⟩⟩
  obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ :=
    S.exists_min_image (fun p : ℕ × ℕ ↦ dist (q₁ p.1) (q₂ p.2)) hSne
  let δ₀ : ℝ := dist (q₁ i₀) (q₂ j₀)
  have hδ₀ : 0 < δ₀ := dist_pos.mpr (hdisj i₀ j₀)
  have hper₁ : ∀ i : ℕ, q₁ (i % m₁) = q₁ i := fun i ↦ by
    have hmul : (shift F)^[(i / m₁) * m₁] q₁ = q₁ := (hq₁.const_mul (i / m₁)).eq
    have hcoord := congrArg (fun w : InverseLimit F ↦ w (i % m₁)) hmul
    rw [shift_iterate_apply, Nat.mul_comm, Nat.mod_add_div] at hcoord
    exact hcoord.symm
  have hper₂ : ∀ j : ℕ, q₂ (j % m₂) = q₂ j := fun j ↦ by
    have hmul : (shift F)^[(j / m₂) * m₂] q₂ = q₂ := (hq₂.const_mul (j / m₂)).eq
    have hcoord := congrArg (fun w : InverseLimit F ↦ w (j % m₂)) hmul
    rw [shift_iterate_apply, Nat.mul_comm, Nat.mod_add_div] at hcoord
    exact hcoord.symm
  have hδ₀_le : ∀ i j : ℕ, δ₀ ≤ dist (q₁ i) (q₂ j) := fun i j ↦ by
    rw [← hper₁ i, ← hper₂ j]
    exact hmin (i % m₁, j % m₂) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt i hm₁), Finset.mem_range.mpr (Nat.mod_lt j hm₂)⟩)
  let δ : ℝ := δ₀ / 8
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x ε hε s _ ↦ ?_⟩
  have hfar : (∀ i : ℕ, 4 * δ ≤ dist x (q₁ i)) ∨ (∀ j : ℕ, 4 * δ ≤ dist x (q₂ j)) := by
    by_cases h1 : ∀ i : ℕ, 4 * δ ≤ dist x (q₁ i)
    · exact Or.inl h1
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      refine Or.inr fun j ↦ ?_
      have htri : δ₀ ≤ dist (q₁ i) x + dist x (q₂ j) :=
        (hδ₀_le i j).trans (dist_triangle (q₁ i) x (q₂ j))
      rw [dist_comm (q₁ i) x] at htri
      linarith [show δ₀ = 8 * δ by dsimp [δ]; ring]
  have hchoose : ∀ q : InverseLimit F, (∀ i : ℕ, 4 * δ ≤ dist x (q i)) →
      ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧
        ∃ n : ℕ, 1 ≤ n ∧ δ < dist (s n) (t n) := fun q hq_far ↦ by
    let ε' : ℝ := min ε δ
    have hε' : 0 < ε' := lt_min hε hδ
    obtain ⟨px, hpx0⟩ := exists_mem_inverseLimit_proj_zero hsurj x
    let V_x : Set (InverseLimit F) :=
      InverseLimit.proj (F := F) 0 ⁻¹' Metric.ball (α := X) x ε'
    have hVx_open : IsOpen V_x := Metric.isOpen_ball.preimage (InverseLimit.continuous_proj F 0)
    have hVx_ne : V_x.Nonempty := ⟨px, by
      change px 0 ∈ Metric.ball x ε'
      rw [hpx0]
      exact Metric.mem_ball_self hε'⟩
    obtain ⟨p_th, hp_Vx, hp_per⟩ :=
      hchaos.dense_periodicPts.inter_open_nonempty V_x hVx_open hVx_ne
    obtain ⟨n, hn_pos, hp_fix⟩ := Function.mem_periodicPts.mp hp_per
    let p_orb : ℕ → X := fun k ↦ p_th ((n - k % n) % n)
    have hp_th_per : ∀ i : ℕ, p_th (i + n) = p_th i := fun i ↦ by
      have h := congrArg (fun w : InverseLimit F ↦ w i) hp_fix.eq
      simpa [shift_iterate_apply] using h
    have hp_orb_step : ∀ k : ℕ, p_orb (k + 1) ∈ F (p_orb k) := fun k ↦ by
      dsimp only [p_orb]
      let a : ℕ := k % n
      have ha_def : k % n = a := rfl
      have ha_lt : a < n := Nat.mod_lt k hn_pos
      rcases Nat.eq_or_lt_of_le hn_pos with rfl | h1n
      · simp only [Nat.mod_one, Nat.sub_zero]
        have h0 := p_th.coherent 0
        rwa [show p_th (0 + 1) = p_th 0 from hp_th_per 0] at h0
      · by_cases ha0 : a = 0
        · have h1 : (k + 1) % n = 1 := by
            rw [Nat.add_mod, ha_def, ha0, zero_add, Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt h1n]
          rw [ha_def, ha0, h1, Nat.sub_zero, Nat.mod_self,
            Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          have hcoh := p_th.coherent (n - 1)
          rwa [show n - 1 + 1 = n by omega, show p_th n = p_th 0 by simpa using hp_th_per 0] at hcoh
        · have hna : (n - a) % n = n - a := Nat.mod_eq_of_lt (by omega)
          rw [ha_def, hna]
          by_cases halast : a + 1 = n
          · have h1 : (k + 1) % n = 0 := by
              rw [Nat.add_mod, ha_def, Nat.mod_eq_of_lt h1n, halast, Nat.mod_self]
            rw [h1, Nat.sub_zero, Nat.mod_self, show n - a = 1 by omega]
            exact p_th.coherent 0
          · have halt1 : a + 1 < n := by omega
            have h1 : (k + 1) % n = a + 1 := by
              rw [Nat.add_mod, ha_def, Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt halt1]
            rw [h1, Nat.mod_eq_of_lt (by omega : n - (a + 1) < n)]
            have hcoh := p_th.coherent (n - (a + 1))
            rwa [show n - (a + 1) + 1 = n - a by omega] at hcoh
    let U_cyl : Set (InverseLimit F) :=
      ⋂ i : Fin (n + 1), InverseLimit.proj (F := F) i.1 ⁻¹' Metric.ball (α := X) (q i.1) δ
    have hUcyl_open : IsOpen U_cyl :=
      isOpen_iInter_of_finite fun i ↦
        Metric.isOpen_ball.preimage (InverseLimit.continuous_proj F i.1)
    have hUcyl_ne : U_cyl.Nonempty := ⟨q, Set.mem_iInter.mpr fun i ↦
      Metric.mem_ball_self hδ⟩
    let V_xn : Set (InverseLimit F) :=
      InverseLimit.proj (F := F) n ⁻¹' Metric.ball (α := X) x ε'
    have hVxn_open : IsOpen V_xn := Metric.isOpen_ball.preimage (InverseLimit.continuous_proj F n)
    have hVxn_ne : V_xn.Nonempty := ⟨p_th, by
      change p_th n ∈ Metric.ball x ε'
      rw [show p_th n = p_th 0 by simpa using hp_th_per 0]
      exact hp_Vx⟩
    obtain ⟨k, _, z_th, ⟨w, hw_Ucyl, hwk⟩, hz_Vxn⟩ :=
      hchaos.isPositivelyTransitive U_cyl V_xn hUcyl_open hUcyl_ne hVxn_open hVxn_ne
    let N : ℕ := n + k
    let r : ℕ := N % n
    let j : ℕ := N / n
    have hj_pos : 1 ≤ j := Nat.div_pos (Nat.le_add_right n k) hn_pos
    have hjn_pos : 1 ≤ j * n := Nat.mul_pos hj_pos hn_pos
    have hr_lt : r < n := Nat.mod_lt N hn_pos
    have hN_eq : r + j * n = N := by
      dsimp only [r, j]
      rw [Nat.mul_comm, Nat.mod_add_div]
    have hwN_ball : w N ∈ Metric.ball x ε' := by
      have hz_mem : z_th n ∈ Metric.ball x ε' := hz_Vxn
      rwa [← hwk, shift_iterate_apply] at hz_mem
    have hwr_ball : w r ∈ Metric.ball (q r) δ :=
      Set.mem_iInter.mp hw_Ucyl ⟨r, Nat.lt_succ_of_lt hr_lt⟩
    have hwr_iter : w r ∈ iterate F (j * n) (w N) := by
      have hstep : ∀ d a : ℕ, w a ∈ iterate F d (w (a + d)) := fun d ↦ by
        induction d with
        | zero => intro a; simp
        | succ d ih =>
          intro a
          rw [← Nat.add_assoc]
          exact mem_iterate_succ_iff'.mpr ⟨w (a + d), w.coherent (a + d), ih a⟩
      rw [← hN_eq]
      exact hstep (j * n) r
    obtain ⟨t, ht_orb, ht_jn⟩ := exists_isOrbit_of_mem_iterate hF_ne hwr_iter
    have hp_jn : p_orb (j * n) = p_th 0 := by
      dsimp only [p_orb]
      rw [Nat.mul_mod_left, Nat.sub_zero, Nat.mod_self]
    have hdist_pt : 2 * δ < dist (p_orb (j * n)) (t (j * n)) := by
      have hfar_r : 4 * δ ≤ dist x (q r) := hq_far r
      have hp_lt : dist x (p_orb (j * n)) < δ := by
        rw [hp_jn, dist_comm]
        exact (Metric.mem_ball.mp hp_Vx).trans_le (min_le_right _ _)
      have ht_lt : dist (t (j * n)) (q r) < δ := by
        rw [ht_jn]
        exact Metric.mem_ball.mp hwr_ball
      have htri : dist x (q r) ≤
          dist x (p_orb (j * n)) + dist (p_orb (j * n)) (t (j * n)) + dist (t (j * n)) (q r) :=
        calc
          dist x (q r) ≤ dist x (t (j * n)) + dist (t (j * n)) (q r) := dist_triangle _ _ _
          _ ≤ (dist x (p_orb (j * n)) + dist (p_orb (j * n)) (t (j * n))) +
                dist (t (j * n)) (q r) := add_le_add_left (dist_triangle _ _ _) _
      linarith
    have htri_s : dist (p_orb (j * n)) (t (j * n)) ≤
        dist (s (j * n)) (p_orb (j * n)) + dist (s (j * n)) (t (j * n)) := by
      rw [dist_comm (s (j * n)) (p_orb (j * n))]
      exact dist_triangle (p_orb (j * n)) (s (j * n)) (t (j * n))
    by_cases hst : δ < dist (s (j * n)) (t (j * n))
    · exact ⟨w N, Metric.ball_subset_ball (min_le_left _ _) hwN_ball, t, ht_orb,
        j * n, hjn_pos, hst⟩
    · have hsp : δ < dist (s (j * n)) (p_orb (j * n)) := by linarith
      exact ⟨p_th 0, Metric.ball_subset_ball (min_le_left _ _) hp_Vx, p_orb,
        ⟨by simp [p_orb], hp_orb_step⟩, j * n, hjn_pos, hsp⟩
  rcases hfar with h1 | h2
  · exact hchoose q₁ h1
  · exact hchoose q₂ h2

private lemma isSensitive_shift_intersecting_case {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hF_ne : ∀ x : X, (F x).Nonempty)
    (hsurj : image F Set.univ = Set.univ)
    (hchaos : Dynamics.IsPositivelyDevaneyChaotic (shift F))
    (hnot_disj : ¬ ∃ (q₁ q₂ : InverseLimit F) (m₁ m₂ : ℕ),
      1 ≤ m₁ ∧ Function.IsPeriodicPt (shift F) m₁ q₁ ∧
      1 ≤ m₂ ∧ Function.IsPeriodicPt (shift F) m₂ q₂ ∧
      ∀ i j : ℕ, q₁ i ≠ q₂ j) :
    IsSensitive F := by
  push Not at hnot_disj
  rcases isEmpty_or_nonempty X with hempty | hneX
  · exact ⟨1, zero_lt_one, fun x ↦ IsEmpty.elim hempty x⟩
  · have : Nonempty (InverseLimit F) := nonempty_inverseLimit hsurj
    have hinv_inf : Infinite (InverseLimit F) := by
      rw [← not_finite_iff_infinite]
      intro hfin
      classical
      let _ : Fintype (InverseLimit F) := Fintype.ofFinite (InverseLimit F)
      obtain ⟨δ, hδ, hsens⟩ := hchaos.isSensitive
      obtain ⟨x₀⟩ := ‹Nonempty (InverseLimit F)›
      have hiso : ∃ ε > (0 : ℝ), ∀ y : InverseLimit F, y ∈ Metric.ball x₀ ε → y = x₀ := by
        by_cases hsub : Subsingleton (InverseLimit F)
        · exact ⟨1, zero_lt_one, fun y _ ↦ Subsingleton.elim y x₀⟩
        · rw [not_subsingleton_iff_nontrivial] at hsub
          let S : Finset (InverseLimit F) := Finset.univ.erase x₀
          have hSne : S.Nonempty := by
            obtain ⟨y, hy⟩ := exists_ne x₀
            exact ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩
          obtain ⟨y₀, hy₀, hmin⟩ := S.exists_min_image (fun y ↦ dist x₀ y) hSne
          have hy₀' : y₀ ≠ x₀ := (Finset.mem_erase.mp hy₀).1
          refine ⟨dist x₀ y₀, dist_pos.mpr hy₀'.symm, fun y hy ↦ ?_⟩
          by_contra hyne
          have hle : dist x₀ y₀ ≤ dist x₀ y :=
            hmin y (Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ y⟩)
          rw [Metric.mem_ball, dist_comm] at hy
          linarith
      obtain ⟨ε, hε, hball⟩ := hiso
      obtain ⟨y, hy_dist, _, hdist⟩ := hsens x₀ ε hε
      rw [hball y (Metric.mem_ball.mpr hy_dist), dist_self] at hdist
      linarith
    obtain ⟨q, _, hq_per⟩ := hchaos.dense_periodicPts.inter_open_nonempty
      Set.univ isOpen_univ ⟨Classical.arbitrary (InverseLimit F), Set.mem_univ _⟩
    obtain ⟨mq, hmq, hq_fix⟩ := Function.mem_periodicPts.mp hq_per
    have hq_mod : ∀ i : ℕ, q (i % mq) = q i := fun i ↦ by
      have hmul : (shift F)^[(i / mq) * mq] q = q := (hq_fix.const_mul (i / mq)).eq
      have hcoord := congrArg (fun w : InverseLimit F ↦ w (i % mq)) hmul
      rw [shift_iterate_apply, Nat.mul_comm, Nat.mod_add_div] at hcoord
      exact hcoord.symm
    have hq_mul : ∀ b s : ℕ, q (s + b * mq) = q s := fun b s ↦ by
      have hmul : (shift F)^[b * mq] q = q := (hq_fix.const_mul b).eq
      have hcoord := congrArg (fun w : InverseLimit F ↦ w s) hmul
      simpa [shift_iterate_apply] using hcoord
    have hstep_thread : ∀ (u : InverseLimit F) (d a : ℕ), u a ∈ iterate F d (u (a + d)) := by
      intro u d
      induction d with
      | zero => intro a; simp
      | succ d ih =>
        intro a
        rw [← Nat.add_assoc]
        exact mem_iterate_succ_iff'.mpr ⟨u (a + d), u.coherent (a + d), ih a⟩
    have hbranch : ∃ idx : ℕ, ∃ b₁ ∈ F (q idx), ∃ b₂ ∈ F (q idx), b₁ ≠ b₂ := by
      by_contra hsub
      push Not at hsub
      let S_fin : Set (InverseLimit F) := (fun c : ℕ ↦ (shift F)^[c] q) '' (Finset.range mq : Set ℕ)
      have hS_fin : S_fin.Finite := (Finset.finite_toSet _).image _
      have hper_sub : Function.periodicPts (shift F) ⊆ S_fin := fun p hp ↦ by
        obtain ⟨mp, hmp, hp_fix⟩ := Function.mem_periodicPts.mp hp
        have hp_mul : ∀ a r : ℕ, p (r + a * mp) = p r := fun a r ↦ by
          have hmul : (shift F)^[a * mp] p = p := (hp_fix.const_mul a).eq
          have hcoord := congrArg (fun w : InverseLimit F ↦ w r) hmul
          simpa [shift_iterate_apply] using hcoord
        obtain ⟨i, j, hij⟩ := hnot_disj p q mp mq hmp hp_fix hmq hq_fix
        let c : ℕ := (j + i * mq - i) % mq
        refine ⟨c, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hmq)), ?_⟩
        apply InverseLimit.ext
        intro r
        rw [shift_iterate_apply]
        let K : ℕ := (r + 1) * mp
        let I : ℕ := i + K * mq
        let J : ℕ := j + i * mq + K * mq
        have hIJ_eq : p I = q J := by
          have hpI : p I = p i := by
            have hmul_eq : I = i + ((r + 1) * mq) * mp := by dsimp [I, K]; ring
            rw [hmul_eq]
            exact hp_mul ((r + 1) * mq) i
          have hqJ : q J = q j := by
            have hmul_eq : J = j + (i + K) * mq := by dsimp [J]; ring
            rw [hmul_eq]
            exact hq_mul (i + K) j
          rw [hpI, hqJ]
          exact hij
        have hdown : ∀ k : ℕ, k ≤ I → p (I - k) = q (J - k) := fun k ↦ by
          induction k with
          | zero => intro _; simpa using hIJ_eq
          | succ k ih =>
            intro hk1
            have hk : k ≤ I := Nat.le_of_succ_le hk1
            have heq_prev := ih hk
            have hp_coh : p (I - (k + 1)) ∈ F (p (I - k)) := by
              have hidx : I - (k + 1) + 1 = I - k := by omega
              simpa [hidx] using p.coherent (I - (k + 1))
            have hq_coh : q (J - (k + 1)) ∈ F (q (J - k)) := by
              have hle_i : i ≤ i * mq := Nat.le_mul_of_pos_right i hmq
              have hIJ_le : I ≤ J := by dsimp [I, J]; omega
              have hidx : J - (k + 1) + 1 = J - k := by omega
              simpa [hidx] using q.coherent (J - (k + 1))
            rw [heq_prev] at hp_coh
            exact hsub (J - k) _ hp_coh _ hq_coh
        have hr_le : r ≤ I := by
          have hpos_m : 1 ≤ mp * mq := Nat.mul_pos hmp hmq
          have h1 : r + 1 ≤ (r + 1) * (mp * mq) := Nat.le_mul_of_pos_right (r + 1) hpos_m
          dsimp [I, K]
          rw [mul_assoc]
          omega
        have hpr : p r = q (J - (I - r)) := by
          simpa [Nat.sub_sub_self hr_le] using hdown (I - r) (Nat.sub_le I r)
        change q (r + c) = p r
        have hle_i : i ≤ i * mq := Nat.le_mul_of_pos_right i hmq
        have hJI_eq : J - (I - r) = r + (j + i * mq - i) := by
          dsimp [J, I]
          omega
        rw [hpr, hJI_eq, ← hq_mod (r + c), ← hq_mod (r + (j + i * mq - i))]
        congr 1
        dsimp [c]
        rw [Nat.add_mod r ((j + i * mq - i) % mq) mq, Nat.mod_mod, ← Nat.add_mod]
      have hcl : (Set.univ : Set (InverseLimit F)) ⊆ S_fin := by
        rw [← hchaos.dense_periodicPts.closure_eq]
        exact closure_minimal hper_sub hS_fin.isClosed
      exact Set.infinite_univ (hS_fin.subset hcl)
    obtain ⟨idx, b₁, hb₁, b₂, hb₂, hne⟩ := hbranch
    let δ : ℝ := dist b₁ b₂ / 4
    have hδ : 0 < δ := by
      have : 0 < dist b₁ b₂ := dist_pos.mpr hne
      positivity
    refine ⟨δ, hδ, fun x ε hε s _ ↦ ?_⟩
    obtain ⟨px, hpx0⟩ := exists_mem_inverseLimit_proj_zero hsurj x
    let V_x : Set (InverseLimit F) :=
      InverseLimit.proj (F := F) 0 ⁻¹' Metric.ball (α := X) x ε
    have hVx_open : IsOpen V_x := Metric.isOpen_ball.preimage (InverseLimit.continuous_proj F 0)
    have hVx_ne : V_x.Nonempty := ⟨px, by
      change px 0 ∈ Metric.ball x ε
      rw [hpx0]
      exact Metric.mem_ball_self hε⟩
    obtain ⟨p, hp_Vx, hp_per⟩ :=
      hchaos.dense_periodicPts.inter_open_nonempty V_x hVx_open hVx_ne
    obtain ⟨mp, hmp, hp_fix⟩ := Function.mem_periodicPts.mp hp_per
    have hp_mul : ∀ a r : ℕ, p (r + a * mp) = p r := fun a r ↦ by
      have hmul : (shift F)^[a * mp] p = p := (hp_fix.const_mul a).eq
      have hcoord := congrArg (fun w : InverseLimit F ↦ w r) hmul
      simpa [shift_iterate_apply] using hcoord
    obtain ⟨i, j, hij⟩ := hnot_disj p q mp mq hmp hp_fix hmq hq_fix
    let A : ℕ := i / mp + 1
    have hi_lt : i < A * mp := by
      simpa [A, Nat.mul_comm] using Nat.lt_mul_div_succ i hmp
    have hpi_iter : q j ∈ iterate F (A * mp - i) (p 0) := by
      rw [← hij]
      have hpA : p (A * mp) = p 0 := by simpa using hp_mul A 0
      rw [← hpA]
      have hsum : i + (A * mp - i) = A * mp := Nat.add_sub_of_le hi_lt.le
      simpa [hsum] using hstep_thread p (A * mp - i) i
    let idx0 : ℕ := idx % mq
    have hidx0_lt : idx0 < mq := Nat.mod_lt idx hmq
    have hle_j1 : idx0 ≤ j + 1 * mq := by omega
    let d : ℕ := j + 1 * mq - idx0
    have hqidx_iter : q idx ∈ iterate F d (q j) := by
      rw [← hq_mod idx, show idx % mq = idx0 from rfl, ← hq_mul 1 j]
      have hsum : idx0 + d = j + 1 * mq := Nat.add_sub_of_le hle_j1
      simpa [hsum] using hstep_thread q d idx0
    let M : ℕ := (A * mp - i) + d
    have htot_iter : q idx ∈ iterate F M (p 0) := by
      rw [iterate_add]
      exact Set.mem_biUnion hpi_iter hqidx_iter
    have hb₁_iter : b₁ ∈ iterate F (M + 1) (p 0) :=
      mem_iterate_succ_iff.mpr ⟨q idx, htot_iter, hb₁⟩
    have hb₂_iter : b₂ ∈ iterate F (M + 1) (p 0) :=
      mem_iterate_succ_iff.mpr ⟨q idx, htot_iter, hb₂⟩
    obtain ⟨t₁, ht₁_orb, ht₁_end⟩ := exists_isOrbit_of_mem_iterate hF_ne hb₁_iter
    obtain ⟨t₂, ht₂_orb, ht₂_end⟩ := exists_isOrbit_of_mem_iterate hF_ne hb₂_iter
    have htri : dist b₁ b₂ ≤ dist (s (M + 1)) b₁ + dist (s (M + 1)) b₂ := by
      rw [dist_comm (s (M + 1)) b₁]
      exact dist_triangle b₁ (s (M + 1)) b₂
    by_cases h1 : δ < dist (s (M + 1)) (t₁ (M + 1))
    · exact ⟨p 0, hp_Vx, t₁, ht₁_orb, M + 1, Nat.le_add_left 1 M, h1⟩
    · have h2 : δ < dist (s (M + 1)) (t₂ (M + 1)) := by
        rw [ht₁_end] at h1
        rw [ht₂_end]
        linarith [show dist b₁ b₂ = 4 * δ by dsimp [δ]; ring]
      exact ⟨p 0, hp_Vx, t₂, ht₂_orb, M + 1, Nat.le_add_left 1 M, h2⟩

/-- Unconditional descent of Devaney chaos from the generalized inverse limit (`\label{devaney}`,
lines 426–431): on any compact metric space `X` (infinite or finite), if `F : X → Set X` has
nonempty values, satisfies $F(X) = X$, and has `SetValuedMap.shift F` Devaney chaotic on
`SetValuedMap.InverseLimit F`, then `F` is Devaney chaotic on `X` (without requiring lower
semicontinuity or `[Infinite X]`). -/
theorem isDevaneyChaotic_of_isDevaneyChaotic_shift_unconditional
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hF_ne : ∀ x : X, (F x).Nonempty)
    (hsurj : image F Set.univ = Set.univ)
    (hchaos : Dynamics.IsPositivelyDevaneyChaotic (shift F)) :
    IsDevaneyChaotic F := by
  refine ⟨isTransitive_of_isPositivelyTransitive_shift hF_ne hsurj hchaos.isPositivelyTransitive,
    dense_periodicPts_of_dense_periodicPts_shift hsurj hchaos.dense_periodicPts, ?_⟩
  by_cases hdisj : ∃ (q₁ q₂ : InverseLimit F) (m₁ m₂ : ℕ),
      1 ≤ m₁ ∧ Function.IsPeriodicPt (shift F) m₁ q₁ ∧
      1 ≤ m₂ ∧ Function.IsPeriodicPt (shift F) m₂ q₂ ∧
      ∀ i j : ℕ, q₁ i ≠ q₂ j
  · obtain ⟨q₁, q₂, m₁, m₂, hm₁, hq₁, hm₂, hq₂, hij⟩ := hdisj
    exact isSensitive_shift_disjoint_case hF_ne hsurj hchaos hm₁ hq₁ hm₂ hq₂ hij
  · exact isSensitive_shift_intersecting_case hF_ne hsurj hchaos hdisj

/-- Surjective descent of Devaney chaos for set-valued dynamical systems (`\label{devaney}`,
lines 426–431): let $(X, F)$ be a set-valued dynamical system on a compact metric space $X$ with
$F(X) = X$. If $\varprojlim F$ is positively Devaney chaotic via $\sigma$, then $F$ is Devaney
chaotic. -/
theorem devaney {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hF : IsSetValuedDynamicalSystem F)
    (hsurj : image F Set.univ = Set.univ)
    (hchaos : Dynamics.IsPositivelyDevaneyChaotic (shift F)) :
    IsDevaneyChaotic F :=
  isDevaneyChaotic_of_isDevaneyChaotic_shift_unconditional hF.nonempty_apply hsurj hchaos

/-! ### Final Example of Section 5 (lines 434–440) -/

/-- For the two-point map $F(0) = \{0, 1\}$, $F(1) = \{0\}$ (`Papers.arxiv_2210_13719.exatranMap`)
of lines 434–440, item (1) ($F$ is Devaney chaotic on `TwoPointSpace`) is true — even though item
(1)'s invocation of `\label{thm123}` on a finite space is invalid — whereas item (2)
($\varprojlim F$ is not positively Devaney chaotic via $\sigma$) is false because $\varprojlim F$ is
in fact positively Devaney chaotic (`Papers.arxiv_2210_13719.exatran_paperMap_analysis`). -/
theorem isDevaneyChaotic_exatranMap :
    IsDevaneyChaotic exatranMap ∧ Dynamics.IsPositivelyDevaneyChaotic (shift exatranMap) := by
  obtain ⟨hsys, _, hsurj, _, _, _, _, hdev_shift⟩ := exatran_paperMap_analysis
  exact ⟨devaney hsys hsurj hdev_shift, hdev_shift⟩

/-- Repaired counterexample to the converse of `\label{devaney}` on the compact metric space
`Set.Icc (0 : ℝ) 1` (Section 5, final Example, lines 433–440): `SetValuedMap.sawtoothPairIcc`
satisfies all standing assumptions (`IsSetValuedDynamicalSystem`), is lower hemicontinuous,
satisfies $F([0, 1]) = [0, 1]$, and is Devaney chaotic on $[0, 1]$, whereas $\varprojlim F$ is not
positively Devaney chaotic via $\sigma$. -/
theorem sec5_final_example_repaired :
    IsSetValuedDynamicalSystem sawtoothPairIcc ∧
      LowerHemicontinuous sawtoothPairIcc ∧
      image sawtoothPairIcc Set.univ = Set.univ ∧
      IsDevaneyChaotic sawtoothPairIcc ∧
      ¬ Dynamics.IsPositivelyDevaneyChaotic (shift sawtoothPairIcc) := by
  obtain ⟨hsys, hlsc, hsurj, _, hdev, _, hnot_dev_shift⟩ := exatran_repaired_counterexample
  exact ⟨hsys, hlsc, hsurj, hdev, hnot_dev_shift⟩

end Papers.arxiv_2210_13719
