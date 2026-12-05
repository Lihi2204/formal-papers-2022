module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Edelman, Avigayil Helman,
   "Asymptotically periodic points, bifurcations, and transition to chaos in fractional
   difference maps", arXiv:2209.15462 (v1), https://arxiv.org/abs/2209.15462. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15462.Prelims

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotic Period-l Cycle Equations and Vanishing Sum of S_p

This module formalizes the limiting period-$l$ equations, the cycle coefficients $S_{p,l}$, the
vanishing sum
identity $\sum_{p=1}^l S_p = 0$, and the rigorous derivation of the limiting
cycle equations from asymptotic periodicity of generalized universal $\alpha$-orbits in Section 2
of Edelman and Helman (`arXiv:2209.15462v1`).

## Main declarations

* `Papers.arxiv_2209_15462.coeffS`: general series coefficient $S_{p,l}$ for a kernel $U$.
* `Papers.arxiv_2209_15462.caputoS`: Caputo cycle coefficient $S_{p,l}$ for $U_\alpha$.
* `Papers.arxiv_2209_15462.IsAsympPeriodCycleEq`: system of period-$l$ limiting equations.
* `Papers.arxiv_2209_15462.sum_coeffS_eq_zero`,
  `Papers.arxiv_2209_15462.sum_caputoS_eq_zero`: vanishing sum $\sum_{p=1}^l S_{p,l} = 0$.
* `Papers.arxiv_2209_15462.isAsympPeriodCycleEq_of_tendsto_univAlphaOrbit`: derivation of
  the limiting period-$l$ equations from asymptotic $l$-periodicity.

## Source correspondence

* `PerPointLetCorr.tex` (`arXiv:2209.15462v1`, Section 2):
  - Eqs.:
    `coeffS`, `caputoS`, `IsAsympPeriodCycleEq`,
    `isAsympPeriodCycleEq_of_tendsto_univAlphaOrbit`.
  - Eq.: `sum_coeffS_eq_zero`, `sum_caputoS_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2209_15462

/-! ### Period-$l$ limiting equations, $S_p$ coefficients, and $\sum_{p=1}^l S_p = 0$ -/

/-- Series coefficients `S_{p,l} = \sum_{k=0}^\infty [U(lk + p - 1) - U(lk + p)]`
for `1 ≤ p ≤ l` (corresponding to `S_{j+1}` with `j = p - 1`). -/
noncomputable def coeffS (U : ℕ → ℝ) (l p : ℕ) : ℝ :=
  ∑' k : ℕ, (U (l * k + p - 1) - U (l * k + p))

lemma coeffS_def (U : ℕ → ℝ) (l p : ℕ) :
    coeffS U l p = ∑' k : ℕ, (U (l * k + p - 1) - U (l * k + p)) := by rfl

/-- Caputo series coefficient `S_{p,l}` for the Caputo falling-factorial kernel `U_\alpha`. -/
noncomputable def caputoS (α : ℝ) (l p : ℕ) : ℝ :=
  coeffS (fun n : ℕ ↦ caputoKernel α (n : ℤ)) l p

lemma caputoS_def (α : ℝ) (l p : ℕ) :
    caputoS α l p =
      ∑' k : ℕ, (caputoKernel α ((l * k + p - 1 : ℕ) : ℤ) -
        caputoKernel α ((l * k + p : ℕ) : ℤ)) := by rfl

/-- System of equations defining period-`l` limiting cycle points
`(x_{\lim, 1}, \dots, x_{\lim, l})` in generalized fractional maps (indexing `xlim 1, ..., xlim l`):
1. For `0 < m < l`,
   `x_{m+1} - x_m = S_1 G^0(x_m) + \sum_{j=1}^{m-1} S_{j+1} G^0(x_{m-j}) + \sum_{j=m}^{l-1}`
   `S_{j+1} G^0(x_{m-j+l})`;
2. `\sum_{j=1}^l G^0(x_j) = 0`. -/
def IsAsympPeriodCycleEq (G0 : ℝ → ℝ) (S : ℕ → ℝ) (l : ℕ) (xlim : ℕ → ℝ) : Prop :=
  (∀ m : ℕ, 0 < m → m < l →
    xlim (m + 1) - xlim m =
      S 1 * G0 (xlim m) +
        (∑ j ∈ Finset.Ico 1 m, S (j + 1) * G0 (xlim (m - j))) +
        (∑ j ∈ Finset.Ico m l, S (j + 1) * G0 (xlim (m + l - j)))) ∧
  (∑ j ∈ Finset.Icc 1 l, G0 (xlim j) = 0)

theorem isAsympPeriodCycleEq_iff (G0 : ℝ → ℝ) (S : ℕ → ℝ) (l : ℕ) (xlim : ℕ → ℝ) :
    IsAsympPeriodCycleEq G0 S l xlim ↔
      (∀ m : ℕ, 0 < m → m < l →
        xlim (m + 1) - xlim m =
          S 1 * G0 (xlim m) +
            (∑ j ∈ Finset.Ico 1 m, S (j + 1) * G0 (xlim (m - j))) +
            (∑ j ∈ Finset.Ico m l, S (j + 1) * G0 (xlim (m + l - j)))) ∧
      (∑ j ∈ Finset.Icc 1 l, G0 (xlim j) = 0) := by rfl

private lemma sum_Icc_blocks (l M : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 (M * l), f s =
      ∑ k ∈ Finset.range M, ∑ j ∈ Finset.Icc 1 l, f (k * l + j) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.add_mul, one_mul]
    have hsp : Finset.Icc 1 (m * l + l) =
        Finset.Icc 1 (m * l) ∪ Finset.Icc (m * l + 1) (m * l + l) := by
      ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdj : Disjoint (Finset.Icc 1 (m * l)) (Finset.Icc (m * l + 1) (m * l + l)) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdj]
    congr 1
    refine Finset.sum_bij (fun s _ ↦ s - m * l) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
    · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨m * l + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs; rw [Finset.mem_Icc] at hs; congr 1; omega

/-- **Vanishing sum of `S_p`**: if `U 0 = 0`, `U n → 0`, and `n ↦ |U n - U (n + 1)|` is
summable (in particular, if `U ∈ \mathbb{D}^0(\mathbb{N}_1)` with `U 0 = 0` and `U n → 0`),
then for every `l ≥ 1`, `\sum_{p=1}^l S_{p,l} = 0`. -/
theorem sum_coeffS_eq_zero {U : ℕ → ℝ} (hU0 : U 0 = 0) (hUtend : Tendsto U atTop (𝓝 0))
    (hUsum : Summable fun n : ℕ ↦ |U n - U (n + 1)|) {l : ℕ} (hl : 1 ≤ l) :
    ∑ p ∈ Finset.Icc 1 l, coeffS U l p = 0 := by
  have hsum_abs : Summable fun n : ℕ ↦ U n - U (n + 1) := Summable.of_abs hUsum
  have hsum_p : ∀ p ∈ Finset.Icc 1 l,
      Summable fun k : ℕ ↦ U (l * k + p - 1) - U (l * k + p) := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hinj : Function.Injective (fun k : ℕ ↦ l * k + p - 1) := by
      intro a b hab
      dsimp only at hab
      have ha : 1 ≤ l * a + p := le_trans hp1 (Nat.le_add_left p (l * a))
      have hb : 1 ≤ l * b + p := le_trans hp1 (Nat.le_add_left p (l * b))
      have h1 : l * a + p = l * b + p := by omega
      exact Nat.eq_of_mul_eq_mul_left hl (Nat.add_right_cancel h1)
    have hsub := hsum_abs.comp_injective hinj
    refine hsub.congr fun k ↦ ?_
    have hge : 1 ≤ l * k + p := le_trans hp1 (Nat.le_add_left p (l * k))
    rw [Function.comp_apply, show l * k + p - 1 + 1 = l * k + p by omega]
  have htot :
      ∑ p ∈ Finset.Icc 1 l, coeffS U l p =
        ∑' k : ℕ, ∑ p ∈ Finset.Icc 1 l, (U (l * k + p - 1) - U (l * k + p)) := by
    simp only [coeffS]
    exact (Summable.tsum_finsetSum (fun p hp ↦ hsum_p p hp)).symm
  have hblock : ∀ k : ℕ,
      ∑ p ∈ Finset.Icc 1 l, (U (l * k + p - 1) - U (l * k + p)) =
        U (l * k) - U (l * (k + 1)) := by
    intro k
    have hbij :
        ∑ p ∈ Finset.Icc 1 l, (U (l * k + p - 1) - U (l * k + p)) =
          ∑ j ∈ Finset.range l, (U (l * k + j) - U (l * k + j + 1)) := by
      refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_Icc] at hp; rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_Icc] at hp₁ hp₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        rw [Finset.mem_Icc] at hp
        have hp1 : 1 ≤ p := hp.1
        rw [show l * k + p - 1 = l * k + (p - 1) by omega,
          show l * k + (p - 1) + 1 = l * k + p by omega]
    rw [hbij]
    have htel_m : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, (U (l * k + j) - U (l * k + j + 1)) =
          U (l * k) - U (l * k + m) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Nat.add_assoc (l * k) m 1]
        ring
    rw [htel_m l, show l * k + l = l * (k + 1) by ring]
  rw [htot]
  simp_rw [hblock]
  have hsum_block : Summable fun k : ℕ ↦ U (l * k) - U (l * (k + 1)) := by
    have hsum_s := summable_sum fun p hp ↦ hsum_p p hp
    refine hsum_s.congr fun k ↦ ?_
    exact hblock k
  have htsum_block : HasSum (fun k : ℕ ↦ U (l * k) - U (l * (k + 1))) 0 := by
    have hpart : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (U (l * k) - U (l * (k + 1))) = U 0 - U (l * N) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have ht1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (U (l * k) - U (l * (k + 1))))
        atTop (𝓝 (∑' k : ℕ, (U (l * k) - U (l * (k + 1))))) :=
      hsum_block.hasSum.tendsto_sum_nat
    have hmul_tend : Tendsto (fun N : ℕ ↦ l * N) atTop atTop :=
      Filter.tendsto_atTop.mpr fun B ↦
        Filter.eventually_atTop.mpr ⟨B, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_left N hl)⟩
    have ht2 : Tendsto (fun N : ℕ ↦ U 0 - U (l * N)) atTop (𝓝 0) := by
      have htU : Tendsto (fun N : ℕ ↦ U (l * N)) atTop (𝓝 0) := hUtend.comp hmul_tend
      simpa [hU0] using (tendsto_const_nhds (x := U 0)).sub htU
    have ht2' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (U (l * k) - U (l * (k + 1))))
        atTop (𝓝 0) := by
      simpa [hpart] using ht2
    have hts := tendsto_nhds_unique ht1 ht2'
    rw [← hts]
    exact hsum_block.hasSum
  exact htsum_block.tsum_eq

/-- Summability of `k ↦ |caputoKernel α k - caputoKernel α (k + 1)|` on `ℕ` for `0 < α < 1`. -/
theorem summable_abs_caputoKernel_sub_succ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable fun n : ℕ ↦
      |caputoKernel α (n : ℤ) - caputoKernel α ((n + 1 : ℕ) : ℤ)| := by
  rw [← summable_nat_add_iff 1]
  have hmem := ((memDDeltaSpace_iff _ _).mp (caputoKernel_memDDeltaSpace hα0 hα1)).2
  refine hmem.congr fun k ↦ ?_
  simp [forwardDiff_apply, abs_sub_comm]

/-- Vanishing sum of the Caputo cycle coefficients (`\sum_{p=1}^l S_{p,l} = 0`) for
`0 < α < 1` and `l ≥ 1`. -/
theorem sum_caputoS_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {l : ℕ} (hl : 1 ≤ l) :
    ∑ p ∈ Finset.Icc 1 l, caputoS α l p = 0 :=
  sum_coeffS_eq_zero (by simp) (tendsto_caputoKernel_atTop hα0 hα1)
    (summable_abs_caputoKernel_sub_succ hα0 hα1) hl

private noncomputable def cycLookup (xlim : ℕ → ℝ) (l m j : ℕ) : ℝ :=
  if j = 0 then xlim m else if j < m then xlim (m - j) else xlim (m + l - j)

private lemma bounded_of_tendsto_mod {a : ℕ → ℝ} {l : ℕ} (hl : 1 ≤ l) {alim : ℕ → ℝ}
    (ha : ∀ r ∈ Finset.Icc 1 l, Tendsto (fun N : ℕ ↦ a (N * l + r)) atTop (𝓝 (alim r))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |a n| ≤ C := by
  have hbdd_r : ∀ r : ℕ, r ∈ Finset.Icc 1 l →
      ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ N : ℕ, |a (N * l + r)| ≤ C_r := by
    intro r hr
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (ha r hr) 1 zero_lt_one
    let M₀ : ℝ :=
      Finset.sup' (Finset.range (N₀ + 1)) (by simp) fun N ↦ |a (N * l + r)|
    refine ⟨max M₀ (|alim r| + 1), le_trans (by positivity) (le_max_right _ _), fun N ↦ ?_⟩
    rcases le_or_gt N N₀ with hle | hgt
    · refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup' (fun k : ℕ ↦ |a (k * l + r)|) (Finset.mem_range.mpr (by omega))
    · have hd := hN₀ N hgt.le
      rw [Real.dist_eq] at hd
      have hab : |a (N * l + r)| ≤ |alim r| + 1 := by
        linarith [abs_sub_abs_le_abs_sub (a (N * l + r)) (alim r)]
      exact hab.trans (le_max_right _ _)
  choose C_r hC_nn hC_le using fun r (hr : r ∈ Finset.Icc 1 l) ↦ hbdd_r r hr
  let S_C := (Finset.Icc 1 l).attach.image fun r ↦ C_r r.1 r.2
  let C₀ : ℝ := if hne : S_C.Nonempty then S_C.max' hne else 0
  refine ⟨max C₀ |a 0|, le_trans (abs_nonneg _) (le_max_right _ _), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_max_right _ _
  · let r := (n - 1) % l + 1
    let N := (n - 1) / l
    have hr_mem : r ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr
      ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt _ hl)⟩
    have hn_eq : n = N * l + r := by
      dsimp only [r, N]
      have hdm := Nat.div_add_mod (n - 1) l
      rw [Nat.mul_comm l ((n - 1) / l)] at hdm
      omega
    rw [hn_eq]
    have hle_Cr := hC_le r hr_mem N
    have hCr_mem : C_r r hr_mem ∈ S_C :=
      Finset.mem_image.mpr ⟨⟨r, hr_mem⟩, Finset.mem_attach _ _, rfl⟩
    have hle_C0 : C_r r hr_mem ≤ C₀ := by
      dsimp only [C₀]
      split_ifs with hne
      · exact Finset.le_max' S_C _ hCr_mem
      · exact absurd ⟨_, hCr_mem⟩ hne
    exact hle_Cr.trans (hle_C0.trans (le_max_left _ _))

private lemma summable_norm_bounded_mul_pow {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n : ℕ, |a n| ≤ C)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable fun n : ℕ ↦ ‖a n * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hz0 hz1).mul_left (max C 0))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0]
  exact mul_le_mul_of_nonneg_right ((ha n).trans (le_max_left C 0)) (pow_nonneg hz0 n)

private lemma tendsto_one_sub_mul_tsum_pow_of_tendsto {c : ℕ → ℝ} {L : ℝ}
    (hc : Tendsto c atTop (𝓝 L)) {w : ℕ → ℝ} (hw0 : ∀ K : ℕ, 0 ≤ w K)
    (hw1 : ∀ K : ℕ, w K < 1) (hw_lim : Tendsto w atTop (𝓝 1)) :
    Tendsto (fun K : ℕ ↦ (1 - w K) * ∑' k : ℕ, c k * (w K) ^ k) atTop (𝓝 L) := by
  have hmod : ∀ r ∈ Finset.Icc 1 1, Tendsto (fun N : ℕ ↦ c (N * 1 + r)) atTop (𝓝 L) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr1 : r = 1 := by omega
    subst hr1
    have hshift := hc.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun N ↦ ?_
    simp [mul_one]
  obtain ⟨C, hC_nn, hC_le⟩ := bounded_of_tendsto_mod le_rfl hmod
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (by positivity)
  have hzero :
      Tendsto (fun K : ℕ ↦ (1 - w K) * ((K₀ : ℝ) * (C + |L|))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hw_lim).mul_const
      ((K₀ : ℝ) * (C + |L|))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hzero (ε / 2) (by positivity)
  refine ⟨N₁, fun K hK ↦ ?_⟩
  have hw_nn : 0 ≤ w K := hw0 K
  have hw_lt : w K < 1 := hw1 K
  have h1w_pos : 0 < 1 - w K := sub_pos.mpr hw_lt
  have hsum_c : Summable fun k : ℕ ↦ c k * (w K) ^ k :=
    (summable_norm_bounded_mul_pow hC_le hw_nn hw_lt).of_norm
  have hsum_L : Summable fun k : ℕ ↦ L * (w K) ^ k :=
    (summable_geometric_of_lt_one hw_nn hw_lt).mul_left L
  have hsum_diff : Summable fun k : ℕ ↦ (c k - L) * (w K) ^ k := by
    refine (hsum_c.sub hsum_L).congr fun k ↦ ?_
    ring
  have hL_eq : (1 - w K) * ∑' k : ℕ, L * (w K) ^ k = L := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hw_nn hw_lt]
    field_simp [h1w_pos.ne']
  have hdiff_eq :
      (1 - w K) * ∑' k : ℕ, c k * (w K) ^ k - L =
        (1 - w K) * ∑' k : ℕ, (c k - L) * (w K) ^ k := by
    calc
      (1 - w K) * ∑' k : ℕ, c k * (w K) ^ k - L
          = (1 - w K) * ∑' k : ℕ, c k * (w K) ^ k -
              (1 - w K) * ∑' k : ℕ, L * (w K) ^ k := by rw [hL_eq]
      _ = (1 - w K) * ((∑' k : ℕ, c k * (w K) ^ k) - ∑' k : ℕ, L * (w K) ^ k) := by ring
      _ = (1 - w K) * ∑' k : ℕ, (c k * (w K) ^ k - L * (w K) ^ k) := by
            rw [← hsum_c.tsum_sub hsum_L]
      _ = (1 - w K) * ∑' k : ℕ, (c k - L) * (w K) ^ k := by
            congr 1; refine tsum_congr fun k ↦ by ring
  have hsplit :
      ∑ k ∈ Finset.range K₀, (c k - L) * (w K) ^ k +
          ∑' k : ℕ, (c (K₀ + k) - L) * (w K) ^ (K₀ + k) =
        ∑' k : ℕ, (c k - L) * (w K) ^ k := by
    simpa [Nat.add_comm] using hsum_diff.sum_add_tsum_nat_add K₀
  have hhead :
      |∑ k ∈ Finset.range K₀, (c k - L) * (w K) ^ k| ≤ (K₀ : ℝ) * (C + |L|) := by
    calc
      |∑ k ∈ Finset.range K₀, (c k - L) * (w K) ^ k|
          ≤ ∑ k ∈ Finset.range K₀, |(c k - L) * (w K) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range K₀, (C + |L|) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_pow, abs_of_nonneg hw_nn]
            have hcL : |c k - L| ≤ C + |L| := by
              calc
                |c k - L| ≤ |c k| + |L| := abs_sub _ _
                _ ≤ C + |L| := add_le_add (hC_le k) le_rfl
            have hpow_le : (w K) ^ k ≤ 1 := pow_le_one₀ hw_nn hw_lt.le
            exact (mul_le_mul_of_nonneg_right hcL (pow_nonneg hw_nn k)).trans
              (mul_le_of_le_one_right (by positivity) hpow_le)
      _ = (K₀ : ℝ) * (C + |L|) := by simp [nsmul_eq_mul]; ring
  have htail :
      |∑' k : ℕ, (c (K₀ + k) - L) * (w K) ^ (K₀ + k)| ≤ (ε / 2) * (1 - w K)⁻¹ := by
    have hsum_tail_norm :
        Summable fun k : ℕ ↦ ‖(c (K₀ + k) - L) * (w K) ^ (K₀ + k)‖ := by
      have hnorm : Summable fun k : ℕ ↦ ‖(c k - L) * (w K) ^ k‖ :=
        (summable_norm_bounded_mul_pow (C := C + |L|)
          (fun k ↦ (abs_sub (c k) L).trans (add_le_add (hC_le k) le_rfl)) hw_nn hw_lt)
      exact hnorm.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
    have hsum_dom : Summable fun k : ℕ ↦ (ε / 2) * (w K) ^ (K₀ + k) := by
      simpa [pow_add, mul_assoc] using ((summable_geometric_of_lt_one hw_nn hw_lt).mul_left
        ((ε / 2) * (w K) ^ K₀))
    calc
      |∑' k : ℕ, (c (K₀ + k) - L) * (w K) ^ (K₀ + k)|
          ≤ ∑' k : ℕ, ‖(c (K₀ + k) - L) * (w K) ^ (K₀ + k)‖ := by
            simpa [Real.norm_eq_abs] using
              (norm_tsum_le_tsum_norm (f := fun k ↦ (c (K₀ + k) - L) * (w K) ^ (K₀ + k))
                hsum_tail_norm)
      _ ≤ ∑' k : ℕ, (ε / 2) * (w K) ^ (K₀ + k) := by
            refine hsum_tail_norm.tsum_le_tsum (fun k ↦ ?_) hsum_dom
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hw_nn]
            have hck : |c (K₀ + k) - L| ≤ ε / 2 := by
              have hd := hK₀ (K₀ + k) (by omega)
              rw [Real.dist_eq] at hd
              exact hd.le
            exact mul_le_mul_of_nonneg_right hck (pow_nonneg hw_nn _)
      _ = (ε / 2) * (w K) ^ K₀ * (1 - w K)⁻¹ := by
            simp_rw [pow_add, ← mul_assoc]
            rw [tsum_mul_left, tsum_geometric_of_lt_one hw_nn hw_lt]
      _ ≤ (ε / 2) * 1 * (1 - w K)⁻¹ := by
            have hpow_le : (w K) ^ K₀ ≤ 1 := pow_le_one₀ hw_nn hw_lt.le
            have hinv_nn : 0 ≤ (1 - w K)⁻¹ := inv_nonneg.mpr h1w_pos.le
            gcongr
      _ = (ε / 2) * (1 - w K)⁻¹ := by ring
  have hbound :
      |(1 - w K) * ∑' k : ℕ, c k * (w K) ^ k - L| ≤
        (1 - w K) * ((K₀ : ℝ) * (C + |L|)) + ε / 2 := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg h1w_pos.le, ← hsplit]
    calc
      (1 - w K) * |∑ k ∈ Finset.range K₀, (c k - L) * (w K) ^ k +
          ∑' k : ℕ, (c (K₀ + k) - L) * (w K) ^ (K₀ + k)|
          ≤ (1 - w K) * (|∑ k ∈ Finset.range K₀, (c k - L) * (w K) ^ k| +
              |∑' k : ℕ, (c (K₀ + k) - L) * (w K) ^ (K₀ + k)|) := by
            gcongr; exact abs_add_le _ _
      _ ≤ (1 - w K) * ((K₀ : ℝ) * (C + |L|) + (ε / 2) * (1 - w K)⁻¹) := by
            gcongr
      _ = (1 - w K) * ((K₀ : ℝ) * (C + |L|)) + ε / 2 := by
            rw [mul_add]
            congr 1
            field_simp [h1w_pos.ne']
  have hsmall := hN₁ K hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  rw [Real.dist_eq]
  linarith

private lemma tendsto_one_sub_mul_tsum_pow_periodic {a : ℕ → ℝ} {l : ℕ} (hl : 1 ≤ l)
    {alim : ℕ → ℝ}
    (ha : ∀ r ∈ Finset.Icc 1 l, Tendsto (fun N : ℕ ↦ a (N * l + r)) atTop (𝓝 (alim r)))
    {z : ℕ → ℝ} (hz0 : ∀ K : ℕ, 0 ≤ z K) (hz1 : ∀ K : ℕ, z K < 1)
    (hz_lim : Tendsto z atTop (𝓝 1)) :
    Tendsto (fun K : ℕ ↦ (1 - z K) * ∑' n : ℕ, a n * (z K) ^ n) atTop
      (𝓝 ((∑ r ∈ Finset.Icc 1 l, alim r) / (l : ℝ))) := by
  obtain ⟨C, hC_nn, hC_le⟩ := bounded_of_tendsto_mod hl ha
  let e : Fin l × ℕ ≃ ℕ :=
    { toFun := fun p ↦ p.2 * l + p.1.1
      invFun := fun m ↦ (⟨m % l, Nat.mod_lt m hl⟩, m / l)
      left_inv := fun ⟨j, k⟩ ↦ by
        simp only [Prod.mk.injEq]
        constructor
        · ext; simp [Nat.mod_eq_of_lt j.2]
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt j.2, zero_add]
      right_inv := fun m ↦ by simp [Nat.div_add_mod'] }
  have hdecomp : ∀ K : ℕ,
      (1 - z K) * ∑' n : ℕ, a n * (z K) ^ n =
        (1 - z K) * a 0 +
          ∑ j : Fin l, ((z K) ^ (j.1 + 1) / ∑ i ∈ Finset.range l, (z K) ^ i) *
            ((1 - (z K) ^ l) * ∑' k : ℕ, a (k * l + (j.1 + 1)) * ((z K) ^ l) ^ k) := by
    intro K
    have hzK0 : 0 ≤ z K := hz0 K
    have hzK1 : z K < 1 := hz1 K
    have hsum_a : Summable fun n : ℕ ↦ a n * (z K) ^ n :=
      (summable_norm_bounded_mul_pow hC_le hzK0 hzK1).of_norm
    have hsplit0 : ∑' n : ℕ, a n * (z K) ^ n = a 0 + ∑' m : ℕ, a (m + 1) * (z K) ^ (m + 1) := by
      simpa using hsum_a.tsum_eq_zero_add
    have hsum_m : Summable fun m : ℕ ↦ a (m + 1) * (z K) ^ (m + 1) :=
      (summable_nat_add_iff 1).mpr hsum_a
    have hsum_e : Summable fun p : Fin l × ℕ ↦ a (e p + 1) * (z K) ^ (e p + 1) :=
      (e.summable_iff).mpr hsum_m
    have hprod_e :
        (∑' m : ℕ, a (m + 1) * (z K) ^ (m + 1)) =
          ∑ j : Fin l, (z K) ^ (j.1 + 1) *
            ∑' k : ℕ, a (k * l + (j.1 + 1)) * ((z K) ^ l) ^ k := by
      rw [← e.tsum_eq (fun m ↦ a (m + 1) * (z K) ^ (m + 1)),
        hsum_e.tsum_prod' (fun j ↦ hsum_e.comp_injective fun x y h ↦ (Prod.mk.inj h).2),
        tsum_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have he_val : e (j, k) + 1 = k * l + (j.1 + 1) := by
        change (k * l + j.1) + 1 = k * l + (j.1 + 1)
        omega
      rw [he_val, pow_add, ← pow_mul, mul_comm l k]
      ring
    have hgeom : (∑ i ∈ Finset.range l, (z K) ^ i) * (1 - z K) = 1 - (z K) ^ l := by
      have h := geom_sum_mul_neg (z K) l
      linarith
    have hdenom_pos : 0 < ∑ i ∈ Finset.range l, (z K) ^ i := by
      calc
        (0 : ℝ) < (z K) ^ 0 := by simp
        _ ≤ ∑ i ∈ Finset.range l, (z K) ^ i :=
            Finset.single_le_sum (fun i _ ↦ pow_nonneg hzK0 i) (Finset.mem_range.mpr hl)
    rw [hsplit0, hprod_e, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (1 - z K) * ((z K) ^ (j.1 + 1) * ∑' k : ℕ, a (k * l + (j.1 + 1)) * ((z K) ^ l) ^ k)
          = ((z K) ^ (j.1 + 1) / ∑ i ∈ Finset.range l, (z K) ^ i) *
              (((∑ i ∈ Finset.range l, (z K) ^ i) * (1 - z K)) *
                ∑' k : ℕ, a (k * l + (j.1 + 1)) * ((z K) ^ l) ^ k) := by
            field_simp [hdenom_pos.ne']
      _ = _ := by rw [hgeom]
  have hlim0 : Tendsto (fun K : ℕ ↦ (1 - z K) * a 0) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz_lim).mul_const (a 0)
  have hlim_j : ∀ j : Fin l,
      Tendsto (fun K : ℕ ↦
        ((z K) ^ (j.1 + 1) / ∑ i ∈ Finset.range l, (z K) ^ i) *
          ((1 - (z K) ^ l) * ∑' k : ℕ, a (k * l + (j.1 + 1)) * ((z K) ^ l) ^ k))
        atTop (𝓝 ((1 / (l : ℝ)) * alim (j.1 + 1))) := by
    intro j
    have hnum : Tendsto (fun K : ℕ ↦ (z K) ^ (j.1 + 1)) atTop (𝓝 1) := by
      simpa using hz_lim.pow (j.1 + 1)
    have hden : Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.range l, (z K) ^ i) atTop (𝓝 (l : ℝ)) := by
      have hs := tendsto_finsetSum (Finset.range l) fun i _ ↦ by simpa using hz_lim.pow i
      simpa [Finset.sum_const, nsmul_eq_mul] using hs
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hratio :
        Tendsto (fun K : ℕ ↦ (z K) ^ (j.1 + 1) / ∑ i ∈ Finset.range l, (z K) ^ i)
          atTop (𝓝 (1 / (l : ℝ))) := hnum.div hden hl_ne
    have hps :
        Tendsto (fun K : ℕ ↦
          (1 - (z K) ^ l) * ∑' k : ℕ, a (k * l + (j.1 + 1)) * ((z K) ^ l) ^ k)
          atTop (𝓝 (alim (j.1 + 1))) := by
      have hj_mem : j.1 + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, j.2⟩
      exact tendsto_one_sub_mul_tsum_pow_of_tendsto (ha (j.1 + 1) hj_mem)
        (fun K ↦ pow_nonneg (hz0 K) l)
        (fun K ↦ pow_lt_one₀ (hz0 K) (hz1 K) (by omega))
        (by simpa using hz_lim.pow l)
    exact hratio.mul hps
  have htot := hlim0.add (tendsto_finsetSum Finset.univ fun j _ ↦ hlim_j j)
  have hsum_eq : 0 + ∑ j : Fin l, (1 / (l : ℝ)) * alim (j.1 + 1) =
      (∑ r ∈ Finset.Icc 1 l, alim r) / (l : ℝ) := by
    rw [zero_add, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ alim (j + 1)) l]
    have hbij : ∑ j ∈ Finset.range l, alim (j + 1) = ∑ r ∈ Finset.Icc 1 l, alim r := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hbij]
    ring
  rw [hsum_eq] at htot
  exact htot.congr fun K ↦ (hdecomp K).symm

private lemma tendsto_abs_ps_atTop_of_memDDeltaSpace {U : ℕ → ℝ} (hU0 : U 0 = 0)
    (hUD : MemDDeltaSpace 0 U) {z : ℕ → ℝ} (hz0 : ∀ K : ℕ, 0 < z K)
    (hz1 : ∀ K : ℕ, z K < 1) (hz_lim : Tendsto z atTop (𝓝 1)) :
    Tendsto (fun K : ℕ ↦ |∑' n : ℕ, U n * (z K) ^ n|) atTop atTop := by
  have hUD_pair := (memDDeltaSpace_iff _ _).mp hUD
  have hUsum_abs : Summable fun n : ℕ ↦ |U n - U (n + 1)| := by
    rw [← summable_nat_add_iff 1]
    refine hUD_pair.2.congr fun k ↦ ?_
    simp [forwardDiff_apply, abs_sub_comm]
  let Dsum : ℝ := ∑' n : ℕ, |U n - U (n + 1)|
  have hD_nn : 0 ≤ Dsum := tsum_nonneg fun _ ↦ abs_nonneg _
  have hU_bdd : ∀ n : ℕ, |U n| ≤ Dsum := by
    intro n
    have htel : U 0 - U n = ∑ k ∈ Finset.range n, (U k - U (k + 1)) := by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    have habs : |U n| = |U 0 - U n| := by rw [hU0, zero_sub, abs_neg]
    rw [habs, htel]
    calc
      |∑ k ∈ Finset.range n, (U k - U (k + 1))|
          ≤ ∑ k ∈ Finset.range n, |U k - U (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ Dsum := hUsum_abs.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
  let P : ℕ → ℝ := fun M ↦ ∑ m ∈ Finset.Icc 1 M, U m
  have hP0 : P 0 = 0 := by simp [P]
  have hP_step : ∀ m : ℕ, P (m + 1) - P m = U (m + 1) := fun m ↦ by
    dsimp only [P]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring
  have hP_bdd : ∀ M : ℕ, |P M| ≤ (M : ℝ) * Dsum := by
    intro M
    dsimp only [P]
    calc
      |∑ m ∈ Finset.Icc 1 M, U m|
          ≤ ∑ m ∈ Finset.Icc 1 M, |U m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 M, Dsum := Finset.sum_le_sum fun m _ ↦ hU_bdd m
      _ = (M : ℝ) * Dsum := by simp [Nat.card_Icc]
  have hP_abs_tend : Tendsto (fun M : ℕ ↦ |P M|) atTop atTop := by
    simpa [P] using hUD_pair.1
  obtain ⟨M₀, hM₀⟩ :=
    Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hP_abs_tend (Dsum + 1))
  have hsign : (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Tendsto (fun M : ℕ ↦ σ * P M) atTop atTop) := by
    by_cases hpos : 0 < P M₀
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hge : ∀ k : ℕ, Dsum + 1 ≤ P (M₀ + k) := by
        intro k
        induction k with
        | zero =>
          have h0 := hM₀ M₀ le_rfl
          rwa [abs_of_pos hpos] at h0
        | succ m ih =>
          have hnext := hM₀ (M₀ + (m + 1)) (by omega)
          have hstep : |P (M₀ + (m + 1)) - P (M₀ + m)| ≤ Dsum := by
            rw [← Nat.add_assoc, hP_step]
            exact hU_bdd _
          rcases le_or_gt 0 (P (M₀ + (m + 1))) with hnn | hneg
          · rwa [abs_of_nonneg hnn] at hnext
          · rw [abs_of_neg hneg] at hnext
            linarith [abs_le.mp hstep]
      rw [Filter.tendsto_atTop]
      intro B
      rw [Filter.eventually_atTop]
      obtain ⟨M₁, hM₁⟩ :=
        Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hP_abs_tend (max B (Dsum + 1)))
      refine ⟨max M₀ M₁, fun M hM ↦ ?_⟩
      have hM_pos : 0 < P M := by
        have hk := hge (M - M₀)
        rw [Nat.add_sub_cancel' (le_trans (le_max_left M₀ M₁) hM)] at hk
        linarith
      have hB := hM₁ M (le_trans (le_max_right M₀ M₁) hM)
      rw [abs_of_pos hM_pos] at hB
      rw [one_mul]
      exact le_trans (le_max_left B (Dsum + 1)) hB
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hneg0 : P M₀ < 0 := by
        have h0 := hM₀ M₀ le_rfl
        have hne : P M₀ ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at h0; linarith
        exact lt_of_le_of_ne (not_lt.mp hpos) hne
      have hle : ∀ k : ℕ, P (M₀ + k) ≤ -(Dsum + 1) := by
        intro k
        induction k with
        | zero =>
          have h0 := hM₀ M₀ le_rfl
          rw [abs_of_neg hneg0] at h0
          rw [Nat.add_zero]
          linarith
        | succ m ih =>
          have hnext := hM₀ (M₀ + (m + 1)) (by omega)
          have hstep : |P (M₀ + (m + 1)) - P (M₀ + m)| ≤ Dsum := by
            rw [← Nat.add_assoc, hP_step]
            exact hU_bdd _
          rcases le_or_gt (P (M₀ + (m + 1))) 0 with hnp | hpos'
          · rw [abs_of_nonpos hnp] at hnext; linarith
          · rw [abs_of_pos hpos'] at hnext
            linarith [abs_le.mp hstep]
      rw [Filter.tendsto_atTop]
      intro B
      rw [Filter.eventually_atTop]
      obtain ⟨M₁, hM₁⟩ :=
        Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hP_abs_tend (max B (Dsum + 1)))
      refine ⟨max M₀ M₁, fun M hM ↦ ?_⟩
      have hM_neg : P M < 0 := by
        have hk := hle (M - M₀)
        rw [Nat.add_sub_cancel' (le_trans (le_max_left M₀ M₁) hM)] at hk
        linarith
      have hB := hM₁ M (le_trans (le_max_right M₀ M₁) hM)
      rw [abs_of_neg hM_neg] at hB
      linarith [le_max_left B (Dsum + 1)]
  obtain ⟨σ, hσ_sign, hσ_tend⟩ := hsign
  have hps_eq : ∀ K : ℕ,
      (∑' n : ℕ, U n * (z K) ^ n) = (1 - z K) * ∑' M : ℕ, P M * (z K) ^ M := by
    intro K
    have hzK0 : 0 < z K := hz0 K
    have hzK1 : z K < 1 := hz1 K
    have hnorm_z : ‖z K‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hzK0] using hzK1
    have hsum_P_norm : Summable fun M : ℕ ↦ ‖P M * (z K) ^ M‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
        ((summable_norm_pow_mul_geometric_of_norm_lt_one 1 hnorm_z).mul_left Dsum)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hzK0]
      have h1 : |P M| * (z K) ^ M ≤ ((M : ℝ) * Dsum) * (z K) ^ M :=
        mul_le_mul_of_nonneg_right (hP_bdd M) (pow_nonneg hzK0.le M)
      simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hzK0, mul_comm, mul_left_comm,
        mul_assoc] using h1
    have hsum_P : Summable fun M : ℕ ↦ P M * (z K) ^ M := hsum_P_norm.of_norm
    have hsum_P_succ : Summable fun m : ℕ ↦ P (m + 1) * (z K) ^ (m + 1) :=
      (summable_nat_add_iff 1).mpr hsum_P
    have hsum_P_shift : Summable fun m : ℕ ↦ P m * (z K) ^ (m + 1) := by
      have : (fun m : ℕ ↦ P m * (z K) ^ (m + 1)) = fun m ↦ z K * (P m * (z K) ^ m) :=
        funext fun m ↦ by ring
      rw [this]
      exact hsum_P.mul_left (z K)
    have hsum_U : Summable fun n : ℕ ↦ U n * (z K) ^ n :=
      (summable_norm_bounded_mul_pow hU_bdd hzK0.le hzK1).of_norm
    have hU_split : (∑' n : ℕ, U n * (z K) ^ n) = ∑' m : ℕ, U (m + 1) * (z K) ^ (m + 1) := by
      have h0 := hsum_U.tsum_eq_zero_add
      rw [hU0, zero_mul, zero_add] at h0
      exact h0
    have hP_split : (∑' M : ℕ, P M * (z K) ^ M) = ∑' m : ℕ, P (m + 1) * (z K) ^ (m + 1) := by
      have h0 := hsum_P.tsum_eq_zero_add
      rw [hP0, zero_mul, zero_add] at h0
      exact h0
    rw [hU_split]
    have hcongr : (∑' m : ℕ, U (m + 1) * (z K) ^ (m + 1)) =
        ∑' m : ℕ, (P (m + 1) * (z K) ^ (m + 1) - P m * (z K) ^ (m + 1)) := by
      refine tsum_congr fun m ↦ ?_
      rw [← hP_step m]
      ring
    rw [hcongr, hsum_P_succ.tsum_sub hsum_P_shift]
    have hmul_z : (∑' m : ℕ, P m * (z K) ^ (m + 1)) = z K * ∑' m : ℕ, P m * (z K) ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ by ring
    rw [hmul_z, ← hP_split]
    ring
  have hσ_ps_tend : Tendsto (fun K : ℕ ↦ σ * ∑' n : ℕ, U n * (z K) ^ n) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_atTop]
    obtain ⟨M₁, hM₁⟩ :=
      Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hσ_tend (max B 0 + 1))
    let F_fin : ℝ := ∑ M ∈ Finset.range M₁, |P M|
    have hfin_lim : Tendsto (fun K : ℕ ↦ (1 - z K) * F_fin) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz_lim).mul_const F_fin
    have htail_lim : Tendsto (fun K : ℕ ↦ (max B 0 + 1) * (z K) ^ M₁) atTop
        (𝓝 (max B 0 + 1)) := by
      simpa using (hz_lim.pow M₁).const_mul (max B 0 + 1)
    have hdiff_lim :
        Tendsto (fun K : ℕ ↦ (max B 0 + 1) * (z K) ^ M₁ - (1 - z K) * F_fin) atTop
          (𝓝 (max B 0 + 1)) := by
      simpa using htail_lim.sub hfin_lim
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff_lim (1 / 2) (by norm_num)
    refine ⟨N₂, fun K hK ↦ ?_⟩
    have hzK0 : 0 < z K := hz0 K
    have hzK1 : z K < 1 := hz1 K
    have h1z_pos : 0 < 1 - z K := sub_pos.mpr hzK1
    have hnorm_z : ‖z K‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hzK0] using hzK1
    have hsum_P_norm : Summable fun M : ℕ ↦ ‖P M * (z K) ^ M‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
        ((summable_norm_pow_mul_geometric_of_norm_lt_one 1 hnorm_z).mul_left Dsum)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hzK0]
      have h1 : |P M| * (z K) ^ M ≤ ((M : ℝ) * Dsum) * (z K) ^ M :=
        mul_le_mul_of_nonneg_right (hP_bdd M) (pow_nonneg hzK0.le M)
      simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hzK0, mul_comm, mul_left_comm,
        mul_assoc] using h1
    have hsum_σP : Summable fun M : ℕ ↦ (σ * P M) * (z K) ^ M := by
      have : (fun M : ℕ ↦ (σ * P M) * (z K) ^ M) = fun M ↦ σ * (P M * (z K) ^ M) :=
        funext fun M ↦ by ring
      rw [this]
      exact hsum_P_norm.of_norm.mul_left σ
    have hsplit :
        ∑ M ∈ Finset.range M₁, (σ * P M) * (z K) ^ M +
            ∑' k : ℕ, (σ * P (M₁ + k)) * (z K) ^ (M₁ + k) =
          ∑' M : ℕ, (σ * P M) * (z K) ^ M := by
      simpa [Nat.add_comm] using hsum_σP.sum_add_tsum_nat_add M₁
    have hhead_lb : -F_fin ≤ ∑ M ∈ Finset.range M₁, (σ * P M) * (z K) ^ M := by
      have hab : |∑ M ∈ Finset.range M₁, (σ * P M) * (z K) ^ M| ≤ F_fin := by
        calc
          |∑ M ∈ Finset.range M₁, (σ * P M) * (z K) ^ M|
              ≤ ∑ M ∈ Finset.range M₁, |(σ * P M) * (z K) ^ M| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ M ∈ Finset.range M₁, |P M| := by
                refine Finset.sum_le_sum fun M _ ↦ ?_
                rw [abs_mul, abs_mul, abs_pow, abs_of_pos hzK0]
                have hσ1 : |σ| = 1 := by rcases hσ_sign with rfl | rfl <;> norm_num
                rw [hσ1, one_mul]
                exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hzK0.le hzK1.le)
      linarith [neg_abs_le (∑ M ∈ Finset.range M₁, (σ * P M) * (z K) ^ M)]
    have hsum_dom : Summable fun k : ℕ ↦ (max B 0 + 1) * (z K) ^ (M₁ + k) := by
      simpa [pow_add, mul_assoc] using ((summable_geometric_of_lt_one hzK0.le hzK1).mul_left
        ((max B 0 + 1) * (z K) ^ M₁))
    have hsum_tail : Summable fun k : ℕ ↦ (σ * P (M₁ + k)) * (z K) ^ (M₁ + k) :=
      hsum_σP.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
    have htail_lb :
        (max B 0 + 1) * (z K) ^ M₁ / (1 - z K) ≤
          ∑' k : ℕ, (σ * P (M₁ + k)) * (z K) ^ (M₁ + k) := by
      have hgeom :
          (max B 0 + 1) * (z K) ^ M₁ / (1 - z K) =
            ∑' k : ℕ, (max B 0 + 1) * (z K) ^ (M₁ + k) := by
        simp_rw [pow_add, ← mul_assoc]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hzK0.le hzK1, div_eq_mul_inv]
      rw [hgeom]
      refine hsum_dom.tsum_le_tsum (fun k ↦ ?_) hsum_tail
      exact mul_le_mul_of_nonneg_right (hM₁ (M₁ + k) (by omega)) (pow_nonneg hzK0.le _)
    have hcomb :
        (max B 0 + 1) * (z K) ^ M₁ - (1 - z K) * F_fin ≤
          σ * ∑' n : ℕ, U n * (z K) ^ n := by
      rw [hps_eq K, ← mul_assoc, mul_comm σ (1 - z K), mul_assoc]
      have hmul_σ : σ * ∑' M : ℕ, P M * (z K) ^ M =
          ∑' M : ℕ, (σ * P M) * (z K) ^ M := by
        rw [← tsum_mul_left]
        refine tsum_congr fun M ↦ by ring
      rw [hmul_σ, ← hsplit]
      have hstep : (1 - z K) * (-F_fin + (max B 0 + 1) * (z K) ^ M₁ / (1 - z K)) ≤
          (1 - z K) * (∑ M ∈ Finset.range M₁, (σ * P M) * (z K) ^ M +
            ∑' k : ℕ, (σ * P (M₁ + k)) * (z K) ^ (M₁ + k)) := by
        gcongr
      calc
        (max B 0 + 1) * (z K) ^ M₁ - (1 - z K) * F_fin
            = (1 - z K) * (-F_fin + (max B 0 + 1) * (z K) ^ M₁ / (1 - z K)) := by
              field_simp [h1z_pos.ne']; ring
        _ ≤ _ := hstep
    have hd := hN₂ K hK
    rw [Real.dist_eq] at hd
    have h_gt : max B 0 + 1 / 2 < (max B 0 + 1) * (z K) ^ M₁ - (1 - z K) * F_fin := by
      linarith [abs_sub_lt_iff.mp hd]
    linarith [le_max_left B 0]
  refine tendsto_atTop_mono (fun K ↦ ?_) hσ_ps_tend
  rcases hσ_sign with rfl | rfl
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

/-- **Derivation of the limiting period-`l` cycle equations**: if `U : ℕ → ℝ` satisfies
`U 0 = 0`, `U ∈ \mathbb{D}^0(\mathbb{N}_1)`, and an orbit `x = univAlphaOrbit G U h α x₀` is
asymptotically `l`-periodic (`x_{N l + r} → x_{\lim, r}` for each `1 ≤ r ≤ l`) with `G^0`
continuous at each `x_{\lim, r}`, then `x_{\lim}` satisfies
`IsAsympPeriodCycleEq (gZero G h α) (coeffS U l) l xlim`. -/
theorem isAsympPeriodCycleEq_of_tendsto_univAlphaOrbit {G : ℝ → ℝ} {U : ℕ → ℝ}
    (hU0 : U 0 = 0) (hUD : MemDDeltaSpace 0 U) {h α x₀ : ℝ} {l : ℕ} (hl : 1 ≤ l)
    {xlim : ℕ → ℝ}
    (hx_lim : ∀ r ∈ Finset.Icc 1 l,
      Tendsto (fun N : ℕ ↦ univAlphaOrbit G U h α x₀ (N * l + r)) atTop (𝓝 (xlim r)))
    (hG_cont : ∀ r ∈ Finset.Icc 1 l, ContinuousAt (gZero G h α) (xlim r)) :
    IsAsympPeriodCycleEq (gZero G h α) (coeffS U l) l xlim := by
  let x := univAlphaOrbit G U h α x₀
  let G0 := gZero G h α
  have hUD_pair := (memDDeltaSpace_iff _ _).mp hUD
  have hUsum_abs : Summable fun n : ℕ ↦ |U n - U (n + 1)| := by
    rw [← summable_nat_add_iff 1]
    refine hUD_pair.2.congr fun k ↦ ?_
    simp [forwardDiff_apply, abs_sub_comm]
  have hG_lim : ∀ r ∈ Finset.Icc 1 l,
      Tendsto (fun N : ℕ ↦ G0 (x (N * l + r))) atTop (𝓝 (G0 (xlim r))) :=
    fun r hr ↦ (hG_cont r hr).tendsto.comp (hx_lim r hr)
  obtain ⟨C, hC_nn, hC_le⟩ := bounded_of_tendsto_mod (a := fun n ↦ G0 (x n)) hl hG_lim
  obtain ⟨Cx, hCx_nn, hCx_le⟩ := bounded_of_tendsto_mod (a := x) hl hx_lim
  constructor
  · intro m hm0 hml
    have hm_mem : m ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨hm0, hml.le⟩
    have hm1_mem : m + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hml⟩
    have hdiff_lim :
        Tendsto (fun N : ℕ ↦ x (N * l + (m + 1)) - x (N * l + m)) atTop
          (𝓝 (xlim (m + 1) - xlim m)) :=
      (hx_lim (m + 1) hm1_mem).sub (hx_lim m hm_mem)
    have hdiff_eq : ∀ N : ℕ,
        x (N * l + (m + 1)) - x (N * l + m) =
          ∑' s : ℕ,
            (if s ≤ N * l + m then G0 (x (N * l + m - s)) * (U s - U (s + 1)) else 0) := by
      intro N
      dsimp only [x, G0]
      rw [univAlphaOrbit_apply, univAlphaOrbit_apply]
      have hsum_diff :
          (x₀ - ∑ r ∈ Finset.range (N * l + (m + 1)), gZero G h α (x r) * U (N * l + (m + 1) - r)) -
            (x₀ - ∑ r ∈ Finset.range (N * l + m), gZero G h α (x r) * U (N * l + m - r)) =
            ∑ r ∈ Finset.range (N * l + m + 1),
              gZero G h α (x r) * (U (N * l + m - r) - U (N * l + m + 1 - r)) := by
        rw [show N * l + (m + 1) = N * l + m + 1 by omega]
        have hlast : gZero G h α (x (N * l + m)) * U (N * l + m - (N * l + m)) = 0 := by
          rw [Nat.sub_self, hU0, mul_zero]
        have hsum0 :
            ∑ r ∈ Finset.range (N * l + m + 1), gZero G h α (x r) * U (N * l + m - r) =
              ∑ r ∈ Finset.range (N * l + m), gZero G h α (x r) * U (N * l + m - r) := by
          rw [Finset.sum_range_succ, hlast, add_zero]
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsum0]
        ring
      rw [hsum_diff]
      have hrefl :
          ∑ r ∈ Finset.range (N * l + m + 1),
              gZero G h α (x r) * (U (N * l + m - r) - U (N * l + m + 1 - r)) =
            ∑ s ∈ Finset.range (N * l + m + 1),
              gZero G h α (x (N * l + m - s)) * (U s - U (s + 1)) := by
        rw [← Finset.sum_range_reflect
          (fun r ↦ gZero G h α (x r) * (U (N * l + m - r) - U (N * l + m + 1 - r)))
          (N * l + m + 1)]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_le : s ≤ N * l + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hsub : N * l + m + 1 - 1 - s = N * l + m - s := by omega
        have h1 : N * l + m - (N * l + m - s) = s := by omega
        have h2 : N * l + m + 1 - (N * l + m - s) = s + 1 := by omega
        rw [hsub, h1, h2]
      rw [hrefl]
      symm
      rw [tsum_eq_sum (s := Finset.range (N * l + m + 1))]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_le : s ≤ N * l + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        simp only [hs_le, ↓reduceIte]
        rfl
      · intro s hs
        rw [Finset.mem_range, not_lt] at hs
        have hnot : ¬ (s ≤ N * l + m) := by omega
        simp only [hnot, ↓reduceIte]
    have hdom_summable : Summable fun s : ℕ ↦ C * |U s - U (s + 1)| :=
      hUsum_abs.mul_left C
    have hlim_rhs :
        Tendsto (fun N : ℕ ↦ ∑' s : ℕ,
            if s ≤ N * l + m then G0 (x (N * l + m - s)) * (U s - U (s + 1)) else 0)
          atTop
          (𝓝 (∑' s : ℕ, G0 (cycLookup xlim l m (s % l)) * (U s - U (s + 1)))) := by
      refine tendsto_tsum_of_dominated_convergence hdom_summable (fun s ↦ ?_) ?_
      · let k := s / l
        let j := s % l
        have hs_eq : s = k * l + j := by
          have := Nat.div_add_mod s l
          dsimp only [k, j]; linarith
        have hj_lt : j < l := Nat.mod_lt s hl
        have hpt :
            Tendsto (fun N : ℕ ↦ G0 (x (N * l + m - s)) * (U s - U (s + 1))) atTop
              (𝓝 (G0 (cycLookup xlim l m j) * (U s - U (s + 1)))) := by
          refine Tendsto.mul_const _ ?_
          dsimp only [cycLookup]
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]
            have hshift : Tendsto (fun N : ℕ ↦ G0 (x ((N - k) * l + m))) atTop (𝓝 (G0 (xlim m))) :=
              (hG_lim m hm_mem).comp (tendsto_sub_atTop_nat k)
            refine hshift.congr' ?_
            filter_upwards [eventually_ge_atTop k] with N hNk
            have heq : N * l + m - s = (N - k) * l + m := by
              rw [hs_eq, hj0, add_zero, Nat.sub_mul]
              have hkN : k * l ≤ N * l := Nat.mul_le_mul_right l hNk
              omega
            rw [heq]
          · simp only [hj0, ↓reduceIte]
            by_cases hjm : j < m
            · simp only [hjm, ↓reduceIte]
              have hmr : m - j ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hshift :
                  Tendsto (fun N : ℕ ↦ G0 (x ((N - k) * l + (m - j)))) atTop
                    (𝓝 (G0 (xlim (m - j)))) :=
                (hG_lim (m - j) hmr).comp (tendsto_sub_atTop_nat k)
              refine hshift.congr' ?_
              filter_upwards [eventually_ge_atTop k] with N hNk
              have heq : N * l + m - s = (N - k) * l + (m - j) := by
                rw [hs_eq, Nat.sub_mul]
                have hkN : k * l ≤ N * l := Nat.mul_le_mul_right l hNk
                omega
              rw [heq]
            · simp only [hjm, ↓reduceIte]
              have hmr : m + l - j ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hshift :
                  Tendsto (fun N : ℕ ↦ G0 (x ((N - (k + 1)) * l + (m + l - j)))) atTop
                    (𝓝 (G0 (xlim (m + l - j)))) :=
                (hG_lim (m + l - j) hmr).comp (tendsto_sub_atTop_nat (k + 1))
              refine hshift.congr' ?_
              filter_upwards [eventually_ge_atTop (k + 1)] with N hNk
              have heq : N * l + m - s = (N - (k + 1)) * l + (m + l - j) := by
                have hN_eq : N * l = (N - (k + 1)) * l + (k + 1) * l := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hNk]
                have hkl : (k + 1) * l = k * l + l := by ring
                rw [hs_eq, hN_eq, hkl]
                have hj_le : j ≤ l := hj_lt.le
                have hm_le : m ≤ j := Nat.le_of_not_lt hjm
                have hle : k * l + j ≤ (N - (k + 1)) * l + (k * l + l) + m := by
                  have h1 : k * l + j ≤ k * l + l := Nat.add_le_add_left hj_le (k * l)
                  have h2 : k * l + l ≤ (N - (k + 1)) * l + (k * l + l) := Nat.le_add_left _ _
                  have h3 : (N - (k + 1)) * l + (k * l + l) ≤
                      (N - (k + 1)) * l + (k * l + l) + m := Nat.le_add_right _ _
                  exact le_trans h1 (le_trans h2 h3)
                rw [Nat.sub_eq_iff_eq_add hle]
                have hm_add : m + l - j + j = m + l := Nat.sub_add_cancel (by omega : j ≤ m + l)
                calc
                  (N - (k + 1)) * l + (k * l + l) + m
                      = (N - (k + 1)) * l + (m + l) + k * l := by ring
                  _ = (N - (k + 1)) * l + (m + l - j + j) + k * l := by rw [hm_add]
                  _ = (N - (k + 1)) * l + (m + l - j) + (k * l + j) := by ring
              rw [heq]
        refine hpt.congr' ?_
        filter_upwards [eventually_ge_atTop (s + 1)] with N hNs
        have hle : s ≤ N * l + m := by
          have : s ≤ N * l := le_trans (by omega) (Nat.le_mul_of_pos_right N hl)
          omega
        simp only [hle, ↓reduceIte]
      · filter_upwards with N s
        split_ifs
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC_le _) (abs_nonneg _)
        · rw [norm_zero]
          exact mul_nonneg hC_nn (abs_nonneg _)
    have heq_tsum := tendsto_nhds_unique (hdiff_lim.congr fun N ↦ hdiff_eq N) hlim_rhs
    have hsplit_tsum :
        (∑' s : ℕ, G0 (cycLookup xlim l m (s % l)) * (U s - U (s + 1))) =
          coeffS U l 1 * G0 (xlim m) +
            (∑ j ∈ Finset.Ico 1 m, coeffS U l (j + 1) * G0 (xlim (m - j))) +
            (∑ j ∈ Finset.Ico m l, coeffS U l (j + 1) * G0 (xlim (m + l - j))) := by
      let e : Fin l × ℕ ≃ ℕ :=
        { toFun := fun p ↦ p.2 * l + p.1.1
          invFun := fun s ↦ (⟨s % l, Nat.mod_lt s hl⟩, s / l)
          left_inv := fun ⟨j, k⟩ ↦ by
            simp only [Prod.mk.injEq]
            constructor
            · ext; simp [Nat.mod_eq_of_lt j.2]
            · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt j.2, zero_add]
          right_inv := fun s ↦ by simp [Nat.div_add_mod'] }
      let Mlim : ℝ :=
        Finset.sup' (Finset.Icc 1 l) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hl⟩⟩ fun r ↦ |G0 (xlim r)|
      have hMlim : ∀ s : ℕ, |G0 (cycLookup xlim l m (s % l))| ≤ Mlim := by
        intro s
        have hs_mod : s % l < l := Nat.mod_lt s hl
        dsimp only [cycLookup]
        split_ifs with hj0 hjm
        · exact Finset.le_sup' (fun r ↦ |G0 (xlim r)|) hm_mem
        · exact Finset.le_sup' (fun r ↦ |G0 (xlim r)|) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · exact Finset.le_sup' (fun r ↦ |G0 (xlim r)|) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hsumm_s : Summable fun s : ℕ ↦ G0 (cycLookup xlim l m (s % l)) * (U s - U (s + 1)) := by
        refine Summable.of_norm_bounded (hUsum_abs.mul_left Mlim) fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hMlim s) (abs_nonneg _)
      have hsumm_e : Summable fun p : Fin l × ℕ ↦
          G0 (cycLookup xlim l m ((e p) % l)) * (U (e p) - U (e p + 1)) :=
        (e.summable_iff).mpr hsumm_s
      rw [← e.tsum_eq (fun s ↦ G0 (cycLookup xlim l m (s % l)) * (U s - U (s + 1)))]
      rw [hsumm_e.tsum_prod' (fun j ↦ hsumm_e.comp_injective fun a b h ↦ (Prod.mk.inj h).2),
        tsum_fintype]
      have hterm_j : ∀ j : Fin l,
          (∑' k : ℕ, G0 (cycLookup xlim l m ((e (j, k)) % l)) * (U (e (j, k)) - U (e (j, k) + 1))) =
            coeffS U l (j.1 + 1) * G0 (cycLookup xlim l m j.1) := by
        intro j
        have hmod : ∀ k : ℕ, (e (j, k)) % l = j.1 := fun k ↦ by
          dsimp only [e]; simp [Nat.mod_eq_of_lt j.2]
        have he_eq : ∀ k : ℕ, U (e (j, k)) - U (e (j, k) + 1) =
            U (l * k + (j.1 + 1) - 1) - U (l * k + (j.1 + 1)) := fun k ↦ by
          have hval : e (j, k) = k * l + j.1 := rfl
          rw [hval, mul_comm l k,
            show k * l + (j.1 + 1) - 1 = k * l + j.1 by omega,
            show k * l + (j.1 + 1) = k * l + j.1 + 1 by omega]
        simp_rw [hmod, he_eq, mul_comm _ (G0 _)]
        rw [tsum_mul_left, ← coeffS_def]
      simp_rw [hterm_j]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ coeffS U l (j + 1) * G0 (cycLookup xlim l m j)) l]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hl]
      have hIco_split : Finset.Ico 1 l = Finset.Ico 1 m ∪ Finset.Ico m l := by
        ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      have hIco_disj : Disjoint (Finset.Ico 1 m) (Finset.Ico m l) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rw [Finset.mem_Ico] at hj1 hj2; omega
      rw [hIco_split, Finset.sum_union hIco_disj, add_assoc]
      have h0 : coeffS U l (0 + 1) * G0 (cycLookup xlim l m 0) = coeffS U l 1 * G0 (xlim m) := by
        simp [cycLookup]
      have h1 :
          ∑ j ∈ Finset.Ico 1 m, coeffS U l (j + 1) * G0 (cycLookup xlim l m j) =
            ∑ j ∈ Finset.Ico 1 m, coeffS U l (j + 1) * G0 (xlim (m - j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        simp [cycLookup, show j ≠ 0 by omega, hj.2]
      have h2 :
          ∑ j ∈ Finset.Ico m l, coeffS U l (j + 1) * G0 (cycLookup xlim l m j) =
            ∑ j ∈ Finset.Ico m l, coeffS U l (j + 1) * G0 (xlim (m + l - j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        simp [cycLookup, show j ≠ 0 by omega, show ¬ (j < m) by omega]
      rw [h0, h1, h2]
    exact heq_tsum.trans hsplit_tsum
  · by_contra hS_ne
    let S : ℝ := ∑ j ∈ Finset.Icc 1 l, G0 (xlim j)
    let z : ℕ → ℝ := fun K ↦ 1 - ((K : ℝ) + 2)⁻¹
    have hz0 : ∀ K : ℕ, 0 < z K := fun K ↦ by
      dsimp only [z]
      have h2 : (2 : ℝ) ≤ (K : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      have hinv : ((K : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have hz1 : ∀ K : ℕ, z K < 1 := fun K ↦ by
      dsimp only [z]
      have : 0 < ((K : ℝ) + 2)⁻¹ := by positivity
      linarith
    have hz_lim : Tendsto z atTop (𝓝 1) := by
      have hinv : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [z] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    let Dsum : ℝ := ∑' n : ℕ, |U n - U (n + 1)|
    have hU_bdd : ∀ n : ℕ, |U n| ≤ Dsum := by
      intro n
      have htel : U 0 - U n = ∑ k ∈ Finset.range n, (U k - U (k + 1)) := by
        induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
      have habs : |U n| = |U 0 - U n| := by rw [hU0, zero_sub, abs_neg]
      rw [habs, htel]
      calc
        |∑ k ∈ Finset.range n, (U k - U (k + 1))|
            ≤ ∑ k ∈ Finset.range n, |U k - U (k + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ Dsum := hUsum_abs.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    have hG_ps :
        Tendsto (fun K : ℕ ↦ (1 - z K) * ∑' k : ℕ, G0 (x k) * (z K) ^ k) atTop
          (𝓝 (S / (l : ℝ))) :=
      tendsto_one_sub_mul_tsum_pow_periodic hl hG_lim (fun K ↦ (hz0 K).le) hz1 hz_lim
    have hx_ps :
        Tendsto (fun K : ℕ ↦ (1 - z K) * ∑' n : ℕ, x n * (z K) ^ n) atTop
          (𝓝 ((∑ r ∈ Finset.Icc 1 l, xlim r) / (l : ℝ))) :=
      tendsto_one_sub_mul_tsum_pow_periodic hl hx_lim (fun K ↦ (hz0 K).le) hz1 hz_lim
    have hprod_eq : ∀ K : ℕ,
        ((1 - z K) * ∑' k : ℕ, G0 (x k) * (z K) ^ k) * (∑' m : ℕ, U m * (z K) ^ m) =
          x₀ - (1 - z K) * ∑' n : ℕ, x n * (z K) ^ n := by
      intro K
      have hzK0 : 0 ≤ z K := (hz0 K).le
      have hzK1 : z K < 1 := hz1 K
      have hf_norm : Summable fun k : ℕ ↦ ‖G0 (x k) * (z K) ^ k‖ :=
        summable_norm_bounded_mul_pow hC_le hzK0 hzK1
      have hg_norm : Summable fun m : ℕ ↦ ‖U m * (z K) ^ m‖ :=
        summable_norm_bounded_mul_pow hU_bdd hzK0 hzK1
      have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
      have hterm : ∀ n : ℕ,
          (∑ kl ∈ Finset.antidiagonal n,
              (G0 (x kl.1) * (z K) ^ kl.1) * (U kl.2 * (z K) ^ kl.2)) =
            (x₀ - x n) * (z K) ^ n := by
        intro n
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          fun k m ↦ (G0 (x k) * (z K) ^ k) * (U m * (z K) ^ m)]
        rw [Finset.sum_range_succ, Nat.sub_self, hU0, zero_mul, mul_zero, add_zero]
        have hpow_k :
            ∑ k ∈ Finset.range n, (G0 (x k) * (z K) ^ k) * (U (n - k) * (z K) ^ (n - k)) =
              (∑ k ∈ Finset.range n, G0 (x k) * U (n - k)) * (z K) ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := (Finset.mem_range.mp hk).le
          calc
            (G0 (x k) * (z K) ^ k) * (U (n - k) * (z K) ^ (n - k))
                = (G0 (x k) * U (n - k)) * ((z K) ^ k * (z K) ^ (n - k)) := by ring
            _ = (G0 (x k) * U (n - k)) * (z K) ^ (k + (n - k)) := by rw [pow_add]
            _ = (G0 (x k) * U (n - k)) * (z K) ^ n := by rw [Nat.add_sub_cancel' hkn]
        rw [hpow_k]
        have hx_n : x n = x₀ - ∑ k ∈ Finset.range n, G0 (x k) * U (n - k) :=
          univAlphaOrbit_apply G U h α x₀ n
        have hsum_eq : ∑ k ∈ Finset.range n, G0 (x k) * U (n - k) = x₀ - x n := by linarith
        rw [hsum_eq]
      simp_rw [hterm] at hcauchy
      have hsum_x0 : Summable fun n : ℕ ↦ x₀ * (z K) ^ n :=
        (summable_geometric_of_lt_one hzK0 hzK1).mul_left x₀
      have hsum_x : Summable fun n : ℕ ↦ x n * (z K) ^ n :=
        (summable_norm_bounded_mul_pow hCx_le hzK0 hzK1).of_norm
      have hrhs : (∑' n : ℕ, (x₀ - x n) * (z K) ^ n) =
          x₀ * (1 - z K)⁻¹ - ∑' n : ℕ, x n * (z K) ^ n := by
        have hsub : (∑' n : ℕ, (x₀ - x n) * (z K) ^ n) =
            (∑' n : ℕ, x₀ * (z K) ^ n) - ∑' n : ℕ, x n * (z K) ^ n := by
          rw [← hsum_x0.tsum_sub hsum_x]
          refine tsum_congr fun n ↦ by ring
        rw [hsub, tsum_mul_left, tsum_geometric_of_lt_one hzK0 hzK1]
      have h1z_ne : 1 - z K ≠ 0 := (sub_pos.mpr hzK1).ne'
      calc
        ((1 - z K) * ∑' k : ℕ, G0 (x k) * (z K) ^ k) * (∑' m : ℕ, U m * (z K) ^ m)
            = (1 - z K) * ((∑' k : ℕ, G0 (x k) * (z K) ^ k) * (∑' m : ℕ, U m * (z K) ^ m)) := by
              ring
        _ = (1 - z K) * (x₀ * (1 - z K)⁻¹ - ∑' n : ℕ, x n * (z K) ^ n) := by
              rw [hcauchy, hrhs]
        _ = x₀ - (1 - z K) * ∑' n : ℕ, x n * (z K) ^ n := by
              field_simp [h1z_ne]
    have hSl_ne : S / (l : ℝ) ≠ 0 := div_ne_zero hS_ne (Nat.cast_ne_zero.mpr (by omega))
    have hU_ps_conv :
        Tendsto (fun K : ℕ ↦ ∑' m : ℕ, U m * (z K) ^ m) atTop
          (𝓝 ((x₀ - (∑ r ∈ Finset.Icc 1 l, xlim r) / (l : ℝ)) / (S / (l : ℝ)))) := by
      have hratio :
          Tendsto
            (fun K : ℕ ↦
              (x₀ - (1 - z K) * ∑' n : ℕ, x n * (z K) ^ n) /
                ((1 - z K) * ∑' k : ℕ, G0 (x k) * (z K) ^ k))
            atTop (𝓝 ((x₀ - (∑ r ∈ Finset.Icc 1 l, xlim r) / (l : ℝ)) / (S / (l : ℝ)))) :=
        ((tendsto_const_nhds (x := x₀)).sub hx_ps).div hG_ps hSl_ne
      have hne_ev : ∀ᶠ K : ℕ in atTop,
          (1 - z K) * ∑' k : ℕ, G0 (x k) * (z K) ^ k ≠ 0 := by
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hG_ps (|S / (l : ℝ)| / 2)
          (div_pos (abs_pos.mpr hSl_ne) two_pos)
        filter_upwards [eventually_ge_atTop K₀] with K hK h0
        have hd := hK₀ K hK
        rw [Real.dist_eq, h0, zero_sub, abs_neg] at hd
        have hpos_abs : 0 < |S / (l : ℝ)| := abs_pos.mpr hSl_ne
        linarith
      refine hratio.congr' ?_
      filter_upwards [hne_ev] with K hKne
      rw [← hprod_eq K, mul_div_cancel_left₀ _ hKne]
    have hU_abs_conv := hU_ps_conv.abs
    have hU_abs_div := tendsto_abs_ps_atTop_of_memDDeltaSpace hU0 hUD hz0 hz1 hz_lim
    exact not_tendsto_atTop_of_tendsto_nhds hU_abs_conv hU_abs_div

/-- **Specialization to the Caputo fractional difference map**: for `0 < α < 1`, if a Caputo
orbit `x = univAlphaOrbit G (fun n ↦ caputoKernel α n) h α x₀` is asymptotically `l`-periodic
with `G^0` continuous at each limit point, then `x_{\lim}` satisfies the limiting equations
with coefficients `caputoS α l`. -/
theorem isAsympPeriodCycleEq_of_tendsto_caputoOrbit {G : ℝ → ℝ} {h α x₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {l : ℕ} (hl : 1 ≤ l) {xlim : ℕ → ℝ}
    (hx_lim : ∀ r ∈ Finset.Icc 1 l,
      Tendsto (fun N : ℕ ↦
        univAlphaOrbit G (fun n : ℕ ↦ caputoKernel α (n : ℤ)) h α x₀ (N * l + r))
        atTop (𝓝 (xlim r)))
    (hG_cont : ∀ r ∈ Finset.Icc 1 l, ContinuousAt (gZero G h α) (xlim r)) :
    IsAsympPeriodCycleEq (gZero G h α) (caputoS α l) l xlim :=
  isAsympPeriodCycleEq_of_tendsto_univAlphaOrbit (by simp)
    (caputoKernel_memDDeltaSpace hα0 hα1) hl hx_lim hG_cont

end Papers.arxiv_2209_15462
