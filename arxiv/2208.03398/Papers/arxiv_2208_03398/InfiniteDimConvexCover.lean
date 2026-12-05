module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Geometric Approach For
   Majorizing Measures", arXiv:2208.03398, https://arxiv.org/abs/2208.03398. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03398.InfiniteDimSetup
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Covering-Number Upper Bound on `conv(counterSet)` in `ℓ¹(ℕ)`

This module establishes finiteness and polynomial-in-`ε⁻¹` log-covering-number upper bounds for
`convexHull ℝ counterSet` in `L1Seq = ℓ¹(ℕ, ℝ)` for Section 5 of Shih-Yu Chang,
*Geometric Approach For Majorizing Measures* (`arXiv:2208.03398`,
`GeometricApproach_GC_v2.tex`), under standard Lean axioms.

## Main declarations

- `coveringNumber_convexHull_ne_top` and `externalCoveringNumber_convexHull_ne_top`: finiteness of
  internal and external `ε`-covering numbers of `conv(counterSet)` for every `ε > 0`.
- `cHi`, `cHi_pos`, and `coveringNumber_convexHull_upper_small`: explicit upper bound
  `log N(conv(counterSet), ε) ≤ cHi * ε ^ (-29/12)` for `0 < ε ≤ 1/64`.
- `coveringNumber_convexHull_le_one_of_le_one` and
  `externalCoveringNumber_convexHull_le_one_of_le_one`: single-ball cover persistence from
  `counterSet` to `conv(counterSet)`.

## Source correspondence

- `\label{sec:Infinite Dimensional T Discussions}` (`GeometricApproach_GC_v2.tex:467-528`):
  covering-number upper estimate for `T_h` used to refute `\label{thm:the existence of L}`.

## Mathematical notes

See `InfiniteDimRefutation.lean` and `README.md#formalization-notes` for the formal refutation of
Theorem 4 (`\label{thm:the existence of L}`).
-/

open scoped ENNReal NNReal Topology
open Filter Metric Set

namespace Papers.arxiv_2208_03398

public section

private lemma summable_abs_sub_l1 (x y : L1Seq) :
    Summable (fun i : ℕ ↦ |x i - y i|) := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  have h := lp.memℓp (x - y)
  rw [memℓp_gen_iff hp] at h
  simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h

private lemma summable_abs_l1_local (x : L1Seq) :
    Summable (fun i : ℕ ↦ |x i|) := by
  simpa using summable_abs_sub_l1 x 0

private lemma lp_sum_apply {α : Type*} (s : Finset α) (f : α → L1Seq) (i : ℕ) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma tsum_nat_eq_even_add_odd_local {f : ℕ → ℝ} (hf : Summable f) :
    ∑' i : ℕ, f i = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have heven : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (fun _ _ h ↦ by omega)
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.comp_injective (fun _ _ h ↦ by omega)
  have hpair : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) := heven.add hodd
  rw [← heven.tsum_add hodd]
  have hlim1 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (2 * n), f i) atTop (𝓝 (∑' i, f i)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone
      (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
  have hlim2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)))
      atTop (𝓝 (∑' k, (f (2 * k) + f (2 * k + 1)))) :=
    hpair.hasSum.tendsto_sum_nat
  have heq : ∀ n : ℕ,
      ∑ i ∈ Finset.range (2 * n), f i = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
  exact tendsto_nhds_unique hlim1 (by simpa [heq] using hlim2)

private def convexSuperset : Set L1Seq :=
  {x : L1Seq |
    (∀ k : ℕ, 0 ≤ x (2 * k)) ∧
    (∀ s : Finset ℕ, ∑ k ∈ s, x (2 * k) / seqA k ≤ 1) ∧
    (∀ k : ℕ, 0 ≤ x (2 * k + 1) ∧ x (2 * k + 1) ≤ seqC k)}

private lemma convex_convexSuperset : Convex ℝ convexSuperset := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  refine ⟨fun k ↦ ?_, fun s ↦ ?_, fun k ↦ ?_⟩
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx1 k)) (mul_nonneg hb (hy1 k))
  · calc
      ∑ k ∈ s, (a • x + b • y) (2 * k) / seqA k
          = a * (∑ k ∈ s, x (2 * k) / seqA k) + b * (∑ k ∈ s, y (2 * k) / seqA k) := by
            simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              add_div, mul_div_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx2 s) ha)
              (mul_le_mul_of_nonneg_left (hy2 s) hb)
      _ = 1 := by linarith
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hx3 k).1) (mul_nonneg hb (hy3 k).1), ?_⟩
    calc
      a * x (2 * k + 1) + b * y (2 * k + 1)
          ≤ a * seqC k + b * seqC k :=
            add_le_add (mul_le_mul_of_nonneg_left (hx3 k).2 ha)
              (mul_le_mul_of_nonneg_left (hy3 k).2 hb)
      _ = seqC k := by linear_combination seqC k * hab

private lemma counterSet_subset_convexSuperset : counterSet ⊆ convexSuperset := by
  intro x hx
  rw [mem_counterSet_iff] at hx
  rcases hx with hx1 | hx2
  · rcases mem_counterT1_iff.mp hx1 with rfl | ⟨j, rfl⟩
    · refine ⟨fun _ ↦ le_rfl, fun s ↦ by simp, fun k ↦ ⟨le_rfl, (seqC_pos k).le⟩⟩
    · refine ⟨fun k ↦ ?_, fun s ↦ ?_, fun k ↦ ?_⟩
      · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply]
        split_ifs <;> simp [(seqA_pos j).le]
      · have hterm : ∀ k ∈ s, (seqA j • l1Basis (2 * j)) (2 * k) / seqA k =
            if k = j then 1 else 0 := fun k _ ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply]
          by_cases hkj : k = j
          · subst hkj; simp [(seqA_pos k).ne']
          · have hne : 2 * k ≠ 2 * j := by omega
            simp [hkj, hne]
        rw [Finset.sum_congr rfl hterm]
        simp only [Finset.sum_ite_eq']
        split_ifs <;> norm_num
      · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply,
          ite_eq_right_iff.mpr (by omega), mul_zero]
        exact ⟨le_rfl, (seqC_pos k).le⟩
  · rw [mem_counterT2_iff] at hx2
    refine ⟨fun k ↦ by simp [hx2.1 k], fun s ↦ by simp [hx2.1], hx2.2⟩

private lemma convexHull_counterSet_subset_convexSuperset :
    convexHull ℝ counterSet ⊆ convexSuperset :=
  convexHull_min counterSet_subset_convexSuperset convex_convexSuperset

private lemma convexSuperset_even_le_one {x : L1Seq} (hx : x ∈ convexSuperset) (k : ℕ) :
    x (2 * k) ≤ 1 := by
  have h1 := hx.2.1 {k}
  rw [Finset.sum_singleton, div_le_one (seqA_pos k)] at h1
  exact h1.trans (seqA_le_one k)

private lemma convexSuperset_even_tail_le {x : L1Seq} (hx : x ∈ convexSuperset) (K : ℕ) :
    ∑' m : ℕ, |x (2 * (m + K))| ≤ seqA K := by
  have hsum : Summable (fun m : ℕ ↦ |x (2 * (m + K))|) := by
    have heven : Summable (fun k : ℕ ↦ |x (2 * k)|) :=
      (summable_abs_l1_local x).comp_injective (fun _ _ h ↦ by omega)
    exact (summable_nat_add_iff K).mpr heven
  refine hsum.tsum_le_of_sum_range_le fun n ↦ ?_
  let s : Finset ℕ := (Finset.range n).image (fun m ↦ m + K)
  have hle : ∑ m ∈ Finset.range n, |x (2 * (m + K))| ≤
      (∑ k ∈ s, x (2 * k) / seqA k) * seqA K := by
    have hterm : ∀ m ∈ Finset.range n, |x (2 * (m + K))| ≤
        (x (2 * (m + K)) / seqA (m + K)) * seqA K := fun m _ ↦ by
      rw [abs_of_nonneg (hx.1 (m + K))]
      have hdiv : 0 ≤ x (2 * (m + K)) / seqA (m + K) :=
        div_nonneg (hx.1 (m + K)) (seqA_pos _).le
      calc
        x (2 * (m + K)) = (x (2 * (m + K)) / seqA (m + K)) * seqA (m + K) := by
          rw [div_mul_cancel₀ _ (seqA_pos _).ne']
        _ ≤ (x (2 * (m + K)) / seqA (m + K)) * seqA K :=
          mul_le_mul_of_nonneg_left (seqA_anti (Nat.le_add_left K m)) hdiv
    have hsum_img : ∑ m ∈ Finset.range n, (x (2 * (m + K)) / seqA (m + K)) * seqA K =
        (∑ k ∈ s, x (2 * k) / seqA k) * seqA K := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_image (f := fun k ↦ x (2 * k) / seqA k) (fun _ _ _ _ h ↦ by omega)]
    exact (Finset.sum_le_sum hterm).trans_eq hsum_img
  calc
    ∑ m ∈ Finset.range n, |x (2 * (m + K))|
        ≤ (∑ k ∈ s, x (2 * k) / seqA k) * seqA K := hle
    _ ≤ 1 * seqA K := mul_le_mul_of_nonneg_right (hx.2.1 s) (seqA_pos K).le
    _ = seqA K := one_mul _

private noncomputable def evenGridPt (K M₁ : ℕ) (a : Fin K → Fin (M₁ + 1)) : L1Seq :=
  ∑ j : Fin K, (((a j : ℕ) : ℝ) / (M₁ : ℝ)) • l1Basis (2 * (j : ℕ))

private lemma evenGridPt_apply_odd (K M₁ : ℕ) (a : Fin K → Fin (M₁ + 1)) (k : ℕ) :
    evenGridPt K M₁ a (2 * k + 1) = 0 := by
  classical
  rw [evenGridPt, lp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply,
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma evenGridPt_apply_even_lt (K M₁ : ℕ) (a : Fin K → Fin (M₁ + 1)) (j : Fin K) :
    evenGridPt K M₁ a (2 * (j : ℕ)) = ((a j : ℕ) : ℝ) / (M₁ : ℝ) := by
  classical
  rw [evenGridPt, lp_sum_apply]
  have hterm : ∀ i : Fin K,
      ((((a i : ℕ) : ℝ) / (M₁ : ℝ)) • l1Basis (2 * (i : ℕ))) (2 * (j : ℕ)) =
        if i = j then ((a j : ℕ) : ℝ) / (M₁ : ℝ) else 0 := fun i ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : 2 * (j : ℕ) ≠ 2 * (i : ℕ) := fun h ↦ hij (Fin.ext (by omega))
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
      simp [hij]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

private lemma evenGridPt_apply_even_ge (K M₁ : ℕ) (a : Fin K → Fin (M₁ + 1)) {k : ℕ}
    (hk : K ≤ k) : evenGridPt K M₁ a (2 * k) = 0 := by
  classical
  rw [evenGridPt, lp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply,
    ite_eq_right_iff.mpr (by omega), mul_zero]

private noncomputable def oddGridPt (N m : ℕ) (b : Fin N → Fin m) : L1Seq :=
  ∑ j : Fin N, (((b j : ℕ) : ℝ) / (m : ℝ) * seqC j) • l1Basis (2 * (j : ℕ) + 1)

private lemma oddGridPt_apply_even (N m : ℕ) (b : Fin N → Fin m) (k : ℕ) :
    oddGridPt N m b (2 * k) = 0 := by
  classical
  rw [oddGridPt, lp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply,
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma oddGridPt_apply_odd_lt (N m : ℕ) (b : Fin N → Fin m) (j : Fin N) :
    oddGridPt N m b (2 * (j : ℕ) + 1) = ((b j : ℕ) : ℝ) / (m : ℝ) * seqC j := by
  classical
  rw [oddGridPt, lp_sum_apply]
  have hterm : ∀ i : Fin N,
      ((((b i : ℕ) : ℝ) / (m : ℝ) * seqC i) • l1Basis (2 * (i : ℕ) + 1)) (2 * (j : ℕ) + 1) =
        if i = j then ((b j : ℕ) : ℝ) / (m : ℝ) * seqC j else 0 := fun i ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : 2 * (j : ℕ) + 1 ≠ 2 * (i : ℕ) + 1 := fun h ↦ hij (Fin.ext (by omega))
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
      simp [hij]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

private lemma oddGridPt_apply_odd_ge (N m : ℕ) (b : Fin N → Fin m) {k : ℕ} (hk : N ≤ k) :
    oddGridPt N m b (2 * k + 1) = 0 := by
  classical
  rw [oddGridPt, lp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply,
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma exists_unit_grid_coord {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {M₁ : ℕ}
    (hM₁ : 1 ≤ M₁) :
    ∃ q : Fin (M₁ + 1), |t - ((q : ℕ) : ℝ) / (M₁ : ℝ)| ≤ 1 / (M₁ : ℝ) := by
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  let idx : ℕ := ⌊(M₁ : ℝ) * t⌋₊
  have hidx_real : (idx : ℝ) ≤ (M₁ : ℝ) * t := Nat.floor_le (by positivity)
  have hidx_le : idx ≤ M₁ := by
    have h1 : (idx : ℝ) ≤ (M₁ : ℝ) := hidx_real.trans (by nlinarith)
    exact Nat.cast_le.mp h1
  refine ⟨⟨idx, Nat.lt_succ_of_le hidx_le⟩, ?_⟩
  have hlt : (M₁ : ℝ) * t < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : ((idx : ℕ) : ℝ) / (M₁ : ℝ) ≤ t := (div_le_iff₀ hM₁_pos).mpr (by linarith)
  have hhi : t ≤ ((idx : ℕ) : ℝ) / (M₁ : ℝ) + 1 / (M₁ : ℝ) := by
    have h1 : t < ((idx : ℝ) + 1) / (M₁ : ℝ) := (lt_div_iff₀ hM₁_pos).mpr (by linarith)
    linarith [show ((idx : ℝ) + 1) / (M₁ : ℝ) = (idx : ℝ) / (M₁ : ℝ) + 1 / (M₁ : ℝ) by ring]
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma exists_scaled_grid_coord {t c : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t) (htc : t ≤ c)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : Fin m, |t - ((q : ℕ) : ℝ) / (m : ℝ) * c| ≤ c / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let idx : ℕ := min (m - 1) ⌊(t / c) * (m : ℝ)⌋₊
  have hidx_lt : idx < m := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hm zero_lt_one)
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  by_cases hle : ⌊(t / c) * (m : ℝ)⌋₊ ≤ m - 1
  · have hidx : idx = ⌊(t / c) * (m : ℝ)⌋₊ := min_eq_right hle
    have h1 : (idx : ℝ) ≤ (t / c) * (m : ℝ) := by rw [hidx]; exact Nat.floor_le (by positivity)
    have h2 : (t / c) * (m : ℝ) < (idx : ℝ) + 1 := by rw [hidx]; exact Nat.lt_floor_add_one _
    have hlower : ((idx : ℝ) / (m : ℝ)) * c ≤ t := by
      have h' := (mul_le_mul_iff_left₀ hc).mpr ((div_le_iff₀ hm_pos).mpr h1)
      rwa [div_mul_cancel₀ _ hc.ne'] at h'
    have hupper : t ≤ ((idx : ℝ) / (m : ℝ)) * c + c / (m : ℝ) := by
      have h' : t / c ≤ ((idx : ℝ) + 1) / (m : ℝ) := ((lt_div_iff₀ hm_pos).mpr h2).le
      have h'' := (mul_le_mul_iff_left₀ hc).mpr h'
      rw [div_mul_cancel₀ _ hc.ne'] at h''
      linarith [show ((idx : ℝ) + 1) / (m : ℝ) * c = (idx : ℝ) / (m : ℝ) * c + c / (m : ℝ) by ring]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · push Not at hle
    have hidx : idx = m - 1 := min_eq_left hle.le
    have hfl : (m : ℝ) ≤ (t / c) * (m : ℝ) :=
      le_trans (Nat.cast_le.mpr (by omega : m ≤ ⌊(t / c) * (m : ℝ)⌋₊))
        (Nat.floor_le (by positivity))
    have hidx_cast : (idx : ℝ) = (m : ℝ) - 1 := by rw [hidx, Nat.cast_sub hm, Nat.cast_one]
    have hlower : ((idx : ℝ) / (m : ℝ)) * c ≤ t := by
      have h1 : ((m : ℝ) - 1) / (m : ℝ) ≤ t / c := (div_le_iff₀ hm_pos).mpr (by linarith)
      have h' := (mul_le_mul_iff_left₀ hc).mpr h1
      rw [div_mul_cancel₀ _ hc.ne', ← hidx_cast] at h'
      exact h'
    rw [abs_of_nonneg (by linarith)]
    have hcalc : ((idx : ℝ) / (m : ℝ)) * c = c - c / (m : ℝ) := by
      rw [hidx_cast]; field_simp [hm_pos.ne']
    linarith

private lemma externalCoveringNumber_convexHull_grid {K M₁ N m : ℕ}
    (hM₁ : 1 ≤ M₁) (hN : 1 ≤ N) (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η)
    (h_even_head_bd : (K : ℝ) / (M₁ : ℝ) ≤ η / 4)
    (h_even_tail_bd : seqA K ≤ η / 4)
    (h_odd_head_bd : (∑' j : ℕ, seqC j) / (m : ℝ) ≤ η / 4)
    (h_odd_tail_bd : (5 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) ≤ η / 4) :
    Metric.externalCoveringNumber (Real.toNNReal η) (convexHull ℝ counterSet) ≤
      (((M₁ + 1) ^ K * m ^ N : ℕ) : ℕ∞) := by
  classical
  let grid : (Fin K → Fin (M₁ + 1)) × (Fin N → Fin m) → L1Seq :=
    fun p ↦ evenGridPt K M₁ p.1 + oddGridPt N m p.2
  have hF_card : (Finset.univ.image grid).card ≤ (M₁ + 1) ^ K * m ^ N := by
    calc
      (Finset.univ.image grid).card
          ≤ (Finset.univ : Finset ((Fin K → Fin (M₁ + 1)) × (Fin N → Fin m))).card :=
            Finset.card_image_le
      _ = (M₁ + 1) ^ K * m ^ N := by simp [Fintype.card_pi]
  have hF_cov :
      Metric.IsCover (Real.toNNReal η) (convexHull ℝ counterSet)
        ((Finset.univ.image grid : Finset L1Seq) : Set L1Seq) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx_hull
    have hx : x ∈ convexSuperset := convexHull_counterSet_subset_convexSuperset hx_hull
    choose a ha using fun j : Fin K ↦
      exists_unit_grid_coord (hx.1 j) (convexSuperset_even_le_one hx j) hM₁
    choose b hb using fun j : Fin N ↦
      exists_scaled_grid_coord (seqC_pos j) (hx.2.2 j).1 (hx.2.2 j).2 hm
    refine mem_iUnion₂.mpr ⟨grid (a, b),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem grid (Finset.mem_univ (a, b))), ?_⟩
    rw [mem_closedBall, Real.coe_toNNReal η hη.le, dist_eq_norm, norm_sub_l1_eq_tsum]
    have hs := summable_abs_sub_l1 x (grid (a, b))
    rw [tsum_nat_eq_even_add_odd_local hs]
    have heven_sum : Summable (fun k : ℕ ↦ |x (2 * k) - grid (a, b) (2 * k)|) :=
      hs.comp_injective (fun _ _ h ↦ by omega)
    have hodd_sum : Summable (fun k : ℕ ↦ |x (2 * k + 1) - grid (a, b) (2 * k + 1)|) :=
      hs.comp_injective (fun _ _ h ↦ by omega)
    have hy_even : ∀ k : ℕ, grid (a, b) (2 * k) = evenGridPt K M₁ a (2 * k) := fun k ↦ by
      simp [grid, oddGridPt_apply_even]
    have hy_odd : ∀ k : ℕ, grid (a, b) (2 * k + 1) = oddGridPt N m b (2 * k + 1) := fun k ↦ by
      simp [grid, evenGridPt_apply_odd]
    have h_even_head : ∑ j ∈ Finset.range K, |x (2 * j) - grid (a, b) (2 * j)| ≤ η / 4 := by
      have h1 : ∑ j ∈ Finset.range K, |x (2 * j) - grid (a, b) (2 * j)| ≤
          ∑ _j ∈ Finset.range K, (1 / (M₁ : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjK : j < K := Finset.mem_range.mp hj
        rw [hy_even j]
        simpa [evenGridPt_apply_even_lt K M₁ a ⟨j, hjK⟩] using ha ⟨j, hjK⟩
      have h2 : ∑ _j ∈ Finset.range K, (1 / (M₁ : ℝ)) = (K : ℝ) / (M₁ : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact h1.trans (h2.le.trans h_even_head_bd)
    have h_even_tail :
        ∑' k : ℕ, |x (2 * (k + K)) - grid (a, b) (2 * (k + K))| ≤ η / 4 := by
      have h1 : ∑' k : ℕ, |x (2 * (k + K)) - grid (a, b) (2 * (k + K))| =
          ∑' k : ℕ, |x (2 * (k + K))| := by
        refine tsum_congr fun k ↦ ?_
        rw [hy_even, evenGridPt_apply_even_ge K M₁ a (Nat.le_add_left K k), sub_zero]
      exact h1.le.trans ((convexSuperset_even_tail_le hx K).trans h_even_tail_bd)
    have h_odd_head : ∑ j ∈ Finset.range N, |x (2 * j + 1) - grid (a, b) (2 * j + 1)| ≤ η / 4 := by
      have h1 : ∑ j ∈ Finset.range N, |x (2 * j + 1) - grid (a, b) (2 * j + 1)| ≤
          ∑ j ∈ Finset.range N, seqC j / (m : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjN : j < N := Finset.mem_range.mp hj
        rw [hy_odd j]
        simpa [oddGridPt_apply_odd_lt N m b ⟨j, hjN⟩] using hb ⟨j, hjN⟩
      have h2 : ∑ j ∈ Finset.range N, seqC j / (m : ℝ) ≤ (∑' j : ℕ, seqC j) / (m : ℝ) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right
          (summable_seqC.sum_le_tsum (Finset.range N) (fun j _ ↦ (seqC_pos j).le))
          (Nat.cast_nonneg m)
      exact h1.trans (h2.trans h_odd_head_bd)
    have h_odd_tail :
        ∑' k : ℕ, |x (2 * (k + N) + 1) - grid (a, b) (2 * (k + N) + 1)| ≤ η / 4 := by
      have hterm : ∀ k : ℕ,
          |x (2 * (k + N) + 1) - grid (a, b) (2 * (k + N) + 1)| ≤ seqC (k + N) := fun k ↦ by
        rw [hy_odd, oddGridPt_apply_odd_ge N m b (Nat.le_add_left N k), sub_zero,
          abs_of_nonneg (hx.2.2 (k + N)).1]
        exact (hx.2.2 (k + N)).2
      have htail_le : ∑' k : ℕ, |x (2 * (k + N) + 1) - grid (a, b) (2 * (k + N) + 1)| ≤
          (5 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) :=
        (((summable_nat_add_iff N).mpr hodd_sum).tsum_le_tsum hterm
          ((summable_nat_add_iff N).mpr summable_seqC)).trans (tsum_seqC_tail_le N hN)
      exact htail_le.trans h_odd_tail_bd
    rw [← heven_sum.sum_add_tsum_nat_add K, ← hodd_sum.sum_add_tsum_nat_add N]
    linarith
  exact hF_cov.externalCoveringNumber_le_encard.trans
    (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hF_card)

private noncomputable def covK (η : ℝ) : ℕ := max 1 (Nat.ceil ((4 / η) ^ (20 / 9 : ℝ)))
private noncomputable def covM1 (η : ℝ) : ℕ := max 1 (Nat.ceil (4 * (covK η : ℝ) / η))
private noncomputable def covN (η : ℝ) : ℕ := max 1 (Nat.ceil ((20 / (3 * η)) ^ (5 / 3 : ℝ)))
private noncomputable def covM2 (η : ℝ) : ℕ := max 1 (Nat.ceil (4 * (∑' j : ℕ, seqC j) / η))

private lemma covK_cast_le {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 128) :
    (covK η : ℝ) ≤ 2 * (4 / η) ^ (20 / 9 : ℝ) := by
  have harg : 1 ≤ (4 / η) ^ (20 / 9 : ℝ) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    rw [le_div_iff₀ hη]
    linarith
  have hceil_le : (Nat.ceil ((4 / η) ^ (20 / 9 : ℝ)) : ℝ) ≤ 2 * (4 / η) ^ (20 / 9 : ℝ) := by
    have hlt : (Nat.ceil ((4 / η) ^ (20 / 9 : ℝ)) : ℝ) < (4 / η) ^ (20 / 9 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  rw [covK, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) hceil_le

private lemma covN_cast_le {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 128) :
    (covN η : ℝ) ≤ 2 * (20 / (3 * η)) ^ (5 / 3 : ℝ) := by
  have harg : 1 ≤ (20 / (3 * η)) ^ (5 / 3 : ℝ) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hceil_le : (Nat.ceil ((20 / (3 * η)) ^ (5 / 3 : ℝ)) : ℝ) ≤
      2 * (20 / (3 * η)) ^ (5 / 3 : ℝ) := by
    have hlt : (Nat.ceil ((20 / (3 * η)) ^ (5 / 3 : ℝ)) : ℝ) <
        (20 / (3 * η)) ^ (5 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rw [covN, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) hceil_le

private lemma covM1_add_one_cast_le {η : ℝ} (hη : 0 < η) :
    ((covM1 η + 1 : ℕ) : ℝ) ≤ 4 * (covK η : ℝ) / η + 2 := by
  have hceil_le : (Nat.ceil (4 * (covK η : ℝ) / η) : ℝ) ≤ 4 * (covK η : ℝ) / η + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  rw [Nat.cast_add, Nat.cast_one, covM1, Nat.cast_max, Nat.cast_one]
  have hmax : max (1 : ℝ) (Nat.ceil (4 * (covK η : ℝ) / η) : ℝ) ≤
      4 * (covK η : ℝ) / η + 1 :=
    max_le (by linarith [show (0 : ℝ) ≤ 4 * (covK η : ℝ) / η by positivity]) hceil_le
  linarith

private lemma covM2_cast_le {η : ℝ} (hη : 0 < η) :
    (covM2 η : ℝ) ≤ 4 * (∑' j : ℕ, seqC j) / η + 1 := by
  have hsum_nn : 0 ≤ ∑' j : ℕ, seqC j := tsum_nonneg fun j ↦ (seqC_pos j).le
  have hceil_le : (Nat.ceil (4 * (∑' j : ℕ, seqC j) / η) : ℝ) ≤
      4 * (∑' j : ℕ, seqC j) / η + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  rw [covM2, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith [show (0 : ℝ) ≤ 4 * (∑' j : ℕ, seqC j) / η by positivity]) hceil_le

private lemma externalCoveringNumber_convexHull_explicit {η : ℝ} (hη : 0 < η) :
    Metric.externalCoveringNumber (Real.toNNReal η) (convexHull ℝ counterSet) ≤
      (((covM1 η + 1) ^ covK η * (covM2 η) ^ covN η : ℕ) : ℕ∞) := by
  have hM₁ : 1 ≤ covM1 η := le_max_left _ _
  have hN : 1 ≤ covN η := le_max_left _ _
  have hm : 1 ≤ covM2 η := le_max_left _ _
  refine externalCoveringNumber_convexHull_grid hM₁ hN hm hη ?_ ?_ ?_ ?_
  · have hM₁_ge : 4 * (covK η : ℝ) / η ≤ (covM1 η : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hM₁_pos : (0 : ℝ) < (covM1 η : ℝ) := Nat.cast_pos.mpr hM₁
    rw [div_le_iff₀ hM₁_pos]
    have h4 := (div_le_iff₀ hη).mp hM₁_ge
    linarith
  · rw [seqA_def]
    have hK_ge : (4 / η) ^ (20 / 9 : ℝ) ≤ (covK η : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hle : (4 / η) ^ (20 / 9 : ℝ) ≤ (covK η : ℝ) + 1 := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num : -(9 / 20 : ℝ) ≤ 0)
    have hcalc : ((4 / η) ^ (20 / 9 : ℝ)) ^ (-(9 / 20 : ℝ)) = η / 4 := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg (by positivity), Real.rpow_one]
      field_simp
    exact hpow.trans_eq hcalc
  · have hm_ge : 4 * (∑' j : ℕ, seqC j) / η ≤ (covM2 η : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hm_pos : (0 : ℝ) < (covM2 η : ℝ) := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hm_pos]
    have h4 := (div_le_iff₀ hη).mp hm_ge
    linarith
  · have hN_ge : (20 / (3 * η)) ^ (5 / 3 : ℝ) ≤ (covN η : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by norm_num : -(3 / 5 : ℝ) ≤ 0)
    have hcalc : ((20 / (3 * η)) ^ (5 / 3 : ℝ)) ^ (-(3 / 5 : ℝ)) = 3 * η / 20 := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg (by positivity), Real.rpow_one]
      field_simp
    rw [hcalc] at hpow
    linarith

private lemma coveringNumber_convexHull_le_explicit {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) ≤
      (((covM1 (ε / 2) + 1) ^ covK (ε / 2) *
        (covM2 (ε / 2)) ^ covN (ε / 2) : ℕ) : ℕ∞) := by
  have hhalf : Real.toNNReal ε = 2 * Real.toNNReal (ε / 2) := by
    ext
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal ε hε.le,
      Real.coe_toNNReal (ε / 2) (by positivity)]
    ring
  rw [hhalf]
  exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans
    (externalCoveringNumber_convexHull_explicit (half_pos hε))

/-- For every `ε > 0`, the internal `ε`-covering number of `conv(counterSet)` is finite. -/
theorem coveringNumber_convexHull_ne_top {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (coveringNumber_convexHull_le_explicit hε)

/-- For every `ε > 0`, the external `ε`-covering number of `conv(counterSet)` is finite. -/
theorem externalCoveringNumber_convexHull_ne_top {ε : ℝ} (hε : 0 < ε) :
    Metric.externalCoveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) ≠ ⊤ :=
  ne_top_of_le_ne_top (coveringNumber_convexHull_ne_top hε)
    (Metric.externalCoveringNumber_le_coveringNumber _ _)

private lemma rpow_log_le {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    Real.log x ≤ (1 / p) * x ^ p := by
  have h1 : Real.log (x ^ p) ≤ x ^ p - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  rw [Real.log_rpow hx] at h1
  have h2 : p * Real.log x ≤ x ^ p := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hp).le
  rwa [← mul_assoc, one_div_mul_cancel hp.ne', one_mul] at h3

/-- Explicit constant in the polynomial-in-`ε⁻¹` log-covering upper bound on
`conv(counterSet)`. -/
noncomputable def cHi : ℝ :=
  let cK : ℝ := 2 * (8 : ℝ) ^ (20 / 9 : ℝ)
  let cN : ℝ := 2 * (40 / 3 : ℝ) ^ (5 / 3 : ℝ)
  let b1 : ℝ := max (8 * cK + 2) (8 * (∑' j : ℕ, seqC j) + 1)
  (cK + cN) * ((116 / 7 : ℝ) * b1 ^ (7 / 116 : ℝ))

theorem cHi_pos : 0 < cHi := by
  have hS : 0 < ∑' j : ℕ, seqC j :=
    lt_of_lt_of_le (seqC_pos 0) (summable_seqC.le_tsum 0 (fun j _ ↦ (seqC_pos j).le))
  dsimp only [cHi]
  positivity

/-- Upper bound `log N(conv(counterSet), ε) ≤ cHi * ε ^ (-29/12)` for `0 < ε ≤ 1/64`. -/
theorem coveringNumber_convexHull_upper_small {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 64) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat : ℝ) ≤
      cHi * ε ^ (-(29 / 12 : ℝ)) := by
  have hε1 : ε ≤ 1 := hε_le.trans (by norm_num)
  have hne : Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) ≠ ⊤ :=
    coveringNumber_convexHull_ne_top hε
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  have hη_le : η ≤ 1 / 128 := by dsimp [η]; linarith
  let K := covK η
  let M₁ := covM1 η
  let N := covN η
  let m := covM2 η
  have hnat_le :
      (Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat ≤
        (M₁ + 1) ^ K * m ^ N := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]
    exact coveringNumber_convexHull_le_explicit hε
  have hcov_pos :
      0 < (Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat := by
    have hpos : 0 < Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) :=
      Metric.coveringNumber_pos_iff.mpr (counterSet_nonempty.mono (subset_convexHull ℝ counterSet))
    rw [← ENat.natCast_toNat hne] at hpos
    exact_mod_cast hpos
  have hM₁_pos : 1 ≤ M₁ + 1 := by omega
  have hm_pos : 1 ≤ m := le_max_left _ _
  have hlog_le :
      Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat : ℝ) ≤
        (K : ℝ) * Real.log ((M₁ + 1 : ℕ) : ℝ) + (N : ℝ) * Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hcov_pos) (Nat.cast_le (α := ℝ).mpr hnat_le)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    exact h1
  let cK : ℝ := 2 * (8 : ℝ) ^ (20 / 9 : ℝ)
  let cN : ℝ := 2 * (40 / 3 : ℝ) ^ (5 / 3 : ℝ)
  let b1 : ℝ := max (8 * cK + 2) (8 * (∑' j : ℕ, seqC j) + 1)
  have hK_le : (K : ℝ) ≤ cK * ε ^ (-(20 / 9 : ℝ)) := by
    have heq : 2 * (4 / η) ^ (20 / 9 : ℝ) = cK * ε ^ (-(20 / 9 : ℝ)) := by
      dsimp only [η, cK]
      rw [show 4 / (ε / 2) = 8 * ε⁻¹ by ring, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε.le),
        Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
      ring
    exact (covK_cast_le hη hη_le).trans_eq heq
  have hN_le : (N : ℝ) ≤ cN * ε ^ (-(20 / 9 : ℝ)) := by
    have heq : 2 * (20 / (3 * η)) ^ (5 / 3 : ℝ) = cN * ε ^ (-(5 / 3 : ℝ)) := by
      dsimp only [η, cN]
      rw [show 20 / (3 * (ε / 2)) = (40 / 3 : ℝ) * ε⁻¹ by ring,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le,
        ← Real.rpow_neg hε.le]
      ring
    have hrpow_cmp : ε ^ (-(5 / 3 : ℝ)) ≤ ε ^ (-(20 / 9 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
    exact (covN_cast_le hη hη_le).trans
      (heq.le.trans (mul_le_mul_of_nonneg_left hrpow_cmp (by positivity)))
  have hpow1_ge : 1 ≤ ε ^ (-(29 / 9 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)
  have hM₁_le : ((M₁ + 1 : ℕ) : ℝ) ≤ b1 * ε ^ (-(29 / 9 : ℝ)) := by
    have hmax_le : ((M₁ + 1 : ℕ) : ℝ) ≤ 4 * (K : ℝ) / η + 2 := covM1_add_one_cast_le hη
    have hK_term : 4 * (K : ℝ) / η ≤ 8 * cK * ε ^ (-(29 / 9 : ℝ)) := by
      have h1 : 4 * (K : ℝ) / η = 8 * (K : ℝ) * ε⁻¹ := by dsimp [η]; ring
      have hneg1 : ε ^ (-1 : ℝ) = ε⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_one]
      rw [h1]
      calc
        8 * (K : ℝ) * ε⁻¹ ≤ 8 * (cK * ε ^ (-(20 / 9 : ℝ))) * ε⁻¹ := by gcongr
        _ = 8 * cK * (ε ^ (-(20 / 9 : ℝ)) * ε ^ (-1 : ℝ)) := by rw [hneg1]; ring
        _ = 8 * cK * ε ^ (-(29 / 9 : ℝ)) := by
          rw [← Real.rpow_add hε]
          norm_num
    calc
      ((M₁ + 1 : ℕ) : ℝ) ≤ 4 * (K : ℝ) / η + 2 := hmax_le
      _ ≤ 8 * cK * ε ^ (-(29 / 9 : ℝ)) + 2 * ε ^ (-(29 / 9 : ℝ)) := by linarith
      _ = (8 * cK + 2) * ε ^ (-(29 / 9 : ℝ)) := by ring
      _ ≤ b1 * ε ^ (-(29 / 9 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hm_le : (m : ℝ) ≤ b1 * ε ^ (-(29 / 9 : ℝ)) := by
    have hS : 0 < ∑' j : ℕ, seqC j :=
      lt_of_lt_of_le (seqC_pos 0) (summable_seqC.le_tsum 0 (fun j _ ↦ (seqC_pos j).le))
    have hmax_le : (m : ℝ) ≤ 4 * (∑' j : ℕ, seqC j) / η + 1 := covM2_cast_le hη
    have hm_term : 4 * (∑' j : ℕ, seqC j) / η = 8 * (∑' j : ℕ, seqC j) * ε ^ (-1 : ℝ) := by
      dsimp only [η]
      rw [Real.rpow_neg hε.le, Real.rpow_one]
      ring
    have hrpow_cmp : ε ^ (-1 : ℝ) ≤ ε ^ (-(29 / 9 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
    calc
      (m : ℝ) ≤ 4 * (∑' j : ℕ, seqC j) / η + 1 := hmax_le
      _ = 8 * (∑' j : ℕ, seqC j) * ε ^ (-1 : ℝ) + 1 := by rw [hm_term]
      _ ≤ 8 * (∑' j : ℕ, seqC j) * ε ^ (-(29 / 9 : ℝ)) + 1 * ε ^ (-(29 / 9 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hrpow_cmp (by positivity)) (by simpa using hpow1_ge)
      _ = (8 * (∑' j : ℕ, seqC j) + 1) * ε ^ (-(29 / 9 : ℝ)) := by ring
      _ ≤ b1 * ε ^ (-(29 / 9 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hlog_bound : ∀ y : ℝ, 1 ≤ y → y ≤ b1 * ε ^ (-(29 / 9 : ℝ)) →
      Real.log y ≤ (116 / 7 : ℝ) * b1 ^ (7 / 116 : ℝ) * ε ^ (-(7 / 36 : ℝ)) := by
    intro y hy1 hy_le
    have hy_pos : 0 < y := by linarith
    have h1 := rpow_log_le hy_pos (by norm_num : (0 : ℝ) < 7 / 116)
    have h2 : y ^ (7 / 116 : ℝ) ≤ (b1 * ε ^ (-(29 / 9 : ℝ))) ^ (7 / 116 : ℝ) :=
      Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
    have h3 : (b1 * ε ^ (-(29 / 9 : ℝ))) ^ (7 / 116 : ℝ) =
        b1 ^ (7 / 116 : ℝ) * ε ^ (-(7 / 36 : ℝ)) := by
      have hb1_nn : 0 ≤ b1 := by dsimp [b1]; positivity
      rw [Real.mul_rpow hb1_nn (by positivity), ← Real.rpow_mul hε.le]
      norm_num
    have h4 : 1 / (7 / 116 : ℝ) = 116 / 7 := by norm_num
    rw [h4] at h1
    rw [h3] at h2
    calc
      Real.log y ≤ (116 / 7 : ℝ) * y ^ (7 / 116 : ℝ) := h1
      _ ≤ (116 / 7 : ℝ) * (b1 ^ (7 / 116 : ℝ) * ε ^ (-(7 / 36 : ℝ))) := by gcongr
      _ = (116 / 7 : ℝ) * b1 ^ (7 / 116 : ℝ) * ε ^ (-(7 / 36 : ℝ)) := by ring
  have hlogM₁ := hlog_bound ((M₁ + 1 : ℕ) : ℝ) (by exact_mod_cast hM₁_pos) hM₁_le
  have hlogm := hlog_bound (m : ℝ) (by exact_mod_cast hm_pos) hm_le
  have hexp_sum : ε ^ (-(20 / 9 : ℝ)) * ε ^ (-(7 / 36 : ℝ)) = ε ^ (-(29 / 12 : ℝ)) := by
    rw [← Real.rpow_add hε]
    norm_num
  calc
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat : ℝ)
        ≤ (K : ℝ) * Real.log ((M₁ + 1 : ℕ) : ℝ) + (N : ℝ) * Real.log (m : ℝ) := hlog_le
    _ ≤ (cK * ε ^ (-(20 / 9 : ℝ))) *
          ((116 / 7 : ℝ) * b1 ^ (7 / 116 : ℝ) * ε ^ (-(7 / 36 : ℝ))) +
        (cN * ε ^ (-(20 / 9 : ℝ))) *
          ((116 / 7 : ℝ) * b1 ^ (7 / 116 : ℝ) * ε ^ (-(7 / 36 : ℝ))) := by
        refine add_le_add (mul_le_mul hK_le hlogM₁ (Real.log_nonneg (by exact_mod_cast hM₁_pos))
          (by positivity)) (mul_le_mul hN_le hlogm (Real.log_nonneg (by exact_mod_cast hm_pos))
          (by positivity))
    _ = cHi * (ε ^ (-(20 / 9 : ℝ)) * ε ^ (-(7 / 36 : ℝ))) := by
        dsimp only [cHi, b1, cK, cN]
        ring
    _ = cHi * ε ^ (-(29 / 12 : ℝ)) := by rw [hexp_sum]

private lemma subset_closedBall_of_isCover_encard_lt_two {r : ℝ≥0} {C : Set L1Seq}
    (hCcov : Metric.IsCover r counterSet C) (hCcard : C.encard < 2) :
    ∃ c ∈ C, convexHull ℝ counterSet ⊆ closedBall c (r : ℝ) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exfalso
    obtain ⟨_, hx⟩ := counterSet_nonempty
    obtain ⟨_, hy, _⟩ := hCcov hx
    exact hy
  · have hc_eq : C = {c} := by
      by_contra hne
      obtain ⟨d, hd, hdc⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr
        ⟨Set.singleton_subset_iff.mpr hc, fun h ↦ hne h.symm⟩)
      have hdc' : c ≠ d := fun h ↦ hdc (Set.mem_singleton_iff.mpr h.symm)
      have hsub : ({c, d} : Set L1Seq) ⊆ C :=
        Set.insert_subset hc (Set.singleton_subset_iff.mpr hd)
      have henc : ({c, d} : Set L1Seq).encard = 2 := Set.encard_pair hdc'
      have h2 : (2 : ℕ∞) ≤ C.encard := henc ▸ Set.encard_le_encard hsub
      exact not_le_of_gt hCcard h2
    refine ⟨c, hc, convexHull_min ?_ (convex_closedBall c (r : ℝ))⟩
    intro x hx
    rw [Metric.isCover_iff_subset_iUnion_closedBall, hc_eq] at hCcov
    rcases mem_iUnion₂.mp (hCcov hx) with ⟨y, hy, hxy⟩
    rwa [Set.mem_singleton_iff.mp hy] at hxy

/-- If `counterSet` can be internally covered by one `r`-ball, so can `conv(counterSet)`. -/
theorem coveringNumber_convexHull_le_one_of_le_one {r : ℝ≥0}
    (hcov : Metric.coveringNumber r counterSet ≤ 1) :
    Metric.coveringNumber r (convexHull ℝ counterSet) ≤ 1 := by
  have hlt : Metric.coveringNumber r counterSet < 2 := lt_of_le_of_lt hcov (by decide)
  have hex : ∃ C : Set L1Seq, C ⊆ counterSet ∧ Metric.IsCover r counterSet C ∧ C.encard < 2 := by
    by_contra hno
    push Not at hno
    have hge : (2 : ℕ∞) ≤ Metric.coveringNumber r counterSet := by
      rw [Metric.coveringNumber]
      exact le_iInf fun C ↦ le_iInf fun hCT ↦ le_iInf fun hC ↦ hno C hCT hC
    exact not_le_of_gt hlt hge
  rcases hex with ⟨C, hCT, hCcov, hCcard⟩
  rcases subset_closedBall_of_isCover_encard_lt_two hCcov hCcard with ⟨c, hc, hhull_ball⟩
  have hc_cov : Metric.IsCover r (convexHull ℝ counterSet) {c} := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    exact mem_iUnion₂.mpr ⟨c, Set.mem_singleton c, hhull_ball hx⟩
  exact (hc_cov.coveringNumber_le_encard
    (Set.singleton_subset_iff.mpr (subset_convexHull ℝ counterSet (hCT hc)))).trans (by simp)

/-- If `counterSet` can be externally covered by one `r`-ball, so can `conv(counterSet)`. -/
theorem externalCoveringNumber_convexHull_le_one_of_le_one {r : ℝ≥0}
    (hcov : Metric.externalCoveringNumber r counterSet ≤ 1) :
    Metric.externalCoveringNumber r (convexHull ℝ counterSet) ≤ 1 := by
  have hlt : Metric.externalCoveringNumber r counterSet < 2 := lt_of_le_of_lt hcov (by decide)
  have hex : ∃ C : Set L1Seq, Metric.IsCover r counterSet C ∧ C.encard < 2 := by
    by_contra hno
    push Not at hno
    have hge : (2 : ℕ∞) ≤ Metric.externalCoveringNumber r counterSet := by
      rw [Metric.externalCoveringNumber]
      exact le_iInf fun C ↦ le_iInf fun hC ↦ hno C hC
    exact not_le_of_gt hlt hge
  rcases hex with ⟨C, hCcov, hCcard⟩
  rcases subset_closedBall_of_isCover_encard_lt_two hCcov hCcard with ⟨c, _, hhull_ball⟩
  have hc_cov : Metric.IsCover r (convexHull ℝ counterSet) {c} := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    exact mem_iUnion₂.mpr ⟨c, Set.mem_singleton c, hhull_ball hx⟩
  exact hc_cov.externalCoveringNumber_le_encard.trans (by simp)

end

end Papers.arxiv_2208_03398
