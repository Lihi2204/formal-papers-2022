module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "Locally almost square
   Banach lattices", arXiv:2210.13306, https://arxiv.org/abs/2210.13306. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13306.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weakly Null Almost-M-Orthogonal Nets in Positively Locally Almost Square Banach Lattices

This module formalizes the main structural theorem of Stefano Ciaci, *"Locally almost square
Banach lattices"* (`arXiv:2210.13306`), together with its separable-dual strengthening to weak
almost squareness (`WASQ`) and its `c₀ = C₀(ℕ, ℝ)` witness, under standard Lean axioms:

1. **Main structural theorem** (`exists_weaklyNull_net_of_isPositiveLASQ`):
   Every `positive LASQ` Banach lattice `X` satisfies that for every `y ∈ Metric.sphere (0 : X) 1`
   there exists a weakly null net `(x α)` indexed by a directed preorder `I` with
   `‖x α‖ → 1` and `‖y ± x α‖ → 1`.
2. **Separable-dual criterion** (`IsPositiveLASQ.isWASQ`):
   Every `positive LASQ` Banach lattice with separable strong dual `StrongDual ℝ X` is weakly
   almost square (`NormedSpace.IsWASQ X`), proved by extracting a diagonal sequence vanishing on a
   countable dense subset of `StrongDual ℝ X`.
3. **Canonical `c₀` witness** (`isWASQ_c0_via_main`):
   `c₀ = C₀(ℕ, ℝ)` is weakly almost square via `isPositiveLASQ_c0` and
   `separableSpace_strongDual_c0`.

## Main declarations

- `Papers.arxiv_2210_13306.exists_weaklyNull_net_of_isPositiveLASQ`
- `Papers.arxiv_2210_13306.IsPositiveLASQ.isWASQ`
- `Papers.arxiv_2210_13306.isWASQ_c0_via_main`

## Source correspondence

-  (`main.tex:123-173`):
  `exists_weaklyNull_net_of_isPositiveLASQ`.
-  (`main.tex:183-191`):
  `IsPositiveLASQ.isWASQ`, exemplified by `isWASQ_c0_via_main`.

## Formalization Notes

None.
-/

public section

open Filter Metric PaperLib Set Topology
open scoped ZeroAtInfty

namespace Papers.arxiv_2210_13306

/-! ### Recursive Positive Unit-Sphere Sequence and Norm Bounds -/

section PositiveSequence

private lemma geom_half_sum_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private lemma exists_positiveLASQ_seq_with_bounds {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    (h : IsPositiveLASQ X) {y : X} (hy : y ∈ Metric.sphere (0 : X) 1) (m : ℕ) :
    ∃ seq : ℕ → { x : X // 0 ≤ x ∧ ‖x‖ = 1 }, ∀ j k : ℕ, j ≠ k →
      |‖(seq (j + 1)).1 - (seq (k + 1)).1‖ - 1| ≤ (m + 1 : ℝ)⁻¹ ∧
      |‖y + ((seq (j + 1)).1 - (seq (k + 1)).1)‖ - 1| ≤ (m + 1 : ℝ)⁻¹ ∧
      |‖y - ((seq (j + 1)).1 - (seq (k + 1)).1)‖ - 1| ≤ (m + 1 : ℝ)⁻¹ := by
  let a : ℝ := 1 + (m + 1 : ℝ)⁻¹
  have ha_gt : 1 < a := by
    have hm : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
    linarith
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt
  let ε : ℕ → ℝ := fun n ↦ Real.exp (Real.log a * (1 / 2 : ℝ) ^ (n + 1)) - 1
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by
    have hlog : 0 < Real.log a := Real.log_pos ha_gt
    have hpow : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hmul : 0 < Real.log a * (1 / 2 : ℝ) ^ (n + 1) := mul_pos hlog hpow
    have hexp : 1 < Real.exp (Real.log a * (1 / 2 : ℝ) ^ (n + 1)) := Real.one_lt_exp_iff.mpr hmul
    linarith
  have hprod_le : ∀ n : ℕ, ∏ i ∈ Finset.range n, (1 + ε i) ≤ a := fun n ↦ by
    have hterm : ∀ i : ℕ, 1 + ε i = Real.exp (Real.log a * (1 / 2 : ℝ) ^ (i + 1)) := fun i ↦ by
      dsimp [ε]
      ring
    simp_rw [hterm]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    have hsum_le : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith [geom_half_sum_le n]
    have hexp_le : Real.log a * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) ≤ Real.log a := by
      simpa using mul_le_mul_of_nonneg_left hsum_le (Real.log_pos ha_gt).le
    calc
      Real.exp (Real.log a * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1))
          ≤ Real.exp (Real.log a) := Real.exp_le_exp.mpr hexp_le
      _ = a := Real.exp_log ha_pos
  let Elem := { x : X // 0 ≤ x ∧ ‖x‖ = 1 }
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  have hy_abs_norm : ‖|y|‖ = 1 := by rw [norm_abs_eq_norm, hy_norm]
  let y0 : Elem := ⟨|y|, abs_nonneg y, hy_abs_norm⟩
  let nextStep : ℕ → X × Elem → X × Elem := fun n p ↦
    if hS : 1 ≤ ‖p.1‖ then
      let S : X := p.1
      let yHat : X := ‖S‖⁻¹ • S
      have hS_pos : 0 < ‖S‖ := lt_of_lt_of_le zero_lt_one hS
      have hyHat_sphere : yHat ∈ Metric.sphere (0 : X) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), inv_mul_cancel₀ hS_pos.ne']
      let hex := (isPositiveLASQ_iff X).mp h yHat hyHat_sphere (ε n) (hε_pos n)
      let hx_spec := Classical.choose_spec hex
      let w : Elem := ⟨Classical.choose hex, hx_spec.2.1,
        by simpa [Metric.mem_sphere, dist_zero_right] using hx_spec.1⟩
      (S + w.1, w)
    else (p.1 + y0.1, y0)
  let pairSeq : ℕ → X × Elem := Nat.rec (|y|, y0) nextStep
  let seq : ℕ → Elem := fun n ↦ (pairSeq n).2
  let S : ℕ → X := fun n ↦ (pairSeq n).1
  have hbounds : ∀ n : ℕ,
      0 ≤ S n ∧ 1 ≤ ‖S n‖ ∧ ‖S n‖ ≤ ∏ i ∈ Finset.range n, (1 + ε i) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨abs_nonneg y, by simp [S, pairSeq, hy_abs_norm], by simp [S, pairSeq, hy_abs_norm]⟩
    | succ n ih =>
      obtain ⟨hS0, hS1, hS_prod⟩ := ih
      have hS_pos : 0 < ‖S n‖ := lt_of_lt_of_le zero_lt_one hS1
      have hSn_eq : S (n + 1) = S n + (seq (n + 1)).1 := by
        change (nextStep n (pairSeq n)).1 = (pairSeq n).1 + (nextStep n (pairSeq n)).2.1
        dsimp only [nextStep]
        split_ifs <;> rfl
      have hstep_if : nextStep n (pairSeq n) =
          let yHat : X := ‖S n‖⁻¹ • S n
          have hyHat_sphere : yHat ∈ Metric.sphere (0 : X) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), inv_mul_cancel₀ hS_pos.ne']
          let hex := (isPositiveLASQ_iff X).mp h yHat hyHat_sphere (ε n) (hε_pos n)
          let hx_spec := Classical.choose_spec hex
          let w : Elem := ⟨Classical.choose hex, hx_spec.2.1,
            by simpa [Metric.mem_sphere, dist_zero_right] using hx_spec.1⟩
          (S n + w.1, w) := dite_eq_left hS1
      let yHat : X := ‖S n‖⁻¹ • S n
      have hyHat_norm : ‖yHat‖ = 1 := by
        dsimp [yHat]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), inv_mul_cancel₀ hS_pos.ne']
      have hyHat_sphere : yHat ∈ Metric.sphere (0 : X) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hyHat_norm
      have hex := (isPositiveLASQ_iff X).mp h yHat hyHat_sphere (ε n) (hε_pos n)
      have hx_spec := Classical.choose_spec hex
      have hnext_eq : (seq (n + 1)).1 = Classical.choose hex := by
        change (nextStep n (pairSeq n)).2.1 = _
        rw [hstep_if]
      have hadd_le_eps : ‖yHat + (seq (n + 1)).1‖ ≤ 1 + ε n := by
        rw [hnext_eq]
        exact hx_spec.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · rw [hSn_eq]
        exact add_nonneg hS0 (seq (n + 1)).2.1
      · rw [hSn_eq]
        have hle : |S n| ≤ |S n + (seq (n + 1)).1| := by
          rw [abs_of_nonneg hS0, abs_of_nonneg (add_nonneg hS0 (seq (n + 1)).2.1)]
          exact le_add_of_nonneg_right (seq (n + 1)).2.1
        exact hS1.trans (HasSolidNorm.solid hle)
      · rw [hSn_eq]
        have hS_eq' : S n = ‖S n‖ • yHat := by
          dsimp [yHat]
          rw [smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
        have hdecomp : S n + (seq (n + 1)).1 = (‖S n‖ - 1) • yHat + (yHat + (seq (n + 1)).1) := by
          conv_lhs => rw [hS_eq']
          rw [sub_smul, one_smul]
          abel
        have hstep1 : ‖S n + (seq (n + 1)).1‖ ≤
            ‖(‖S n‖ - 1) • yHat‖ + ‖yHat + (seq (n + 1)).1‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
        have hstep2 : ‖(‖S n‖ - 1) • yHat‖ = ‖S n‖ - 1 := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hS1), hyHat_norm, mul_one]
        have hstep3 : ‖S n + (seq (n + 1)).1‖ ≤ ‖S n‖ + ε n := by linarith
        have hstep4 : ‖S n‖ + ε n ≤ (1 + ε n) * ‖S n‖ := by
          have hεn : ε n ≤ ε n * ‖S n‖ := le_mul_of_one_le_right (hε_pos n).le hS1
          linarith
        have hstep5 : (1 + ε n) * ‖S n‖ ≤ (1 + ε n) * ∏ i ∈ Finset.range n, (1 + ε i) :=
          mul_le_mul_of_nonneg_left hS_prod (by linarith [hε_pos n])
        rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range n, (1 + ε i)) (1 + ε n)]
        exact hstep3.trans (hstep4.trans hstep5)
  have hS_eq : ∀ n : ℕ, S n = ∑ i ∈ Finset.range (n + 1), (seq i).1 := fun n ↦ by
    induction n with
    | zero =>
      simp [S, seq, pairSeq, y0]
    | succ n ih =>
      have hrec : S (n + 1) = S n + (seq (n + 1)).1 := by
        change (nextStep n (pairSeq n)).1 = (pairSeq n).1 + (nextStep n (pairSeq n)).2.1
        dsimp only [nextStep]
        split_ifs <;> rfl
      rw [Finset.sum_range_succ (fun i ↦ (seq i).1) (n + 1), ← ih, hrec]
  have hS0_seq : (seq 0).1 = |y| := by simp [seq, pairSeq, y0]
  have hS_nonneg : ∀ n : ℕ, 0 ≤ S n := fun n ↦ (hbounds n).1
  have hS_norm_le : ∀ n : ℕ, ‖S n‖ ≤ a := fun n ↦ (hbounds n).2.2.trans (hprod_le n)
  refine ⟨seq, fun j k hjk ↦ ?_⟩
  let N : ℕ := max j k + 1
  have hjN : j + 1 < N + 1 := by omega
  have hkN : k + 1 < N + 1 := by omega
  let T3 : Finset ℕ := {0, j + 1, k + 1}
  have hT3_sub : T3 ⊆ Finset.range (N + 1) := by
    intro i hi
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hT3_sum : ∑ i ∈ T3, (seq i).1 = |y| + (seq (j + 1)).1 + (seq (k + 1)).1 := by
    have h0_mem : (0 : ℕ) ∉ ({j + 1, k + 1} : Finset ℕ) := by simp
    have hj_mem : j + 1 ∉ ({k + 1} : Finset ℕ) := by simp [hjk]
    dsimp [T3]
    rw [Finset.sum_insert h0_mem, Finset.sum_insert hj_mem, Finset.sum_singleton, hS0_seq,
      add_assoc]
  have h3_le : |y| + (seq (j + 1)).1 + (seq (k + 1)).1 ≤ S N := by
    rw [← hT3_sum, hS_eq N]
    exact Finset.sum_le_sum_of_subset_of_nonneg hT3_sub fun i _ _ ↦ (seq i).2.1
  let T2 : Finset ℕ := {j + 1, k + 1}
  have hT2_sub : T2 ⊆ Finset.range (N + 1) := by
    intro i hi
    simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have h2_le : (seq (j + 1)).1 + (seq (k + 1)).1 ≤ S N := by
    have hj_mem : j + 1 ∉ ({k + 1} : Finset ℕ) := by simp [hjk]
    have hsum2 : ∑ i ∈ T2, (seq i).1 = (seq (j + 1)).1 + (seq (k + 1)).1 := by
      dsimp [T2]
      rw [Finset.sum_insert hj_mem, Finset.sum_singleton]
    rw [← hsum2, hS_eq N]
    exact Finset.sum_le_sum_of_subset_of_nonneg hT2_sub fun i _ _ ↦ (seq i).2.1
  let u : X := (seq (j + 1)).1
  let v : X := (seq (k + 1)).1
  let x : X := u - v
  have hu0 : 0 ≤ u := (seq (j + 1)).2.1
  have hv0 : 0 ≤ v := (seq (k + 1)).2.1
  have hu_norm : ‖u‖ = 1 := (seq (j + 1)).2.2
  have hv_norm : ‖v‖ = 1 := (seq (k + 1)).2.2
  have hx_abs_le : |x| ≤ u + v := by
    dsimp [x]
    rw [sub_eq_add_neg]
    exact (abs_add_le u (-v)).trans_eq (by rw [abs_neg, abs_of_nonneg hu0, abs_of_nonneg hv0])
  have huv_add_le : ‖u + v‖ ≤ a := by
    have habs : |u + v| ≤ |S N| := by
      rw [abs_of_nonneg (add_nonneg hu0 hv0), abs_of_nonneg (hS_nonneg N)]
      exact h2_le
    exact (HasSolidNorm.solid habs).trans (hS_norm_le N)
  have hx_norm_le : ‖x‖ ≤ a := by
    have habs : |x| ≤ |S N| := by
      rw [abs_of_nonneg (hS_nonneg N)]
      exact hx_abs_le.trans h2_le
    exact (HasSolidNorm.solid habs).trans (hS_norm_le N)
  have hx_norm_ge : 1 - (m + 1 : ℝ)⁻¹ ≤ ‖x‖ := by
    have htwo : (2 : ℝ) ≤ ‖u + v‖ + ‖x‖ := by
      calc
        (2 : ℝ) = ‖(2 : ℝ) • u‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu_norm, mul_one]
        _ = ‖(u + v) + (u - v)‖ := by
          congr 1
          rw [two_smul]
          abel
        _ ≤ ‖u + v‖ + ‖u - v‖ := norm_add_le _ _
    linarith [huv_add_le]
  have hy_add_le : ‖y + x‖ ≤ a := by
    have habs : |y + x| ≤ |S N| := by
      rw [abs_of_nonneg (hS_nonneg N)]
      calc
        |y + x| ≤ |y| + |x| := abs_add_le y x
        _ ≤ |y| + (u + v) := add_le_add_right hx_abs_le |y|
        _ = |y| + u + v := (add_assoc _ _ _).symm
        _ ≤ S N := h3_le
    exact (HasSolidNorm.solid habs).trans (hS_norm_le N)
  have hy_sub_le : ‖y - x‖ ≤ a := by
    have habs : |y - x| ≤ |S N| := by
      rw [abs_of_nonneg (hS_nonneg N), sub_eq_add_neg]
      calc
        |y + -x| ≤ |y| + |-x| := abs_add_le y (-x)
        _ = |y| + |x| := by rw [abs_neg]
        _ ≤ |y| + (u + v) := add_le_add_right hx_abs_le |y|
        _ = |y| + u + v := (add_assoc _ _ _).symm
        _ ≤ S N := h3_le
    exact (HasSolidNorm.solid habs).trans (hS_norm_le N)
  have hy_add_ge : 1 - (m + 1 : ℝ)⁻¹ ≤ ‖y + x‖ := by
    have htwo : (2 : ℝ) ≤ ‖y + x‖ + ‖y - x‖ := by
      calc
        (2 : ℝ) = ‖(2 : ℝ) • y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hy_norm, mul_one]
        _ = ‖(y + x) + (y - x)‖ := by
          congr 1
          rw [two_smul]
          abel
        _ ≤ ‖y + x‖ + ‖y - x‖ := norm_add_le _ _
    linarith [hy_sub_le]
  have hy_sub_ge : 1 - (m + 1 : ℝ)⁻¹ ≤ ‖y - x‖ := by
    have htwo : (2 : ℝ) ≤ ‖y + x‖ + ‖y - x‖ := by
      calc
        (2 : ℝ) = ‖(2 : ℝ) • y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hy_norm, mul_one]
        _ = ‖(y + x) + (y - x)‖ := by
          congr 1
          rw [two_smul]
          abel
        _ ≤ ‖y + x‖ + ‖y - x‖ := norm_add_le _ _
    linarith [hy_add_le]
  refine ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

end PositiveSequence

/-! ### Weak Neighborhood Basis and Finite-Dimensional Compactness Helper -/

section WeakCompactness

private lemma exists_fin_strongDual_ball_subset_weakSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (WeakSpace ℝ E)} (hU : IsOpen U) {x₀ : E}
    (hx₀ : toWeakSpace ℝ E x₀ ∈ U) :
    ∃ (m : ℕ) (g : Fin m → StrongDual ℝ E) (δ : ℝ), 0 < δ ∧
      { x : E | ∀ j : Fin m, |g j x - g j x₀| < δ } ⊆ (toWeakSpace ℝ E) ⁻¹' U := by
  let f : WeakSpace ℝ E → (StrongDual ℝ E → ℝ) := fun x φ ↦ φ ((toWeakSpace ℝ E).symm x)
  have hf_open : @IsOpen (WeakSpace ℝ E) (TopologicalSpace.induced f Pi.topologicalSpace) U := hU
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hf_open
  have hW_nhds : W ∈ 𝓝 (f (toWeakSpace ℝ E x₀)) :=
    hW_open.mem_nhds (by rw [← Set.mem_preimage, hW_eq]; exact hx₀)
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds
  obtain ⟨I, t, ht_nhds, hpi_sub⟩ := hW_nhds
  choose r hr_pos hr_sub using fun φ : StrongDual ℝ E ↦
    Metric.mem_nhds_iff.mp (by simpa [f] using ht_nhds φ)
  by_cases hI : I.Nonempty
  · let δ : ℝ := I.inf' hI r
    refine ⟨I.card, fun j ↦ (I.equivFin.symm j).1, δ,
      (Finset.lt_inf'_iff hI).mpr fun φ _ ↦ hr_pos φ, fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    refine hpi_sub fun φ hφ ↦ hr_sub φ ?_
    have hgx : |φ x - φ x₀| < δ := by simpa using hx (I.equivFin ⟨φ, hφ⟩)
    simpa [f, Real.dist_eq] using hgx.trans_le (Finset.inf'_le r hφ)
  · refine ⟨0, Fin.elim0, 1, one_pos, fun x _ ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    exact hpi_sub fun φ hφ ↦ False.elim (hI ⟨φ, hφ⟩)

private lemma exists_lt_norm_sub_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ} (T : X →L[ℝ] (Fin K → ℝ)) {u : ℕ → X} (hu : ∀ n : ℕ, ‖u n‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ j k : ℕ, j < k ∧ ‖T (u j) - T (u k)‖ < δ := by
  have hmem : ∀ n : ℕ, T (u n) ∈ Metric.closedBall (0 : Fin K → ℝ) ‖T‖ := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖T (u n)‖ ≤ ‖T‖ * ‖u n‖ := T.le_opNorm (u n)
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (hu n) (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖
  obtain ⟨z₀, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : Fin K → ℝ) ‖T‖).tendsto_subseq hmem
  have hcauchy : CauchySeq (fun k : ℕ ↦ T (u (ψ k))) := hψ_lim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy δ hδ
  refine ⟨ψ N, ψ (N + 1), hψ_mono (Nat.lt_succ_self N), ?_⟩
  rw [← dist_eq_norm]
  exact hN N le_rfl (N + 1) (Nat.le_succ N)

end WeakCompactness

/-! ### Main Structural Theorem and Separable-Dual Criterion -/

section MainTheorems

/-- **Main result**: in any `positive LASQ` real Banach lattice `X`, every unit vector
`y ∈ Metric.sphere (0 : X) 1` admits a weakly null net `(x α)` indexed by a nonempty directed
preorder `I` satisfying `‖x α‖ → 1` and `‖y ± x α‖ → 1`. -/
theorem exists_weaklyNull_net_of_isPositiveLASQ.{u} {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    (h : IsPositiveLASQ X) {y : X} (hy : y ∈ Metric.sphere (0 : X) 1) :
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (x : I → X),
      Tendsto (fun α ↦ toWeakSpace ℝ X (x α)) atTop (𝓝 0) ∧
      Tendsto (fun α ↦ ‖x α‖) atTop (𝓝 1) ∧
      Tendsto (fun α ↦ ‖y + x α‖) atTop (𝓝 1) ∧
      Tendsto (fun α ↦ ‖y - x α‖) atTop (𝓝 1) := by
  choose seq hseq using fun m : ℕ ↦ exists_positiveLASQ_seq_with_bounds h hy m
  let Idx : Type u := ℕ × ({ U : Set (WeakSpace ℝ X) // U ∈ 𝓝 (0 : WeakSpace ℝ X) })ᵒᵈ
  let instDir : IsDirectedOrder Idx :=
    ⟨fun a b ↦ ⟨(max a.1 b.1, OrderDual.toDual
        ⟨(OrderDual.ofDual a.2).1 ∩ (OrderDual.ofDual b.2).1,
          Filter.inter_mem (OrderDual.ofDual a.2).2 (OrderDual.ofDual b.2).2⟩),
      ⟨le_max_left a.1 b.1, Set.inter_subset_left⟩,
      ⟨le_max_right a.1 b.1, Set.inter_subset_right⟩⟩⟩
  let instNe : Nonempty Idx := ⟨(0, OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩)⟩
  have hchoice : ∀ α : Idx, ∃ j k : ℕ, j ≠ k ∧
      toWeakSpace ℝ X ((seq α.1 (j + 1)).1 - (seq α.1 (k + 1)).1) ∈
        (OrderDual.ofDual α.2).1 := fun α ↦ by
    obtain ⟨V, hVU, hV_open, h0V⟩ := mem_nhds_iff.mp (OrderDual.ofDual α.2).2
    have h0V' : toWeakSpace ℝ X 0 ∈ V := by simpa using h0V
    obtain ⟨K, g, δ, hδ, hg_sub⟩ := exists_fin_strongDual_ball_subset_weakSpace hV_open h0V'
    let T : X →L[ℝ] (Fin K → ℝ) := ContinuousLinearMap.pi g
    obtain ⟨j, k, hjk, hT_lt⟩ := exists_lt_norm_sub_lt T
      (fun n ↦ ((seq α.1 (n + 1)).2.2).le) hδ
    refine ⟨j, k, hjk.ne, hVU (@hg_sub ((seq α.1 (j + 1)).1 - (seq α.1 (k + 1)).1)
      fun r ↦ ?_)⟩
    have hcoord : g r ((seq α.1 (j + 1)).1 - (seq α.1 (k + 1)).1) - g r 0 =
        (T (seq α.1 (j + 1)).1 - T (seq α.1 (k + 1)).1) r := by
      simp [T, map_sub]
    rw [hcoord]
    exact (norm_le_pi_norm (T (seq α.1 (j + 1)).1 - T (seq α.1 (k + 1)).1) r).trans_lt hT_lt
  choose jOf kOf hjNe hkMem using hchoice
  let x : Idx → X := fun α ↦ (seq α.1 (jOf α + 1)).1 - (seq α.1 (kOf α + 1)).1
  have hweak : Tendsto (fun α ↦ toWeakSpace ℝ X (x α)) atTop (𝓝 0) := by
    rw [Filter.tendsto_atTop']
    intro U hU
    refine ⟨(0, OrderDual.toDual ⟨U, hU⟩), fun α hα ↦ hα.2 (hkMem α)⟩
  have hnorm_bnd : ∀ (φ : X → ℝ),
      (∀ α : Idx, |φ (x α) - 1| ≤ (α.1 + 1 : ℝ)⁻¹) →
      Tendsto (fun α ↦ φ (x α)) atTop (𝓝 1) := fun φ hφ ↦ by
    rw [Filter.tendsto_atTop']
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨(M, OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩), fun α hα ↦ hball ?_⟩
    have hM_le : (M : ℝ) + 1 ≤ (α.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hα.1
    have hinv_le : (α.1 + 1 : ℝ)⁻¹ ≤ (M + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hM_le
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hφ α).trans_lt (hinv_le.trans_lt (by simpa [one_div] using hM))
  refine ⟨Idx, inferInstance, instDir, instNe, x, hweak, ?_, ?_, ?_⟩
  · exact hnorm_bnd norm fun α ↦ (hseq α.1 (jOf α) (kOf α) (hjNe α)).1
  · exact hnorm_bnd (fun z ↦ ‖y + z‖) fun α ↦ (hseq α.1 (jOf α) (kOf α) (hjNe α)).2.1
  · exact hnorm_bnd (fun z ↦ ‖y - z‖) fun α ↦ (hseq α.1 (jOf α) (kOf α) (hjNe α)).2.2

/-- Every `positive LASQ` Banach lattice `X` whose strong dual `StrongDual ℝ X` is separable is
weakly almost square (`WASQ`). -/
theorem IsPositiveLASQ.isWASQ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] [TopologicalSpace.SeparableSpace (StrongDual ℝ X)]
    (h : IsPositiveLASQ X) : NormedSpace.IsWASQ X := by
  rw [NormedSpace.isWASQ_iff]
  intro y hy
  obtain ⟨φ, hφ_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ X)
  choose seq hseq using fun m : ℕ ↦ exists_positiveLASQ_seq_with_bounds h hy m
  have hchoice : ∀ m : ℕ, ∃ j k : ℕ, j ≠ k ∧
      ∀ r : Fin (m + 1), |φ r ((seq m (j + 1)).1 - (seq m (k + 1)).1)| < (m + 1 : ℝ)⁻¹ :=
    fun m ↦ by
      let T : X →L[ℝ] (Fin (m + 1) → ℝ) := ContinuousLinearMap.pi fun r : Fin (m + 1) ↦ φ r
      obtain ⟨j, k, hjk, hT_lt⟩ := exists_lt_norm_sub_lt T
        (fun n ↦ ((seq m (n + 1)).2.2).le) (by positivity : (0 : ℝ) < (m + 1 : ℝ)⁻¹)
      refine ⟨j, k, hjk.ne, fun r ↦ ?_⟩
      have hcoord : φ r ((seq m (j + 1)).1 - (seq m (k + 1)).1) =
          (T (seq m (j + 1)).1 - T (seq m (k + 1)).1) r := by
        simp [T, map_sub]
      rw [hcoord]
      exact (norm_le_pi_norm (T (seq m (j + 1)).1 - T (seq m (k + 1)).1) r).trans_lt hT_lt
  choose jOf kOf hjNe hφ_lt using hchoice
  let x : ℕ → X := fun m ↦ (seq m (jOf m + 1)).1 - (seq m (kOf m + 1)).1
  have hx_le_two : ∀ m : ℕ, ‖x m‖ ≤ 2 := fun m ↦ by
    calc
      ‖x m‖ ≤ ‖(seq m (jOf m + 1)).1‖ + ‖(seq m (kOf m + 1)).1‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [(seq m (jOf m + 1)).2.2, (seq m (kOf m + 1)).2.2]
      _ = 2 := by norm_num
  have hweak : Tendsto (fun m : ℕ ↦ toWeakSpace ℝ X (x m)) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ X) = toWeakSpace ℝ X 0 := (map_zero (toWeakSpace ℝ X)).symm
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro ψ
    rw [map_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨i, hi_dist⟩ := hφ_dense.exists_dist_lt ψ (by positivity : 0 < ε / 4)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    refine ⟨max i N, fun m hm ↦ ?_⟩
    have him : i < m + 1 := Nat.lt_succ_of_le ((le_max_left i N).trans hm)
    have hNm : N ≤ m := (le_max_right i N).trans hm
    have hN_le : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hNm
    have hinv_le : (m + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) hN_le
    have hi_val : |φ i (x m)| < ε / 2 :=
      (hφ_lt m ⟨i, him⟩).trans (hinv_le.trans_lt (by simpa [one_div] using hN))
    have hdiff_val : |(ψ - φ i) (x m)| < ε / 2 := by
      have h1 : |(ψ - φ i) (x m)| ≤ ‖ψ - φ i‖ * ‖x m‖ := (ψ - φ i).le_opNorm (x m)
      have h2 : ‖ψ - φ i‖ * ‖x m‖ ≤ ‖ψ - φ i‖ * 2 :=
        mul_le_mul_of_nonneg_left (hx_le_two m) (norm_nonneg _)
      have hdist : ‖ψ - φ i‖ < ε / 4 := by rwa [← dist_eq_norm]
      linarith
    have htri : |ψ (x m)| ≤ |(ψ - φ i) (x m)| + |φ i (x m)| := by
      calc
        |ψ (x m)| = |(ψ - φ i) (x m) + φ i (x m)| := by
          congr 1
          simp
        _ ≤ |(ψ - φ i) (x m)| + |φ i (x m)| := abs_add_le _ _
    rw [Real.dist_eq, sub_zero]
    linarith
  have hnorm_bnd : ∀ (f : X → ℝ),
      (∀ m : ℕ, |f (x m) - 1| ≤ (m + 1 : ℝ)⁻¹) →
      Tendsto (fun m : ℕ ↦ f (x m)) atTop (𝓝 1) := fun f hf ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun m hm ↦ ?_⟩
    have hM_le : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    have hinv_le : (m + 1 : ℝ)⁻¹ ≤ (M + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) hM_le
    rw [Real.dist_eq]
    exact (hf m).trans_lt (hinv_le.trans_lt (by simpa [one_div] using hM))
  refine ⟨x, hweak, ?_, ?_, ?_⟩
  · exact hnorm_bnd norm fun m ↦ (hseq m (jOf m) (kOf m) (hjNe m)).1
  · exact hnorm_bnd (fun z ↦ ‖y + z‖) fun m ↦ (hseq m (jOf m) (kOf m) (hjNe m)).2.1
  · exact hnorm_bnd (fun z ↦ ‖y - z‖) fun m ↦ (hseq m (jOf m) (kOf m) (hjNe m)).2.2

/-- The sequence space `c₀ = C₀(ℕ, ℝ)` is weakly almost square (`WASQ`), obtained from
`isPositiveLASQ_c0` and `separableSpace_strongDual_c0` via `IsPositiveLASQ.isWASQ`. -/
theorem isWASQ_c0_via_main : NormedSpace.IsWASQ C₀(ℕ, ℝ) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ C₀(ℕ, ℝ)) :=
    separableSpace_strongDual_c0
  exact isPositiveLASQ_c0.isWASQ

end MainTheorems

end Papers.arxiv_2210_13306
