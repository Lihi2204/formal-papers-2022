module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_02446.ForestPartition

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Dynamic Programming Recurrence and Exact Evaluation of `\phi`

This module proves the Bellman optimality recurrence for `\Phi`, identifies
`\Phi(x) = \Psi(x) = (1 - x) / \delta` via alternating sequences and recursive telescoping,
reduces `\phi` (`centreRatioSup`) to `\sup_{x \in [\delta, 1]} \Phi(x)` via the Bellman forest
decomposition and single-chain witnesses, and evaluates `\phi = (1 - \delta) / \delta` together
with `\lambda(L < 1/2) \le (1 - \delta) \lambda(H > 1/2)` for Stanisław Cichomski and Adam
Osękowski, *"Contradictory predictions with multiple agents"* (`arXiv:2211.02446v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».prop_bellman_recurrence`, `bellmanPhi_eq_bellmanPsi`: Bellman
  optimality recurrence and exact identity `\Phi(x) = \Psi(x) = (1 - x) / \delta` on `[\delta, 1]`.
- `Papers.«arxiv-2211.02446».prop_centreRatioSup_eq_sup_bellmanPhi`, `lemma_centre`: reduction
  `\phi = \sup_{x \in [\delta, 1]} \Phi(x)` and evaluation `\phi = (1 - \delta) / \delta`.
- `Papers.«arxiv-2211.02446».volume_L_lt_le_of_isLambdaDeltaPair`: linear measure estimate
  `\lambda(L < 1/2) \le (1 - \delta) \lambda(H > 1/2)` for all `(H, L) \in \Lambda^\delta(k)`.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`):
  - Section 2, Lemma 2.7 (`\label{centre}`) and measure estimate in the proof of Theorem 1.2:
    `lemma_centre`, `volume_L_lt_le_of_isLambdaDeltaPair`.
  - Section 3, Propositions 3.2 (`\eqref{centre2}`–`\eqref{centre5}`) and 3.3 (`\eqref{BELL-re}`):
    `prop_centreRatioSup_eq_sup_bellmanPhi`, `prop_bellman_recurrence`, `bellmanPhi_eq_bellmanPsi`.
-/

public section

open MeasureTheory Filter Finset Topology
open scoped BigOperators MeasureTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Dynamic Programming Recurrence and Exact Evaluation -/

section BellmanEvaluation

private lemma ite_zero_eq {α : Type*} [Zero α] {P : Prop} [Decidable P] (h : ¬ P) (a : α) :
    (if P then a else 0) = 0 := by by_cases hp : P <;> [exact absurd hp h; simp [hp]]

private lemma ite_val_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by by_cases hp : P <;> [simp [hp]; exact absurd h hp]

private lemma ite_val_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by by_cases hp : P <;> [exact absurd hp h; simp [hp]]

private lemma halfOpenInterval_lo_mem (I : HalfOpenInterval) : I.lo ∈ I.toSet := by
  rw [HalfOpenInterval.toSet_def]; exact Set.left_mem_Ico.mpr I.lt

private lemma sum_fBiUnion_le {α : Type*} (s : Finset α) (t : α → Finset HalfOpenInterval) :
    ∑ b ∈ fBiUnion s t, b.len ≤ ∑ a ∈ s, ∑ b ∈ t a, b.len := by
  classical
  rw [fBiUnion_eq]; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ b ∈ t a ∪ s.biUnion t, b.len ≤
          (∑ b ∈ t a, b.len) + (∑ b ∈ s.biUnion t, b.len) := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ ↦ b.len_nonneg)
      exact hunion.trans (add_le_add le_rfl ih)

private def prependSeq (x : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => v n

private lemma seqWeight_cons {δ x y : ℝ} (hδ : 1 / 2 < δ)
    (hx : x ∈ Set.Icc δ 1) {v : ℕ → ℝ} (hv : IsAdmissibleSeq δ y v)
    (hy : y ∈ Set.Icc (1 - x + δ) 1) :
    IsAdmissibleSeq δ x (prependSeq x v) ∧
      seqWeight (prependSeq x v) = ((1 - x) / x) * (1 + seqWeight v) := by
  have hu : IsAdmissibleSeq δ x (prependSeq x v) := ⟨rfl,
    fun n ↦ by cases n with | zero => exact hx | succ m => exact hv.2.1 m,
    fun n ↦ by cases n with
      | zero => change 1 - x + δ ≤ v 0; rw [hv.1]; exact hy.1
      | succ m => exact hv.2.2 m⟩
  refine ⟨hu, ?_⟩; rw [seqWeight_def, seqWeight_def, (hu.summable hδ).tsum_eq_zero_add]
  have h0 : (∏ i ∈ Finset.range (0 + 1), (1 - prependSeq x v i) / prependSeq x v i) =
      (1 - x) / x := by simp [prependSeq]
  have hsucc : ∀ n : ℕ,
      (∏ i ∈ Finset.range (n + 1 + 1), (1 - prependSeq x v i) / prependSeq x v i) =
      ((1 - x) / x) * (∏ i ∈ Finset.range (n + 1), (1 - v i) / v i) := fun n ↦ by
    rw [Finset.prod_range_succ']; simp [prependSeq, mul_comm]
  rw [h0]; simp_rw [hsucc, tsum_mul_left]; ring

private lemma bellmanPhi_le_upper {δ y : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) (hy : y ∈ Set.Icc δ 1) :
    bellmanPhi δ y ≤ ∑' n : ℕ, ((1 - δ) / δ) ^ (n + 1) := by
  obtain ⟨v, hv⟩ := exists_admissibleSeq hδ2 hy; rw [bellmanPhi_def]
  refine csSup_le ⟨seqWeight v, v, hv, rfl⟩ ?_; rintro r ⟨w, hw, rfl⟩
  have hδpos : 0 < δ := by linarith
  have hq0 : 0 ≤ (1 - δ) / δ := div_nonneg (sub_nonneg.mpr hδ2) hδpos.le
  have hq1 : (1 - δ) / δ < 1 := (div_lt_one hδpos).mpr (by linarith)
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (hw.summable hδ1)
    ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective)
  induction n with
  | zero =>
      simpa using div_le_div₀ (sub_nonneg.mpr hδ2) (sub_le_sub_left (hw.2.1 0).1 1)
        hδpos (hw.2.1 0).1
  | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (div_le_div₀ (sub_nonneg.mpr hδ2) (sub_le_sub_left (hw.2.1 (k + 1)).1 1)
        hδpos (hw.2.1 (k + 1)).1) (div_nonneg (sub_nonneg.mpr (hw.2.1 (k + 1)).2)
        (hδpos.trans_le (hw.2.1 (k + 1)).1).le) (pow_nonneg hq0 (k + 1))

/-- Bellman optimality recurrence for `\Phi(x)` on `[\delta, 1]`. -/
theorem prop_bellman_recurrence {δ x : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1)
    (hx : x ∈ Set.Icc δ 1) :
    bellmanPhi δ x =
      ((1 - x) / x) * (1 + sSup { r : ℝ | ∃ y ∈ Set.Icc (1 - x + δ) 1, r = bellmanPhi δ y }) := by
  let Sy : Set ℝ := { r : ℝ | ∃ y ∈ Set.Icc (1 - x + δ) 1, r = bellmanPhi δ y }
  have hSy_ne : Sy.Nonempty := ⟨bellmanPhi δ 1, 1, ⟨by linarith [hx.1], le_rfl⟩, rfl⟩
  have hSy_bdd : BddAbove Sy :=
    ⟨∑' n : ℕ, ((1 - δ) / δ) ^ (n + 1), fun r ⟨y, hy, hr⟩ ↦
      hr ▸ bellmanPhi_le_upper hδ1 hδ2 ⟨by linarith [hy.1, hx.2], hy.2⟩⟩
  have hx_nonneg : 0 ≤ (1 - x) / x := div_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1])
  apply le_antisymm
  · obtain ⟨u₀, hu₀⟩ := exists_admissibleSeq hδ2 hx; rw [bellmanPhi_def]
    refine csSup_le ⟨seqWeight u₀, u₀, hu₀, rfl⟩ ?_; rintro r ⟨u, hu, rfl⟩
    let v : ℕ → ℝ := fun n ↦ u (n + 1)
    have hy_mem : u 1 ∈ Set.Icc (1 - x + δ) 1 := ⟨by simpa [hu.1] using hu.2.2 0, (hu.2.1 1).2⟩
    have hv : IsAdmissibleSeq δ (u 1) v := ⟨rfl, fun n ↦ hu.2.1 (n + 1), fun n ↦ hu.2.2 (n + 1)⟩
    have hu_eq : u = prependSeq x v := by ext n; cases n with | zero => exact hu.1 | succ m => rfl
    rw [hu_eq, (seqWeight_cons hδ1 hx hv hy_mem).2]
    exact mul_le_mul_of_nonneg_left (add_le_add_right ((le_csSup (bellmanPhi_bddAbove hδ1 hδ2)
      ⟨v, hv, rfl⟩).trans (le_csSup hSy_bdd ⟨u 1, hy_mem, rfl⟩)) 1) hx_nonneg
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · simp only [sub_self, zero_div, zero_mul]; exact bellmanPhi_nonneg hδ1 hδ2 hx
    · have hx_pos : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx_lt) (by linarith [hx.1])
      have hsup_le : sSup Sy ≤ bellmanPhi δ x / ((1 - x) / x) - 1 := by
        refine csSup_le hSy_ne ?_; rintro r ⟨y, hy, rfl⟩
        obtain ⟨v₀, hv₀⟩ := exists_admissibleSeq hδ2 ⟨by linarith [hy.1, hx.2], hy.2⟩
        rw [bellmanPhi_def δ y]
        refine csSup_le ⟨seqWeight v₀, v₀, hv₀, rfl⟩ fun s ⟨v, hv, hs⟩ ↦ hs ▸ ?_
        obtain ⟨hu, h_eq⟩ := seqWeight_cons hδ1 hx hv hy
        have hle := h_eq ▸ le_csSup (bellmanPhi_bddAbove hδ1 hδ2) ⟨prependSeq x v, hu, rfl⟩
        rw [← bellmanPhi_def] at hle
        linarith [(le_div_iff₀' hx_pos).mpr hle]
      exact (le_div_iff₀' hx_pos).mp (by linarith)

/-- Exact evaluation `\Phi(x) = \Psi(x) = (1 - x) / \delta` on `[\delta, 1]`. -/
theorem bellmanPhi_eq_bellmanPsi {δ x : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1)
    (hx : x ∈ Set.Icc δ 1) :
    bellmanPhi δ x = bellmanPsi δ x := by
  have hδpos : 0 < δ := by linarith
  apply le_antisymm
  · have h_part : ∀ (m : ℕ) (z : ℝ) (_ : z ∈ Set.Icc δ 1) (u : ℕ → ℝ),
        IsAdmissibleSeq δ z u →
        ∑ n ∈ Finset.range (m + 1), (∏ i ∈ Finset.range (n + 1), (1 - u i) / u i) ≤
          bellmanPsi δ z := fun m ↦ by
      induction m with
      | zero =>
          intro z hz u hu
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.prod_singleton,
            bellmanPsi_def]
          rw [hu.1]; exact div_le_div₀ (sub_nonneg.mpr hz.2) le_rfl hδpos hz.1
      | succ k ih =>
          intro z hz u hu; let v : ℕ → ℝ := fun i ↦ u (i + 1)
          have hy_mem : u 1 ∈ Set.Icc (1 - z + δ) 1 :=
            ⟨by simpa [hu.1] using hu.2.2 0, (hu.2.1 1).2⟩
          have ih_v := ih (u 1) ⟨by linarith [hy_mem.1, hz.2], hy_mem.2⟩ v
            ⟨rfl, fun n ↦ hu.2.1 (n + 1), fun n ↦ hu.2.2 (n + 1)⟩
          rw [Finset.sum_range_succ']
          have h0 : (∏ i ∈ Finset.range (0 + 1), (1 - u i) / u i) = (1 - z) / z := by simp [hu.1]
          have hsucc : ∀ n : ℕ, (∏ i ∈ Finset.range (n + 1 + 1), (1 - u i) / u i) =
              ((1 - z) / z) * (∏ i ∈ Finset.range (n + 1), (1 - v i) / v i) := fun n ↦ by
            rw [Finset.prod_range_succ']; simp [v, hu.1, mul_comm]
          rw [h0]; simp_rw [hsucc, ← Finset.mul_sum]
          have hz_nonneg : 0 ≤ (1 - z) / z := div_nonneg (sub_nonneg.mpr hz.2) (by linarith [hz.1])
          have hpsi_y : bellmanPsi δ (u 1) ≤ (z - δ) / δ := by
            rw [bellmanPsi_def]; exact div_le_div_of_nonneg_right (by linarith [hy_mem.1]) hδpos.le
          calc ((1 - z) / z) * (∑ n ∈ Finset.range (k + 1),
                  ∏ i ∈ Finset.range (n + 1), (1 - v i) / v i) + (1 - z) / z
              = ((1 - z) / z) * (1 + ∑ n ∈ Finset.range (k + 1),
                  ∏ i ∈ Finset.range (n + 1), (1 - v i) / v i) := by ring
            _ ≤ ((1 - z) / z) * (1 + bellmanPsi δ (u 1)) :=
                mul_le_mul_of_nonneg_left (add_le_add_right ih_v 1) hz_nonneg
            _ ≤ ((1 - z) / z) * (1 + (z - δ) / δ) :=
                mul_le_mul_of_nonneg_left (add_le_add_right hpsi_y 1) hz_nonneg
            _ = bellmanPsi δ z := by
                have hz0 : z ≠ 0 := by linarith [hz.1]
                have hδ0 : δ ≠ 0 := hδpos.ne'; rw [bellmanPsi_def]; field_simp; ring
    obtain ⟨u₀, hu₀⟩ := exists_admissibleSeq hδ2 hx; rw [bellmanPhi_def]
    refine csSup_le ⟨seqWeight u₀, u₀, hu₀, rfl⟩ fun r ⟨u, hu, hr⟩ ↦ hr ▸ ?_
    rw [seqWeight_def]; refine le_of_tendsto (hu.summable hδ1).tendsto_sum_tsum_nat ?_
    rw [eventually_atTop]
    exact ⟨1, fun N hN ↦
      by obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩; exact h_part m x hx u hu⟩
  · let u : ℕ → ℝ := fun n ↦ if Even n then x else 1 - x + δ
    have hu : IsAdmissibleSeq δ x u := ⟨by dsimp [u],
      fun n ↦ by
        dsimp [u]; split_ifs <;> [exact hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩],
      fun n ↦ by
        dsimp [u]; by_cases hn : Even n
        · rw [ite_val_eq hn, ite_val_neg (fun h ↦ (Nat.even_add_one.mp h) hn)]
        · rw [ite_val_neg hn, ite_val_eq (Nat.even_add_one.mpr hn)]; linarith⟩
    have h_eq : seqWeight u = bellmanPsi δ x := by
      let a : ℝ := (1 - x) / x; let b : ℝ := (x - δ) / (1 - x + δ)
      have hab0 : 0 ≤ a * b := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
        (div_nonneg (sub_nonneg.mpr hx.1) (by linarith [hx.2]))
      have hx_ne : x ≠ 0 := by linarith [hx.1]
      have h1xδ_pos : 0 < 1 - x + δ := by linarith [hx.2]
      have h1xδ_ne : 1 - x + δ ≠ 0 := h1xδ_pos.ne'
      have h1_sub_ab : 1 - a * b = δ / (x * (1 - x + δ)) := by dsimp [a, b]; field_simp; ring
      have hab1 : a * b < 1 := by
        rw [← sub_pos, h1_sub_ab]; exact div_pos hδpos (mul_pos (by linarith [hx.1]) h1xδ_pos)
      have hu_ev : ∀ k, (1 - u (2 * k)) / u (2 * k) = a := fun k ↦ by
        dsimp [u, a]; rw [ite_val_eq ⟨k, by ring⟩]
      have hu_odd : ∀ k, (1 - u (2 * k + 1)) / u (2 * k + 1) = b := fun k ↦ by
        dsimp [u, b]; rw [ite_val_neg (fun ⟨r, hr⟩ ↦ by omega)]; ring
      have hP_even_odd : ∀ m : ℕ,
          (∏ i ∈ Finset.range (2 * m + 1), (1 - u i) / u i) = a * (a * b) ^ m ∧
          (∏ i ∈ Finset.range (2 * m + 2), (1 - u i) / u i) = (a * b) ^ (m + 1) := fun m ↦ by
        induction m with
        | zero =>
            rw [show 2 * 0 + 1 = 1 by rfl, show 2 * 0 + 2 = 2 by rfl, Finset.prod_range_one,
              Finset.prod_range_succ, Finset.prod_range_one, hu_ev 0, hu_odd 0]
            exact ⟨by ring, by ring⟩
        | succ k ih =>
            have h1 : (∏ i ∈ Finset.range (2 * (k + 1) + 1), (1 - u i) / u i) =
                a * (a * b) ^ (k + 1) := by
              rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Finset.prod_range_succ,
                ih.2, show 2 * k + 2 = 2 * (k + 1) by omega, hu_ev (k + 1)]; ring
            refine ⟨h1, ?_⟩
            rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, Finset.prod_range_succ,
              h1, hu_odd (k + 1)]; ring
      have h_tendsto_full : Tendsto (fun M : ℕ ↦
          ∑ n ∈ Finset.range (2 * M), ∏ i ∈ Finset.range (n + 1), (1 - u i) / u i)
          atTop (𝓝 (seqWeight u)) := by
        rw [seqWeight_def]; exact (hu.summable hδ1).tendsto_sum_tsum_nat.comp
          (tendsto_atTop_atTop_of_monotone (fun _ _ hmn ↦ Nat.mul_le_mul_left 2 hmn)
            fun N ↦ ⟨N, by omega⟩)
      have h_sum_split : ∀ M : ℕ,
          (∑ n ∈ Finset.range (2 * M), ∏ i ∈ Finset.range (n + 1), (1 - u i) / u i) =
          (a + a * b) * ∑ m ∈ Finset.range M, (a * b) ^ m := fun M ↦ by
        induction M with
        | zero => simp
        | succ k ih =>
            rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, Finset.sum_range_succ,
              (hP_even_odd k).1, (hP_even_odd k).2]; ring
      have h_geom := (summable_geometric_of_lt_one hab0 hab1).tendsto_sum_tsum_nat
      rw [tsum_geometric_of_lt_one hab0 hab1] at h_geom
      have h_tendsto_rhs : Tendsto (fun M : ℕ ↦
          ∑ n ∈ Finset.range (2 * M), ∏ i ∈ Finset.range (n + 1), (1 - u i) / u i)
          atTop (𝓝 ((a + a * b) * (1 - a * b)⁻¹)) := by
        simp_rw [h_sum_split]; exact h_geom.const_mul (a + a * b)
      rw [tendsto_nhds_unique h_tendsto_full h_tendsto_rhs, h1_sub_ab, bellmanPsi_def]
      dsimp [a, b]; have hδ0 : δ ≠ 0 := hδpos.ne'; field_simp; ring
    exact h_eq ▸ le_csSup (bellmanPhi_bddAbove hδ1 hδ2) ⟨u, hu, rfl⟩

end BellmanEvaluation

/-! ### Reduction of `\phi` to `\sup \Phi` and Exact Formula -/

section CentreSupremum

private noncomputable def desc {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (I : HalfOpenInterval) : ℕ → Finset HalfOpenInterval
  | 0 => {I}
  | d + 1 => fBiUnion (desc F I d) F.children

private lemma desc_succ_eq {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (I : HalfOpenInterval) (d : ℕ) :
    desc F I (d + 1) = fBiUnion (F.children I) (fun C ↦ desc F C d) := by
  induction d with
  | zero =>
      ext x; simp only [desc, mem_fBiUnion, Finset.mem_singleton]
      exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨x, ha ▸ hx, rfl⟩, fun ⟨C, hC, hx⟩ ↦ ⟨I, rfl, hx.symm ▸ hC⟩⟩
  | succ d ih =>
      change fBiUnion (desc F I (d + 1)) F.children = _
      rw [ih]; ext x; simp only [desc, mem_fBiUnion]
      exact ⟨fun ⟨K, ⟨C, hC, hKC⟩, hx⟩ ↦ ⟨C, hC, K, hKC, hx⟩,
        fun ⟨C, hC, K, hKC, hx⟩ ↦ ⟨K, ⟨C, hC, hKC⟩, hx⟩⟩

private lemma level_eq_biUnion_desc {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (d : ℕ) :
    F.level d = fBiUnion (F.level 0) (fun I ↦ desc F I d) := by
  induction d with
  | zero =>
      ext x; simp only [desc, mem_fBiUnion, Finset.mem_singleton]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨I, hI, hx⟩ ↦ hx.symm ▸ hI⟩
  | succ d ih =>
      rw [F.level_succ, ih]; ext x; simp only [desc, mem_fBiUnion]
      exact ⟨fun ⟨K, ⟨I, hI, hIK⟩, hx⟩ ↦ ⟨I, hI, K, hIK, hx⟩,
        fun ⟨I, hI, K, hIK, hx⟩ ↦ ⟨K, ⟨I, hI, hIK⟩, hx⟩⟩

private lemma sum_desc_len_le {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1)
    (hHL : IsLambdaDeltaPair δ k H L) (m : ℕ) :
    ∀ (i : ℕ) (I : HalfOpenInterval), I ∈ F.level i →
      ∑ d ∈ Finset.range m, (∑ K ∈ desc F I (d + 1), K.len) ≤
        I.len * bellmanPhi δ (H I.lo) := by
  classical
  induction m with
  | zero =>
      intro i I hI; obtain ⟨x, hx_Icc, hx_const⟩ := F.const_on_vertex i I hI
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg I.len_nonneg
        (bellmanPhi_nonneg hδ1 hδ2 ((hx_const I.lo (halfOpenInterval_lo_mem I)).symm ▸ hx_Icc))
  | succ m ih =>
      intro i I hI; obtain ⟨x, hx_Icc, hx_const⟩ := F.const_on_vertex i I hI
      have hx_eq : x = H I.lo := (hx_const I.lo (halfOpenInterval_lo_mem I)).symm
      rw [← hx_eq]; obtain ⟨hsub, hsum⟩ := F.children_spec i I hI x hx_const
      let Sy : Set ℝ := { r : ℝ | ∃ y ∈ Set.Icc (1 - x + δ) 1, r = bellmanPhi δ y }
      have hSy_bdd : BddAbove Sy :=
        ⟨∑' n : ℕ, ((1 - δ) / δ) ^ (n + 1), fun r ⟨y, hy, hr⟩ ↦
          hr ▸ bellmanPhi_le_upper hδ1 hδ2 ⟨by linarith [hy.1, hx_Icc.2], hy.2⟩⟩
      have h_child_le : ∀ C ∈ F.children I,
          C.len + ∑ d ∈ Finset.range m, (∑ K ∈ desc F C (d + 1), K.len) ≤
            C.len * (1 + sSup Sy) := fun C hC ↦ by
        have hC_lvl : C ∈ F.level (i + 1) := by
          rw [F.level_succ, fBiUnion_eq]; exact Finset.mem_biUnion.mpr ⟨I, hI, hC⟩
        have ihC := ih (i + 1) C hC_lvl
        obtain ⟨y, hy_Icc, hy_const⟩ := F.const_on_vertex (i + 1) C hC_lvl
        have hy_eq : H C.lo = y := hy_const C.lo (halfOpenInterval_lo_mem C)
        have hC_L := hsub C hC (halfOpenInterval_lo_mem C)
        have hmem_L : C.lo ∈ {t : ℝ | 0 ≤ t ∧ L t < 1 / 2} :=
          ⟨hC_L.1, by rw [hC_L.2]; linarith [hx_Icc.1]⟩
        rw [← hHL.2.2.2] at hmem_L; simp only [Set.mem_ofPred_eq] at hmem_L
        have hy_mem : y ∈ Set.Icc (1 - x + δ) 1 :=
          ⟨by have h1 := hmem_L.2; rw [hC_L.2, hy_eq] at h1; exact h1, hy_Icc.2⟩
        have hphi_le : bellmanPhi δ (H C.lo) ≤ sSup Sy := hy_eq ▸ le_csSup hSy_bdd ⟨y, hy_mem, rfl⟩
        linarith [mul_le_mul_of_nonneg_left hphi_le C.len_nonneg]
      calc ∑ d ∈ Finset.range (m + 1), (∑ K ∈ desc F I (d + 1), K.len)
          = (∑ K ∈ desc F I 1, K.len) +
              ∑ d ∈ Finset.range m, (∑ K ∈ desc F I (d + 2), K.len) := by
              rw [Finset.sum_range_succ', add_comm]
        _ ≤ (∑ C ∈ F.children I, C.len) +
              ∑ d ∈ Finset.range m, (∑ C ∈ F.children I, ∑ K ∈ desc F C (d + 1), K.len) := by
              refine add_le_add (by simp [desc, fBiUnion_eq]) (Finset.sum_le_sum fun d _ ↦ ?_)
              rw [desc_succ_eq]; exact sum_fBiUnion_le (F.children I) (fun C ↦ desc F C (d + 1))
        _ = ∑ C ∈ F.children I,
              (C.len + ∑ d ∈ Finset.range m, ∑ K ∈ desc F C (d + 1), K.len) := by
              rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        _ ≤ ∑ C ∈ F.children I, C.len * (1 + sSup Sy) := Finset.sum_le_sum h_child_le
        _ = I.len * (((1 - x) / x) * (1 + sSup Sy)) := by rw [← Finset.sum_mul, hsum]; ring
        _ = I.len * bellmanPhi δ x := by rw [prop_bellman_recurrence hδ1 hδ2 hx_Icc]

private lemma chain_witness_of_admissible {δ x : ℝ} (_ : 1 / 2 < δ) (hδ2 : δ ≤ 1)
    (_ : x ∈ Set.Icc δ 1) (hx_lt : x < 1) {u : ℕ → ℝ} (hu : IsAdmissibleSeq δ x u)
    (m : ℕ) :
    ∃ (k : ℕ) (H L : ℝ → ℝ), 0 < k ∧ IsLambdaDeltaPair δ k H L ∧
      0 < volume {z : ℝ | 0 ≤ z ∧ 1 / 2 < H z} ∧
      ∑ n ∈ Finset.range (m + 1), (∏ i ∈ Finset.range (n + 1), (1 - u i) / u i) =
        volume.real {z : ℝ | 0 ≤ z ∧ L z < 1 / 2} /
          (volume.real {z : ℝ | 0 ≤ z ∧ 1 / 2 < H z} -
            volume.real {z : ℝ | 0 ≤ z ∧ L z < 1 / 2}) := by
  classical
  let S_idx : Finset ℕ := (Finset.range (m + 1)).filter (fun j ↦ ∀ i ≤ j, u i < 1)
  have h0_mem : 0 ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m),
    fun i hi ↦ by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; exact hu.1 ▸ hx_lt⟩
  let m' : ℕ := S_idx.max' ⟨0, h0_mem⟩
  have hm'_mem := Finset.max'_mem S_idx ⟨0, h0_mem⟩
  have hu_lt1 : ∀ i ≤ m', u i < 1 := (Finset.mem_filter.mp hm'_mem).2
  have hsum_eq : ∑ n ∈ Finset.range (m + 1), (∏ i ∈ Finset.range (n + 1), (1 - u i) / u i) =
      ∑ n ∈ Finset.range (m' + 1), (∏ i ∈ Finset.range (n + 1), (1 - u i) / u i) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (· ≤ m')]
    have hfilt1 : (Finset.range (m + 1)).filter (· ≤ m') = Finset.range (m' + 1) := by
      have hm'_le : m' ≤ m :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm'_mem).1)
      ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hfilt2 : ∑ n ∈ (Finset.range (m + 1)).filter (fun j ↦ ¬ j ≤ m'),
        (∏ i ∈ Finset.range (n + 1), (1 - u i) / u i) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_; rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnot : m' + 1 ∉ S_idx := fun h ↦ by have := Finset.le_max' S_idx (m' + 1) h; omega
      simp only [S_idx, Finset.mem_filter, Finset.mem_range, not_and, not_forall, not_lt] at hnot
      obtain ⟨i, hi1, hi2⟩ := hnot (by omega)
      obtain rfl : i = m' + 1 := by by_contra hne; exact (hu_lt1 i (by omega)).not_ge hi2
      have hu_eq1 : u (m' + 1) = 1 := le_antisymm (hu.2.1 (m' + 1)).2 hi2
      exact Finset.prod_eq_zero
        (Finset.mem_range.mpr (by omega : m' + 1 < n + 1)) (by simp [hu_eq1])
    rw [hfilt1, hfilt2, add_zero]
  let w : ℕ → ℝ := Nat.rec 1 (fun n wn ↦ ((1 - u n) / u n) * wn)
  have hw_pos : ∀ n ≤ m' + 1, 0 < w n := fun n ↦ by
    induction n with
    | zero => intro _; norm_num [w]
    | succ k ih =>
        intro hk
        exact mul_pos (div_pos (sub_pos.mpr (hu_lt1 k (by omega)))
          (by linarith [(hu.2.1 k).1])) (ih (by omega))
  have hw_prod : ∀ n, w (n + 1) = ∏ i ∈ Finset.range (n + 1), (1 - u i) / u i := fun n ↦ by
    induction n with
    | zero => simp [w]
    | succ k ih =>
        rw [Finset.prod_range_succ, ← ih]
        change ((1 - u (k + 1)) / u (k + 1)) * w (k + 1) = w (k + 1) * ((1 - u (k + 1)) / u (k + 1))
        ring
  let N : ℕ := m' + 2
  let t : Fin (N + 1) → ℝ := fun j ↦ ∑ i ∈ Finset.range j.1, w i
  have ht0 : t 0 = 0 := by simp [t]
  have ht_mono : StrictMono t := fun i j hij ↦ by
    change ∑ r ∈ Finset.range i.1, w r < ∑ r ∈ Finset.range j.1, w r
    rw [← Finset.sum_range_add_sum_Ico w (Fin.lt_def.mp hij).le]
    have hpos_ico : 0 < ∑ r ∈ Finset.Ico i.1 j.1, w r :=
      Finset.sum_pos (fun r hr ↦ hw_pos r (by
        have hr2 := (Finset.mem_Ico.mp hr).2
        have hj2 : j.1 ≤ m' + 2 := Nat.lt_succ_iff.mp j.2; omega))
        ⟨i.1, Finset.mem_Ico.mpr ⟨le_rfl, Fin.lt_def.mp hij⟩⟩
    linarith
  have ht_diff : ∀ r : Fin N, t r.succ - t r.castSucc = w r.1 := fun r ↦ by
    simp [t, Finset.sum_range_succ]
  let hVal : Fin N → ℝ := fun r ↦ if r.1 ≤ m' then u r.1 else 1
  let lVal : Fin N → ℝ := fun r ↦ if r.1 = 0 then 1 / 2 else 1 - u (r.1 - 1)
  let Hc : ℝ → ℝ := chainFun t hVal (1 / 2)
  let Lc : ℝ → ℝ := chainFun t lVal (1 / 2)
  have h_hVal_Icc : ∀ r : Fin N, hVal r ∈ Set.Icc δ 1 := fun r ↦ by
    dsimp [hVal]; split_ifs with hr
    · exact hu.2.1 r.1
    · exact ⟨hδ2, le_rfl⟩
  have h_lVal_bounds : ∀ r : Fin N,
      (r.1 = 0 → lVal r = 1 / 2) ∧
      (r.1 ≠ 0 → 0 < lVal r ∧ lVal r ≤ 1 - δ ∧ lVal r + δ ≤ hVal r) := fun r ↦ by
    refine ⟨fun hr0 ↦ by dsimp [lVal]; exact ite_val_eq hr0 _ _, fun hr0 ↦ ?_⟩
    have hr_le : r.1 - 1 ≤ m' := by have := r.2; omega
    have hu_mem := hu.2.1 (r.1 - 1); have hu_lt := hu_lt1 (r.1 - 1) hr_le
    have h_eq_l : lVal r = 1 - u (r.1 - 1) := by dsimp [lVal]; exact ite_val_neg hr0 _ _
    rw [h_eq_l]; refine ⟨by linarith, by linarith [hu_mem.1], ?_⟩
    dsimp [hVal]; split_ifs with hr_m'
    · have hadm := hu.2.2 (r.1 - 1); rw [show (r.1 - 1) + 1 = r.1 by omega] at hadm; exact hadm
    · linarith [hu_mem.1]
  have h_bounds : ∀ z, 0 ≤ z → 0 ≤ Lc z ∧ Lc z ≤ 1 / 2 ∧ 1 / 2 ≤ Hc z ∧ Hc z ≤ 1 := fun z hz ↦ by
    dsimp [Hc, Lc]; rcases chainFun_trichotomy ht_mono ht0 hz with ⟨r, hzr⟩ | htail
    · rw [chainFun_apply_Ico ht_mono hVal (1 / 2) r hzr,
        chainFun_apply_Ico ht_mono lVal (1 / 2) r hzr]
      rcases eq_or_ne r.1 0 with hr0 | hr0
      · rw [(h_lVal_bounds r).1 hr0]
        exact ⟨by norm_num, le_rfl, by linarith [(h_hVal_Icc r).1], (h_hVal_Icc r).2⟩
      · obtain ⟨hl0, _, _⟩ := (h_lVal_bounds r).2 hr0
        exact ⟨hl0.le, by linarith, by linarith [(h_hVal_Icc r).1], (h_hVal_Icc r).2⟩
    · rw [chainFun_apply_tail ht_mono hVal (1 / 2) htail,
        chainFun_apply_tail ht_mono lVal (1 / 2) htail]; norm_num
  have hH_gt : volume.real {z : ℝ | 0 ≤ z ∧ 1 / 2 < Hc z} =
      1 + ∑ r ∈ Finset.range (m' + 1), w (r + 1) := by
    dsimp [Hc]
    rw [(chainFun_setOf_pred ht_mono ht0 hVal (1 / 2) (fun y ↦ 1 / 2 < y) (lt_irrefl _)).2]
    have hsum1 : (∑ r : Fin N, if 1 / 2 < hVal r then t r.succ - t r.castSucc else 0) =
        ∑ r : Fin N, w r.1 := Finset.sum_congr rfl fun r _ ↦ by
      rw [ht_diff]; exact ite_val_eq (by linarith [(h_hVal_Icc r).1]) _ _
    rw [hsum1, Fin.sum_univ_eq_sum_range (fun j ↦ w j), show N = (m' + 1) + 1 by omega,
      Finset.sum_range_succ']
    have hw0 : w 0 = 1 := rfl; linarith
  have hL_lt : volume.real {z : ℝ | 0 ≤ z ∧ Lc z < 1 / 2} =
      ∑ r ∈ Finset.range (m' + 1), w (r + 1) := by
    dsimp [Lc]
    rw [(chainFun_setOf_pred ht_mono ht0 lVal (1 / 2) (fun y ↦ y < 1 / 2) (lt_irrefl _)).2]
    have h_eq_sum : (∑ r : Fin N, if lVal r < 1 / 2 then t r.succ - t r.castSucc else 0) =
        ∑ r : Fin N, if r.1 ≠ 0 then w r.1 else 0 := Finset.sum_congr rfl fun r _ ↦ by
      rw [ht_diff]; by_cases hr0 : r.1 = 0
      · rw [ite_zero_eq (by rw [(h_lVal_bounds r).1 hr0]; norm_num), ite_zero_eq (not_not.mpr hr0)]
      · rw [ite_val_eq (by linarith [(h_lVal_bounds r).2 hr0 |>.2.1]) _ _, ite_val_eq hr0 _ _]
    rw [h_eq_sum, Fin.sum_univ_eq_sum_range (fun j ↦ if j ≠ 0 then w j else 0),
      show N = (m' + 1) + 1 by omega, Finset.sum_range_succ']; simp
  have hH_pos : 0 < volume {z : ℝ | 0 ≤ z ∧ 1 / 2 < Hc z} := by
    have hsub : Set.Ico (t (0 : Fin N).castSucc) (t (0 : Fin N).succ) ⊆
        {z : ℝ | 0 ≤ z ∧ 1 / 2 < Hc z} := by
      dsimp [Hc]
      rw [(chainFun_setOf_pred ht_mono ht0 hVal (1 / 2) (fun y ↦ 1 / 2 < y) (lt_irrefl _)).1]
      intro z hz
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      exact ⟨0, by linarith [(h_hVal_Icc 0).1], hz⟩
    have hlt_01 : t (0 : Fin N).castSucc < t (0 : Fin N).succ := ht_mono (by simp)
    have hvol_pos : 0 < volume (Set.Ico (t (0 : Fin N).castSucc) (t (0 : Fin N).succ)) := by
      rw [Real.volume_Ico, ENNReal.ofReal_pos]; linarith
    exact hvol_pos.trans_le (measure_mono hsub)
  have h_cond4 : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      ((1 - y) / y) * (volume.real {z : ℝ | 0 ≤ z ∧ Hc z = y} +
          volume.real {z : ℝ | 0 ≤ z ∧ Lc z = y}) =
        volume.real {z : ℝ | 0 ≤ z ∧ Hc z = 1 - y} +
          volume.real {z : ℝ | 0 ≤ z ∧ Lc z = 1 - y} := fun y hy ↦ by
    by_cases hy1 : y = 1
    · subst hy1
      have hL1 : {z : ℝ | 0 ≤ z ∧ Lc z = 1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z ⟨hz0, hzL⟩ ↦ by linarith [(h_bounds z hz0).2.1]
      have hH0 : {z : ℝ | 0 ≤ z ∧ Hc z = 0} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z ⟨hz0, hzH⟩ ↦ by linarith [(h_bounds z hz0).2.2.1]
      have hL0 : {z : ℝ | 0 ≤ z ∧ Lc z = 0} = ∅ := by
        dsimp [Lc]
        rw [(chainFun_setOf_pred ht_mono ht0 lVal (1 / 2) (fun v ↦ v = 0) (by norm_num)).1]
        simp only [Set.iUnion_eq_empty, Finset.mem_filter, Finset.mem_univ, true_and]
        intro r hr; rcases eq_or_ne r.1 0 with hr0 | hr0
        · rw [(h_lVal_bounds r).1 hr0] at hr; norm_num at hr
        · linarith [(h_lVal_bounds r).2 hr0 |>.1]
      rw [hL1, show (1 - (1 : ℝ)) = 0 by ring, hH0, hL0]; simp
    · by_cases hy12 : y = 1 / 2
      · subst hy12; dsimp [Hc, Lc]
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
          volume_real_chainFun_tail ht_mono ht0 hVal (1 / 2),
          volume_real_chainFun_tail ht_mono ht0 lVal (1 / 2)]; simp
      · have h1y12 : 1 - y ≠ 1 / 2 := fun h ↦ hy12 (by linarith)
        dsimp [Hc, Lc]
        rw [(chainFun_setOf_pred ht_mono ht0 hVal (1 / 2) (fun v ↦ v = y) (Ne.symm hy12)).2,
          (chainFun_setOf_pred ht_mono ht0 lVal (1 / 2) (fun v ↦ v = y) (Ne.symm hy12)).2,
          (chainFun_setOf_pred ht_mono ht0 hVal (1 / 2) (fun v ↦ v = 1 - y)
            (Ne.symm h1y12)).2,
          (chainFun_setOf_pred ht_mono ht0 lVal (1 / 2) (fun v ↦ v = 1 - y)
            (Ne.symm h1y12)).2]
        simp_rw [ht_diff]
        have hh_last : hVal (Fin.last (m' + 1)) = 1 := by simp [hVal]
        have hh_cast : ∀ j : Fin (m' + 1), hVal j.castSucc = u j.1 := fun j ↦ by
          dsimp [hVal]; exact ite_val_eq (Nat.lt_succ_iff.mp j.2) _ _
        have hl_zero : lVal 0 = 1 / 2 := by simp [lVal]
        have hl_succ : ∀ j : Fin (m' + 1), lVal j.succ = 1 - u j.1 := fun j ↦ by dsimp [lVal]
        have hsum_hVal : ∀ z : ℝ, z ≠ 1 →
            (∑ r : Fin N, if hVal r = z then w r.1 else 0) =
            ∑ j : Fin (m' + 1), if u j.1 = z then w j.1 else 0 := fun z hz ↦ by
          rw [Fin.sum_univ_castSucc, hh_last, ite_zero_eq hz.symm, add_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hh_cast]
        have hsum_lVal : ∀ z : ℝ, z ≠ 1 / 2 →
            (∑ r : Fin N, if lVal r = z then w r.1 else 0) =
            ∑ j : Fin (m' + 1), if 1 - u j.1 = z then w (j.1 + 1) else 0 := fun z hz ↦ by
          rw [Fin.sum_univ_succ, hl_zero, ite_zero_eq hz.symm, zero_add]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hl_succ]
        rw [hsum_hVal y hy1, hsum_hVal (1 - y) (fun h ↦ by linarith [hy.1]),
          hsum_lVal y hy12, hsum_lVal (1 - y) h1y12, mul_add, Finset.mul_sum, Finset.mul_sum]
        have h_term1 : ∀ j : Fin (m' + 1),
            ((1 - y) / y) * (if u j.1 = y then w j.1 else 0) =
            if 1 - u j.1 = 1 - y then w (j.1 + 1) else 0 := fun j ↦ by
          by_cases h1 : u j.1 = y
          · have h2 : 1 - u j.1 = 1 - y := by linarith
            rw [ite_val_eq h1, ite_val_eq h2, ← h1]
          · have h2 : ¬ (1 - u j.1 = 1 - y) := fun h ↦ h1 (by linarith)
            rw [ite_zero_eq h1, ite_zero_eq h2, mul_zero]
        have h_term2 : ∀ j : Fin (m' + 1),
            ((1 - y) / y) * (if 1 - u j.1 = y then w (j.1 + 1) else 0) =
            if u j.1 = 1 - y then w j.1 else 0 := fun j ↦ by
          have huj_lt1 : u j.1 < 1 := hu_lt1 j.1 (Nat.lt_succ_iff.mp j.2)
          have huj_pos : 0 < u j.1 := by linarith [(hu.2.1 j.1).1]
          by_cases h1 : 1 - u j.1 = y
          · have h2 : u j.1 = 1 - y := by linarith
            rw [ite_val_eq h1, ite_val_eq h2, ← h1]
            change ((1 - (1 - u j.1)) / (1 - u j.1)) * (((1 - u j.1) / u j.1) * w j.1) = w j.1
            have hne1 : 1 - u j.1 ≠ 0 := by linarith
            have hne2 : u j.1 ≠ 0 := huj_pos.ne'; field_simp; ring
          · have h2 : ¬ (u j.1 = 1 - y) := fun h ↦ h1 (by linarith)
            rw [ite_zero_eq h1, ite_zero_eq h2, mul_zero]
        simp_rw [h_term1, h_term2, add_comm]
  have h_delta_eq : {z : ℝ | 0 ≤ z ∧ Lc z + δ ≤ Hc z} = {z : ℝ | 0 ≤ z ∧ Lc z < 1 / 2} := by
    dsimp [Hc, Lc]
    rw [(chainFun_setOf_pred ht_mono ht0 lVal (1 / 2) (fun v ↦ v < 1 / 2) (lt_irrefl _)).1]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz0, hz_le⟩; rcases chainFun_trichotomy ht_mono ht0 hz0 with ⟨r, hzr⟩ | htail
      · rw [chainFun_apply_Ico ht_mono hVal (1 / 2) r hzr,
          chainFun_apply_Ico ht_mono lVal (1 / 2) r hzr] at hz_le
        refine ⟨r, ?_, hzr⟩; rcases eq_or_ne r.1 0 with hr0 | hr0
        · rw [(h_lVal_bounds r).1 hr0] at hz_le; linarith [(h_hVal_Icc r).2]
        · linarith [(h_lVal_bounds r).2 hr0 |>.2.1]
      · rw [chainFun_apply_tail ht_mono hVal (1 / 2) htail,
          chainFun_apply_tail ht_mono lVal (1 / 2) htail] at hz_le; linarith
    · rintro ⟨r, hrL, hzr⟩
      have hz0 : 0 ≤ z := (ht0 ▸ ht_mono.monotone (Fin.zero_le r.castSucc)).trans hzr.1
      rw [chainFun_apply_Ico ht_mono hVal (1 / 2) r hzr,
        chainFun_apply_Ico ht_mono lVal (1 / 2) r hzr]
      have hr0 : r.1 ≠ 0 := fun hr0' ↦ by
        rw [(h_lVal_bounds r).1 hr0'] at hrL; exact lt_irrefl _ hrL
      exact ⟨hz0, (h_lVal_bounds r).2 hr0 |>.2.2⟩
  let S_meas : ℝ := (1 + ∑ r ∈ Finset.range (m' + 1), w (r + 1)) +
    (∑ r ∈ Finset.range (m' + 1), w (r + 1))
  let k : ℕ := Nat.ceil (2 * S_meas) + 1
  have hk_le : (k : ℝ) ≥ 2 * S_meas := by
    have h1 := Nat.le_ceil (2 * S_meas)
    have h2 : (Nat.ceil (2 * S_meas) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hH_ne_top : volume {z : ℝ | 0 ≤ z ∧ 1 / 2 < Hc z} ≠ ⊤ :=
    volume_chainFun_setOf_ne_top ht_mono ht0 hVal (1 / 2) (fun y ↦ 1 / 2 < y) (lt_irrefl _)
  have hL_ne_top : volume {z : ℝ | 0 ≤ z ∧ Lc z < 1 / 2} ≠ ⊤ :=
    volume_chainFun_setOf_ne_top ht_mono ht0 lVal (1 / 2) (fun y ↦ y < 1 / 2) (lt_irrefl _)
  have h_vol_sum : volume {z : ℝ | 0 ≤ z ∧ 1 / 2 < Hc z} +
      volume {z : ℝ | 0 ≤ z ∧ Lc z < 1 / 2} ≤ (k : ℝ≥0∞) / 2 := by
    rw [← ENNReal.ofReal_toReal hH_ne_top, ← ENNReal.ofReal_toReal hL_ne_top,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    change ENNReal.ofReal (volume.real {z : ℝ | 0 ≤ z ∧ 1 / 2 < Hc z} +
      volume.real {z : ℝ | 0 ≤ z ∧ Lc z < 1 / 2}) ≤ (k : ℝ≥0∞) / 2
    rw [hH_gt, hL_lt, show (k : ℝ≥0∞) / 2 = ENNReal.ofReal ((k : ℝ) / 2) by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h_isLD : IsLambdaDeltaPair δ k Hc Lc := by
    refine ⟨⟨h_bounds, isRightContStepFun_chainFun ht_mono ht0 hVal (1 / 2),
      isRightContStepFun_chainFun ht_mono ht0 lVal (1 / 2), h_vol_sum, h_cond4⟩,
      fun z hz ↦ ?_, fun z hz ↦ ?_, h_delta_eq⟩
    · dsimp [Hc]; rcases chainFun_trichotomy ht_mono ht0 hz with ⟨r, hzr⟩ | htail
      · rw [chainFun_apply_Ico ht_mono hVal (1 / 2) r hzr]
        rintro ⟨_, h2⟩; linarith [(h_hVal_Icc r).1]
      · rw [chainFun_apply_tail ht_mono hVal (1 / 2) htail]; rintro ⟨h1, _⟩; exact lt_irrefl _ h1
    · dsimp [Lc]; rcases chainFun_trichotomy ht_mono ht0 hz with ⟨r, hzr⟩ | htail
      · rw [chainFun_apply_Ico ht_mono lVal (1 / 2) r hzr]
        rcases eq_or_ne r.1 0 with hr0 | hr0
        · rw [(h_lVal_bounds r).1 hr0]; rintro ⟨_, h2⟩; exact lt_irrefl _ h2
        · rintro ⟨h1, _⟩; linarith [(h_lVal_bounds r).2 hr0 |>.2.1]
      · rw [chainFun_apply_tail ht_mono lVal (1 / 2) htail]; rintro ⟨_, h2⟩; exact lt_irrefl _ h2
  refine ⟨k, Hc, Lc, Nat.succ_pos _, h_isLD, hH_pos, ?_⟩
  rw [hH_gt, hL_lt, hsum_eq, add_sub_cancel_right, div_one]; simp_rw [hw_prod]

private lemma subset_H_gt_of_isLambdaDeltaPair {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L) :
    {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ⊆ {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := fun x hx ↦ by
  have hm := hx; rw [← hHL.2.2.2] at hm; exact ⟨hx.1, by linarith [hδ, (hHL.1.1 x hx.1).1, hm.2]⟩

private lemma centreRatio_le_sup_bellmanPhi {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) (hHL : IsLambdaDeltaPair δ k H L)
    (F : BellmanForest δ k H L)
    (h_cov : (⋃ I ∈ F.vertices, I.toSet) = {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) :
    0 < volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} -
          volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ∧
      volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} /
        (volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} -
          volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2}) ≤
        sSup { r : ℝ | ∃ x ∈ Set.Icc δ 1, r = bellmanPhi δ x } := by
  classical
  let RHS : Set ℝ := { r : ℝ | ∃ x ∈ Set.Icc δ 1, r = bellmanPhi δ x }
  have hRHS_bdd : BddAbove RHS :=
    ⟨∑' n : ℕ, ((1 - δ) / δ) ^ (n + 1), fun r ⟨x, hx, hr⟩ ↦ hr ▸ bellmanPhi_le_upper hδ1 hδ2 hx⟩
  have hW_eq : {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} = ⋃ n : ℕ, ⋃ I ∈ F.level n, I.toSet := by
    rw [← h_cov]; ext t
    simp only [BellmanForest.vertices_def, Set.mem_iUnion, Finset.mem_coe, exists_prop]
    exact ⟨fun ⟨I, ⟨n, hI⟩, ht⟩ ↦ ⟨n, I, hI, ht⟩, fun ⟨n, I, hI, ht⟩ ↦ ⟨I, ⟨n, hI⟩, ht⟩⟩
  have hL_eq : {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} = ⋃ n : ℕ, ⋃ I ∈ F.level (n + 1), I.toSet := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ht ↦ ?_, fun ⟨n, I, hI, htI⟩ ↦ ?_⟩
    · have htW := subset_H_gt_of_isLambdaDeltaPair hδ1 hHL ht
      rw [hW_eq] at htW; simp only [Set.mem_iUnion, exists_prop] at htW
      obtain ⟨n, I, hI, htI⟩ := htW; cases n with
      | zero =>
          linarith [(F.L_const_on_vertex 0 hI).1 t htI, (F.L_const_on_vertex 0 hI).2.1 rfl, ht.2]
      | succ m => exact ⟨m, I, hI, htI⟩
    · obtain ⟨P, hP, _, hLlo⟩ := (F.L_const_on_vertex (n + 1) hI).2.2 n rfl
      obtain ⟨x, hx_Icc, hx_const⟩ := F.const_on_vertex n P hP
      refine ⟨I.nonneg.trans (HalfOpenInterval.toSet_def I ▸ htI).1, ?_⟩
      rw [(F.L_const_on_vertex (n + 1) hI).1 t htI, hLlo, hx_const P.lo (halfOpenInterval_lo_mem P)]
      linarith [hx_Icc.1]
  obtain ⟨hsumm_W, hvol_W⟩ := F.volume_real_iUnion_levels (fun _ _ ↦ True)
    (by simpa [← hW_eq] using hHL.1.volume_H_gt_ne_top)
  simp only [Finset.filter_true] at hsumm_W hvol_W
  have hW_split : volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} =
      (∑ I ∈ F.level 0, I.len) + ∑' n : ℕ, ∑ I ∈ F.level (n + 1), I.len := by
    rw [hW_eq, hvol_W, hsumm_W.tsum_eq_zero_add]
  have hL_vol : volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} =
      ∑' n : ℕ, ∑ I ∈ F.level (n + 1), I.len := by
    have h_shift : (⋃ n : ℕ, ⋃ I ∈ F.level (n + 1), I.toSet) =
        ⋃ n : ℕ, ⋃ I ∈ (F.level n).filter (fun _ ↦ n ≠ 0), I.toSet := by
      ext t; simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
      exact ⟨fun ⟨n, I, hI, ht⟩ ↦ ⟨n + 1, I, ⟨hI, Nat.succ_ne_zero n⟩, ht⟩,
        fun ⟨n, I, ⟨hI, hn⟩, ht⟩ ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact ⟨m, I, hI, ht⟩⟩
    obtain ⟨hsumm_L, hvol_L⟩ := F.volume_real_iUnion_levels (fun n _ ↦ n ≠ 0)
      (by rw [← h_shift, ← hL_eq]; exact hHL.1.volume_L_lt_ne_top)
    rw [hL_eq, h_shift, hvol_L, hsumm_L.tsum_eq_zero_add]
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.sum_empty, zero_add]
    exact tsum_congr fun n ↦ by simp
  have h_diff_eq : volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} -
      volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} = ∑ I ∈ F.level 0, I.len := by
    rw [hW_split, hL_vol]; ring
  have h0_pos : 0 < ∑ I ∈ F.level 0, I.len :=
    Finset.sum_pos (fun I _ ↦ I.len_pos) F.level_zero_nonempty
  have h_part_le : ∀ m : ℕ,
      ∑ d ∈ Finset.range m, (∑ K ∈ F.level (d + 1), K.len) ≤
        (∑ I ∈ F.level 0, I.len) * sSup RHS := fun m ↦ by
    calc ∑ d ∈ Finset.range m, (∑ K ∈ F.level (d + 1), K.len)
        = ∑ d ∈ Finset.range m,
            (∑ K ∈ fBiUnion (F.level 0) (fun I ↦ desc F I (d + 1)), K.len) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [level_eq_biUnion_desc]
      _ ≤ ∑ d ∈ Finset.range m, (∑ I ∈ F.level 0, ∑ K ∈ desc F I (d + 1), K.len) :=
            Finset.sum_le_sum fun d _ ↦ sum_fBiUnion_le (F.level 0) (fun I ↦ desc F I (d + 1))
      _ = ∑ I ∈ F.level 0, ∑ d ∈ Finset.range m, ∑ K ∈ desc F I (d + 1), K.len := Finset.sum_comm
      _ ≤ ∑ I ∈ F.level 0, I.len * bellmanPhi δ (H I.lo) :=
            Finset.sum_le_sum fun I hI ↦ sum_desc_len_le F hδ1 hδ2 hHL m 0 I hI
      _ ≤ ∑ I ∈ F.level 0, I.len * sSup RHS := by
            refine Finset.sum_le_sum fun I hI ↦ mul_le_mul_of_nonneg_left ?_ I.len_nonneg
            obtain ⟨x, hx_Icc, hx_const⟩ := F.const_on_vertex 0 I hI
            exact le_csSup hRHS_bdd ⟨x, hx_Icc, by rw [hx_const I.lo (halfOpenInterval_lo_mem I)]⟩
      _ = (∑ I ∈ F.level 0, I.len) * sSup RHS := by rw [← Finset.sum_mul]
  have hL_le :
      volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ≤ (∑ I ∈ F.level 0, I.len) * sSup RHS := by
    rw [hL_vol]
    exact le_of_tendsto ((summable_nat_add_iff 1).mpr hsumm_W).tendsto_sum_tsum_nat
      (Filter.Eventually.of_forall h_part_le)
  rw [h_diff_eq]; exact ⟨h0_pos, (div_le_iff₀' h0_pos).mpr hL_le⟩

/-- Reduction of the centre ratio supremum `\phi` to the supremum of the Bellman value
function `\Phi(x)` over `x \in [\delta, 1]`. -/
theorem prop_centreRatioSup_eq_sup_bellmanPhi {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    centreRatioSup δ = sSup { r : ℝ | ∃ x ∈ Set.Icc δ 1, r = bellmanPhi δ x } := by
  classical
  let RHS : Set ℝ := { r : ℝ | ∃ x ∈ Set.Icc δ 1, r = bellmanPhi δ x }
  have hRHS_ne : RHS.Nonempty := ⟨bellmanPhi δ 1, 1, ⟨hδ2, le_rfl⟩, rfl⟩
  let LHS : Set ℝ := { r : ℝ | ∃ (k : ℕ) (H L : ℝ → ℝ),
    0 < k ∧ IsLambdaDeltaPair δ k H L ∧ 0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} ∧
    r = volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} /
      (volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} -
        volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2}) }
  have hLHS_ne : LHS.Nonempty := by
    rcases eq_or_lt_of_le hδ2 with rfl | hδ_lt
    · let t : Fin 2 → ℝ := ![0, 1]
      have ht_mono : StrictMono t := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
      let H1 : ℝ → ℝ := chainFun t ![1] (1 / 2)
      let L1 : ℝ → ℝ := chainFun t ![1 / 2] (1 / 2)
      have hL1_eq : ∀ x ≥ 0, L1 x = 1 / 2 := fun x hx ↦ by
        dsimp [L1]; rcases chainFun_trichotomy ht_mono rfl hx with ⟨r, hr⟩ | ht
        · rw [chainFun_apply_Ico ht_mono ![1 / 2] (1 / 2) r hr]; fin_cases r; rfl
        · exact chainFun_apply_tail ht_mono ![1 / 2] (1 / 2) ht
      have hH_gt : {x : ℝ | 0 ≤ x ∧ 1 / 2 < H1 x} = Set.Ico 0 1 := by
        dsimp [H1]
        rw [(chainFun_setOf_pred ht_mono rfl ![1] (1 / 2) (fun v ↦ 1 / 2 < v) (lt_irrefl _)).1]
        ext x; simp [t]; norm_num
      have hL_lt : {x : ℝ | 0 ≤ x ∧ L1 x < 1 / 2} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxL⟩ ↦ by rw [hL1_eq x hx0] at hxL; linarith
      have h_vol : volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H1 x} +
          volume {x : ℝ | 0 ≤ x ∧ L1 x < 1 / 2} ≤ ((2 : ℕ) : ℝ≥0∞) / 2 := by
        rw [hH_gt, hL_lt, Real.volume_Ico, measure_empty, add_zero, sub_zero, ENNReal.ofReal_one]
        exact le_of_eq (ENNReal.div_self two_ne_zero (by simp)).symm
      have h_cond4 : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
          ((1 - y) / y) * (volume.real {x : ℝ | 0 ≤ x ∧ H1 x = y} +
              volume.real {x : ℝ | 0 ≤ x ∧ L1 x = y}) =
            volume.real {x : ℝ | 0 ≤ x ∧ H1 x = 1 - y} +
              volume.real {x : ℝ | 0 ≤ x ∧ L1 x = 1 - y} := fun y hy ↦ by
        dsimp [H1, L1]
        by_cases hy12 : y = 1 / 2
        · subst hy12; rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
            volume_real_chainFun_tail ht_mono rfl ![1] (1 / 2),
            volume_real_chainFun_tail ht_mono rfl ![1 / 2] (1 / 2)]; simp
        · have h1y12 : 1 - y ≠ 1 / 2 := fun h ↦ hy12 (by linarith)
          rw [(chainFun_setOf_pred ht_mono rfl ![1] (1 / 2) (fun v ↦ v = y) (Ne.symm hy12)).2,
            (chainFun_setOf_pred ht_mono rfl ![1 / 2] (1 / 2) (fun v ↦ v = y) (Ne.symm hy12)).2,
            (chainFun_setOf_pred ht_mono rfl ![1] (1 / 2) (fun v ↦ v = 1 - y) (Ne.symm h1y12)).2,
            (chainFun_setOf_pred ht_mono rfl ![1 / 2] (1 / 2) (fun v ↦ v = 1 - y)
              (Ne.symm h1y12)).2]
          norm_num [Fin.sum_univ_one, t]
          by_cases hy1 : y = 1
          · subst hy1; norm_num
          · rw [ite_zero_eq (Ne.symm hy1), ite_zero_eq (Ne.symm hy12),
              ite_zero_eq (show (1 : ℝ) ≠ 1 - y from fun h ↦ by linarith [hy.1]),
              ite_zero_eq (Ne.symm h1y12), add_zero, mul_zero]
      have hH_bounds : ∀ x ≥ 0, H1 x = 1 ∨ H1 x = 1 / 2 := fun x hx ↦ by
        dsimp [H1]; rcases chainFun_trichotomy ht_mono rfl hx with ⟨r, hr⟩ | ht
        · left; rw [chainFun_apply_Ico ht_mono ![1] (1 / 2) r hr]; fin_cases r; rfl
        · right; exact chainFun_apply_tail ht_mono ![1] (1 / 2) ht
      refine ⟨_, 2, H1, L1, two_pos, ⟨⟨fun x hx ↦ by
        rw [hL1_eq x hx]; rcases hH_bounds x hx with h | h <;> rw [h] <;> norm_num,
        isRightContStepFun_chainFun ht_mono rfl ![1] (1 / 2),
        isRightContStepFun_chainFun ht_mono rfl ![1 / 2] (1 / 2), h_vol, h_cond4⟩,
        fun x hx ↦ by rcases hH_bounds x hx with h | h <;> rw [h] <;> norm_num,
        fun x hx ↦ by rw [hL1_eq x hx]; norm_num,
        by rw [hL_lt]; refine Set.eq_empty_of_forall_notMem fun x ⟨hx0, hle⟩ ↦ ?_
           rw [hL1_eq x hx0] at hle; rcases hH_bounds x hx0 with h | h <;> linarith⟩,
        by rw [hH_gt, Real.volume_Ico]; norm_num, rfl⟩
    · obtain ⟨v, hv⟩ := exists_admissibleSeq hδ2 ⟨le_rfl, hδ_lt.le⟩
      obtain ⟨k, H, L, hk, hHL, hpos, _⟩ :=
        chain_witness_of_admissible hδ1 hδ2 ⟨le_rfl, hδ_lt.le⟩ hδ_lt hv 0
      exact ⟨_, k, H, L, hk, hHL, hpos, rfl⟩
  have hLHS_le : ∀ r ∈ LHS, r ≤ sSup RHS := fun r ⟨_, H, L, _, hHL, hpos, hr⟩ ↦
    hr ▸ (centreRatio_le_sup_bellmanPhi hδ1 hδ2 hHL (bellmanForest hδ1 hHL hpos)
      (prop_forest_disjoint_union hδ1 hHL hpos).2.2).2
  have hLHS_bdd : BddAbove LHS := ⟨sSup RHS, hLHS_le⟩
  apply le_antisymm (centreRatioSup_def δ ▸ csSup_le hLHS_ne hLHS_le)
  refine csSup_le hRHS_ne ?_; rintro r ⟨x, hx, rfl⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [bellmanPhi_eq_bellmanPsi hδ1 hδ2 ⟨hδ2, le_rfl⟩, bellmanPsi_def, sub_self, zero_div]
    obtain ⟨_, k, H, L, hk, hHL, hpos, rfl⟩ := hLHS_ne
    have hmono := ENNReal.toReal_mono hHL.1.volume_H_gt_ne_top
      (measure_mono (subset_H_gt_of_isLambdaDeltaPair hδ1 hHL))
    exact (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hmono)).trans
      (le_csSup hLHS_bdd ⟨k, H, L, hk, hHL, hpos, rfl⟩)
  · obtain ⟨u₀, hu₀⟩ := exists_admissibleSeq hδ2 hx; rw [bellmanPhi_def]
    refine csSup_le ⟨seqWeight u₀, u₀, hu₀, rfl⟩ fun s ⟨u, hu, hs⟩ ↦ hs ▸ ?_
    rw [seqWeight_def]
    refine le_of_tendsto (hu.summable hδ1).tendsto_sum_tsum_nat (eventually_atTop.mpr ⟨1, ?_⟩)
    intro N hN; obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    obtain ⟨k, H, L, hk, hHL, hpos, h_eq⟩ := chain_witness_of_admissible hδ1 hδ2 hx hx_lt hu m
    exact h_eq ▸ le_csSup hLHS_bdd ⟨k, H, L, hk, hHL, hpos, rfl⟩

/-- Exact evaluation of the centre ratio supremum `\phi = (1 - \delta) / \delta`. -/
theorem lemma_centre {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    centreRatioSup δ = (1 - δ) / δ := by
  rw [prop_centreRatioSup_eq_sup_bellmanPhi hδ1 hδ2]
  have hδpos : 0 < δ := by linarith
  have h_set_eq : { r : ℝ | ∃ x ∈ Set.Icc δ 1, r = bellmanPhi δ x } =
      { r : ℝ | ∃ x ∈ Set.Icc δ 1, r = (1 - x) / δ } := by
    ext r; simp only [Set.mem_ofPred_eq]
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ by
      rw [bellmanPhi_eq_bellmanPsi hδ1 hδ2 hx, bellmanPsi_def]
  rw [h_set_eq]; apply le_antisymm
  · refine csSup_le ⟨(1 - δ) / δ, δ, ⟨le_rfl, hδ2⟩, rfl⟩ ?_
    rintro r ⟨x, hx, rfl⟩; exact div_le_div_of_nonneg_right (sub_le_sub_left hx.1 1) hδpos.le
  · exact le_csSup ⟨(1 - δ) / δ, fun r ⟨x, hx, hr⟩ ↦
      hr ▸ div_le_div_of_nonneg_right (sub_le_sub_left hx.1 1) hδpos.le⟩ ⟨δ, ⟨le_rfl, hδ2⟩, rfl⟩

/-- For every `(H, L) \in \Lambda^\delta(k)` with `1 / 2 < \delta \le 1`, the measure of
`\{L < 1 / 2\}` is at most `(1 - \delta)` times the measure of `\{H > 1 / 2\}`. -/
theorem volume_L_lt_le_of_isLambdaDeltaPair {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) (hHL : IsLambdaDeltaPair δ k H L) :
    volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ≤
      (1 - δ) * volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := by
  by_cases hpos : 0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}
  · obtain ⟨hdiff_pos, hratio_le⟩ :=
      centreRatio_le_sup_bellmanPhi hδ1 hδ2 hHL (bellmanForest hδ1 hHL hpos)
        (prop_forest_disjoint_union hδ1 hHL hpos).2.2
    rw [← prop_centreRatioSup_eq_sup_bellmanPhi hδ1 hδ2, lemma_centre hδ1 hδ2] at hratio_le
    linarith [(div_le_div_iff₀ hdiff_pos (by linarith : 0 < δ)).mp hratio_le]
  · have hH0 : volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    have hL0 : volume {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} = 0 :=
      le_antisymm ((measure_mono (subset_H_gt_of_isLambdaDeltaPair hδ1 hHL)).trans hH0.le) bot_le
    rw [measureReal_def, measureReal_def, hL0, hH0]; simp

end CentreSupremum

end Papers.arxiv_2211_02446
