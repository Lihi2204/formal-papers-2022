module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergences of
   ergodic averages", arXiv:2211.06599, https://arxiv.org/abs/2211.06599. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06599.Defs
public import Papers.arxiv_2211_06599.AlpernTower

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Krengel's Slow $L^1$ Norm Convergence Theorem via Alpern Towers

This module formalizes Theorem 1 of `arXiv:2211.06599` (lines 66–99), reproducing Krengel's
universal slow $L^1$-norm convergence theorem for ergodic automorphisms using Alpern's countable
multitower partition theorem (`theorem2_alpern_countable_tower`).

## Main declarations

- `Papers.«arxiv-2211.06599».krengelHeights`: inductive sequence of setwise-coprime tower heights
  `h(j)` adapted to a positive null sequence `ψ(N) → +0`.
- `Papers.«arxiv-2211.06599».epsTail`: the tail tower-base mass sum
  `ε_j = ∑_{i > j} a_i / h(i)`.
- `Papers.«arxiv-2211.06599».theorem1_krengel_slow_norm_convergence`: Theorem 1 of
  `arXiv:2211.06599`, constructing a measurable set `A` of measure `1 / 2` whose indicator `f = χ_A`
  satisfies `limsup_{N → ∞} ‖f_N - μ(A)‖_{L^1} / ψ(N) = ∞`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2211_06599

/-! ### 1. Inductive Height Sequence and Tail Sum -/

section HeightConstruction

/-- Step condition for choosing `n = h(j)` given earlier heights `prev k` (`k < j`). -/
private def StepCond (ψ : ℕ → ℝ) (prev : ℕ → ℕ) (j n : ℕ) : Prop :=
  2 ≤ n ∧
  j ≤ n ∧
  (j = 1 → Nat.Coprime (prev 0) n) ∧
  ψ n ≤ (1 / 2 : ℝ) ^ (j + 3) / (j + 1 : ℝ) ∧
  ∀ k < j,
    (1 / 2 : ℝ) ^ (j + 1) / (n : ℝ) ≤
      (1 / 2 : ℝ) ^ (j - k) *
        (min (ψ (prev k) / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ (k + 3)) / (prev k : ℝ))

private lemma exists_stepCond (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (prev : ℕ → ℕ) (j : ℕ)
    (hprev : ∀ k < j, 2 ≤ prev k) :
    ∃ n : ℕ, StepCond ψ prev j n := by
  have hε₁_pos : 0 < (1 / 2 : ℝ) ^ (j + 3) / (j + 1 : ℝ) := by positivity
  have hN₁ := (tendsto_order.mp hψ.2).2 _ hε₁_pos
  rw [eventually_atTop] at hN₁
  obtain ⟨N₁, hN₁⟩ := hN₁
  let c : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) ^ (j - k) *
      (min (ψ (prev k) / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ (k + 3)) / (prev k : ℝ))
  have hc_pos : ∀ k < j, 0 < c k := by
    intro k hk
    have hpk2 : 2 ≤ prev k := hprev k hk
    have hpk1 : 1 ≤ prev k := by omega
    have hψpk : 0 < ψ (prev k) := hψ.1 (prev k) hpk1
    have hpk_pos : (0 : ℝ) < (prev k : ℝ) := by exact_mod_cast (by omega : 0 < prev k)
    have hmin_pos : 0 < min (ψ (prev k) / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ (k + 3)) :=
      lt_min (by positivity) (by positivity)
    exact mul_pos (by positivity) (div_pos hmin_pos hpk_pos)
  let M : ℕ → ℕ := fun k ↦ Nat.ceil ((1 / 2 : ℝ) ^ (j + 1) / c k) + 1
  let N₂ : ℕ := (Finset.range j).sup M
  let m : ℕ := max (max 2 j) (max N₁ N₂)
  by_cases hj1 : j = 1
  · subst hj1
    have hp0 : 2 ≤ prev 0 := hprev 0 (by omega)
    refine ⟨m * prev 0 + 1, ?_, ?_, ?_, ?_, ?_⟩
    · have : 2 ≤ m := le_trans (le_max_left 2 1) (le_max_left _ _)
      nlinarith
    · have : 1 ≤ m := le_trans (by omega) (le_trans (le_max_left 2 1) (le_max_left _ _))
      nlinarith
    · intro _
      rw [Nat.coprime_iff_gcd_eq_one, Nat.mul_comm m, Nat.gcd_mul_left_add_right, Nat.gcd_one_right]
    · apply le_of_lt
      apply hN₁
      have hm1 : N₁ ≤ m := le_trans (le_max_left N₁ N₂) (le_max_right _ _)
      nlinarith
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hck : 0 < c 0 := hc_pos 0 (by omega)
      have hMk : M 0 ≤ N₂ := Finset.le_sup (Finset.mem_range.mpr (by omega))
      have hm2 : N₂ ≤ m := le_trans (le_max_right N₁ N₂) (le_max_right _ _)
      have hn_ge : ((1 / 2 : ℝ) ^ (1 + 1) / c 0) ≤ ((m * prev 0 + 1 : ℕ) : ℝ) := by
        have hceil : (1 / 2 : ℝ) ^ (1 + 1) / c 0 ≤ (M 0 : ℝ) := by
          dsimp [M]
          push_cast
          linarith [Nat.le_ceil ((1 / 2 : ℝ) ^ (1 + 1) / c 0)]
        have hM_le : (M 0 : ℝ) ≤ ((m * prev 0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show M 0 ≤ m * prev 0 + 1 by nlinarith)
        exact hceil.trans hM_le
      have hn_pos : (0 : ℝ) < ((m * prev 0 + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hn_pos]
      have h1 : (1 / 2 : ℝ) ^ (1 + 1) ≤ c 0 * ((m * prev 0 + 1 : ℕ) : ℝ) := by
        have := (div_le_iff₀ hck).mp hn_ge
        linarith
      exact h1
  · refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (le_max_left 2 j) (le_max_left _ _)
    · exact le_trans (le_max_right 2 j) (le_max_left _ _)
    · intro h
      exact False.elim (hj1 h)
    · apply le_of_lt
      apply hN₁
      exact le_trans (le_max_left N₁ N₂) (le_max_right _ _)
    · intro k hk
      have hck : 0 < c k := hc_pos k hk
      have hMk : M k ≤ N₂ := Finset.le_sup (Finset.mem_range.mpr hk)
      have hm2 : N₂ ≤ m := le_trans (le_max_right N₁ N₂) (le_max_right _ _)
      have hn_ge : ((1 / 2 : ℝ) ^ (j + 1) / c k) ≤ (m : ℝ) := by
        have hceil : (1 / 2 : ℝ) ^ (j + 1) / c k ≤ (M k : ℝ) := by
          dsimp [M]
          push_cast
          linarith [Nat.le_ceil ((1 / 2 : ℝ) ^ (j + 1) / c k)]
        have hM_le : (M k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMk.trans hm2
        exact hceil.trans hM_le
      have hn_pos : (0 : ℝ) < (m : ℝ) := by
        have : 2 ≤ m := le_trans (le_max_left 2 j) (le_max_left _ _)
        exact_mod_cast (by omega : 0 < m)
      rw [div_le_iff₀ hn_pos]
      have := (div_le_iff₀ hck).mp hn_ge
      linarith

private noncomputable def krengelHeightRec (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) :
    {n : ℕ // 2 ≤ n} :=
  Nat.strongRec
    (fun j ih ↦
      let prev : ℕ → ℕ := fun k ↦ if hk : k < j then (ih k hk).1 else 2
      have hprev : ∀ k < j, 2 ≤ prev k := fun k hk ↦ by
        simp only [prev, hk, ↓reduceDIte]
        exact (ih k hk).2
      let ex := exists_stepCond ψ hψ prev j hprev
      ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩)
    j

private lemma krengelHeightRec_eq (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) :
    krengelHeightRec ψ hψ j =
      (let prev : ℕ → ℕ := fun k ↦ if k < j then (krengelHeightRec ψ hψ k).1 else 2
       have hprev : ∀ k < j, 2 ≤ prev k := fun k _ ↦ by
         simp only [prev]
         split_ifs
         exact (krengelHeightRec ψ hψ k).2
       let ex := exists_stepCond ψ hψ prev j hprev
       ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩) :=
  Nat.strongRec_eq _ j

/-- Inductive sequence of tower heights `h(j)` adapted to `ψ : ℕ → ℝ` with
`IsPositiveNullSeq ψ`, satisfying `2 ≤ h j`, `j ≤ h j`, `Nat.Coprime (h 0) (h 1)`,
`ψ (h j) ≤ (1 / 2 : ℝ) ^ (j + 3) / (j + 1 : ℝ)`, and rapid decay of `(1 / 2) ^ (j + 1) / h j`. -/
noncomputable def krengelHeights (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) : ℕ :=
  (krengelHeightRec ψ hψ j).1

private lemma krengelHeights_stepCond (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) :
    StepCond ψ (krengelHeights ψ hψ) j (krengelHeights ψ hψ j) := by
  set prev : ℕ → ℕ := fun k ↦ if k < j then (krengelHeightRec ψ hψ k).1 else 2
  have hprev : ∀ k < j, 2 ≤ prev k := fun k _ ↦ by
    simp only [prev]
    split_ifs
    exact (krengelHeightRec ψ hψ k).2
  have hspec := Classical.choose_spec (exists_stepCond ψ hψ prev j hprev)
  have heq : krengelHeights ψ hψ j = Classical.choose (exists_stepCond ψ hψ prev j hprev) := by
    dsimp [krengelHeights]
    rw [krengelHeightRec_eq]
  rw [heq]
  rcases hspec with ⟨h2, hjle, hcop, hψle, hstep⟩
  refine ⟨h2, hjle, ?_, hψle, ?_⟩
  · intro hj1
    have h0j : 0 < j := by omega
    have hp0 : prev 0 = krengelHeights ψ hψ 0 := by
      simp only [prev, h0j, ↓reduceIte, krengelHeights]
    rw [← hp0]
    exact hcop hj1
  · intro k hk
    have hpk : prev k = krengelHeights ψ hψ k := by
      simp only [prev, hk, ↓reduceIte, krengelHeights]
    rw [← hpk]
    exact hstep k hk

lemma krengelHeights_ge_two (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) :
    2 ≤ krengelHeights ψ hψ j :=
  (krengelHeights_stepCond ψ hψ j).1

lemma krengelHeights_le_self (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) :
    j ≤ krengelHeights ψ hψ j :=
  (krengelHeights_stepCond ψ hψ j).2.1

lemma krengelHeights_coprime_zero_one (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) :
    Nat.Coprime (krengelHeights ψ hψ 0) (krengelHeights ψ hψ 1) :=
  (krengelHeights_stepCond ψ hψ 1).2.2.1 rfl

lemma krengelHeights_setwise_coprime (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) :
    ∀ d : ℕ, (∀ j : ℕ, d ∣ krengelHeights ψ hψ j) → d = 1 := by
  intro d hd
  have hd01 : d ∣ Nat.gcd (krengelHeights ψ hψ 0) (krengelHeights ψ hψ 1) :=
    Nat.dvd_gcd (hd 0) (hd 1)
  rw [(krengelHeights_coprime_zero_one ψ hψ).gcd_eq_one] at hd01
  exact Nat.dvd_one.mp hd01

lemma psi_krengelHeights_le (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) :
    ψ (krengelHeights ψ hψ j) ≤ (1 / 2 : ℝ) ^ (j + 3) / (j + 1 : ℝ) :=
  (krengelHeights_stepCond ψ hψ j).2.2.2.1

lemma krengelHeights_ratio_step (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) {k j : ℕ} (hkj : k < j) :
    (1 / 2 : ℝ) ^ (j + 1) / (krengelHeights ψ hψ j : ℝ) ≤
      (1 / 2 : ℝ) ^ (j - k) *
        (min (ψ (krengelHeights ψ hψ k) / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ (k + 3)) /
          (krengelHeights ψ hψ k : ℝ)) :=
  (krengelHeights_stepCond ψ hψ j).2.2.2.2 k hkj

/-- Tail sum `ε_j = ∑_{i > j} (1 / 2) ^ (i + 1) / h(i)` of base measures of towers above index `j`.
-/
@[expose] noncomputable def epsTail (h : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∑' r : ℕ, (1 / 2 : ℝ) ^ (j + 1 + r + 1) / (h (j + 1 + r) : ℝ)

lemma epsTail_def (h : ℕ → ℕ) (j : ℕ) :
    epsTail h j = ∑' r : ℕ, (1 / 2 : ℝ) ^ (j + 1 + r + 1) / (h (j + 1 + r) : ℝ) :=
  rfl

@[simp] lemma epsTail_apply (h : ℕ → ℕ) (j : ℕ) :
    epsTail h j = ∑' r : ℕ, (1 / 2 : ℝ) ^ (j + 1 + r + 1) / (h (j + 1 + r) : ℝ) :=
  rfl

lemma epsTail_nonneg (h : ℕ → ℕ) (j : ℕ) : 0 ≤ epsTail h j := by
  rw [epsTail_apply]
  exact tsum_nonneg fun r ↦ by positivity

private lemma summable_half_pow_mul (c : ℝ) :
    HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1) * c) c := by
  have hgeom : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) 2 := hasSum_geometric_two
  have hmul : HasSum (fun r : ℕ ↦ ((1 / 2 : ℝ) * c) * (1 / 2 : ℝ) ^ r) (((1 / 2 : ℝ) * c) * 2) :=
    hgeom.mul_left ((1 / 2 : ℝ) * c)
  have heq : (fun r : ℕ ↦ ((1 / 2 : ℝ) * c) * (1 / 2 : ℝ) ^ r) =
      (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1) * c) := by
    ext r
    rw [pow_succ]
    ring
  rw [heq, show ((1 / 2 : ℝ) * c) * 2 = c by ring] at hmul
  exact hmul

lemma epsTail_krengelHeights_summable (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) :
    Summable (fun r : ℕ ↦
      (1 / 2 : ℝ) ^ (j + 1 + r + 1) / (krengelHeights ψ hψ (j + 1 + r) : ℝ)) := by
  let h := krengelHeights ψ hψ
  let c : ℝ := min (ψ (h j) / (j + 1 : ℝ)) ((1 / 2 : ℝ) ^ (j + 3)) / (h j : ℝ)
  refine Summable.of_nonneg_of_le (fun r ↦ by positivity) (fun r ↦ ?_)
    (summable_half_pow_mul c).summable
  have hlt : j < j + 1 + r := by omega
  have hdiff : j + 1 + r - j = r + 1 := by omega
  have hstep := krengelHeights_ratio_step ψ hψ hlt
  rw [hdiff] at hstep
  exact hstep

lemma epsTail_mul_le (ψ : ℕ → ℝ) (hψ : IsPositiveNullSeq ψ) (j : ℕ) :
    epsTail (krengelHeights ψ hψ) j * (krengelHeights ψ hψ j : ℝ) ≤
      min (ψ (krengelHeights ψ hψ j) / (j + 1 : ℝ)) ((1 / 2 : ℝ) ^ (j + 3)) := by
  let h := krengelHeights ψ hψ
  let c : ℝ := min (ψ (h j) / (j + 1 : ℝ)) ((1 / 2 : ℝ) ^ (j + 3)) / (h j : ℝ)
  have hsum_major : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1) * c) c :=
    summable_half_pow_mul c
  have hle_c : epsTail h j ≤ c := by
    rw [epsTail_apply, ← hsum_major.tsum_eq]
    refine (epsTail_krengelHeights_summable ψ hψ j).tsum_le_tsum (fun r ↦ ?_)
      hsum_major.summable
    have hlt : j < j + 1 + r := by omega
    have hdiff : j + 1 + r - j = r + 1 := by omega
    have hstep := krengelHeights_ratio_step ψ hψ hlt
    rw [hdiff] at hstep
    exact hstep
  have hge2 : 2 ≤ h j := krengelHeights_ge_two ψ hψ j
  have hhj_pos : (0 : ℝ) < (h j : ℝ) := by exact_mod_cast (by omega : 0 < h j)
  calc
    epsTail h j * (h j : ℝ) ≤ c * (h j : ℝ) :=
      mul_le_mul_of_nonneg_right hle_c hhj_pos.le
    _ = min (ψ (h j) / (j + 1 : ℝ)) ((1 / 2 : ℝ) ^ (j + 3)) :=
      div_mul_cancel₀ _ hhj_pos.ne'

end HeightConstruction

/-! ### 2. Tower Localization and $L^1$ Norm Lower Bound -/

section TowerLocalization

private lemma measure_iterate_image_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (s : ℕ) (S : Set X) :
    μ (T^[s] '' S) = μ S := by
  induction s generalizing S with
  | zero => simp
  | succ k ih =>
    have himg : (T : X → X) '' (T^[k] '' S) = T.symm ⁻¹' (T^[k] '' S) :=
      T.toEquiv.image_eq_preimage_symm _
    rw [iterate_succ', Set.image_comp, himg,
      hT.symm.measure_preimage_emb T.symm.measurableEmbedding, ih]

/-- If `x = T^[s] y` with `y ∈ B i`, `s + N < h i`, and `towerSet T (B i) (h i)` is disjoint from
`A`, then `ergodicAverage T (A.indicator 1) N x = 0`. -/
private lemma ergodicAverage_eq_zero_of_tower_interior {X : Type*} (T : X → X)
    {A B : Set X} {h N s : ℕ} {y : X} (hy : y ∈ B) (hsN : s + N < h)
    (hdisj : Disjoint (towerSet T B h) A) :
    ergodicAverage T (A.indicator (1 : X → ℝ)) N (T^[s] y) = 0 := by
  rw [ergodicAverage_apply]
  have hsum : ∑ m ∈ Finset.Icc 1 N, A.indicator (1 : X → ℝ) (T^[m] (T^[s] y)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hsm : s + m < h := by omega
    have hiter : T^[m] (T^[s] y) = T^[s + m] y := by
      rw [← iterate_add_apply, Nat.add_comm]
    have hmem_tower : T^[s + m] y ∈ towerSet T B h :=
      mem_towerSet_iff.mpr ⟨s + m, hsm, ⟨y, hy, rfl⟩⟩
    have hnotA : T^[m] (T^[s] y) ∉ A := by
      rw [hiter]
      exact Set.disjoint_left.mp hdisj hmem_tower
    exact indicator_of_notMem hnotA _
  rw [hsum, mul_zero]

/-- Measure bound on `{x ∈ C_j | ergodicAverage T (A.indicator 1) (h j) x ≠ 0}` where
`A = towerSet T (B 0) (h 0)` and `C_j = ⋃ r, towerSet T (B (j + 1 + r)) (h (j + 1 + r))`. -/
private lemma measure_tail_nonzero_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {B : ℕ → Set X} {h : ℕ → ℕ}
    (hh : ∀ j : ℕ, 1 ≤ h j)
    (hB_tower : ∀ j : ℕ, IsTower T (B j) (h j))
    (hB_disj : Pairwise (Disjoint on fun j : ℕ ↦ towerSet T (B j) (h j)))
    (hB_meas : ∀ j : ℕ, μ (towerSet T (B j) (h j)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)))
    (j : ℕ)
    (hsum_tail : Summable (fun r : ℕ ↦
      (1 / 2 : ℝ) ^ (j + 1 + r + 1) / (h (j + 1 + r) : ℝ))) :
    μ {x ∈ ⋃ r : ℕ, towerSet T (B (j + 1 + r)) (h (j + 1 + r)) |
        ergodicAverage T ((towerSet T (B 0) (h 0)).indicator (1 : X → ℝ)) (h j) x ≠ 0} ≤
      ENNReal.ofReal (epsTail h j * (h j : ℝ)) := by
  let A : Set X := towerSet T (B 0) (h 0)
  let f : X → ℝ := A.indicator (1 : X → ℝ)
  let C : Set X := ⋃ r : ℕ, towerSet T (B (j + 1 + r)) (h (j + 1 + r))
  let badSlice : ℕ → Set X := fun r ↦
    ⋃ s ∈ Finset.Ico (h (j + 1 + r) - h j) (h (j + 1 + r)), T^[s] '' B (j + 1 + r)
  have hsub : {x ∈ C | ergodicAverage T f (h j) x ≠ 0} ⊆ ⋃ r : ℕ, badSlice r := by
    intro x ⟨hxC, hxne⟩
    rcases mem_iUnion.mp hxC with ⟨r, hxr⟩
    let i := j + 1 + r
    obtain ⟨s, hs_lt, y, hyB, rfl⟩ := mem_towerSet_iff.mp hxr
    refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨?_, ⟨y, hyB, rfl⟩⟩⟩⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, hs_lt⟩
    have hi_eq : h (j + 1 + r) = h i := rfl
    by_contra hlt
    have hsN : s + h j < h i := by omega
    have hdisj : Disjoint (towerSet T (B i) (h i)) A := hB_disj (by omega : i ≠ 0)
    exact hxne (ergodicAverage_eq_zero_of_tower_interior T hyB hsN hdisj)
  have hB_base_meas : ∀ i : ℕ,
      μ (B i) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1) / (h i : ℝ)) := by
    intro i
    have hti := (hB_tower i).measure_towerSet hT
    rw [hB_meas i] at hti
    have hhi_pos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast (by have := hh i; omega : 0 < h i)
    have hhi_ne : (h i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by have := hh i; omega : h i ≠ 0)
    have hhi_top : (h i : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (h i)
    have hprod : (h i : ℝ≥0∞) * μ (B i) =
        (h i : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1) / (h i : ℝ)) := by
      rw [← hti, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        mul_div_cancel₀ _ hhi_pos.ne']
    exact (ENNReal.mul_right_inj hhi_ne hhi_top).mp hprod
  have hbad_le : ∀ r : ℕ, μ (badSlice r) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ (j + 1 + r + 1) / (h (j + 1 + r) : ℝ)) * (h j : ℝ)) := by
    intro r
    let i := j + 1 + r
    calc
      μ (badSlice r)
          ≤ ∑ s ∈ Finset.Ico (h i - h j) (h i), μ (T^[s] '' B i) :=
            measure_biUnion_finset_le _ _
      _ = ∑ _s ∈ Finset.Ico (h i - h j) (h i), μ (B i) :=
            Finset.sum_congr rfl fun s _ ↦ measure_iterate_image_eq hT s (B i)
      _ = ((Finset.Ico (h i - h j) (h i)).card : ℝ≥0∞) * μ (B i) := by simp
      _ ≤ (h j : ℝ≥0∞) * μ (B i) := by
            have hcard : (Finset.Ico (h i - h j) (h i)).card ≤ h j := by
              rw [Nat.card_Ico]
              omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
      _ = ENNReal.ofReal (((1 / 2 : ℝ) ^ (i + 1) / (h i : ℝ)) * (h j : ℝ)) := by
            rw [hB_base_meas i, ← ENNReal.ofReal_natCast, mul_comm,
              ← ENNReal.ofReal_mul (by positivity)]
  calc
    μ {x ∈ C | ergodicAverage T f (h j) x ≠ 0}
        ≤ μ (⋃ r : ℕ, badSlice r) := measure_mono hsub
    _ ≤ ∑' r : ℕ, μ (badSlice r) := measure_iUnion_le _
    _ ≤ ∑' r : ℕ,
          ENNReal.ofReal (((1 / 2 : ℝ) ^ (j + 1 + r + 1) / (h (j + 1 + r) : ℝ)) * (h j : ℝ)) :=
          tsum_le_tsum hbad_le
    _ = ENNReal.ofReal
          (∑' r : ℕ, ((1 / 2 : ℝ) ^ (j + 1 + r + 1) / (h (j + 1 + r) : ℝ)) * (h j : ℝ)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_tail.mul_right _)]
    _ = ENNReal.ofReal (epsTail h j * (h j : ℝ)) := by
          rw [tsum_mul_right, epsTail_apply]

/-- $L^1$ norm lower bound on the tail union `C_j` (line 97 of `arXiv:2211.06599`). -/
private lemma ergodicAverageL1Error_ge_of_tail {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A C : Set X} (hA : MeasurableSet A) (hC : MeasurableSet C) (hμA : μ.real A = 1 / 2)
    {N : ℕ} {η : ℝ} (hη_nonneg : 0 ≤ η)
    (hbad : μ {x ∈ C | ergodicAverage T (A.indicator (1 : X → ℝ)) N x ≠ 0} ≤ ENNReal.ofReal η) :
    (1 / 2 : ℝ) * μ.real C - (1 / 2 : ℝ) * η ≤
      ergodicAverageL1Error μ T (A.indicator (1 : X → ℝ)) (μ.real A) N := by
  let f : X → ℝ := A.indicator (1 : X → ℝ)
  let E : Set X := {x ∈ C | ergodicAverage T f N x ≠ 0}
  let G : Set X := C \ E
  have hfN_meas : Measurable (ergodicAverage T f N) :=
    measurable_ergodicAverage hT.measurable (measurable_const.indicator hA) N
  have hE_meas : MeasurableSet E := hC.inter (hfN_meas (measurableSet_singleton 0).compl)
  have hG_meas : MeasurableSet G := hC.diff hE_meas
  have hpt : ∀ x : X,
      G.indicator (fun _ ↦ (1 / 2 : ℝ)) x ≤ |ergodicAverage T f N x - μ.real A| := by
    intro x
    by_cases hxG : x ∈ G
    · rw [indicator_of_mem hxG]
      have hx_notE : x ∉ E := hxG.2
      have hxC : x ∈ C := hxG.1
      have hzero : ergodicAverage T f N x = 0 := by
        by_contra hne
        exact hx_notE ⟨hxC, hne⟩
      rw [hzero, hμA, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · rw [indicator_of_notMem hxG]
      exact abs_nonneg _
  have hint_lhs : Integrable (G.indicator (fun _ ↦ (1 / 2 : ℝ))) μ :=
    (integrable_const (1 / 2 : ℝ)).indicator hG_meas
  have hint_rhs : Integrable (fun x ↦ |ergodicAverage T f N x - μ.real A|) μ :=
    (integrable_ergodicAverage_indicator_sub hT.measurable hA (μ.real A) N).norm
  have hmono : ∫ x, G.indicator (fun _ ↦ (1 / 2 : ℝ)) x ∂μ ≤
      ergodicAverageL1Error μ T f (μ.real A) N := by
    rw [ergodicAverageL1Error_apply]
    exact integral_mono hint_lhs hint_rhs hpt
  rw [integral_indicator_const (1 / 2 : ℝ) hG_meas, smul_eq_mul, mul_comm] at hmono
  have hEC : E ⊆ C := fun _ hx ↦ hx.1
  have hμC : μ C = μ G + μ E := by
    rw [← measure_sdiff_add_inter C hE_meas, inter_eq_right.mpr hEC]
  have hμC_real : μ.real C = μ.real G + μ.real E := by
    simp only [Measure.real, hμC]
    exact ENNReal.toReal_add (measure_ne_top μ G) (measure_ne_top μ E)
  have hμE_real : μ.real E ≤ η := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rwa [ENNReal.toReal_ofReal hη_nonneg] at hle
  linarith

end TowerLocalization

/-! ### 3. Main Theorem (Theorem 1 of `arXiv:2211.06599`) -/

section MainTheorem

/-- **Theorem 1** (`arXiv:2211.06599`, lines 66–99): for every positive null sequence
`ψ(N) → +0` (`IsPositiveNullSeq ψ`) and every ergodic measurable automorphism `T : X ≃ᵐ X`
of a countably separated atomless probability space `(X, μ)`, there exists a measurable set
`A` of measure `1 / 2` such that for `f = χ_A` and `a = μ(A) = 1 / 2`,
`limsup_{N → ∞} ‖f_N - a‖_{L^1} / ψ(N) = ∞`. -/
theorem theorem1_krengel_slow_norm_convergence {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ]
    [IsAtomless μ] {T : X ≃ᵐ X} (hT : Ergodic T μ) {ψ : ℕ → ℝ} (hψ : IsPositiveNullSeq ψ) :
    ∃ A : Set X, MeasurableSet A ∧ μ A = ENNReal.ofReal (1 / 2) ∧
      Filter.limsup (fun N : ℕ ↦
        ((ergodicAverageL1Error μ T (A.indicator (1 : X → ℝ)) (μ.real A) N / ψ N : ℝ) : EReal))
        Filter.atTop = ⊤ := by
  let h : ℕ → ℕ := krengelHeights ψ hψ
  have hh_one : ∀ j : ℕ, 1 ≤ h j := fun j ↦ by
    have := krengelHeights_ge_two ψ hψ j
    change 2 ≤ h j at this
    omega
  let a : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ by dsimp [a]; positivity
  have ha_hasSum : HasSum a 1 := by
    simpa [a, mul_one] using summable_half_pow_mul 1
  have ha_sum : ∑' j : ℕ, a j = 1 := ha_hasSum.tsum_eq
  have haper : IsAperiodic T μ := hT.isAperiodic
  obtain ⟨B, hB_tower, hB_disj, _, hB_meas⟩ :=
    theorem2_alpern_countable_tower hT.toMeasurePreserving h hh_one
      (krengelHeights_setwise_coprime ψ hψ) a ha_pos ha_sum
  let A : Set X := towerSet T (B 0) (h 0)
  have hA_meas : MeasurableSet A := (hB_tower 0).measurableSet
  have hA_mu : μ A = ENNReal.ofReal (1 / 2) := by
    rw [hB_meas 0]
    norm_num [a]
  have hA_real : μ.real A = 1 / 2 := by
    simp [Measure.real, hA_mu]
  refine ⟨A, hA_meas, hA_mu, ?_⟩
  have hratio_ge : ∀ j : ℕ,
      (j + 1 : ℝ) ≤
        ergodicAverageL1Error μ T (A.indicator (1 : X → ℝ)) (μ.real A) (h j) / ψ (h j) := by
    intro j
    let C : Set X := ⋃ r : ℕ, towerSet T (B (j + 1 + r)) (h (j + 1 + r))
    have hC_meas : MeasurableSet C :=
      MeasurableSet.iUnion fun r ↦ (hB_tower (j + 1 + r)).measurableSet
    have hC_disj : Pairwise (Disjoint on fun r : ℕ ↦ towerSet T (B (j + 1 + r)) (h (j + 1 + r))) :=
      fun r₁ r₂ hr ↦ hB_disj (by omega)
    have hC_tail_hasSum : HasSum (fun r : ℕ ↦ a (j + 1 + r)) ((1 / 2 : ℝ) ^ (j + 1)) := by
      have h1 := (summable_half_pow_mul ((1 / 2 : ℝ) ^ (j + 1)))
      have heq : (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ (j + 1)) =
          (fun r : ℕ ↦ a (j + 1 + r)) := by
        ext r
        dsimp [a]
        rw [← pow_add]
        congr 1
        omega
      rwa [heq] at h1
    have hC_mu : μ C = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
      rw [measure_iUnion hC_disj (fun r ↦ (hB_tower (j + 1 + r)).measurableSet)]
      simp_rw [hB_meas]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ (ha_pos _).le) hC_tail_hasSum.summable,
        hC_tail_hasSum.tsum_eq]
    have hC_real : μ.real C = (1 / 2 : ℝ) ^ (j + 1) := by
      simp [Measure.real, hC_mu]
    have hsum_tail : Summable (fun r : ℕ ↦
        (1 / 2 : ℝ) ^ (j + 1 + r + 1) / (h (j + 1 + r) : ℝ)) :=
      epsTail_krengelHeights_summable ψ hψ j
    have hbad := measure_tail_nonzero_le hT.toMeasurePreserving hh_one
      hB_tower hB_disj hB_meas j hsum_tail
    have hη_nonneg : 0 ≤ epsTail h j * (h j : ℝ) :=
      mul_nonneg (epsTail_nonneg h j) (by positivity)
    have hl1 := ergodicAverageL1Error_ge_of_tail hT.toMeasurePreserving hA_meas hC_meas hA_real
      hη_nonneg hbad
    have heps_le : epsTail h j * (h j : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 3) :=
      (epsTail_mul_le ψ hψ j).trans (min_le_right _ _)
    have hl1_pow : (1 / 2 : ℝ) ^ (j + 3) ≤
        ergodicAverageL1Error μ T (A.indicator (1 : X → ℝ)) (μ.real A) (h j) := by
      rw [hC_real] at hl1
      have hpow1 : (1 / 2 : ℝ) ^ (j + 1) = 4 * (1 / 2 : ℝ) ^ (j + 3) := by
        rw [show j + 3 = (j + 1) + 2 by omega, pow_add]
        ring
      linarith
    have hψj_pos : 0 < ψ (h j) := hψ.1 (h j) (hh_one j)
    have hψj_le : ψ (h j) ≤ (1 / 2 : ℝ) ^ (j + 3) / (j + 1 : ℝ) :=
      psi_krengelHeights_le ψ hψ j
    rw [le_div_iff₀ hψj_pos]
    have hmul : (j + 1 : ℝ) * ψ (h j) ≤ (1 / 2 : ℝ) ^ (j + 3) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (j + 1 : ℝ))).mp hψj_le
      linarith
    exact hmul.trans hl1_pow
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  have hle_succ : ((r + 1 : ℝ) : EReal) ≤
      Filter.limsup (fun N : ℕ ↦
        ((ergodicAverageL1Error μ T (A.indicator (1 : X → ℝ)) (μ.real A) N / ψ N : ℝ) : EReal))
        Filter.atTop := by
    refine le_limsup_of_frequently_le (frequently_atTop.mpr fun M ↦ ?_)
      ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
    obtain ⟨J, hJ⟩ := exists_nat_ge (r + 1)
    let j := max J M
    refine ⟨h j, le_trans (le_max_right J M) (krengelHeights_le_self ψ hψ j), ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hr1 : r + 1 ≤ (j + 1 : ℝ) := by
      have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_left J M
      linarith
    exact hr1.trans (hratio_ge j)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hle_succ

end MainTheorem

end Papers.arxiv_2211_06599
