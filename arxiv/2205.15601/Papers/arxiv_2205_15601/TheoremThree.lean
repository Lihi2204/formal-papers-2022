/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Murakami, Yohei Tachiya, "Linear
   independence of certain numbers in the base-$b$ number system", arXiv:2205.15601,
   https://arxiv.org/abs/2205.15601. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2205_15601.Defs

import PaperLib.NumberTheory.Diophantine.PowerDifference
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_15601.Vanishing

/-!
# Characterization of Linear Independence Over Arbitrary Infinite Subsets

This module establishes the full necessary and sufficient characterization for base-$b$ lacunary
series indexed by $\mathcal{A} \subseteq \mathbb{N}_{\ge 1} \times \mathbb{N}_{\ge 2}$ to remain
$\mathbb{Q}$-linearly independent (alongside `1`) for arbitrary infinite subsets $T_{i,j} \subseteq
\mathbb{N}_{\ge 1}$ and bounded nonzero integer coefficients $a_{i,j}$, together with Kumar's
arbitrary-subseries corollary for $k \ge 3$ under $k$-th root irrationality.

## Main declarations

* `Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_iff`,
  `Papers.arxiv_2205_15601.linearIndepOn_lacunaryBaseSeries_iff`: necessary and sufficient
  conditions `(i)` (`p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2` for distinct `p₁, p₂ ∈ A` and `1 ≤ u, v`)
  and `(ii)` (`{p ∈ A | p.2 = 2}.Subsingleton`) for `ℚ`-linear independence across all infinite
  `T p ⊆ Ici 1` and bounded nonzero `a p`.
* `Papers.arxiv_2205_15601.linearIndependent_one_lacunaryBaseSeries_const_pow_of_irrational`,
  `Papers.arxiv_2205_15601.linearIndepOn_one_lacunaryBaseSeries_const_pow_of_irrational`:
  arbitrary-subseries generalization of Kumar's theorem for `3 ≤ k` assuming
  `(a r₁ / a r₂)^{1/k} ∉ ℚ` for `r₁ ≠ r₂`.
* `Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_iff_witness`: non-degenerate
  intended-domain witness on `A = {(1, 3), (2, 3)}`, `b = 2`, `T _ = Set.Ici 1`, and `a _ _ = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_15601

private lemma le_mul_pow_self {i j n : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : n ≤ i * n ^ j := by
  cases n with
  | zero => simp
  | succ m =>
    have hpow : m + 1 ≤ (m + 1) ^ j := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos m) hj
    exact hpow.trans (Nat.le_mul_of_pos_left ((m + 1) ^ j) hi)

private def natEquivIciOne : ℕ ≃ Set.Ici (1 : ℕ) where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun k := k.1 - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.2)

private lemma summable_setIci_pow {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun m : Set.Ici (1 : ℕ) ↦ r ^ m.1 := by
  rw [← natEquivIciOne.summable_iff]
  have hgeom := summable_geometric_of_lt_one hr₀ hr₁
  refine (hgeom.mul_left r).congr fun n ↦ ?_
  have hn : (natEquivIciOne n).1 = n + 1 := rfl
  dsimp only [Function.comp_apply]
  rw [hn, pow_succ']

private lemma tsum_setIci_one_half_pow :
    (∑' m : Set.Ici (1 : ℕ), (1 / 2 : ℝ) ^ m.1) = 1 := by
  rw [← natEquivIciOne.tsum_eq]
  have hgeom : (∑' n : ℕ, (1 / 2 : ℝ) ^ (natEquivIciOne n).1) =
      (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      have hn : (natEquivIciOne n).1 = n + 1 := rfl
      rw [hn, pow_succ']
  rw [hgeom, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma tsum_setIci_one_quarter_pow :
    (∑' m : Set.Ici (1 : ℕ), (1 / 4 : ℝ) ^ m.1) = 1 / 3 := by
  rw [← natEquivIciOne.tsum_eq]
  have hgeom : (∑' n : ℕ, (1 / 4 : ℝ) ^ (natEquivIciOne n).1) =
      (1 / 4 : ℝ) * ∑' n : ℕ, (1 / 4 : ℝ) ^ n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      have hn : (natEquivIciOne n).1 = n + 1 := rfl
      rw [hn, pow_succ']
  rw [hgeom, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma not_linearIndepOn_of_eq_mul_pow {b : ℕ} (hb : 2 ≤ b)
    {A : Set (ℕ × ℕ)} (hA : A ⊆ Set.Ici 1 ×ˢ Set.Ici 2)
    (H : ∀ (T : ℕ × ℕ → Set ℕ) (a : ℕ × ℕ → ℕ → ℤ),
      (∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite) →
      (∀ p ∈ A, ∀ n ∈ T p, a p n ≠ 0) →
      (∀ p ∈ A, ∃ C : ℕ, ∀ n ∈ T p, |a p n| ≤ (C : ℤ)) →
      LinearIndepOn ℚ id
        (insert (1 : ℝ) (Set.range fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2))) :
    ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2 := by
  classical
  intro p₁ hp₁ p₂ hp₂ hp_ne u v hu hv hEq
  rcases hA hp₁ with ⟨hi₁, hj₁⟩
  rcases hA hp₂ with ⟨hi₂, hj₂⟩
  change 1 ≤ p₁.1 at hi₁
  change 2 ≤ p₁.2 at hj₁
  change 1 ≤ p₂.1 at hi₂
  change 2 ≤ p₂.2 at hj₂
  let φ₁ : Set.Ici (1 : ℕ) → ℕ := fun m ↦ u * 2 ^ (p₂.2 * m.1)
  let φ₂ : Set.Ici (1 : ℕ) → ℕ := fun m ↦ v * 2 ^ (p₁.2 * m.1)
  have hφ₁_inj : Function.Injective φ₁ := by
    intro m₁ m₂ h
    have hpow := Nat.mul_left_cancel hu h
    have hexp := Nat.pow_right_injective (by norm_num : 1 < 2) hpow
    exact Subtype.ext (Nat.mul_left_cancel (by omega : 0 < p₂.2) hexp)
  have hφ₂_inj : Function.Injective φ₂ := by
    intro m₁ m₂ h
    have hpow := Nat.mul_left_cancel hv h
    have hexp := Nat.pow_right_injective (by norm_num : 1 < 2) hpow
    exact Subtype.ext (Nat.mul_left_cancel (by omega : 0 < p₁.2) hexp)
  let T : ℕ × ℕ → Set ℕ := fun p ↦
    if p = p₁ then Set.range φ₁ else if p = p₂ then Set.range φ₂ else Set.Ici 1
  let a : ℕ × ℕ → ℕ → ℤ := fun p _ ↦ if p = p₂ then 2 else 1
  have hT_ok : ∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite := by
    intro p _
    dsimp [T]
    split_ifs with h1 h2
    · refine ⟨?_, Set.infinite_range_of_injective hφ₁_inj⟩
      rintro _ ⟨m, rfl⟩
      exact Nat.mul_pos hu (pow_pos (by norm_num) _)
    · refine ⟨?_, Set.infinite_range_of_injective hφ₂_inj⟩
      rintro _ ⟨m, rfl⟩
      exact Nat.mul_pos hv (pow_pos (by norm_num) _)
    · exact ⟨Set.Subset.rfl, Set.Ici_infinite 1⟩
  have ha_ne : ∀ p ∈ A, ∀ n ∈ T p, a p n ≠ 0 := by
    intro p _ _ _
    dsimp [a]
    split_ifs <;> norm_num
  have ha_bdd : ∀ p ∈ A, ∃ C : ℕ, ∀ n ∈ T p, |a p n| ≤ (C : ℤ) := fun p _ ↦
    ⟨2, fun _ _ ↦ by dsimp [a]; split_ifs <;> norm_num⟩
  have hli := H T a hT_ok ha_ne ha_bdd
  have hTp₁ : T p₁ = Set.range φ₁ := by simp [T]
  have hTp₂ : T p₂ = Set.range φ₂ := by simp [T, hp_ne.symm]
  have hap₁ : ∀ n, a p₁ n = 1 := fun _ ↦ by simp [a, hp_ne]
  have hap₂ : ∀ n, a p₂ n = 2 := fun _ ↦ by simp [a]
  let e₁ : Set.Ici (1 : ℕ) ≃ T p₁ :=
    (Equiv.ofInjective φ₁ hφ₁_inj).trans (Set.equivOfEq hTp₁.symm)
  let e₂ : Set.Ici (1 : ℕ) ≃ T p₂ :=
    (Equiv.ofInjective φ₂ hφ₂_inj).trans (Set.equivOfEq hTp₂.symm)
  have hS₁_eq : lacunaryBaseSeries b (T p₁) (a p₁) p₁.1 p₁.2 =
      ∑' m : Set.Ici (1 : ℕ), 1 / (b : ℝ) ^ ((p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1)) := by
    rw [lacunaryBaseSeries_def, ← e₁.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have he₁ : (e₁ m).1 = u * 2 ^ (p₂.2 * m.1) := rfl
    rw [he₁, hap₁ (u * 2 ^ (p₂.2 * m.1))]
    have hexp : p₁.1 * (u * 2 ^ (p₂.2 * m.1)) ^ p₁.2 =
        (p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1) := by
      rw [mul_pow, ← pow_mul]
      ring
    simp [hexp]
  have hS₂_eq : lacunaryBaseSeries b (T p₂) (a p₂) p₂.1 p₂.2 =
      2 * lacunaryBaseSeries b (T p₁) (a p₁) p₁.1 p₁.2 := by
    rw [lacunaryBaseSeries_def, ← e₂.tsum_eq, hS₁_eq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have he₂ : (e₂ m).1 = v * 2 ^ (p₁.2 * m.1) := rfl
    rw [he₂, hap₂ (v * 2 ^ (p₁.2 * m.1))]
    have hexp : p₂.1 * (v * 2 ^ (p₁.2 * m.1)) ^ p₂.2 =
        (p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1) := by
      rw [hEq, mul_pow, ← pow_mul]
      ring
    simp [hexp, div_eq_mul_inv]
  let S₁ : ℝ := lacunaryBaseSeries b (T p₁) (a p₁) p₁.1 p₁.2
  let S₂ : ℝ := lacunaryBaseSeries b (T p₂) (a p₂) p₂.1 p₂.2
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hsum_dom : Summable fun m : Set.Ici (1 : ℕ) ↦ (1 / 2 : ℝ) ^ m.1 :=
    summable_setIci_pow (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsum_S₁ :
      Summable fun m : Set.Ici (1 : ℕ) ↦
        1 / (b : ℝ) ^ ((p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1)) := by
    have hs := summable_lacunaryBaseSeries hb hi₁ (by omega : 1 ≤ p₁.2) (C := 1)
      (S := T p₁) (a := a p₁) (fun n _ ↦ by rw [hap₁ n]; norm_num)
    rw [← e₁.summable_iff] at hs
    refine hs.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have he₁ : (e₁ m).1 = u * 2 ^ (p₂.2 * m.1) := rfl
    rw [he₁, hap₁ (u * 2 ^ (p₂.2 * m.1))]
    have hexp : p₁.1 * (u * 2 ^ (p₂.2 * m.1)) ^ p₁.2 =
        (p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1) := by
      rw [mul_pow, ← pow_mul]
      ring
    simp [hexp]
  have hS₁_pos : 0 < S₁ := by
    change 0 < lacunaryBaseSeries b (T p₁) (a p₁) p₁.1 p₁.2
    rw [hS₁_eq]
    exact hsum_S₁.tsum_pos (fun m ↦ by positivity) ⟨1, show (1 : ℕ) ≤ 1 from le_rfl⟩
      (by positivity)
  have hS₁_le : S₁ ≤ 1 / 8 := by
    change lacunaryBaseSeries b (T p₁) (a p₁) p₁.1 p₁.2 ≤ 1 / 8
    rw [hS₁_eq]
    have hterm_le : ∀ m : Set.Ici (1 : ℕ),
        1 / (b : ℝ) ^ ((p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1)) ≤
          (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m.1 := by
      intro m
      have hm1 : 1 ≤ m.1 := m.2
      have h4le_prod : 4 ≤ p₁.2 * p₂.2 := by nlinarith
      have h4mul : 4 * m.1 ≤ p₁.2 * p₂.2 * m.1 := Nat.mul_le_mul_right m.1 h4le_prod
      have hm3 : m.1 + 3 ≤ 4 * m.1 := by omega
      have hlt2p : 4 * m.1 < 2 ^ (4 * m.1) := Nat.lt_two_pow_self
      have hexp_ge : m.1 + 3 ≤ (p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1) := by
        have hpu : 1 ≤ p₁.1 * u ^ p₁.2 := Nat.mul_pos hi₁ (pow_pos hu _)
        have h4le : 4 * m.1 ≤ 2 ^ (p₁.2 * p₂.2 * m.1) :=
          hlt2p.le.trans (Nat.pow_le_pow_right (by norm_num) h4mul)
        calc m.1 + 3 ≤ 4 * m.1 := hm3
          _ ≤ 2 ^ (p₁.2 * p₂.2 * m.1) := h4le
          _ ≤ (p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1) := Nat.le_mul_of_pos_left _ hpu
      have hpow_le : (1 / (b : ℝ)) ^ ((p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1)) ≤
          (1 / 2 : ℝ) ^ (m.1 + 3) := by
        have hinv_le : 1 / (b : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
        calc (1 / (b : ℝ)) ^ ((p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1))
            ≤ (1 / 2 : ℝ) ^ ((p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1)) :=
              pow_le_pow_left₀ (by positivity) hinv_le _
          _ ≤ (1 / 2 : ℝ) ^ (m.1 + 3) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
      calc 1 / (b : ℝ) ^ ((p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1))
          = (1 / (b : ℝ)) ^ ((p₁.1 * u ^ p₁.2) * 2 ^ (p₁.2 * p₂.2 * m.1)) := by
            rw [one_div, one_div, inv_pow]
        _ ≤ (1 / 2 : ℝ) ^ (m.1 + 3) := hpow_le
        _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m.1 := by
            rw [add_comm, pow_add]
            norm_num
    have htsum_le := hsum_S₁.tsum_le_tsum hterm_le (hsum_dom.mul_left (1 / 8))
    rw [tsum_mul_left, tsum_setIci_one_half_pow, mul_one] at htsum_le
    exact htsum_le
  have hS₂_eq' : S₂ = 2 * S₁ := hS₂_eq
  have hS₁_ne_S₂ : S₁ ≠ S₂ := by linarith
  have hS₂_lt1 : S₂ < 1 := by linarith
  rw [linearIndepOn_iff'] at hli
  let s : Finset ℝ := {S₁, S₂}
  let g : ℝ → ℚ := fun x ↦ if x = S₁ then 2 else -1
  have hs_sub : (s : Set ℝ) ⊆
      insert (1 : ℝ) (Set.range fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Set.mem_insert_of_mem 1 ⟨⟨p₁, hp₁⟩, rfl⟩
    · rw [Finset.mem_singleton.mp hx2]
      exact Set.mem_insert_of_mem 1 ⟨⟨p₂, hp₂⟩, rfl⟩
  have hg0 : ∑ x ∈ s, g x • id x = 0 := by
    rw [Finset.sum_pair hS₁_ne_S₂]
    simp [g, hS₁_ne_S₂.symm, Rat.smul_def]
    linarith [hS₂_eq']
  have hg_S₁ := hli s g hs_sub hg0 S₁ (Finset.mem_insert_self _ _)
  simp [g] at hg_S₁

private lemma not_linearIndepOn_of_two_sq {b : ℕ} (hb : 2 ≤ b)
    {A : Set (ℕ × ℕ)} (hA : A ⊆ Set.Ici 1 ×ˢ Set.Ici 2)
    (h_i : ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2)
    (H : ∀ (T : ℕ × ℕ → Set ℕ) (a : ℕ × ℕ → ℕ → ℤ),
      (∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite) →
      (∀ p ∈ A, ∀ n ∈ T p, a p n ≠ 0) →
      (∀ p ∈ A, ∃ C : ℕ, ∀ n ∈ T p, |a p n| ≤ (C : ℤ)) →
      LinearIndepOn ℚ id
        (insert (1 : ℝ) (Set.range fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2))) :
    {p ∈ A | p.2 = 2}.Subsingleton := by
  classical
  rintro p₁ ⟨hp₁, hp₁2⟩ p₂ ⟨hp₂, hp₂2⟩
  by_contra hp_ne
  let i₁ : ℕ := p₁.1
  let i₂ : ℕ := p₂.1
  have hi₁ : 1 ≤ i₁ := (hA hp₁).1
  have hi₂ : 1 ≤ i₂ := (hA hp₂).1
  have hi_ne : i₁ ≠ i₂ := fun hEq ↦ hp_ne (Prod.ext hEq (hp₁2.trans hp₂2.symm))
  have hnsq : ¬ IsSquare (i₁ * i₂) := by
    rintro ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq0 : k = 0 := by omega
      rw [hk_eq0, mul_zero] at hk
      have hpos : 0 < i₁ * i₂ := Nat.mul_pos hi₁ hi₂
      omega
    have hpow_eq : p₁.1 * k ^ p₁.2 = p₂.1 * i₁ ^ p₂.2 := by
      change i₁ * k ^ p₁.2 = i₂ * i₁ ^ p₂.2
      rw [hp₁2, hp₂2, sq, ← hk]
      ring
    exact h_i p₁ hp₁ p₂ hp₂ hp_ne k i₁ hk_pos hi₁ hpow_eq
  let 𝒮 : Set (ℕ × ℕ) :=
    {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧ (q.1 : ℤ) ^ 2 - ((i₁ * i₂ : ℕ) : ℤ) * (q.2 : ℤ) ^ 2 = 1}
  have h𝒮_inf : 𝒮.Infinite :=
    Nat.infinite_setOf_sq_sub_mul_sq_eq_one (Nat.mul_pos hi₁ hi₂) hnsq
  have hfst_inj : Set.InjOn Prod.fst 𝒮 := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hz₁ : (q₁.1 : ℤ) ^ 2 - ((i₁ * i₂ : ℕ) : ℤ) * (q₁.2 : ℤ) ^ 2 = 1 := hq₁.2.2
    have hz₂ : (q₂.1 : ℤ) ^ 2 - ((i₁ * i₂ : ℕ) : ℤ) * (q₂.2 : ℤ) ^ 2 = 1 := hq₂.2.2
    rw [hEq] at hz₁
    have hmul : ((i₁ * i₂ : ℕ) : ℤ) * ((q₁.2 : ℤ) ^ 2 - (q₂.2 : ℤ) ^ 2) = 0 := by linarith
    have hne : ((i₁ * i₂ : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.mul_pos hi₁ hi₂).ne'
    have hsq_eq : (q₁.2 : ℤ) ^ 2 = (q₂.2 : ℤ) ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
    have h2 : q₁.2 = q₂.2 := by nlinarith
    exact Prod.ext hEq h2
  have hsnd_inj : Set.InjOn (fun q : ℕ × ℕ ↦ i₁ * q.2) 𝒮 := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have h2 : q₁.2 = q₂.2 := Nat.mul_left_cancel hi₁ hEq
    have hz₁ : (q₁.1 : ℤ) ^ 2 - ((i₁ * i₂ : ℕ) : ℤ) * (q₁.2 : ℤ) ^ 2 = 1 := hq₁.2.2
    have hz₂ : (q₂.1 : ℤ) ^ 2 - ((i₁ * i₂ : ℕ) : ℤ) * (q₂.2 : ℤ) ^ 2 = 1 := hq₂.2.2
    rw [h2] at hz₁
    have h1 : q₁.1 = q₂.1 := by nlinarith
    exact Prod.ext h1 h2
  let T₁ : Set ℕ := Prod.fst '' 𝒮
  let T₂ : Set ℕ := (fun q : ℕ × ℕ ↦ i₁ * q.2) '' 𝒮
  have hT₁_sub : T₁ ⊆ Set.Ici 1 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  have hT₂_sub : T₂ ⊆ Set.Ici 1 := by
    rintro _ ⟨q, hq, rfl⟩
    exact Nat.mul_pos hi₁ hq.2.1
  let T : ℕ × ℕ → Set ℕ := fun p ↦ if p = p₁ then T₁ else if p = p₂ then T₂ else Set.Ici 1
  let a : ℕ × ℕ → ℕ → ℤ := fun _ _ ↦ 1
  have hT_ok : ∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite := by
    intro p _
    dsimp [T]
    split_ifs with h1 h2
    · exact ⟨hT₁_sub, h𝒮_inf.image hfst_inj⟩
    · exact ⟨hT₂_sub, h𝒮_inf.image hsnd_inj⟩
    · exact ⟨Set.Subset.rfl, Set.Ici_infinite 1⟩
  have hli := H T a hT_ok (fun _ _ _ _ ↦ one_ne_zero) (fun _ _ ↦ ⟨1, fun _ _ ↦ by norm_num⟩)
  have hTp₁ : T p₁ = T₁ := by simp [T]
  have hTp₂ : T p₂ = T₂ := by simp [T, Ne.symm hp_ne]
  let e₁ : 𝒮 ≃ T p₁ :=
    (Equiv.Set.imageOfInjOn Prod.fst 𝒮 hfst_inj).trans (Set.equivOfEq hTp₁.symm)
  let e₂ : 𝒮 ≃ T p₂ :=
    (Equiv.Set.imageOfInjOn (fun q : ℕ × ℕ ↦ i₁ * q.2) 𝒮 hsnd_inj).trans
      (Set.equivOfEq hTp₂.symm)
  let eT₂ : T₂ ≃ T p₂ := Set.equivOfEq hTp₂.symm
  let S₁ : ℝ := lacunaryBaseSeries b (T p₁) (a p₁) p₁.1 p₁.2
  let S₂ : ℝ := lacunaryBaseSeries b (T p₂) (a p₂) p₂.1 p₂.2
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hS₁_tsum : S₁ = ∑' q : 𝒮, 1 / (b : ℝ) ^ (i₁ * q.1.1 ^ 2) := by
    simp only [S₁, lacunaryBaseSeries_def, a, Int.cast_one]
    rw [← e₁.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    have he₁ : (e₁ q).1 = q.1.1 := rfl
    rw [he₁]
    change 1 / (b : ℝ) ^ (p₁.1 * q.1.1 ^ p₁.2) = 1 / (b : ℝ) ^ (i₁ * q.1.1 ^ 2)
    rw [hp₁2]
  have hS₂_tsum : S₂ = ∑' q : 𝒮, 1 / (b : ℝ) ^ (i₂ * (i₁ * q.1.2) ^ 2) := by
    simp only [S₂, lacunaryBaseSeries_def, a, Int.cast_one]
    rw [← e₂.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    have he₂ : (e₂ q).1 = i₁ * q.1.2 := rfl
    rw [he₂]
    change 1 / (b : ℝ) ^ (p₂.1 * (i₁ * q.1.2) ^ p₂.2) = 1 / (b : ℝ) ^ (i₂ * (i₁ * q.1.2) ^ 2)
    rw [hp₂2]
  have hS₂_sum : Summable fun q : 𝒮 ↦ 1 / (b : ℝ) ^ (i₂ * (i₁ * q.1.2) ^ 2) := by
    have hs := summable_lacunaryBaseSeries hb hi₂ (by norm_num : 1 ≤ 2) (C := 1)
      (S := T p₂) (a := a p₂) (fun _ _ ↦ by norm_num [a])
    rw [← e₂.summable_iff] at hs
    refine hs.congr fun q ↦ ?_
    have he₂ : (e₂ q).1 = i₁ * q.1.2 := rfl
    simp [a, he₂]
  have hS₁_eq : (b : ℝ) ^ i₁ * S₁ = S₂ := by
    rw [hS₁_tsum, hS₂_tsum]
    have hterm : ∀ q : 𝒮, 1 / (b : ℝ) ^ (i₁ * q.1.1 ^ 2) =
        ((b : ℝ) ^ i₁)⁻¹ * (1 / (b : ℝ) ^ (i₂ * (i₁ * q.1.2) ^ 2)) := by
      intro q
      have hqZ : (q.1.1 : ℤ) ^ 2 - (i₁ : ℤ) * (i₂ : ℤ) * (q.1.2 : ℤ) ^ 2 = 1 := by
        simpa [Nat.cast_mul] using q.2.2.2
      have hqN : q.1.1 ^ 2 = 1 + i₁ * i₂ * q.1.2 ^ 2 := by zify; linarith [hqZ]
      have hexp : i₁ * q.1.1 ^ 2 = i₁ + i₂ * (i₁ * q.1.2) ^ 2 := by
        rw [hqN]
        ring
      rw [hexp, pow_add]
      have hb_ne1 : (b : ℝ) ^ i₁ ≠ 0 := pow_ne_zero _ hb_pos.ne'
      have hb_ne2 : (b : ℝ) ^ (i₂ * (i₁ * q.1.2) ^ 2) ≠ 0 := pow_ne_zero _ hb_pos.ne'
      field_simp [hb_ne1, hb_ne2]
    simp_rw [hterm, tsum_mul_left]
    have hb_ne1 : (b : ℝ) ^ i₁ ≠ 0 := pow_ne_zero _ hb_pos.ne'
    field_simp [hb_ne1]
  have hS₂_pos : 0 < S₂ := by
    obtain ⟨q₀, hq₀⟩ := h𝒮_inf.nonempty
    rw [hS₂_tsum]
    exact hS₂_sum.tsum_pos (fun q ↦ by positivity) ⟨q₀, hq₀⟩ (by positivity)
  have hS₂_le : S₂ ≤ 1 / 3 := by
    have hterm_le : ∀ n : T₂, (1 : ℝ) / (b : ℝ) ^ (i₂ * n.1 ^ 2) ≤ (1 / 4 : ℝ) ^ n.1 := by
      intro ⟨n, hn⟩
      obtain ⟨q, hq, rfl⟩ := hn
      have hn_pos : 1 ≤ i₁ * q.2 := Nat.mul_pos hi₁ hq.2.1
      have hexp2 : 2 * (i₁ * q.2) ≤ i₂ * (i₁ * q.2) ^ 2 := by
        rcases eq_or_lt_of_le hi₂ with hi₂_eq | hi₂_ge
        · have hi₁_ge2 : 2 ≤ i₁ := by change 1 ≤ i₁ at hi₁; omega
          have hn2 : 2 ≤ i₁ * q.2 := by nlinarith [hq.2.1]
          rw [← hi₂_eq]
          nlinarith
        · nlinarith
      have hinv_le : (1 / (b : ℝ)) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
      calc (1 : ℝ) / (b : ℝ) ^ (i₂ * (i₁ * q.2) ^ 2)
          = (1 / (b : ℝ)) ^ (i₂ * (i₁ * q.2) ^ 2) := by rw [one_div, one_div, inv_pow]
        _ ≤ (1 / 2 : ℝ) ^ (i₂ * (i₁ * q.2) ^ 2) :=
            pow_le_pow_left₀ (by positivity) hinv_le _
        _ ≤ (1 / 2 : ℝ) ^ (2 * (i₁ * q.2)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp2
        _ = (1 / 4 : ℝ) ^ (i₁ * q.2) := by rw [pow_mul]; norm_num
    have hsum_T₂ : Summable fun n : T₂ ↦ (1 : ℝ) / (b : ℝ) ^ (i₂ * n.1 ^ 2) := by
      have hs := summable_lacunaryBaseSeries hb hi₂ (by norm_num : 1 ≤ 2) (C := 1)
        (S := T p₂) (a := a p₂) (fun _ _ ↦ by norm_num [a])
      rw [← eT₂.summable_iff] at hs
      refine hs.congr fun n ↦ ?_
      have heT : (eT₂ n).1 = n.1 := rfl
      simp [a, heT]
    have hq_sum : Summable fun m : Set.Ici (1 : ℕ) ↦ (1 / 4 : ℝ) ^ m.1 :=
      summable_setIci_pow (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
    let emb : T₂ → Set.Ici (1 : ℕ) := fun n ↦ ⟨n.1, hT₂_sub n.2⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (fun x : Set.Ici (1 : ℕ) ↦ x.1) h)
    have hsum_T₂_dom : Summable fun n : T₂ ↦ (1 / 4 : ℝ) ^ n.1 :=
      hq_sum.comp_injective hemb_inj
    have hle1 : S₂ ≤ ∑' n : T₂, (1 / 4 : ℝ) ^ n.1 := by
      have hS₂_def : S₂ = ∑' n : T₂, (1 : ℝ) / (b : ℝ) ^ (i₂ * n.1 ^ 2) := by
        simp only [S₂, lacunaryBaseSeries_def, a, Int.cast_one]
        rw [← eT₂.tsum_eq]
        refine tsum_congr fun n ↦ ?_
        have heT : (eT₂ n).1 = n.1 := rfl
        change (1 : ℝ) / (b : ℝ) ^ (p₂.1 * (eT₂ n).1 ^ p₂.2) = 1 / (b : ℝ) ^ (i₂ * n.1 ^ 2)
        rw [heT, hp₂2]
      rw [hS₂_def]
      exact hsum_T₂.tsum_le_tsum hterm_le hsum_T₂_dom
    have hle2 : ∑' n : T₂, (1 / 4 : ℝ) ^ n.1 ≤ ∑' m : Set.Ici (1 : ℕ), (1 / 4 : ℝ) ^ m.1 :=
      hsum_T₂_dom.tsum_le_tsum_of_inj emb hemb_inj (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
        hq_sum
    exact (hle1.trans hle2).trans_eq tsum_setIci_one_quarter_pow
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) ^ i₁ := by
    have h2 : 2 ≤ b ^ i₁ := hb.trans (Nat.le_self_pow (by change 1 ≤ i₁ at hi₁; omega) b)
    exact_mod_cast h2
  have hS₁_pos : 0 < S₁ := by nlinarith
  have hS₁_lt_S₂ : S₁ < S₂ := by nlinarith
  have hS₁_ne_S₂ : S₁ ≠ S₂ := hS₁_lt_S₂.ne
  rw [linearIndepOn_iff'] at hli
  let s : Finset ℝ := {S₁, S₂}
  let g : ℝ → ℚ := fun x ↦ if x = S₁ then (b ^ i₁ : ℤ) else -1
  have hs_sub : (s : Set ℝ) ⊆
      insert (1 : ℝ) (Set.range fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Set.mem_insert_of_mem 1 ⟨⟨p₁, hp₁⟩, rfl⟩
    · rw [Finset.mem_singleton.mp hx2]
      exact Set.mem_insert_of_mem 1 ⟨⟨p₂, hp₂⟩, rfl⟩
  have hg0 : ∑ x ∈ s, g x • id x = 0 := by
    rw [Finset.sum_pair hS₁_ne_S₂]
    simp [g, hS₁_ne_S₂.symm, Rat.smul_def]
    linarith [hS₁_eq]
  have hg_S₂ := hli s g hs_sub hg0 S₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂))
  simp [g, hS₁_ne_S₂.symm] at hg_S₂

/-- **Necessary and sufficient characterization for $\mathbb{Q}$-linear independence over
arbitrary infinite subsets**: for any integer `b ≥ 2` and `A ⊆ Set.Ici 1 ×ˢ Set.Ici 2`, the
numbers `1` and `lacunaryBaseSeries b (T p) (a p) p.1 p.2` (`p ∈ A`) are `ℚ`-linearly independent
for every choice of infinite `T p ⊆ Set.Ici 1` and nonzero bounded integer coefficients `a p` if
and only if (i) `p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2` for all distinct `p₁, p₂ ∈ A` and `1 ≤ u, v`,
and (ii) `{p ∈ A | p.2 = 2}` has at most one element. -/
theorem linearIndependent_lacunaryBaseSeries_iff {b : ℕ} (hb : 2 ≤ b)
    {A : Set (ℕ × ℕ)} (hA : A ⊆ Set.Ici 1 ×ˢ Set.Ici 2) :
    (∀ (T : ℕ × ℕ → Set ℕ) (a : ℕ × ℕ → ℕ → ℤ),
      (∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite) →
      (∀ p ∈ A, ∀ n ∈ T p, a p n ≠ 0) →
      (∀ p ∈ A, ∃ C : ℕ, ∀ n ∈ T p, |a p n| ≤ (C : ℤ)) →
      LinearIndependent ℚ
        (Option.elim · (1 : ℝ) fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2)) ↔
    ((∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
        p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2) ∧
      {p ∈ A | p.2 = 2}.Subsingleton) := by
  classical
  constructor
  · intro H
    have Hon : ∀ (T : ℕ × ℕ → Set ℕ) (a : ℕ × ℕ → ℕ → ℤ),
        (∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite) →
        (∀ p ∈ A, ∀ n ∈ T p, a p n ≠ 0) →
        (∀ p ∈ A, ∃ C : ℕ, ∀ n ∈ T p, |a p n| ≤ (C : ℤ)) →
        LinearIndepOn ℚ id
          (insert (1 : ℝ)
            (Set.range fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2)) :=
      fun T a hT ha_ne ha_bdd ↦
        linearIndepOn_insert_one_of_linearIndependent _ (H T a hT ha_ne ha_bdd)
    have h_i := not_linearIndepOn_of_eq_mul_pow hb hA Hon
    exact ⟨h_i, not_linearIndepOn_of_two_sq hb hA h_i Hon⟩
  · rintro ⟨h_i, h_ii⟩ T a hT ha_ne ha_bdd
    refine linearIndependent_option_one_of_int
      (fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2) ?_
    intro s c₀ c hrel p₀ hp₀
    have hi₀ : 1 ≤ p₀.1.1 := (hA p₀.2).1
    have hj₀ : 2 ≤ p₀.1.2 := (hA p₀.2).2
    have hC_ex : ∀ p : A, ∃ C : ℕ, ∀ n ∈ T p.1, |a p.1 n| ≤ (C : ℤ) := fun p ↦ ha_bdd p.1 p.2
    choose C hC using hC_ex
    let B : ℕ := ∑ p ∈ s, (c p).natAbs * C p
    let N : ℕ := 2 * B + 2
    have hN1 : 1 ≤ N := by omega
    have hN_large : 2 * B < b ^ N := by
      have h1 : 2 * B < N := by omega
      have h2 : N < 2 ^ N := Nat.lt_two_pow_self
      have h3 : 2 ^ N ≤ b ^ N := Nat.pow_le_pow_left hb N
      exact h1.trans (h2.trans_le h3)
    have hsol_fin : ∀ p ∈ s, ∀ w : ℤ, w ≠ 0 →
        {z : ℤ × ℤ | (p₀.1.1 : ℤ) * z.1 ^ p₀.1.2 - (p.1.1 : ℤ) * z.2 ^ p.1.2 = w}.Finite := by
      intro p _ w hw
      have hp1 : (p.1.1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.pos_of_ne_zero (by
        have := (hA p.2).1; change 1 ≤ p.1.1 at this; omega)).ne'
      have hp₀1 : (p₀.1.1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by
        change 1 ≤ p₀.1.1 at hi₀; omega)
      have hj : 2 ≤ p.1.2 := (hA p.2).2
      by_cases hmax : 3 ≤ max p₀.1.2 p.1.2
      · exact Int.finite_setOf_mul_pow_sub_mul_pow_eq hj₀ hj hmax hp₀1 hp1 hw
      · rw [not_le, max_lt_iff] at hmax
        have hj₀2 : p₀.1.2 = 2 := by change 2 ≤ p₀.1.2 at hj₀; omega
        have hj2 : p.1.2 = 2 := by change 2 ≤ p.1.2 at hj; omega
        have hp_eq : p.1 = p₀.1 := h_ii ⟨p.2, hj2⟩ ⟨p₀.2, hj₀2⟩
        have hsq : IsSquare ((p₀.1.1 : ℤ) * (p.1.1 : ℤ)) := ⟨(p₀.1.1 : ℤ), by rw [hp_eq]⟩
        simpa [hj₀2, hj2] using
          Int.finite_setOf_mul_sq_sub_mul_sq_eq_of_isSquare hp₀1 hp1 hw hsq
    let X : Set ℤ := ⋃ p ∈ s, ⋃ u ∈ Finset.Ico 1 N,
      (Prod.fst '' {z : ℤ × ℤ |
        (p₀.1.1 : ℤ) * z.1 ^ p₀.1.2 - (p.1.1 : ℤ) * z.2 ^ p.1.2 = (u : ℤ)}) ∪
      (Prod.fst '' {z : ℤ × ℤ |
        (p₀.1.1 : ℤ) * z.1 ^ p₀.1.2 - (p.1.1 : ℤ) * z.2 ^ p.1.2 = -(u : ℤ)})
    have hX_fin : X.Finite := by
      refine s.finite_toSet.biUnion fun p hp ↦ (Finset.Ico 1 N).finite_toSet.biUnion fun u hu ↦ ?_
      have hu0 : (u : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr
        (by have hu1 := (Finset.mem_Ico.mp hu).1; omega)
      exact ((hsol_fin p hp (u : ℤ) hu0).image _).union
        ((hsol_fin p hp (-(u : ℤ)) (neg_ne_zero.mpr hu0)).image _)
    let M : ℕ := max N (hX_fin.toFinset.sup Int.natAbs)
    obtain ⟨n₀, hn₀_mem, hn₀_gt⟩ := (hT p₀.1 p₀.2).2.exists_gt M
    have hn₀1 : 1 ≤ n₀ := (hT p₀.1 p₀.2).1 hn₀_mem
    let M₀ : ℕ := p₀.1.1 * n₀ ^ p₀.1.2
    have hM₀ : (M₀ : ℤ) = (p₀.1.1 : ℤ) * (n₀ : ℤ) ^ p₀.1.2 := by
      push_cast [M₀]
      rfl
    have hNM : N ≤ M₀ := by
      have hN_lt : N < n₀ := lt_of_le_of_lt (le_max_left _ _) hn₀_gt
      have hn_le : n₀ ≤ M₀ := le_mul_pow_self hi₀ (by change 2 ≤ p₀.1.2 at hj₀; omega)
      omega
    have hisol : ∀ p ∈ s, ∀ u ∈ Finset.Ico 1 N,
        lacunaryDigit (T p.1) (a p.1) p.1.1 p.1.2 (M₀ - u) = 0 ∧
          lacunaryDigit (T p.1) (a p.1) p.1.1 p.1.2 (M₀ + u) = 0 := by
      intro p hp u hu
      have hu_ltN : u < N := (Finset.mem_Ico.mp hu).2
      have hu_ltM₀ : u ≤ M₀ := (hu_ltN.le).trans hNM
      refine ⟨lacunaryDigit_eq_zero_of_forall_ne fun k _ hEq ↦ ?_,
          lacunaryDigit_eq_zero_of_forall_ne fun k _ hEq ↦ ?_⟩
      · have hz_mem : ((n₀ : ℤ), (k : ℤ)) ∈ {z : ℤ × ℤ |
            (p₀.1.1 : ℤ) * z.1 ^ p₀.1.2 - (p.1.1 : ℤ) * z.2 ^ p.1.2 = (u : ℤ)} := by
          change (p₀.1.1 : ℤ) * (n₀ : ℤ) ^ p₀.1.2 - (p.1.1 : ℤ) * (k : ℤ) ^ p.1.2 = (u : ℤ)
          zify [hu_ltM₀] at hEq ⊢
          change (p.1.1 : ℤ) * (k : ℤ) ^ p.1.2 = (M₀ : ℤ) - (u : ℤ) at hEq
          linarith [hM₀]
        have hx_mem : (n₀ : ℤ) ∈ X :=
          Set.mem_biUnion hp (Set.mem_biUnion hu (Or.inl ⟨((n₀ : ℤ), (k : ℤ)), hz_mem, rfl⟩))
        have hle : n₀ ≤ hX_fin.toFinset.sup Int.natAbs := by
          simpa using Finset.le_sup (f := Int.natAbs) (hX_fin.mem_toFinset.mpr hx_mem)
        exact absurd (hle.trans (le_max_right _ _)) hn₀_gt.not_ge
      · have hz_mem : ((n₀ : ℤ), (k : ℤ)) ∈ {z : ℤ × ℤ |
            (p₀.1.1 : ℤ) * z.1 ^ p₀.1.2 - (p.1.1 : ℤ) * z.2 ^ p.1.2 = -(u : ℤ)} := by
          change (p₀.1.1 : ℤ) * (n₀ : ℤ) ^ p₀.1.2 - (p.1.1 : ℤ) * (k : ℤ) ^ p.1.2 = -(u : ℤ)
          zify at hEq ⊢
          change (p.1.1 : ℤ) * (k : ℤ) ^ p.1.2 = (M₀ : ℤ) + (u : ℤ) at hEq
          linarith [hM₀]
        have hx_mem : (n₀ : ℤ) ∈ X :=
          Set.mem_biUnion hp (Set.mem_biUnion hu (Or.inr ⟨((n₀ : ℤ), (k : ℤ)), hz_mem, rfl⟩))
        have hle : n₀ ≤ hX_fin.toFinset.sup Int.natAbs := by
          simpa using Finset.le_sup (f := Int.natAbs) (hX_fin.mem_toFinset.mpr hx_mem)
        exact absurd (hle.trans (le_max_right _ _)) hn₀_gt.not_ge
    have hvanish := vanishing_coeff_sum_at_isolated_exp s b hb
      (fun p ↦ T p.1) (fun p ↦ a p.1) C (fun p ↦ p.1)
      (fun p _ ↦ (hA p.2).1) (fun p _ ↦ Nat.le_trans (by norm_num) (hA p.2).2) (fun p _ ↦ hC p)
      c₀ c hrel hN1 hNM hN_large hisol
    have hother : ∀ p ∈ s, p ≠ p₀ →
        c p * lacunaryDigit (T p.1) (a p.1) p.1.1 p.1.2 M₀ = 0 := by
      intro p _ hp_ne
      have hne_val : p.1 ≠ p₀.1 := fun hEq ↦ hp_ne (Subtype.ext hEq)
      have hzero : ∀ k ∈ T p.1, p.1.1 * k ^ p.1.2 ≠ M₀ := fun k hk hEq ↦
        h_i p.1 p.2 p₀.1 p₀.2 hne_val k n₀ ((hT p.1 p.2).1 hk) hn₀1 hEq
      rw [lacunaryDigit_eq_zero_of_forall_ne hzero, mul_zero]
    have hsingle : c p₀ * lacunaryDigit (T p₀.1) (a p₀.1) p₀.1.1 p₀.1.2 M₀ = 0 := by
      rw [← Finset.sum_eq_single p₀ (fun p hp hne ↦ hother p hp hne)
        (fun hp ↦ False.elim (hp hp₀))]
      exact hvanish
    rw [lacunaryDigit_mul_pow hi₀ (by omega : 1 ≤ p₀.1.2) hn₀_mem] at hsingle
    exact (mul_eq_zero.mp hsingle).resolve_right (ha_ne p₀.1 p₀.2 n₀ hn₀_mem)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_iff`. -/
theorem linearIndepOn_lacunaryBaseSeries_iff {b : ℕ} (hb : 2 ≤ b)
    {A : Set (ℕ × ℕ)} (hA : A ⊆ Set.Ici 1 ×ˢ Set.Ici 2) :
    (∀ (T : ℕ × ℕ → Set ℕ) (a : ℕ × ℕ → ℕ → ℤ),
      (∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite) →
      (∀ p ∈ A, ∀ n ∈ T p, a p n ≠ 0) →
      (∀ p ∈ A, ∃ C : ℕ, ∀ n ∈ T p, |a p n| ≤ (C : ℤ)) →
      LinearIndepOn ℚ id
        (insert (1 : ℝ)
          (Set.range fun p : A ↦ lacunaryBaseSeries b (T p.1) (a p.1) p.1.1 p.1.2))) ↔
    ((∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
        p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2) ∧
      {p ∈ A | p.2 = 2}.Subsingleton) := by
  constructor
  · intro Hon
    have h_i := not_linearIndepOn_of_eq_mul_pow hb hA Hon
    exact ⟨h_i, not_linearIndepOn_of_two_sq hb hA h_i Hon⟩
  · intro hcond T a hT ha_ne ha_bdd
    exact linearIndepOn_insert_one_of_linearIndependent _
      ((linearIndependent_lacunaryBaseSeries_iff hb hA).mpr hcond T a hT ha_ne ha_bdd)

/-- **Arbitrary-subseries extension of Kumar's theorem for $k \ge 3$**: for integers `k ≥ 3`,
`b ≥ 2`, strictly increasing positive integers `a 0 < ... < a (m - 1)` with `(a r₁ / a r₂)^{1/k}`
irrational whenever `r₁ ≠ r₂`, and arbitrary infinite subsets `T r ⊆ Set.Ici 1`, the numbers
`1, ∑_{n ∈ T r} b^{-a r * n^k}` are linearly independent over `ℚ`. -/
theorem linearIndependent_one_lacunaryBaseSeries_const_pow_of_irrational {k b m : ℕ}
    (hk : 3 ≤ k) (hb : 2 ≤ b) {a : Fin m → ℕ} (ha_mono : StrictMono a)
    (ha_pos : ∀ r, 1 ≤ a r)
    (hirr : ∀ r₁ r₂, r₁ ≠ r₂ → Irrational (((a r₁ : ℝ) / (a r₂ : ℝ)) ^ (k : ℝ)⁻¹))
    (T : Fin m → Set ℕ) (hT_sub : ∀ r, T r ⊆ Set.Ici 1) (hT_inf : ∀ r, (T r).Infinite) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun r : Fin m ↦ lacunaryBaseSeries b (T r) (fun _ ↦ 1) (a r) k) := by
  classical
  let A : Set (ℕ × ℕ) := Set.range fun r : Fin m ↦ (a r, k)
  have hA : A ⊆ Set.Ici 1 ×ˢ Set.Ici 2 := by
    rintro _ ⟨r, rfl⟩
    exact ⟨ha_pos r, show (2 : ℕ) ≤ k from by omega⟩
  have h_i : ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2 := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne u v hu hv hEq
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (by rw [h])
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha₂_pos : (0 : ℝ) < (a r₂ : ℝ) := by exact_mod_cast ha_pos r₂
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hpow_real : ((a r₁ : ℝ) / (a r₂ : ℝ)) = ((v : ℝ) / (u : ℝ)) ^ k := by
      have hEqR : (a r₁ : ℝ) * (u : ℝ) ^ k = (a r₂ : ℝ) * (v : ℝ) ^ k := by exact_mod_cast hEq
      rw [div_pow]
      field_simp [ha₂_pos.ne', hu_pos.ne']
      exact hEqR
    have hroot : (((a r₁ : ℝ) / (a r₂ : ℝ)) ^ (k : ℝ)⁻¹) = (v : ℝ) / (u : ℝ) := by
      rw [hpow_real, ← Real.rpow_natCast ((v : ℝ) / (u : ℝ)) k,
        ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hk_ne, Real.rpow_one]
    have hneq := (hirr r₁ r₂ hr_ne).ne_rational v u
    exact hneq (by simpa using hroot)
  have h_ii : {p ∈ A | p.2 = 2}.Subsingleton := by
    rintro _ ⟨⟨r, rfl⟩, hk2⟩
    change k = 2 at hk2
    omega
  let T' : ℕ × ℕ → Set ℕ := fun p ↦ if h : ∃ r : Fin m, (a r, k) = p then T h.choose else Set.Ici 1
  have hT'_val : ∀ r : Fin m, T' (a r, k) = T r := by
    intro r
    dsimp [T']
    split_ifs with h
    · exact congrArg T (ha_mono.injective (congrArg Prod.fst h.choose_spec))
    · exact False.elim (h ⟨r, rfl⟩)
  have hT'_ok : ∀ p ∈ A, T' p ⊆ Set.Ici 1 ∧ (T' p).Infinite := by
    rintro _ ⟨r, rfl⟩
    rw [hT'_val r]
    exact ⟨hT_sub r, hT_inf r⟩
  have hli := (linearIndependent_lacunaryBaseSeries_iff hb hA).mpr ⟨h_i, h_ii⟩
    T' (fun _ _ ↦ 1) hT'_ok (fun _ _ _ _ ↦ one_ne_zero)
    (fun _ _ ↦ ⟨1, fun _ _ ↦ by norm_num⟩)
  let f : Fin m → A := fun r ↦ ⟨(a r, k), ⟨r, rfl⟩⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦
    ha_mono.injective (congrArg (fun p : A ↦ p.1.1) h)
  have hcomp :
      (Option.elim · (1 : ℝ) fun p : A ↦ lacunaryBaseSeries b (T' p.1) (fun _ ↦ 1) p.1.1 p.1.2) ∘
          Option.map f =
        (Option.elim · (1 : ℝ) fun r : Fin m ↦
          lacunaryBaseSeries b (T r) (fun _ ↦ 1) (a r) k) := by
    ext x
    cases x with
    | none => rfl
    | some r => simp [f, hT'_val r]
  rw [← hcomp]
  exact hli.comp _ (Option.map_injective hf_inj)

/-- Set-level `LinearIndepOn ℚ id` version of
`Papers.arxiv_2205_15601.linearIndependent_one_lacunaryBaseSeries_const_pow_of_irrational`. -/
theorem linearIndepOn_one_lacunaryBaseSeries_const_pow_of_irrational {k b m : ℕ}
    (hk : 3 ≤ k) (hb : 2 ≤ b) {a : Fin m → ℕ} (ha_mono : StrictMono a)
    (ha_pos : ∀ r, 1 ≤ a r)
    (hirr : ∀ r₁ r₂, r₁ ≠ r₂ → Irrational (((a r₁ : ℝ) / (a r₂ : ℝ)) ^ (k : ℝ)⁻¹))
    (T : Fin m → Set ℕ) (hT_sub : ∀ r, T r ⊆ Set.Ici 1) (hT_inf : ∀ r, (T r).Infinite) :
    LinearIndepOn ℚ id
      (insert (1 : ℝ)
        (Set.range fun r : Fin m ↦ lacunaryBaseSeries b (T r) (fun _ ↦ 1) (a r) k)) :=
  linearIndepOn_insert_one_of_linearIndependent _
    (linearIndependent_one_lacunaryBaseSeries_const_pow_of_irrational hk hb ha_mono ha_pos hirr
      T hT_sub hT_inf)

/-- Non-degenerate intended-domain witness for
`Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_iff` at base `b = 2`,
`A = {(1, 3), (2, 3)}`, `T _ = Set.Ici 1`, and constant coefficient `a _ _ = 1`. -/
theorem linearIndependent_lacunaryBaseSeries_iff_witness :
    let A : Set (ℕ × ℕ) := {(1, 3), (2, 3)}
    let T : ℕ × ℕ → Set ℕ := fun _ ↦ Set.Ici 1
    let a : ℕ × ℕ → ℕ → ℤ := fun _ _ ↦ 1
    A.Nontrivial ∧
    A ⊆ Set.Ici 1 ×ˢ Set.Ici 2 ∧
    (∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2) ∧
    {p ∈ A | p.2 = 2}.Subsingleton ∧
    (∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite) ∧
    (∀ p ∈ A, ∀ n ∈ T p, a p n ≠ 0) ∧
    (∀ p ∈ A, ∃ C : ℕ, ∀ n ∈ T p, |a p n| ≤ (C : ℤ)) ∧
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) fun p : A ↦ lacunaryBaseSeries 2 (T p.1) (a p.1) p.1.1 p.1.2) := by
  intro A T a
  have hA_nontriv : A.Nontrivial := ⟨(1, 3), by simp [A], (2, 3), by simp [A], by decide⟩
  have hA : A ⊆ Set.Ici 1 ×ˢ Set.Ici 2 := by
    intro p hp
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have h_i : ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      p₁.1 * u ^ p₁.2 ≠ p₂.1 * v ^ p₂.2 := by
    intro p₁ hp₁ p₂ hp₂ hp_ne u v hu hv hEq
    have hval2 := congrArg (fun n : ℕ ↦ n.factorization 2) hEq
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
    have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · exact hp_ne rfl
    · simp only [one_mul, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hv3, Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_self Nat.prime_two] at hval2
      omega
    · simp only [one_mul, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hu3, Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_self Nat.prime_two] at hval2
      omega
    · exact hp_ne rfl
  have h_ii : {p ∈ A | p.2 = 2}.Subsingleton := by
    intro p₁ hp₁
    have hp₁A := hp₁.1
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁A
    have hp₁2 := hp₁.2
    rcases hp₁A with rfl | rfl <;> norm_num at hp₁2
  have hT : ∀ p ∈ A, T p ⊆ Set.Ici 1 ∧ (T p).Infinite := fun _ _ ↦
    ⟨Set.Subset.rfl, Set.Ici_infinite 1⟩
  have ha_ne : ∀ p ∈ A, ∀ n ∈ T p, a p n ≠ 0 := fun _ _ _ _ ↦ one_ne_zero
  have ha_bdd : ∀ p ∈ A, ∃ C : ℕ, ∀ n ∈ T p, |a p n| ≤ (C : ℤ) := fun _ _ ↦
    ⟨1, fun _ _ ↦ by norm_num [a]⟩
  exact ⟨hA_nontriv, hA, h_i, h_ii, hT, ha_ne, ha_bdd,
    (linearIndependent_lacunaryBaseSeries_iff (by norm_num : 2 ≤ 2) hA).mpr ⟨h_i, h_ii⟩
      T a hT ha_ne ha_bdd⟩

end Papers.arxiv_2205_15601

end
