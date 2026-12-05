/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "The
   g-Drazin invertibility in a Banach algebra", arXiv:2203.07568,
   https://arxiv.org/abs/2203.07568. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07568.Matrix2

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Generalized Drazin Invertibility of Anti-Triangular Matrices over a Banach Algebra

Formalization of the first half of Section 2 (`Lemma 2.1`, `Theorem 2.2`, and
`Corollaries 2.3--2.5`) of Huanyin Chen and Marjan Sheibani, *"The g-Drazin invertibility in a
Banach algebra"* (`arXiv:2203.07568`).

## Main declarations

* `Papers.arxiv_2203_07568.lemma_2_1`: Lemma 2.1 (orthogonal-product series formula for
  $(a + b)^d$ when $a b = 0$).
* `Papers.arxiv_2203_07568.theorem_2_2`: Theorem 2.2 (equivalence of g-Drazin invertibility for
  $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$,
  $\begin{pmatrix} b^{\pi} a & 1 \\ b^{\pi} b & 0 \end{pmatrix}$, and
  $\begin{pmatrix} a b^{\pi} & 1 \\ b b^{\pi} & 0 \end{pmatrix}$ when $a, b, b^{\pi} a \in
  \mathcal{A}^d$ and $b^{\pi} a b^d = 0$).
* `Papers.arxiv_2203_07568.corollary_2_3`, `corollary_2_4`, `corollary_2_5`: Corollaries 2.3--2.5.
-/

@[expose] public section

namespace Papers.arxiv_2203_07568

open Filter Topology

section Section2

variable {A : Type*} [NormedRing A] [CompleteSpace A]

private lemma tendsto_const_rpow_inv_nat_s2 {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    ((Real.continuous_const_rpow ha.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat

private def sqExpandStep : ℕ → Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ)
  | 0 => ({(0, 0)}, 0)
  | n + 1 =>
    let prev := sqExpandStep n
    (prev.1.map (fun p ↦ (p.1 + 1, p.2)) + prev.2, prev.1.map (fun p ↦ (p.1, p.2 + 1)))

@[simp] private lemma sqExpandStep_zero : sqExpandStep 0 = ({(0, 0)}, 0) := rfl

@[simp] private lemma sqExpandStep_succ (n : ℕ) :
    sqExpandStep (n + 1) =
      ((sqExpandStep n).1.map (fun p ↦ (p.1 + 1, p.2)) + (sqExpandStep n).2,
       (sqExpandStep n).1.map (fun p ↦ (p.1, p.2 + 1))) := rfl

omit [CompleteSpace A] in
/-- If $M_0^2 = C_u M_0 + C_v$ where $C_u, C_v$ commute with each other and are quasinilpotent in a
normed ring, then $M_0$ is quasinilpotent. -/
private lemma isQuasinilpotent_of_sq_eq_comm_add {R : Type*} [NormedRing R]
    {M₀ Cu Cv : R} (hsq : M₀ ^ 2 = Cu * M₀ + Cv) (hCuCv : Commute Cu Cv)
    (hCu : IsQuasinilpotent Cu) (hCv : IsQuasinilpotent Cv) :
    IsQuasinilpotent M₀ := by
  have hcard : ∀ n : ℕ, (sqExpandStep n).1.card + (sqExpandStep n).2.card ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      simp only [sqExpandStep_succ, Multiset.card_add, Multiset.card_map]
      calc (sqExpandStep m).1.card + (sqExpandStep m).2.card + (sqExpandStep m).1.card
          ≤ 2 * ((sqExpandStep m).1.card + (sqExpandStep m).2.card) := by omega
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  have hdeg : ∀ n : ℕ,
      (∀ p ∈ (sqExpandStep n).1, p.1 + 2 * p.2 = n) ∧
      (∀ p ∈ (sqExpandStep n).2, p.1 + 2 * p.2 = n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [sqExpandStep_succ, Multiset.mem_add, Multiset.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩ | hp2
        · have := ih.1 q hq; omega
        · exact ih.2 p hp2
      · intro p hp
        simp only [sqExpandStep_succ, Multiset.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        have := ih.1 q hq; omega
  have hexpand : ∀ n : ℕ,
      M₀ ^ (n + 1) =
        ((sqExpandStep n).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum * M₀ +
        ((sqExpandStep n).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum := by
    intro n
    have hmul_sum : ∀ (c : R) (s : Multiset R), c * s.sum = (s.map (c * ·)).sum := by
      intro c s; induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s ih => simp [mul_add, ih]
    induction n with
    | zero => simp
    | succ m ih =>
      have hcomm1 : Commute Cu (((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum) :=
        Commute.multiset_sum_right _ _ fun _ hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩
          exact (Commute.refl Cu).pow_right p.1 |>.mul_right (hCuCv.pow_right p.2)
      have hcomm2 : Commute Cv (((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum) :=
        Commute.multiset_sum_right _ _ fun _ hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩
          exact (hCuCv.symm.pow_right p.1).mul_right ((Commute.refl Cv).pow_right p.2)
      calc M₀ ^ (m + 2) = M₀ ^ (m + 1) * M₀ := by rw [pow_succ]
        _ = (((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum * M₀ +
              ((sqExpandStep m).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum) * M₀ := by rw [ih]
        _ = ((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum * (Cu * M₀ + Cv) +
              ((sqExpandStep m).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum * M₀ := by
              rw [add_mul, mul_assoc, ← _root_.sq, hsq]
        _ = (Cu * ((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum +
              ((sqExpandStep m).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum) * M₀ +
              Cv * ((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum := by
              rw [mul_add, hcomm1.eq, hcomm2.eq]; noncomm_ring
        _ = ((sqExpandStep (m + 1)).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum * M₀ +
              ((sqExpandStep (m + 1)).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum := by
              simp only [sqExpandStep_succ, Multiset.map_add, Multiset.sum_add]
              congr 1
              · congr 1
                rw [hmul_sum]
                simp only [Multiset.map_map, Function.comp_def, pow_succ', mul_assoc]
              · rw [hmul_sum]
                simp only [Multiset.map_map, Function.comp_def]
                refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ ↦ ?_)
                rw [← mul_assoc, (hCuCv.symm.pow_right p.1).eq, mul_assoc, ← pow_succ']
  refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hCu.tendsto_norm_pow_rpow δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hCv.tendsto_norm_pow_rpow (δ ^ 2) (by positivity)
  let M : ℕ := max N₁ N₂ + 1
  let C1 : ℝ := Finset.sup' (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun k ↦ ‖Cu ^ k‖ / δ ^ k) + 1
  let C2 : ℝ := Finset.sup' (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun k ↦ ‖Cv ^ k‖ / (δ ^ 2) ^ k) + 1
  have hC1_ge1 : 1 ≤ C1 := by
    have h0 : 0 ≤ Finset.sup' (Finset.range (M + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ (fun j ↦ ‖Cu ^ j‖ / δ ^ j) :=
      le_trans (by positivity) (Finset.le_sup' (fun j ↦ ‖Cu ^ j‖ / δ ^ j)
        (Finset.mem_range.mpr (Nat.succ_pos M)))
    linarith
  have hC2_ge1 : 1 ≤ C2 := by
    have h0 : 0 ≤ Finset.sup' (Finset.range (M + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ (fun j ↦ ‖Cv ^ j‖ / (δ ^ 2) ^ j) :=
      le_trans (by positivity) (Finset.le_sup' (fun j ↦ ‖Cv ^ j‖ / (δ ^ 2) ^ j)
        (Finset.mem_range.mpr (Nat.succ_pos M)))
    linarith
  have hCu_bound : ∀ k : ℕ, ‖Cu ^ k‖ ≤ C1 * δ ^ k := by
    intro k
    by_cases hk : k ≤ M
    · have hmem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hle := Finset.le_sup' (fun j ↦ ‖Cu ^ j‖ / δ ^ j) hmem
      have hdiv : ‖Cu ^ k‖ / δ ^ k ≤ C1 := by linarith
      exact (div_le_iff₀ (by positivity)).mp hdiv
    · push Not at hk
      have hdist := hN₁ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have hpow : ‖Cu ^ k‖ ≤ δ ^ k := by
        have hr := Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg k)
        rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one, Real.rpow_natCast] at hr
      calc ‖Cu ^ k‖ ≤ 1 * δ ^ k := by simpa using hpow
        _ ≤ C1 * δ ^ k := mul_le_mul_of_nonneg_right hC1_ge1 (by positivity)
  have hCv_bound : ∀ k : ℕ, ‖Cv ^ k‖ ≤ C2 * (δ ^ 2) ^ k := by
    intro k
    by_cases hk : k ≤ M
    · have hmem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hle := Finset.le_sup' (fun j ↦ ‖Cv ^ j‖ / (δ ^ 2) ^ j) hmem
      have hdiv : ‖Cv ^ k‖ / (δ ^ 2) ^ k ≤ C2 := by linarith
      exact (div_le_iff₀ (by positivity)).mp hdiv
    · push Not at hk
      have hdist := hN₂ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have hpow : ‖Cv ^ k‖ ≤ (δ ^ 2) ^ k := by
        have hr := Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg k)
        rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one, Real.rpow_natCast] at hr
      calc ‖Cv ^ k‖ ≤ 1 * (δ ^ 2) ^ k := by simpa using hpow
        _ ≤ C2 * (δ ^ 2) ^ k := mul_le_mul_of_nonneg_right hC2_ge1 (by positivity)
  let K : ℝ := C1 * C2 * (‖M₀‖ + 1)
  have hK_pos : 0 < K := by positivity
  let K' : ℝ := K / (2 * δ) + 1
  have hK'_ge1 : 1 ≤ K' := by dsimp [K']; linarith [show 0 < K / (2 * δ) by positivity]
  have hK'_pos : 0 < K' := by linarith
  obtain ⟨N₃, hN₃⟩ :=
    Metric.tendsto_atTop.mp (tendsto_const_rpow_inv_nat_s2 hK'_pos) 1 (by norm_num)
  refine ⟨max N₃ 1, fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hmultiset_norm_sum : ∀ s : Multiset R, ‖s.sum‖ ≤ (s.map norm).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.sum_cons, Multiset.map_cons]
      exact (norm_add_le _ _).trans (by gcongr)
  have hterm : ∀ p : ℕ × ℕ, ‖Cu ^ p.1 * Cv ^ p.2‖ ≤ C1 * C2 * δ ^ (p.1 + 2 * p.2) := by
    intro p
    calc ‖Cu ^ p.1 * Cv ^ p.2‖ ≤ ‖Cu ^ p.1‖ * ‖Cv ^ p.2‖ := norm_mul_le _ _
      _ ≤ (C1 * δ ^ p.1) * (C2 * (δ ^ 2) ^ p.2) :=
          mul_le_mul (hCu_bound p.1) (hCv_bound p.2) (norm_nonneg _) (by positivity)
      _ = C1 * C2 * (δ ^ p.1 * δ ^ (2 * p.2)) := by rw [← pow_mul]; ring
      _ = C1 * C2 * δ ^ (p.1 + 2 * p.2) := by rw [← pow_add]
  have hsum1 : ‖((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum‖ ≤
      ((sqExpandStep m).1.card : ℝ) * (C1 * C2 * δ ^ m) := by
    refine (hmultiset_norm_sum _).trans ?_
    have hle : ∀ x ∈ ((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2),
        ‖x‖ ≤ C1 * C2 * δ ^ m := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [← (hdeg m).1 p hp]; exact hterm p
    have hcard_le := Multiset.sum_le_card_nsmul
      (((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).map norm)
      (C1 * C2 * δ ^ m) fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hle x hx
    simpa only [Multiset.card_map, nsmul_eq_mul] using hcard_le
  have hsum2 : ‖((sqExpandStep m).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum‖ ≤
      ((sqExpandStep m).2.card : ℝ) * (C1 * C2 * δ ^ m) := by
    refine (hmultiset_norm_sum _).trans ?_
    have hle : ∀ x ∈ ((sqExpandStep m).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2),
        ‖x‖ ≤ C1 * C2 * δ ^ m := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hδ_le1 : δ ≤ 1 := by dsimp [δ]; exact (min_le_right _ _).trans (by norm_num)
      calc ‖Cu ^ p.1 * Cv ^ p.2‖ ≤ C1 * C2 * δ ^ (p.1 + 2 * p.2) := hterm p
        _ = C1 * C2 * δ ^ (m + 1) := by rw [(hdeg m).2 p hp]
        _ ≤ C1 * C2 * δ ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hδ_le1 (by omega)) (by positivity)
    have hcard_le := Multiset.sum_le_card_nsmul
      (((sqExpandStep m).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).map norm)
      (C1 * C2 * δ ^ m) fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hle x hx
    simpa only [Multiset.card_map, nsmul_eq_mul] using hcard_le
  have hnorm_pow : ‖M₀ ^ (m + 1)‖ ≤ K' * (2 * δ) ^ (m + 1) := by
    have hcard_r : ((sqExpandStep m).1.card : ℝ) + ((sqExpandStep m).2.card : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast hcard m
    calc ‖M₀ ^ (m + 1)‖
        ≤ ‖((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum‖ * ‖M₀‖ +
            ‖((sqExpandStep m).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum‖ := by
          rw [hexpand m]
          have hmul := norm_mul_le ((sqExpandStep m).1.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum M₀
          exact (norm_add_le _ _).trans (by gcongr)
      _ ≤ ((sqExpandStep m).1.card : ℝ) * (C1 * C2 * δ ^ m) * (‖M₀‖ + 1) +
            ((sqExpandStep m).2.card : ℝ) * (C1 * C2 * δ ^ m) * (‖M₀‖ + 1) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hsum1 (by linarith) (norm_nonneg _) (by positivity)
          · calc ‖((sqExpandStep m).2.map fun p ↦ Cu ^ p.1 * Cv ^ p.2).sum‖
                ≤ ((sqExpandStep m).2.card : ℝ) * (C1 * C2 * δ ^ m) * 1 := by simp [hsum2]
              _ ≤ ((sqExpandStep m).2.card : ℝ) * (C1 * C2 * δ ^ m) * (‖M₀‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith [norm_nonneg M₀]) (by positivity)
      _ = (((sqExpandStep m).1.card : ℝ) + ((sqExpandStep m).2.card : ℝ)) * (K * δ ^ m) := by
          dsimp [K]; ring
      _ ≤ (2 : ℝ) ^ m * (K * δ ^ m) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = (K / (2 * δ)) * (2 * δ) ^ (m + 1) := by
          rw [pow_succ, mul_pow]; field_simp [show (2 * δ) ≠ 0 by positivity]
      _ ≤ K' * (2 * δ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [K']; linarith) (by positivity)
  have hK'_lt : K' ^ ((m + 1 : ℕ) : ℝ)⁻¹ < 2 := by
    have hdist := hN₃ (m + 1) ((le_max_left N₃ 1).trans hn)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc ‖M₀ ^ (m + 1)‖ ^ ((m + 1 : ℕ) : ℝ)⁻¹
      ≤ (K' * (2 * δ) ^ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ := by gcongr
    _ = K' ^ ((m + 1 : ℕ) : ℝ)⁻¹ * (2 * δ) := by
        rw [Real.mul_rpow hK'_pos.le (by positivity), ← Real.rpow_natCast (2 * δ),
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one]
    _ < 2 * (2 * δ) := mul_lt_mul_of_pos_right hK'_lt (by positivity)
    _ ≤ ε := by
        have hδ_le : δ ≤ ε / 4 := min_le_left _ _
        linarith

/-- **Lemma 2.1** (Chen--Sheibani, `arXiv:2203.07568`):
Let $a, b \in \mathcal{A}^d$. If $a b = 0$, then $a + b \in \mathcal{A}^d$ and
$$(a + b)^d = \sum_{i=0}^{\infty} b^i b^{\pi} (a^d)^{i+1} +
  \sum_{i=0}^{\infty} (b^d)^{i+1} a^i a^{\pi}.$$ -/
theorem lemma_2_1 {a b : A} (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hab : a * b = 0) :
    IsGDrazinInvertible (a + b) ∧
      gDrazinInverse (a + b) =
        (∑' i : ℕ, b ^ i * gDrazinSpectralIdempotent b * gDrazinInverse a ^ (i + 1)) +
        (∑' i : ℕ, gDrazinInverse b ^ (i + 1) * a ^ i * gDrazinSpectralIdempotent a) :=
  ⟨ha.add_of_mul_eq_zero hb hab, gDrazinInverse_add_of_mul_eq_zero ha hb hab⟩

/-- Strengthened form of **Theorem 2.2** (Chen--Sheibani, `arXiv:2203.07568`):
The equivalence of Theorem 2.2 holds solely under $b \in \mathcal{A}^d$ and $b^{\pi} a b^d = 0$
(without requiring $a, b^{\pi} a \in \mathcal{A}^d$, as implicitly used in the paper's proof of
Theorem 3.1). -/
theorem isGDrazinInvertible_antiTriangular_iff_spectral {a b : A}
    (hb : IsGDrazinInvertible b)
    (hbpabd : gDrazinSpectralIdempotent b * a * gDrazinInverse b = 0) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    (IsGDrazinInvertible (antiTriangularMatrix a b) ↔
      IsGDrazinInvertible
        (antiTriangularMatrix (gDrazinSpectralIdempotent b * a)
          (gDrazinSpectralIdempotent b * b))) ∧
    (IsGDrazinInvertible
        (antiTriangularMatrix (gDrazinSpectralIdempotent b * a)
          (gDrazinSpectralIdempotent b * b)) ↔
      IsGDrazinInvertible
        (antiTriangularMatrix (a * gDrazinSpectralIdempotent b)
          (b * gDrazinSpectralIdempotent b))) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let bd := gDrazinInverse b
  let bp := gDrazinSpectralIdempotent b
  have hbd := hb.isGDrazinInverseOf_gDrazinInverse
  have hbp_idem : IsIdempotentElem bp := isIdempotentElem_gDrazinSpectralIdempotent b
  have hbp_comm : Commute b bp := commute_gDrazinSpectralIdempotent b
  have hbp_bbd : bp * (b * bd) = 0 := by
    dsimp [bp, bd]
    calc gDrazinSpectralIdempotent b * (b * gDrazinInverse b)
        = (gDrazinSpectralIdempotent b * b) * gDrazinInverse b := by rw [← mul_assoc]
      _ = (b * gDrazinSpectralIdempotent b) * gDrazinInverse b := by
          rw [← (commute_gDrazinSpectralIdempotent b).eq]
      _ = b * (gDrazinSpectralIdempotent b * gDrazinInverse b) := by rw [mul_assoc]
      _ = 0 := by rw [gDrazinSpectralIdempotent_mul_gDrazinInverse, mul_zero]
  have hbbd_idem : IsIdempotentElem (b * bd) := isIdempotentElem_mul_of_mul_self hbd.2.1
  let M := antiTriangularMatrix a b
  let N := antiTriangularMatrix (bp * a) (bp * b)
  let N' := antiTriangularMatrix (a * bp) (b * bp)
  let p := mat2 bp 0 0 bp
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; dsimp [p]; rw [mat2_mul]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [hbp_idem.eq]
  have h1mp : (1 : Matrix (Fin 2) (Fin 2) A) - p = mat2 (b * bd) 0 0 (b * bd) := by
    dsimp [p, bp, bd]; rw [mat2_one, mat2_sub, gDrazinSpectralIdempotent_def]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hpM1mp : p * M * (1 - p) = 0 := by
    have hbd_comm : Commute b bd := commute_gDrazinInverse b
    rw [h1mp]; dsimp [p, M]; rw [antiTriangularMatrix_def]
    rw [mat2_mul, mat2_mul, mat2_zero]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
      hbp_bbd]
    · calc bp * a * (b * bd) = (bp * a * bd) * b := by simp only [mul_assoc]; rw [hbd_comm.eq]
        _ = 0 := by rw [hbpabd, zero_mul]
    · calc bp * b * (b * bd) = (bp * (b * bd)) * b := by simp only [mul_assoc]; rw [hbd_comm.eq]
        _ = 0 := by rw [hbp_bbd, zero_mul]
  let α := (1 - p) * M * (1 - p)
  have hα_eq : α = mat2 (b * bd * a * (b * bd)) (b * bd) (b ^ 2 * bd) 0 := by
    have hbd_comm : Commute b bd := commute_gDrazinInverse b
    have hbd_mul_self : bd * b * bd = bd := gDrazinInverse_mul_self b
    dsimp [α, M]; rw [antiTriangularMatrix_def]; rw [h1mp, mat2_mul, mat2_mul]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one]
    · exact hbbd_idem.eq
    · calc (b * bd) * b * (b * bd) = b * ((bd * b) * (b * bd)) := by simp only [mul_assoc]
        _ = b * ((b * bd) * (b * bd)) := by rw [← hbd_comm.eq]
        _ = b * (b * bd) := by rw [hbbd_idem.eq]
        _ = b ^ 2 * bd := by rw [← mul_assoc, ← _root_.sq]
  let α_inv := mat2 0 bd (b * bd) (-(b * bd * a * (b * bd) * bd))
  have hα_inv : IsGDrazinInvertible α := by
    have hbd_comm : Commute b bd := commute_gDrazinInverse b
    have hbd_mul_self : bd * b * bd = bd := gDrazinInverse_mul_self b
    have hbd_bbd : bd * (b * bd) = bd := by rw [← mul_assoc]; exact hbd_mul_self
    have hbbd_bd : (b * bd) * bd = bd := by
      calc (b * bd) * bd = (bd * b) * bd := by rw [hbd_comm.eq]
        _ = bd := hbd_mul_self
    have hy_bd : (b ^ 2 * bd) * bd = b * bd := by
      calc (b ^ 2 * bd) * bd = b * ((b * bd) * bd) := by rw [_root_.sq]; simp only [mul_assoc]
        _ = b * bd := by rw [hbbd_bd]
    have hbd_y : bd * (b ^ 2 * bd) = b * bd := by
      calc bd * (b ^ 2 * bd) = (bd * b) * (b * bd) := by rw [_root_.sq]; simp only [mul_assoc]
        _ = (b * bd) * (b * bd) := by rw [← hbd_comm.eq]
        _ = b * bd := hbbd_idem.eq
    have hα_αinv : α * α_inv = mat2 (b * bd) 0 0 (b * bd) := by
      rw [hα_eq]; dsimp [α_inv]; rw [mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_
      · simp only [mul_zero, zero_add, hbbd_idem.eq]
      · rw [mul_neg]
        have h1' : b * bd * (b * bd * a * (b * bd) * bd) = b * bd * a * (b * bd) * bd := by
          calc b * bd * (b * bd * a * (b * bd) * bd)
              = (b * bd * (b * bd)) * (a * (b * bd) * bd) := by simp only [mul_assoc]
            _ = b * bd * a * (b * bd) * bd := by rw [hbbd_idem.eq]; simp only [mul_assoc]
        rw [h1', add_neg_cancel]
      · simp only [mul_zero, zero_mul, add_zero]
      · simp only [zero_mul, add_zero, hy_bd]
    have hαinv_α : α_inv * α = mat2 (b * bd) 0 0 (b * bd) := by
      rw [hα_eq]; dsimp [α_inv]; rw [mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_
      · simp only [zero_mul, zero_add, hbd_y]
      · simp only [zero_mul, mul_zero, add_zero]
      · rw [neg_mul]
        have h1' : b * bd * (b * bd * a * (b * bd)) = b * bd * a * (b * bd) := by
          calc b * bd * (b * bd * a * (b * bd))
              = (b * bd * (b * bd)) * (a * (b * bd)) := by simp only [mul_assoc]
            _ = b * bd * a * (b * bd) := by rw [hbbd_idem.eq]; simp only [mul_assoc]
        have h2' : b * bd * a * (b * bd) * bd * (b ^ 2 * bd) = b * bd * a * (b * bd) := by
          calc b * bd * a * (b * bd) * bd * (b ^ 2 * bd)
              = b * bd * a * (b * bd) * (bd * (b ^ 2 * bd)) := by simp only [mul_assoc]
            _ = b * bd * a * ((b * bd) * (b * bd)) := by rw [hbd_y]; simp only [mul_assoc]
            _ = b * bd * a * (b * bd) := by rw [hbbd_idem.eq]
        rw [h1', h2', add_neg_cancel]
      · simp only [mul_zero, add_zero, hbbd_idem.eq]
    have hα_E : α * mat2 (b * bd) 0 0 (b * bd) = α := by
      rw [hα_eq, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add,
        mul_assoc (b * bd * a) (b * bd), hbbd_idem.eq]
      · calc b ^ 2 * bd * (b * bd) = b * (b * bd * (b * bd)) := by
              rw [_root_.sq]; simp only [mul_assoc]
          _ = b ^ 2 * bd := by rw [hbbd_idem.eq, ← mul_assoc, ← _root_.sq]
    have hE_αinv : mat2 (b * bd) 0 0 (b * bd) * α_inv = α_inv := by
      dsimp [α_inv]; rw [mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add,
        hbbd_bd, hbbd_idem.eq]
      · rw [mul_neg]; congr 1
        calc b * bd * (b * bd * a * (b * bd) * bd)
            = (b * bd * (b * bd)) * (a * (b * bd) * bd) := by simp only [mul_assoc]
          _ = b * bd * a * (b * bd) * bd := by rw [hbbd_idem.eq]; simp only [mul_assoc]
    refine ⟨α_inv, ?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy, hαinv_α, hα_αinv]
    · rw [hαinv_α, hE_αinv]
    · rw [_root_.sq, mul_assoc α α α_inv, hα_αinv, hα_E, sub_self]
      exact isQuasinilpotent_zero
  let D1 := mat2 1 0 0 bp
  let D2 := mat2 bp 0 0 bp
  have hpM_eq : p * M * p = mat2 (bp * a * bp) bp (bp * b * bp) 0 := by
    dsimp [p, M]; rw [antiTriangularMatrix_def]; rw [mat2_mul, mat2_mul]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
      hbp_idem.eq]
  have h12 : IsGDrazinInvertible (p * M * p) ↔ IsGDrazinInvertible N := by
    have h1 : N = D1 * mat2 (bp * a) 1 (bp * b) 0 := by
      dsimp [N, D1]; rw [antiTriangularMatrix_def, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        one_mul]
      · rw [← mul_assoc, hbp_idem.eq]
    have h2 : mat2 (bp * a) 1 (bp * b) 0 * D1 = mat2 (bp * a) bp (bp * b) 0 := by
      dsimp [D1]; rw [mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        one_mul]
    have h3 : mat2 (bp * a) bp (bp * b) 0 = D2 * mat2 (bp * a) 1 (bp * b) 0 := by
      dsimp [D2]; rw [mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        ← mul_assoc, hbp_idem.eq]
    have h4 : mat2 (bp * a) 1 (bp * b) 0 * D2 = p * M * p := by
      rw [hpM_eq]; dsimp [D2]; rw [mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]
    calc IsGDrazinInvertible (p * M * p)
        ↔ IsGDrazinInvertible (mat2 (bp * a) 1 (bp * b) 0 * D2) := by rw [h4]
      _ ↔ IsGDrazinInvertible (D2 * mat2 (bp * a) 1 (bp * b) 0) :=
          isGDrazinInvertible_mul_comm _ _
      _ ↔ IsGDrazinInvertible (mat2 (bp * a) 1 (bp * b) 0 * D1) := by rw [← h3, h2]
      _ ↔ IsGDrazinInvertible (D1 * mat2 (bp * a) 1 (bp * b) 0) :=
          isGDrazinInvertible_mul_comm _ _
      _ ↔ IsGDrazinInvertible N := by rw [← h1]
  have h23 : IsGDrazinInvertible N ↔ IsGDrazinInvertible N' := by
    have hN_d1 : N = D1 * N := by
      dsimp [N, D1]; rw [antiTriangularMatrix_def, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        one_mul]
      · rw [← mul_assoc, hbp_idem.eq]
    have hND1 : N * D1 = mat2 (bp * a) bp (bp * b) 0 := by
      dsimp [N, D1]; rw [antiTriangularMatrix_def, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        one_mul]
    have hpM_left : D2 * M = mat2 (bp * a) bp (bp * b) 0 := by
      dsimp [D2, M]; rw [antiTriangularMatrix_def]; rw [mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one]
    have hMD2 : M * D2 = mat2 (a * bp) bp (b * bp) 0 := by
      dsimp [M, D2]; rw [antiTriangularMatrix_def, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]
    have hN'D1 : N' * D1 = mat2 (a * bp) bp (b * bp) 0 := by
      dsimp [N', D1]; rw [antiTriangularMatrix_def, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        one_mul]
    have hD1N' : D1 * N' = N' := by
      dsimp [D1, N']; rw [antiTriangularMatrix_def]; rw [mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        one_mul]
      · calc bp * (b * bp) = (bp * b) * bp := by rw [← mul_assoc]
          _ = (b * bp) * bp := by rw [← hbp_comm.eq]
          _ = b * (bp * bp) := by rw [mul_assoc]
          _ = b * bp := by rw [hbp_idem.eq]
    calc IsGDrazinInvertible N
        ↔ IsGDrazinInvertible (D1 * N) := by rw [← hN_d1]
      _ ↔ IsGDrazinInvertible (N * D1) := isGDrazinInvertible_mul_comm _ _
      _ ↔ IsGDrazinInvertible (D2 * M) := by rw [hND1, hpM_left]
      _ ↔ IsGDrazinInvertible (M * D2) := isGDrazinInvertible_mul_comm _ _
      _ ↔ IsGDrazinInvertible (N' * D1) := by rw [hMD2, hN'D1]
      _ ↔ IsGDrazinInvertible (D1 * N') := isGDrazinInvertible_mul_comm _ _
      _ ↔ IsGDrazinInvertible N' := by rw [hD1N']
  refine ⟨⟨fun hM ↦ h12.mp (hM.corner_of_mul_one_sub_eq_zero hp hpM1mp hα_inv),
           fun hN ↦ isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero hp hpM1mp
             (h12.mpr hN) hα_inv⟩, h23⟩

/-- **Theorem 2.2** (Chen--Sheibani, `arXiv:2203.07568`):
Let $a, b, b^{\pi} a \in \mathcal{A}^d$ and $b^{\pi} a b^d = 0$. Then the following are equivalent:
1. $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ has g-Drazin inverse;
2. $\begin{pmatrix} b^{\pi} a & 1 \\ b^{\pi} b & 0 \end{pmatrix}$ has g-Drazin inverse;
3. $\begin{pmatrix} a b^{\pi} & 1 \\ b b^{\pi} & 0 \end{pmatrix}$ has g-Drazin inverse. -/
theorem theorem_2_2 {a b : A}
    (_ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (_hbpa : IsGDrazinInvertible (gDrazinSpectralIdempotent b * a))
    (hbpabd : gDrazinSpectralIdempotent b * a * gDrazinInverse b = 0) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    (IsGDrazinInvertible (antiTriangularMatrix a b) ↔
      IsGDrazinInvertible
        (antiTriangularMatrix (gDrazinSpectralIdempotent b * a)
          (gDrazinSpectralIdempotent b * b))) ∧
    (IsGDrazinInvertible
        (antiTriangularMatrix (gDrazinSpectralIdempotent b * a)
          (gDrazinSpectralIdempotent b * b)) ↔
      IsGDrazinInvertible
        (antiTriangularMatrix (a * gDrazinSpectralIdempotent b)
          (b * gDrazinSpectralIdempotent b))) :=
  isGDrazinInvertible_antiTriangular_iff_spectral hb hbpabd

/-- Key commuting-quasinilpotent case: if $x \in \mathcal{A}^d$,
$y \in \mathcal{A}^{\mathrm{qnil}}$, and $x y = y x$, then
$\begin{pmatrix} x & 1 \\ y & 0 \end{pmatrix} \in M_2(\mathcal{A})^d$. -/
private lemma isGDrazinInvertible_antiTriangular_of_commute_of_isQuasinilpotent {x y : A}
    (hx : IsGDrazinInvertible x) (hy : IsQuasinilpotent y) (hxy : Commute x y) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (antiTriangularMatrix x y) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let xd := gDrazinInverse x
  let xp := gDrazinSpectralIdempotent x
  let e := x * xd
  have hxd := hx.isGDrazinInverseOf_gDrazinInverse
  have hxp_idem : IsIdempotentElem xp := isIdempotentElem_gDrazinSpectralIdempotent x
  have hxp_comm : Commute x xp := commute_gDrazinSpectralIdempotent x
  have he_idem : IsIdempotentElem e := isIdempotentElem_mul_of_mul_self hxd.2.1
  have he_xp : e * xp = 0 := by
    dsimp [e, xp]; rw [gDrazinSpectralIdempotent_def, mul_sub, mul_one, he_idem.eq, sub_self]
  have hxp_e : xp * e = 0 := by
    dsimp [e, xp]; rw [gDrazinSpectralIdempotent_def, sub_mul, one_mul, he_idem.eq, sub_self]
  have hy_xd : Commute y xd := (hx.commute_gDrazinInverse_of_commute hxy).symm
  have hy_xp : Commute y xp := (commute_gDrazinSpectralIdempotent_of_commute hxy).symm
  have hy_e : Commute y e := hxy.symm.mul_right hy_xd
  let N := antiTriangularMatrix x y
  let P := mat2 xp 0 0 xp
  have hP : IsIdempotentElem P := by
    rw [IsIdempotentElem]; dsimp [P]; rw [mat2_mul]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [hxp_idem.eq]
  have h1mP : (1 : Matrix (Fin 2) (Fin 2) A) - P = mat2 e 0 0 e := by
    dsimp [P, xp, e]; rw [mat2_one, mat2_sub, gDrazinSpectralIdempotent_def]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [sub_zero, sub_sub_cancel]
    · rfl
    · rfl
  have hPN1mP : P * N * (1 - P) = 0 := by
    rw [h1mP]; dsimp [P, N]; rw [antiTriangularMatrix_def]; rw [mat2_mul, mat2_mul, mat2_zero]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
      hxp_e]
    · calc xp * x * e = x * (xp * e) := by rw [← hxp_comm.eq]; simp only [mul_assoc]
        _ = 0 := by rw [hxp_e, mul_zero]
    · calc xp * y * e = y * (xp * e) := by rw [← hy_xp.eq]; simp only [mul_assoc]
        _ = 0 := by rw [hxp_e, mul_zero]
  -- Corner 1: `P * N * P` is quasinilpotent via `(P * N * P)^2 = Cu * (P * N * P) + Cv`
  have hPNP_inv : IsGDrazinInvertible (P * N * P) := by
    have hPNP_eq : P * N * P = mat2 (x * xp) xp (y * xp) 0 := by
      dsimp [P, N]; rw [antiTriangularMatrix_def]; rw [mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        hxp_idem.eq]
      · calc xp * x * xp = x * (xp * xp) := by rw [← hxp_comm.eq]; simp only [mul_assoc]
          _ = x * xp := by rw [hxp_idem.eq]
      · calc xp * y * xp = y * (xp * xp) := by rw [← hy_xp.eq]; simp only [mul_assoc]
          _ = y * xp := by rw [hxp_idem.eq]
    let u := x * xp
    let v := y * xp
    have hu_qnil : IsQuasinilpotent u := hx.isQuasinilpotent_mul_gDrazinSpectralIdempotent
    have hv_qnil : IsQuasinilpotent v := hy_xp.isQuasinilpotent_mul_left hy
    have huv_comm : Commute u v := by
      rw [Commute, SemiconjBy]
      calc (x * xp) * (y * xp) = x * (xp * y) * xp := by simp only [mul_assoc]
        _ = x * (y * xp) * xp := by rw [← hy_xp.eq]
        _ = (x * y) * (xp * xp) := by simp only [mul_assoc]
        _ = (y * x) * (xp * xp) := by rw [hxy.eq]
        _ = y * (x * xp) * xp := by simp only [mul_assoc]
        _ = y * (xp * x) * xp := by rw [hxp_comm.eq]
        _ = (y * xp) * (x * xp) := by simp only [mul_assoc]
    let Cu := mat2 u 0 0 u
    let Cv := mat2 v 0 0 v
    have hM0_sq : (P * N * P) ^ 2 = Cu * (P * N * P) + Cv := by
      rw [_root_.sq, hPNP_eq]; dsimp [Cu, Cv]; rw [mat2_mul, mat2_mul, mat2_add]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add]
      · dsimp [u, v]; rw [← mul_assoc xp y xp, ← hy_xp.eq, mul_assoc y xp xp, hxp_idem.eq]
      · dsimp [u]
      · dsimp [u]; exact huv_comm.symm.eq
      · dsimp [v]; rw [mul_assoc, hxp_idem.eq]
    have hCuCv : Commute Cu Cv := by
      rw [Commute, SemiconjBy]; dsimp [Cu, Cv]; rw [mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [huv_comm.eq]
    have hqnil := isQuasinilpotent_of_sq_eq_comm_add hM0_sq hCuCv
      (isQuasinilpotent_mat2_diag hu_qnil) (isQuasinilpotent_mat2_diag hv_qnil)
    exact ⟨0, hqnil.isGDrazinInverseOf_zero⟩
  -- Corner 2: `(1 - P) * N * (1 - P) = mat2 (e * x) e (e * y) 0` via Catalan power series
  have h1mPN1mP_inv : IsGDrazinInvertible ((1 - P) * N * (1 - P)) := by
    have he_x : Commute e x := by
      rw [Commute, SemiconjBy]; dsimp [e]
      calc (x * xd) * x = x * (xd * x) := by rw [mul_assoc]
        _ = x * (x * xd) := by rw [(commute_gDrazinInverse x).eq]
    have hM1_eq : (1 - P) * N * (1 - P) = mat2 (e * x) e (e * y) 0 := by
      rw [h1mP]; dsimp [N]; rw [antiTriangularMatrix_def]; rw [mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        he_idem.eq]
      · calc (e * x) * e = e * (x * e) := by rw [mul_assoc]
          _ = e * (e * x) := by rw [he_x.eq]
          _ = e * x := by rw [← mul_assoc, he_idem.eq]
      · calc (e * y) * e = e * (y * e) := by rw [mul_assoc]
          _ = e * (e * y) := by rw [hy_e.eq]
          _ = e * y := by rw [← mul_assoc, he_idem.eq]
    rw [hM1_eq]
    let term : ℕ → A := fun n ↦ (catalan n : ℕ) • (xd ^ (2 * n + 2) * (-y) ^ (n + 1))
    let R : ℝ := 4 * (‖xd‖ + 1) ^ 2 + 1
    have hR_pos : 0 < R := by positivity
    let ε : ℝ := (2 * R)⁻¹
    have hε_pos : 0 < ε := by positivity
    obtain ⟨N_y, hN_y⟩ := Metric.tendsto_atTop.mp hy.neg.tendsto_norm_pow_rpow ε hε_pos
    let C₀ : ℝ := max ‖(1 : A)‖ 1 * (‖xd‖ + 1) ^ 2
    have hC₀_nonneg : 0 ≤ C₀ := by positivity
    have hnorm_nsmul : ∀ (k : ℕ) (z : A), ‖k • z‖ ≤ (k : ℝ) * ‖z‖ := by
      intro k z
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact (norm_add_le _ _).trans (by gcongr)
    have hmul_nsmul : ∀ (c : A) (k : ℕ) (z : A), c * (k • z) = k • (c * z) := by
      intro c k z
      induction k with
      | zero => simp
      | succ k ih => simp only [succ_nsmul, mul_add, ih]
    have hcomm_nsmul : ∀ {u v : A} (k : ℕ), Commute u v → Commute u (k • v) := by
      intro u v k h
      induction k with
      | zero => simp
      | succ k ih => rw [Commute, SemiconjBy, succ_nsmul, mul_add, add_mul, ih.eq, h.eq]
    have hsum_bound : Summable (fun n : ℕ ↦ C₀ * (2⁻¹ : ℝ) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)).mul_left C₀
    have hterm_bound : ∀ᶠ n in Filter.cofinite, ‖term n‖ ≤ C₀ * (2⁻¹ : ℝ) ^ (n + 1) := by
      filter_upwards [Nat.cofinite_eq_atTop.symm ▸ eventually_ge_atTop N_y] with n hn
      have hdist := hN_y (n + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have hy_pow : ‖(-y) ^ (n + 1)‖ ≤ ε ^ (n + 1) := by
        have hr := Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg (n + 1))
        rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one, Real.rpow_natCast] at hr
      have hxd_pow : ‖xd ^ (2 * n + 2)‖ ≤ max ‖(1 : A)‖ 1 * (‖xd‖ + 1) ^ (2 * n + 2) := by
        calc ‖xd ^ (2 * n + 2)‖ ≤ max ‖(1 : A)‖ 1 * ‖xd‖ ^ (2 * n + 2) :=
              (norm_pow_le' xd (by omega)).trans
                (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
          _ ≤ max ‖(1 : A)‖ 1 * (‖xd‖ + 1) ^ (2 * n + 2) := by gcongr; linarith
      have hcat : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast Nat.catalan_le_four_pow n
      have h4R : (4 : ℝ) ^ n * (‖xd‖ + 1) ^ (2 * n + 2) ≤ (‖xd‖ + 1) ^ 2 * R ^ (n + 1) := by
        have hpow_eq : (‖xd‖ + 1) ^ (2 * n + 2) =
            (‖xd‖ + 1) ^ 2 * ((‖xd‖ + 1) ^ 2) ^ n := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hpow_eq]
        calc (4 : ℝ) ^ n * ((‖xd‖ + 1) ^ 2 * ((‖xd‖ + 1) ^ 2) ^ n)
            = (‖xd‖ + 1) ^ 2 * ((4 * (‖xd‖ + 1) ^ 2) ^ n * 1) := by rw [mul_pow]; ring
          _ ≤ (‖xd‖ + 1) ^ 2 * (R ^ n * R) := by
              gcongr
              · dsimp [R]; linarith
              · dsimp [R]; linarith [sq_nonneg (‖xd‖ + 1)]
          _ = (‖xd‖ + 1) ^ 2 * R ^ (n + 1) := by rw [← pow_succ]
      calc ‖term n‖ ≤ (catalan n : ℝ) * ‖xd ^ (2 * n + 2) * (-y) ^ (n + 1)‖ := by
            dsimp [term]; exact hnorm_nsmul _ _
        _ ≤ (catalan n : ℝ) * (‖xd ^ (2 * n + 2)‖ * ‖(-y) ^ (n + 1)‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
        _ ≤ (4 : ℝ) ^ n * ((max ‖(1 : A)‖ 1 * (‖xd‖ + 1) ^ (2 * n + 2)) * ε ^ (n + 1)) :=
            mul_le_mul hcat (mul_le_mul hxd_pow hy_pow (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = max ‖(1 : A)‖ 1 * ((4 : ℝ) ^ n * (‖xd‖ + 1) ^ (2 * n + 2)) * ε ^ (n + 1) := by ring
        _ ≤ max ‖(1 : A)‖ 1 * ((‖xd‖ + 1) ^ 2 * R ^ (n + 1)) * ε ^ (n + 1) := by gcongr
        _ = C₀ * (R * ε) ^ (n + 1) := by dsimp [C₀]; rw [mul_pow]; ring
        _ ≤ C₀ * (2⁻¹ : ℝ) ^ (n + 1) := by
            gcongr; dsimp [ε]; rw [mul_comm R _, ← one_div, div_mul_eq_mul_div,
              div_le_iff₀ (by positivity)]; linarith
    have hsum_term : Summable term :=
      Summable.of_norm_bounded_eventually hsum_bound hterm_bound
    let w : A := ∑' n : ℕ, term n
    have he_xd : e * xd = xd := by
      dsimp [e, xd]; rw [(commute_gDrazinInverse x).eq]; exact gDrazinInverse_mul_self x
    have hex_xd : (e * x) * xd = e := by
      rw [mul_assoc, he_idem.eq]
    have hew : e * w = w := by
      rw [← hsum_term.tsum_mul_left e]
      congr 1; ext n
      dsimp [term]
      rw [hmul_nsmul]
      congr 1
      rw [← mul_assoc, pow_succ' (xd : A), ← mul_assoc e xd, he_xd]
    have hw_sq : w ^ 2 - w - xd ^ 2 * y = 0 := by
      have hsum_norm : Summable (fun n : ℕ ↦ ‖term n‖) :=
        Summable.of_norm_bounded_eventually hsum_bound
          (hterm_bound.mono fun n hn ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
      have hprod : w * w = ∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n, term ij.1 * term ij.2 :=
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_norm hsum_norm
      have hanti : ∀ n : ℕ,
          (∑ ij ∈ Finset.antidiagonal n, term ij.1 * term ij.2) = term (n + 1) := by
        intro n
        have hterm_mul : ∀ ij : ℕ × ℕ, ij ∈ Finset.antidiagonal n →
            term ij.1 * term ij.2 =
              (catalan ij.1 * catalan ij.2 : ℕ) •
                (xd ^ (2 * (n + 1) + 2) * (-y) ^ ((n + 1) + 1)) := by
          intro ij hij
          rw [Finset.mem_antidiagonal] at hij
          dsimp [term]
          rw [smul_mul_smul_comm]
          congr 1
          have hcomm_pow : Commute ((-y) ^ (ij.1 + 1)) (xd ^ (2 * ij.2 + 2)) :=
            (hy_xd.neg_left.pow_left _).pow_right _
          calc xd ^ (2 * ij.1 + 2) * (-y) ^ (ij.1 + 1) * (xd ^ (2 * ij.2 + 2) * (-y) ^ (ij.2 + 1))
              = xd ^ (2 * ij.1 + 2) * ((-y) ^ (ij.1 + 1) * xd ^ (2 * ij.2 + 2)) *
                  (-y) ^ (ij.2 + 1) := by simp only [mul_assoc]
            _ = xd ^ (2 * ij.1 + 2) * (xd ^ (2 * ij.2 + 2) * (-y) ^ (ij.1 + 1)) *
                  (-y) ^ (ij.2 + 1) := by rw [hcomm_pow.eq]
            _ = (xd ^ (2 * ij.1 + 2) * xd ^ (2 * ij.2 + 2)) *
                  ((-y) ^ (ij.1 + 1) * (-y) ^ (ij.2 + 1)) := by simp only [mul_assoc]
            _ = xd ^ (2 * (n + 1) + 2) * (-y) ^ ((n + 1) + 1) := by
                rw [← pow_add, ← pow_add]; congr 1 <;> congr 1 <;> omega
        have hsum_nsmul_right : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (a : A),
            (∑ ij ∈ s, f ij • a) = (∑ ij ∈ s, f ij) • a := by
          intro s f a
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, add_nsmul]
        rw [Finset.sum_congr rfl hterm_mul, hsum_nsmul_right, ← catalan_succ']
      have hww : w * w = w - term 0 := by
        rw [hprod]
        simp_rw [hanti]
        have hsplit := hsum_term.tsum_eq_zero_add
        exact eq_sub_of_add_eq' hsplit.symm
      rw [_root_.sq, hww]
      dsimp [term]
      simp only [catalan_zero, pow_one, mul_neg]
      abel
    let factor : A := ∑' n : ℕ, (catalan n : ℕ) • (xd ^ (2 * n + 2) * (-y) ^ n)
    have hsum_factor : Summable (fun n : ℕ ↦ (catalan n : ℕ) • (xd ^ (2 * n + 2) * (-y) ^ n)) := by
      refine Summable.of_norm_bounded_eventually
        (g := fun n : ℕ ↦ C₀ * (2⁻¹ : ℝ) ^ n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C₀) ?_
      filter_upwards [Nat.cofinite_eq_atTop.symm ▸ eventually_ge_atTop (max N_y 1)] with n hn
      have hdist := hN_y n ((le_max_left N_y 1).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have hy_pow : ‖(-y) ^ n‖ ≤ ε ^ n := by
        have hr := Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg n)
        rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one, Real.rpow_natCast] at hr
      have hxd_pow : ‖xd ^ (2 * n + 2)‖ ≤ max ‖(1 : A)‖ 1 * (‖xd‖ + 1) ^ (2 * n + 2) := by
        calc ‖xd ^ (2 * n + 2)‖ ≤ max ‖(1 : A)‖ 1 * ‖xd‖ ^ (2 * n + 2) :=
              (norm_pow_le' xd (by omega)).trans
                (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
          _ ≤ max ‖(1 : A)‖ 1 * (‖xd‖ + 1) ^ (2 * n + 2) := by gcongr; linarith
      have hcat : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast Nat.catalan_le_four_pow n
      have h4R : (4 : ℝ) ^ n * (‖xd‖ + 1) ^ (2 * n + 2) ≤ (‖xd‖ + 1) ^ 2 * R ^ n := by
        have hpow_eq : (‖xd‖ + 1) ^ (2 * n + 2) =
            (‖xd‖ + 1) ^ 2 * ((‖xd‖ + 1) ^ 2) ^ n := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hpow_eq]
        calc (4 : ℝ) ^ n * ((‖xd‖ + 1) ^ 2 * ((‖xd‖ + 1) ^ 2) ^ n)
            = (‖xd‖ + 1) ^ 2 * (4 * (‖xd‖ + 1) ^ 2) ^ n := by rw [mul_pow]; ring
          _ ≤ (‖xd‖ + 1) ^ 2 * R ^ n := by gcongr; dsimp [R]; linarith
      calc ‖(catalan n : ℕ) • (xd ^ (2 * n + 2) * (-y) ^ n)‖
          ≤ (catalan n : ℝ) * ‖xd ^ (2 * n + 2) * (-y) ^ n‖ := hnorm_nsmul _ _
        _ ≤ (catalan n : ℝ) * (‖xd ^ (2 * n + 2)‖ * ‖(-y) ^ n‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
        _ ≤ (4 : ℝ) ^ n * ((max ‖(1 : A)‖ 1 * (‖xd‖ + 1) ^ (2 * n + 2)) * ε ^ n) :=
            mul_le_mul hcat (mul_le_mul hxd_pow hy_pow (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = max ‖(1 : A)‖ 1 * ((4 : ℝ) ^ n * (‖xd‖ + 1) ^ (2 * n + 2)) * ε ^ n := by ring
        _ ≤ max ‖(1 : A)‖ 1 * ((‖xd‖ + 1) ^ 2 * R ^ n) * ε ^ n := by gcongr
        _ = C₀ * (R * ε) ^ n := by dsimp [C₀]; rw [mul_pow]; ring
        _ ≤ C₀ * (2⁻¹ : ℝ) ^ n := by
            gcongr; dsimp [ε]; rw [mul_comm R _, ← one_div, div_mul_eq_mul_div,
              div_le_iff₀ (by positivity)]; linarith
    have hw_eq_mul : w = (-y) * factor := by
      dsimp [w, factor]; rw [← hsum_factor.tsum_mul_left (-y)]
      congr 1; ext n
      dsimp [term]
      rw [hmul_nsmul]
      congr 1
      rw [← mul_assoc, ((hy_xd.neg_left.pow_right (2 * n + 2))).eq, mul_assoc, ← pow_succ']
    have hw_comm_factor : Commute (-y) factor :=
      Commute.tsum_right (-y) fun n ↦
        hcomm_nsmul _
          ((hy_xd.neg_left.pow_right (2 * n + 2)).mul_right ((Commute.refl (-y)).pow_right n))
    have hw_qnil : IsQuasinilpotent w := by
      rw [hw_eq_mul]; exact hw_comm_factor.isQuasinilpotent_mul_left hy.neg
    have h1mw_unit : IsUnit (1 - w) := hw_qnil.isUnit_one_sub
    rcases h1mw_unit with ⟨u_unit, hu_unit⟩
    let s : A := (e * x) * w
    have hxxd : Commute x xd := commute_gDrazinInverse x
    have he_xd_comm : Commute e xd := by
      rw [Commute, SemiconjBy, he_xd]; dsimp [e]; rw [← mul_assoc]; exact hxd.2.1.symm
    have he_w_comm : Commute e w :=
      Commute.tsum_right e fun n ↦
        hcomm_nsmul _
          ((he_xd_comm.pow_right (2 * n + 2)).mul_right
            (hy_e.symm.neg_right.pow_right (n + 1)))
    have hex_w : Commute (e * x) w :=
      Commute.tsum_right (e * x) fun n ↦
        hcomm_nsmul _
          (((Commute.mul_left he_xd_comm hxxd).pow_right (2 * n + 2)).mul_right
            ((hy_e.symm.mul_left hxy).neg_right.pow_right (n + 1)))
    have hs_qnil : IsQuasinilpotent s := hex_w.isQuasinilpotent_mul_right hw_qnil
    have hes : e * s = s := by dsimp [s]; rw [← mul_assoc, ← mul_assoc, he_idem.eq]
    have hse : s * e = s := by dsimp [s]; rw [mul_assoc, ← he_w_comm.eq, hew]
    have hs_eq : s ^ 2 - s * (e * x) - e * y = 0 := by
      have hs2 : s ^ 2 = (e * x) ^ 2 * w ^ 2 := by
        rw [_root_.sq, _root_.sq, _root_.sq]; dsimp [s]
        calc e * x * w * (e * x * w) = e * x * (w * (e * x)) * w := by simp only [mul_assoc]
          _ = e * x * ((e * x) * w) * w := by rw [hex_w.eq]
          _ = e * x * (e * x) * (w * w) := by simp only [mul_assoc]
      have hsex : s * (e * x) = (e * x) ^ 2 * w := by
        rw [_root_.sq]; dsimp [s]; rw [mul_assoc (e * x) w (e * x), ← hex_w.eq, ← mul_assoc]
      have hey : e * y = (e * x) ^ 2 * (xd ^ 2 * y) := by
        rw [_root_.sq, _root_.sq]
        calc e * y = (e * x) * xd * y := by rw [hex_xd]
          _ = (e * x) * (e * xd) * y := by rw [he_xd]
          _ = ((e * x) * e) * xd * y := by simp only [mul_assoc]
          _ = ((e * x) * (e * e)) * xd * y := by rw [he_idem.eq]
          _ = (e * x) * (e * x) * (xd * xd * y) := by dsimp [e]; simp only [mul_assoc]
      rw [hs2, hsex, hey, ← mul_sub, ← mul_sub, hw_sq, mul_zero]
    have hex_xd_comm : Commute (e * x) xd :=
      he_xd_comm.mul_left hxxd
    have hxd_w_comm : Commute xd w :=
      Commute.tsum_right xd fun n ↦
        hcomm_nsmul _
          (((Commute.refl xd).pow_right (2 * n + 2)).mul_right
            (hy_xd.symm.neg_right.pow_right (n + 1)))
    have hex_u_comm : Commute (e * x) (u_unit : A) := by
      rw [hu_unit]; exact (Commute.one_right _).sub_right hex_w
    have hex_uinv_comm : Commute (e * x) (↑u_unit⁻¹ : A) :=
      hex_u_comm.units_inv_right
    have hxd_u_comm : Commute xd (u_unit : A) := by
      rw [hu_unit]; exact (Commute.one_right _).sub_right hxd_w_comm
    have hxd_uinv_comm : Commute xd (↑u_unit⁻¹ : A) :=
      hxd_u_comm.units_inv_right
    have hxd_ex_xd : xd * (e * x) * xd = xd := by
      calc xd * (e * x) * xd = xd * ((e * x) * xd) := by simp only [mul_assoc]
        _ = xd * e := by rw [hex_xd]
        _ = e * xd := he_xd_comm.symm.eq
        _ = xd := he_xd
    have hex_e : (e * x) * e = e * x := by
      calc (e * x) * e = e * (x * e) := by rw [mul_assoc]
        _ = e * (e * x) := by rw [he_x.eq]
        _ = (e * e) * x := by rw [← mul_assoc]
        _ = e * x := by rw [he_idem.eq]
    have hu_uinv_comm : Commute (u_unit : A) (↑u_unit⁻¹ : A) := by
      rw [Commute, SemiconjBy, Units.mul_inv, Units.inv_mul]
    have h00_inv : IsGDrazinInvertible (e * x - s) := by
      have hfactor : e * x - s = (e * x) * (u_unit : A) := by
        dsimp [s]; rw [hu_unit, mul_sub, mul_one]
      let inv00 : A := xd * (↑u_unit⁻¹ : A)
      refine ⟨inv00, ?_, ?_, ?_⟩
      · rw [hfactor]; exact (hex_xd_comm.mul_right hex_uinv_comm).mul_left
          (hxd_u_comm.symm.mul_right hu_uinv_comm)
      · rw [hfactor]; dsimp [inv00]
        have hu1 : (↑u_unit⁻¹ : A) * (e * x) = (e * x) * ↑u_unit⁻¹ := hex_uinv_comm.symm.eq
        calc xd * (↑u_unit⁻¹ : A) * ((e * x) * (u_unit : A)) * (xd * (↑u_unit⁻¹ : A))
            = (xd * ((↑u_unit⁻¹ : A) * (e * x))) * ((u_unit : A) * xd) * (↑u_unit⁻¹ : A) := by
              simp only [mul_assoc]
          _ = (xd * ((e * x) * (↑u_unit⁻¹ : A))) * (xd * (u_unit : A)) * (↑u_unit⁻¹ : A) := by
              rw [hu1, hxd_u_comm.eq]
          _ = (xd * (e * x) * xd) * (((↑u_unit⁻¹ : A) * (u_unit : A)) * (↑u_unit⁻¹ : A)) := by
              calc (xd * ((e * x) * (↑u_unit⁻¹ : A))) * (xd * (u_unit : A)) * (↑u_unit⁻¹ : A)
                  = (xd * (e * x)) * ((↑u_unit⁻¹ : A) * xd * (u_unit : A)) * (↑u_unit⁻¹ : A) := by
                      simp only [mul_assoc]
                _ = (xd * (e * x)) * (xd * (↑u_unit⁻¹ : A) * (u_unit : A)) * (↑u_unit⁻¹ : A) := by
                      rw [← hxd_uinv_comm.eq]
                _ = (xd * (e * x) * xd) * (((↑u_unit⁻¹ : A) * (u_unit : A)) * (↑u_unit⁻¹ : A)) := by
                      simp only [mul_assoc]
          _ = xd * (↑u_unit⁻¹ : A) := by
              rw [hxd_ex_xd, Units.inv_mul, one_mul]
      · rw [hfactor]; dsimp [inv00]
        have hsq_term : ((e * x) * (u_unit : A)) ^ 2 * (xd * (↑u_unit⁻¹ : A)) =
            (e * x) * (u_unit : A) := by
          rw [_root_.sq]
          have hu2 : (u_unit : A) * (e * x) = (e * x) * u_unit := hex_u_comm.symm.eq
          calc (e * x) * (u_unit : A) * ((e * x) * (u_unit : A)) * (xd * (↑u_unit⁻¹ : A))
              = ((e * x) * ((u_unit : A) * (e * x))) * ((u_unit : A) * xd) * (↑u_unit⁻¹ : A) := by
                simp only [mul_assoc]
            _ = ((e * x) * ((e * x) * (u_unit : A))) * (xd * (u_unit : A)) * (↑u_unit⁻¹ : A) := by
                rw [hu2, hxd_u_comm.eq]
            _ = ((e * x) * ((e * x) * xd)) * (((u_unit : A) * (u_unit : A)) * (↑u_unit⁻¹ : A)) := by
                calc ((e * x) * ((e * x) * (u_unit : A))) * (xd * (u_unit : A)) * (↑u_unit⁻¹ : A)
                    = ((e * x) * (e * x)) * ((u_unit : A) * xd * (u_unit : A)) *
                        (↑u_unit⁻¹ : A) := by simp only [mul_assoc]
                  _ = ((e * x) * (e * x)) * (xd * (u_unit : A) * (u_unit : A)) *
                        (↑u_unit⁻¹ : A) := by rw [hxd_u_comm.eq]
                  _ = ((e * x) * ((e * x) * xd)) *
                        (((u_unit : A) * (u_unit : A)) * (↑u_unit⁻¹ : A)) := by
                      simp only [mul_assoc]
            _ = (e * x) * (u_unit : A) := by
                rw [hex_xd, hex_e, mul_assoc (u_unit : A) (u_unit : A), Units.mul_inv, mul_one]
        rw [hsq_term, sub_self]
        exact isQuasinilpotent_zero
    let T := mat2 1 0 s 1
    let Tinv := mat2 1 0 (-s) 1
    have hT_inv : T * Tinv = 1 := by
      dsimp [T, Tinv]; rw [mat2_mul, mat2_one]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
    have hTinv_T : Tinv * T = 1 := by
      dsimp [T, Tinv]; rw [mat2_mul, mat2_one]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
    let U := mat2 (e * x - s) e 0 s
    have hconj : T * mat2 (e * x) e (e * y) 0 * Tinv = U := by
      dsimp [T, Tinv, U]; rw [mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        one_mul, mul_neg, hes, hse, sub_eq_add_neg]
      have h10 : s * (e * x) + e * y + -(s * s) = -(s ^ 2 - s * (e * x) - e * y) := by
        rw [_root_.sq]; noncomm_ring
      rw [h10, hs_eq, neg_zero]
    have hU_inv : IsGDrazinInvertible U :=
      isGDrazinInvertible_upperTriangular_of_bottomRight_qnil h00_inv hs_qnil
    have hM1_eq_conj : mat2 (e * x) e (e * y) 0 = Tinv * (U * T) := by
      calc mat2 (e * x) e (e * y) 0 = (Tinv * T) * mat2 (e * x) e (e * y) 0 * (Tinv * T) := by
            rw [hTinv_T, one_mul, mul_one]
        _ = Tinv * (T * mat2 (e * x) e (e * y) 0 * Tinv) * T := by simp only [mul_assoc]
        _ = Tinv * (U * T) := by rw [hconj]; simp only [mul_assoc]
    rw [hM1_eq_conj, isGDrazinInvertible_mul_comm, mul_assoc U T Tinv, hT_inv, mul_one]
    exact hU_inv
  exact isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero hP hPN1mP hPNP_inv h1mPN1mP_inv

/-- **Corollary 2.3** (Chen--Sheibani, `arXiv:2203.07568`):
Let $a, b, b^{\pi} a \in \mathcal{A}^d$. If $b^{\pi} a b^d = 0$ and $a b b^{\pi} = b^{\pi} b a$,
then $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ has g-Drazin inverse. -/
theorem corollary_2_3 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hbpa : IsGDrazinInvertible (gDrazinSpectralIdempotent b * a))
    (hbpabd : gDrazinSpectralIdempotent b * a * gDrazinInverse b = 0)
    (hcomm : a * b * gDrazinSpectralIdempotent b = gDrazinSpectralIdempotent b * b * a) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (antiTriangularMatrix a b) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  let bp := gDrazinSpectralIdempotent b
  have hbp_idem : IsIdempotentElem bp := isIdempotentElem_gDrazinSpectralIdempotent b
  have hbp_comm : Commute b bp := commute_gDrazinSpectralIdempotent b
  have h12_23 := theorem_2_2 ha hb hbpa hbpabd
  rw [h12_23.1, h12_23.2]
  have habp_comm : Commute (a * bp) (b * bp) := by
    rw [Commute, SemiconjBy]
    calc (a * bp) * (b * bp) = a * (bp * b) * bp := by simp only [mul_assoc]
      _ = a * (b * bp) * bp := by rw [hbp_comm.eq]
      _ = (a * b * bp) * bp := by simp only [mul_assoc]
      _ = (bp * b * a) * bp := by rw [hcomm]
      _ = (b * bp) * (a * bp) := by rw [hbp_comm.eq]; simp only [mul_assoc]
  have habp_inv : IsGDrazinInvertible (a * bp) := by
    have h1 : a * bp = a * (bp * bp) := by rw [hbp_idem.eq]
    have h2 : bp * (a * bp) = (bp * a) * bp := by rw [mul_assoc]
    rw [h1, ← mul_assoc a bp bp, isGDrazinInvertible_mul_comm, h2]
    have hbp_a_bp : bp * a * bp = bp * a := by
      have h1' : bp * a * (bp + b * gDrazinInverse b) =
          bp * a * bp + bp * a * (b * gDrazinInverse b) := by noncomm_ring
      have hadd : bp + b * gDrazinInverse b = 1 := by
        dsimp [bp]; rw [gDrazinSpectralIdempotent_def]; exact sub_add_cancel _ _
      have h0 : bp * a * (b * gDrazinInverse b) = 0 := by
        calc bp * a * (b * gDrazinInverse b)
            = bp * a * (gDrazinInverse b * b) := by rw [(commute_gDrazinInverse b).eq]
          _ = (bp * a * gDrazinInverse b) * b := by simp only [mul_assoc]
          _ = 0 := by rw [hbpabd, zero_mul]
      rw [hadd, mul_one, h0, add_zero] at h1'
      exact h1'.symm
    rw [hbp_a_bp]; exact hbpa
  exact isGDrazinInvertible_antiTriangular_of_commute_of_isQuasinilpotent
    habp_inv hb.isQuasinilpotent_mul_gDrazinSpectralIdempotent habp_comm

omit [CompleteSpace A] in
private lemma bp_mul_a_mul_bp {a b : A}
    (hbpabd : gDrazinSpectralIdempotent b * a * gDrazinInverse b = 0) :
    gDrazinSpectralIdempotent b * a * gDrazinSpectralIdempotent b =
      gDrazinSpectralIdempotent b * a := by
  have h1' : gDrazinSpectralIdempotent b * a *
      (gDrazinSpectralIdempotent b + b * gDrazinInverse b) =
      gDrazinSpectralIdempotent b * a * gDrazinSpectralIdempotent b +
        gDrazinSpectralIdempotent b * a * (b * gDrazinInverse b) := by noncomm_ring
  have hadd : gDrazinSpectralIdempotent b + b * gDrazinInverse b = 1 := by
    rw [gDrazinSpectralIdempotent_def]; exact sub_add_cancel _ _
  have h0 : gDrazinSpectralIdempotent b * a * (b * gDrazinInverse b) = 0 := by
    calc gDrazinSpectralIdempotent b * a * (b * gDrazinInverse b)
        = gDrazinSpectralIdempotent b * a * (gDrazinInverse b * b) := by
            rw [(commute_gDrazinInverse b).eq]
      _ = (gDrazinSpectralIdempotent b * a * gDrazinInverse b) * b := by simp only [mul_assoc]
      _ = 0 := by rw [hbpabd, zero_mul]
  rw [hadd, mul_one, h0, add_zero] at h1'
  exact h1'.symm

/-- **Corollary 2.4** (Chen--Sheibani, `arXiv:2203.07568`):
Let $a, b, b^{\pi} a \in \mathcal{A}^d$. If $b^{\pi} a b^d = 0$ and $b^{\pi} a b = b^{\pi} b a$,
then $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ has g-Drazin inverse. -/
theorem corollary_2_4 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hbpa : IsGDrazinInvertible (gDrazinSpectralIdempotent b * a))
    (hbpabd : gDrazinSpectralIdempotent b * a * gDrazinInverse b = 0)
    (hcomm : gDrazinSpectralIdempotent b * a * b = gDrazinSpectralIdempotent b * b * a) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (antiTriangularMatrix a b) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  let bp := gDrazinSpectralIdempotent b
  have hbp_comm : Commute b bp := commute_gDrazinSpectralIdempotent b
  have hbp_a_bp : bp * a * bp = bp * a := bp_mul_a_mul_bp hbpabd
  rw [(theorem_2_2 ha hb hbpa hbpabd).1]
  have hbpa_bpb_comm : Commute (bp * a) (bp * b) := by
    have hbp_idem : IsIdempotentElem bp := isIdempotentElem_gDrazinSpectralIdempotent b
    rw [Commute, SemiconjBy]
    calc (bp * a) * (bp * b) = (bp * a) * (b * bp) := by rw [hbp_comm.eq]
      _ = (bp * a * b) * bp := by simp only [mul_assoc]
      _ = (bp * b * a) * bp := by rw [hcomm]
      _ = (b * bp * a) * bp := by rw [← hbp_comm.eq]
      _ = b * (bp * a * bp) := by simp only [mul_assoc]
      _ = b * (bp * a) := by rw [hbp_a_bp]
      _ = (b * bp) * a := by simp only [mul_assoc]
      _ = (bp * b) * a := by rw [hbp_comm.eq]
      _ = (bp * bp * b) * a := by rw [hbp_idem.eq]
      _ = bp * (bp * b) * a := by simp only [mul_assoc]
      _ = bp * (b * bp) * a := by rw [← hbp_comm.eq]
      _ = (bp * b) * (bp * a) := by simp only [mul_assoc]
  have hbpb_qnil : IsQuasinilpotent (bp * b) := by
    rw [← hbp_comm.eq]; exact hb.isQuasinilpotent_mul_gDrazinSpectralIdempotent
  exact isGDrazinInvertible_antiTriangular_of_commute_of_isQuasinilpotent
    hbpa hbpb_qnil hbpa_bpb_comm

/-- **Corollary 2.5** (Chen--Sheibani, `arXiv:2203.07568`):
Let $a, b, b^{\pi} a \in \mathcal{A}^d$. If $b^{\pi} a b^d = 0$, $(b^{\pi} a)^d b^{\pi} a b = 0$,
and $b^{\pi} a b (b^{\pi} a)^{\pi} = 0$, then $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ has
g-Drazin inverse. -/
theorem corollary_2_5 {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hbpa : IsGDrazinInvertible (gDrazinSpectralIdempotent b * a))
    (hbpabd : gDrazinSpectralIdempotent b * a * gDrazinInverse b = 0)
    (h1 : gDrazinInverse (gDrazinSpectralIdempotent b * a) *
      (gDrazinSpectralIdempotent b * a) * b = 0)
    (h2 : gDrazinSpectralIdempotent b * a * b *
      gDrazinSpectralIdempotent (gDrazinSpectralIdempotent b * a) = 0) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (antiTriangularMatrix a b) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let bp := gDrazinSpectralIdempotent b
  have hbp_comm : Commute b bp := commute_gDrazinSpectralIdempotent b
  have hbp_a_bp : bp * a * bp = bp * a := bp_mul_a_mul_bp hbpabd
  rw [(theorem_2_2 ha hb hbpa hbpabd).1]
  let u := bp * a
  let v := bp * b
  let ud := gDrazinInverse u
  let up := gDrazinSpectralIdempotent u
  have hud := hbpa.isGDrazinInverseOf_gDrazinInverse
  have hup_idem : IsIdempotentElem up := isIdempotentElem_gDrazinSpectralIdempotent u
  have hup_comm : Commute u up := commute_gDrazinSpectralIdempotent u
  have hud_v : ud * v = 0 := by
    dsimp [ud, v]
    have h1' : ud * u * b = 0 := h1
    calc ud * (bp * b)
        = (ud * u * ud) * (bp * b) := by rw [hud.2.1]
      _ = ud * ((u * ud) * (bp * b)) := by simp only [mul_assoc]
      _ = ud * ((ud * u) * (bp * b)) := by rw [hud.1.eq]
      _ = ud * (ud * (u * (bp * b))) := by simp only [mul_assoc]
      _ = ud * (ud * (u * b)) := by
          have hubp : u * (bp * b) = u * b := by
            dsimp [u]; rw [← mul_assoc (bp * a) bp b, hbp_a_bp]
          rw [hubp]
      _ = 0 := by rw [← mul_assoc ud u b, h1', mul_zero]
  have huv_up : u * v * up = 0 := by
    dsimp [u, v, up]
    rw [← mul_assoc (bp * a) bp b, hbp_a_bp]
    exact h2
  let N := antiTriangularMatrix u v
  refine isGDrazinInvertible_of_sq ?_
  have hN2 : N ^ 2 = mat2 (u ^ 2 + v) u (v * u) v := by
    rw [_root_.sq]; dsimp [N]; rw [antiTriangularMatrix_def]; rw [mat2_mul]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, mul_one,
      one_mul, _root_.sq]
  let P := mat2 (u ^ 2) u 0 0
  let Q := mat2 v 0 (v * u) v
  have hN2_split : N ^ 2 = P + Q := by
    rw [hN2]; dsimp [P, Q]; rw [mat2_add]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  let Pd := mat2 (ud ^ 2) (ud ^ 3) 0 0
  have hu_ud : u * ud = ud * u := hud.1.eq
  have hud_u_ud : ud * u * ud = ud := hud.2.1
  have hu2ud3 : u ^ 2 * ud ^ 3 = ud := by
    have hidem : (u * ud) * (u * ud) = u * ud := by
      calc (u * ud) * (u * ud) = (ud * u * ud) * u := by rw [hu_ud]; simp only [mul_assoc]
        _ = ud * u := by rw [hud_u_ud]
        _ = u * ud := hu_ud.symm
    calc u ^ 2 * ud ^ 3 = (u * u) * (ud * (ud * ud)) := by rw [_root_.sq, pow_succ' ud 2, _root_.sq]
      _ = (u * (u * ud)) * (ud * ud) := by simp only [mul_assoc]
      _ = (u * (ud * u)) * (ud * ud) := by rw [hu_ud]
      _ = ((u * ud) * (u * ud)) * ud := by simp only [mul_assoc]
      _ = (u * ud) * ud := by rw [hidem]
      _ = (ud * u) * ud := by rw [hu_ud]
      _ = ud := hud_u_ud
  have hP_drazin : IsGDrazinInverseOf P Pd := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy]; dsimp [P, Pd]; rw [mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero]
      · exact (hud.1.pow_pow 2 2).eq
      · have hright : ud ^ 2 * u = ud := by
          calc ud ^ 2 * u = ud * (ud * u) := by rw [_root_.sq, mul_assoc]
            _ = ud * (u * ud) := by rw [hu_ud]
            _ = ud * u * ud := by simp only [mul_assoc]
            _ = ud := hud_u_ud
        exact hu2ud3.trans hright.symm
    · have h22_ud : ud ^ 2 * u ^ 2 * ud ^ 2 = ud ^ 2 := by
        calc ud ^ 2 * u ^ 2 * ud ^ 2
            = ud * ((ud * u) * (u * ud)) * ud := by rw [_root_.sq, _root_.sq]; simp only [mul_assoc]
          _ = ud * ((u * ud) * (ud * u)) * ud := by rw [hu_ud]
          _ = (ud * u * ud) * (ud * u * ud) := by simp only [mul_assoc]
          _ = ud ^ 2 := by rw [hud_u_ud, _root_.sq]
      dsimp [P, Pd]; rw [mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero]
      · exact h22_ud
      · rw [pow_succ (ud : A) 2, ← mul_assoc, h22_ud, ← pow_succ]
    · have hbase : P - P ^ 2 * Pd = mat2 (u ^ 2 - u ^ 4 * ud ^ 2) (u - u ^ 4 * ud ^ 3) 0 0 := by
        rw [_root_.sq]; dsimp [P, Pd]; rw [mat2_mul, mat2_mul, mat2_sub]
        refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, sub_zero]
        · rw [← pow_add]
        · rw [← pow_add]
      have hqnil00 : IsQuasinilpotent (u ^ 2 - u ^ 4 * ud ^ 2) := by
        have hud1 : Commute u ud := hud.1
        have hc : Commute u (u ^ 2 * ud) :=
          ((Commute.refl u).pow_right 2).mul_right hud1
        have hfact : u ^ 2 - u ^ 4 * ud ^ 2 = (u - u ^ 2 * ud) * (u + u ^ 2 * ud) := by
          rw [sub_mul, mul_add, mul_add, ← _root_.sq]
          have h1' : u * (u ^ 2 * ud) = u ^ 2 * ud * u := hc.eq
          have h2' : u ^ 2 * ud * (u ^ 2 * ud) = u ^ 4 * ud ^ 2 := by
            rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, _root_.sq (ud : A)]
            calc u ^ 2 * ud * (u ^ 2 * ud) = u ^ 2 * (ud * u ^ 2) * ud := by simp only [mul_assoc]
              _ = u ^ 2 * (u ^ 2 * ud) * ud := by rw [← (hud1.pow_left 2).eq]
              _ = u ^ 2 * u ^ 2 * (ud * ud) := by simp only [mul_assoc]
          rw [h1', h2']; abel
        rw [hfact]
        have hsub1 : Commute (u - u ^ 2 * ud) u := (Commute.refl u).sub_left hc.symm
        have hsub2 : Commute (u - u ^ 2 * ud) (u ^ 2 * ud) :=
          hc.sub_left (Commute.refl (u ^ 2 * ud))
        exact (hsub1.add_right hsub2).isQuasinilpotent_mul_left hud.2.2
      have hpow : ∀ n : ℕ, 1 ≤ n →
          (P - P ^ 2 * Pd) ^ n =
            mat2 ((u ^ 2 - u ^ 4 * ud ^ 2) ^ n)
              ((u ^ 2 - u ^ 4 * ud ^ 2) ^ (n - 1) * (u - u ^ 4 * ud ^ 3)) 0 0 := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => rw [Nat.sub_self, pow_zero, one_mul, pow_one, pow_one, hbase]
        | succ m hm ih =>
          rw [pow_succ, ih, hbase, mat2_mul]
          refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero]
          · rw [← pow_succ]
          · rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hm, pow_succ, mul_assoc]
      have htop_row : ∀ x y : A, ‖mat2 x y 0 0‖ ≤ ‖x‖ + ‖y‖ := by
        intro x y
        change @Norm.norm _ Matrix.linftyOpNormedRing.toNorm (mat2 x y 0 0) ≤ ‖x‖ + ‖y‖
        rw [Matrix.linfty_opNorm_def]
        have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖mat2 x y 0 0 i j‖₊) ≤
            (‖x‖ + ‖y‖).toNNReal := by
          refine Finset.sup_le fun i _ ↦ ?_
          fin_cases i <;> simp [Fin.sum_univ_two, Real.toNNReal_add (norm_nonneg x) (norm_nonneg y)]
        exact (NNReal.coe_le_coe.mpr hsup).trans_eq
          (Real.coe_toNNReal _ (add_nonneg (norm_nonneg x) (norm_nonneg y)))
      let d0 := u ^ 2 - u ^ 4 * ud ^ 2
      let C0 := ‖d0‖ + ‖u - u ^ 4 * ud ^ 3‖
      have hm1 : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
      have hC0_pos : 0 < max C0 1 := by positivity
      have hsucc : Tendsto (fun m : ℕ ↦ ‖(P - P ^ 2 * Pd) ^ (m + 1)‖ ^ ((m + 1 : ℕ) : ℝ)⁻¹)
          atTop (𝓝 0) := by
        refine squeeze_zero'
          (g := fun m : ℕ ↦ (max C0 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹ *
            (‖d0 ^ m‖ ^ (m : ℝ)⁻¹) ^ ((m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹))
          (.of_forall fun _ ↦ by positivity) ?_ ?_
        · filter_upwards [eventually_ne_atTop 0] with m hm0
          have hbound : ‖(P - P ^ 2 * Pd) ^ (m + 1)‖ ≤ max C0 1 * ‖d0 ^ m‖ := by
            rw [hpow (m + 1) (by omega), Nat.add_sub_cancel]
            calc ‖mat2 (d0 ^ (m + 1)) (d0 ^ m * (u - u ^ 4 * ud ^ 3)) 0 0‖
                ≤ ‖d0 ^ (m + 1)‖ + ‖d0 ^ m * (u - u ^ 4 * ud ^ 3)‖ := htop_row _ _
              _ ≤ ‖d0‖ * ‖d0 ^ m‖ + ‖d0 ^ m‖ * ‖u - u ^ 4 * ud ^ 3‖ := by
                  rw [pow_succ']
                  exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
              _ = C0 * ‖d0 ^ m‖ := by dsimp [C0]; ring
              _ ≤ max C0 1 * ‖d0 ^ m‖ :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          calc ‖(P - P ^ 2 * Pd) ^ (m + 1)‖ ^ ((m + 1 : ℕ) : ℝ)⁻¹
              ≤ (max C0 1 * ‖d0 ^ m‖) ^ ((m + 1 : ℕ) : ℝ)⁻¹ := by gcongr
            _ = (max C0 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹ *
                  (‖d0 ^ m‖ ^ (m : ℝ)⁻¹) ^ ((m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) := by
                rw [Real.mul_rpow hC0_pos.le (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
                  inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm0)]
        · have h1 : Tendsto (fun m : ℕ ↦ (max C0 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
            have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_nhds_zero_nat.comp hm1
            simpa [Function.comp_def] using
              ((Real.continuous_const_rpow hC0_pos.ne').tendsto' 0 1 (Real.rpow_zero _)).comp hinv
          have h3 : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
            have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
              have : (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) =ᶠ[atTop]
                  (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) := by
                filter_upwards [eventually_ne_atTop 0] with m _
                have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hpos]; ring
              rw [tendsto_congr' this]
              have hzero : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
                tendsto_one_div_atTop_nhds_zero_nat.comp hm1
              push_cast at hzero
              simpa using tendsto_const_nhds.sub hzero
            simpa [div_eq_mul_inv] using hlim
          have hpow : Tendsto (fun m : ℕ ↦
              (‖d0 ^ m‖ ^ (m : ℝ)⁻¹) ^ ((m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹))
              atTop (𝓝 ((0 : ℝ) ^ (1 : ℝ))) :=
            (ContinuousAt.tendsto (Real.continuousAt_rpow (p := (0, 1)) (Or.inr zero_lt_one))).comp
              (hqnil00.tendsto_norm_pow_rpow.prodMk_nhds h3)
          simpa using h1.mul hpow
      refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr ?_
      rw [Metric.tendsto_atTop] at hsucc ⊢
      intro ε hε
      obtain ⟨N0, hN0⟩ := hsucc ε hε
      refine ⟨N0 + 1, fun n hn ↦ ?_⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      exact hN0 m (by omega)
  have hP_inv : IsGDrazinInvertible P := ⟨Pd, hP_drazin⟩
  have hP_d : gDrazinInverse P = Pd := hP_drazin.eq_gDrazinInverse.symm
  let p := P * Pd
  have hp : IsIdempotentElem p := isIdempotentElem_mul_of_mul_self hP_drazin.2.1
  have hPp_comm : Commute P p := by
    rw [Commute, SemiconjBy]; dsimp [p]
    calc P * (P * Pd) = P * (Pd * P) := by rw [hP_drazin.1.eq]
      _ = (P * Pd) * P := by simp only [mul_assoc]
  have hPdQ : Pd * Q = 0 := by
    dsimp [Pd, Q]; rw [mat2_mul, mat2_zero]
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [pow_succ (ud : A) 1, pow_succ (ud : A) 2, mul_assoc (ud ^ 1) ud v, hud_v, mul_zero,
        zero_add, mul_assoc (ud ^ 2) ud (v * u), ← mul_assoc ud v u, hud_v, zero_mul, mul_zero]
    · rw [mul_zero, zero_add, pow_succ (ud : A) 2, mul_assoc (ud ^ 2) ud v, hud_v, mul_zero]
    · simp
    · simp
  have hpQ : p * Q = 0 := by dsimp [p]; rw [mul_assoc, hPdQ, mul_zero]
  have h1mpQ : (1 - p) * Q = Q := by rw [sub_mul, one_mul, hpQ, sub_zero]
  have hpP1mp : p * P * (1 - p) = 0 := by
    calc p * P * (1 - p) = P * p * (1 - p) := by rw [hPp_comm.eq]
      _ = P * (p - p * p) := by noncomm_ring
      _ = 0 := by rw [hp.eq, sub_self, mul_zero]
  have hpN2_1mp : p * N ^ 2 * (1 - p) = 0 := by
    rw [hN2_split, mul_add, add_mul, hpQ, zero_mul, add_zero]; exact hpP1mp
  have h22P_eq : (1 - p) * P * (1 - p) = P * gDrazinSpectralIdempotent P := by
    have h1mp_pi : 1 - p = gDrazinSpectralIdempotent P := by
      dsimp [p]; rw [gDrazinSpectralIdempotent_def, ← hP_d]
    rw [h1mp_pi]
    calc gDrazinSpectralIdempotent P * P * gDrazinSpectralIdempotent P
        = P * gDrazinSpectralIdempotent P * gDrazinSpectralIdempotent P := by
            rw [(commute_gDrazinSpectralIdempotent P).eq]
      _ = P * (gDrazinSpectralIdempotent P * gDrazinSpectralIdempotent P) := by
            simp only [mul_assoc]
      _ = P * gDrazinSpectralIdempotent P := by
            rw [(isIdempotentElem_gDrazinSpectralIdempotent P).eq]
  have h11 : IsGDrazinInvertible (p * N ^ 2 * p) := by
    rw [hN2_split, mul_add, add_mul, hpQ, zero_mul, add_zero]
    refine hP_inv.corner_of_mul_one_sub_eq_zero hp hpP1mp ?_
    rw [h22P_eq]
    exact ⟨0, (hP_inv.isQuasinilpotent_mul_gDrazinSpectralIdempotent).isGDrazinInverseOf_zero⟩
  have hQ_inv : IsGDrazinInvertible Q := by
    have hv_qnil : IsQuasinilpotent v := by
      dsimp [v]; rw [← hbp_comm.eq]; exact hb.isQuasinilpotent_mul_gDrazinSpectralIdempotent
    dsimp [Q]
    exact isGDrazinInvertible_lowerTriangular_of_bottomRight_qnil
      ⟨0, hv_qnil.isGDrazinInverseOf_zero⟩ hv_qnil
  have h22 : IsGDrazinInvertible ((1 - p) * N ^ 2 * (1 - p)) := by
    let X := (1 - p) * P * (1 - p)
    let Y := Q * (1 - p)
    rw [hN2_split, mul_add, add_mul, h1mpQ]
    have hX_inv : IsGDrazinInvertible X := by
      dsimp [X]; rw [h22P_eq]
      exact ⟨0, (hP_inv.isQuasinilpotent_mul_gDrazinSpectralIdempotent).isGDrazinInverseOf_zero⟩
    have hY_inv : IsGDrazinInvertible Y := by
      dsimp [Y]; rw [isGDrazinInvertible_mul_comm, h1mpQ]; exact hQ_inv
    have h1mp_eq : (1 : Matrix (Fin 2) (Fin 2) A) - p = mat2 up (-ud) 0 1 := by
      dsimp [p, P, Pd]; rw [mat2_one, mat2_mul, mat2_sub]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, sub_zero]
      · dsimp [up]; rw [gDrazinSpectralIdempotent_def]; congr 1
        calc u ^ 2 * ud ^ 2 = (u * (u * ud)) * ud := by
              rw [_root_.sq, _root_.sq]; simp only [mul_assoc]
          _ = u * (ud * u * ud) := by rw [hu_ud]; simp only [mul_assoc]
          _ = u * ud := by rw [hud_u_ud]
      · rw [hu2ud3, zero_sub ud]
    have hX_eq_mat : X = mat2 (u ^ 2 * up) (u * up) 0 0 := by
      dsimp [X]; rw [h1mp_eq]; dsimp [P]; rw [mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, mul_one]
      · calc up * u ^ 2 * up = (up * u) * (u * up) := by rw [_root_.sq]; simp only [mul_assoc]
          _ = (u * up) * (u * up) := by rw [← hup_comm.eq]
          _ = u * ((up * u) * up) := by simp only [mul_assoc]
          _ = u * ((u * up) * up) := by rw [← hup_comm.eq]
          _ = u ^ 2 * up := by rw [mul_assoc u up up, hup_idem.eq, ← mul_assoc, ← _root_.sq]
      · have h0 : up * u * ud = 0 := by
          rw [← hup_comm.eq]; dsimp [up]; rw [gDrazinSpectralIdempotent_def]
          rw [mul_assoc u (1 - u * ud) ud, hud.one_sub_mul_mul_self, mul_zero]
        calc up * u ^ 2 * (-ud) + up * u = -((up * u * ud) * u) + up * u := by
              rw [_root_.sq, mul_neg]
              congr 1; congr 1
              calc up * (u * u) * ud = up * (u * (u * ud)) := by simp only [mul_assoc]
                _ = up * (u * (ud * u)) := by rw [hu_ud]
                _ = (up * u * ud) * u := by simp only [mul_assoc]
          _ = u * up := by rw [h0, zero_mul, neg_zero, zero_add, hup_comm.symm.eq]
    have hXY_eq : X * Y = mat2 0 (-(u ^ 2 * v + u * v * u) * ud + u * v) 0 0 := by
      dsimp [Y]; rw [← mul_assoc X Q (1 - p), hX_eq_mat, h1mp_eq]; dsimp [Q]
      rw [mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one,
        mul_neg]
      · calc (u ^ 2 * up * v + u * up * (v * u)) * up
            = u * ((u * up) * v * up) + ((u * up) * v) * (u * up) := by
                rw [_root_.sq]; simp only [mul_assoc]; noncomm_ring
          _ = u * (up * ((u * v) * up)) + (up * ((u * v) * up)) * u := by
                rw [hup_comm.eq]; simp only [mul_assoc]
          _ = 0 := by rw [huv_up, mul_zero, mul_zero, zero_mul, add_zero]
      · have hupv : u * up * v = u * v := by
          dsimp [up]; rw [gDrazinSpectralIdempotent_def]
          calc u * (1 - u * ud) * v = u * v - u * (u * (ud * v)) := by noncomm_ring
            _ = u * v := by rw [hud_v, mul_zero, mul_zero, sub_zero]
        have hu2upv : u ^ 2 * up * v = u ^ 2 * v := by
          rw [_root_.sq, mul_assoc u u up, mul_assoc u (u * up) v, hupv, ← mul_assoc, ← _root_.sq]
        rw [hu2upv, ← mul_assoc (u * up) v u, hupv, neg_mul]
      · exact neg_zero
    have hcv : (-(u ^ 2 * v + u * v * u) * ud + u * v) * v = 0 := by
      have huv2 : u * v * v = 0 := by
        have hdecomp : v = (up + u * ud) * v := by
          dsimp [up]; rw [gDrazinSpectralIdempotent_def, sub_add_cancel, one_mul]
        calc u * v * v = (u * v) * ((up + u * ud) * v) := by conv_lhs => enter [2]; rw [hdecomp]
          _ = (u * v * up) * v + u * v * u * (ud * v) := by noncomm_ring
          _ = 0 := by rw [huv_up, zero_mul, hud_v, mul_zero, add_zero]
      rw [add_mul, mul_assoc (-(u ^ 2 * v + u * v * u)) ud v, hud_v, mul_zero, zero_add, huv2]
    have hXYQ : X * Y * Q = 0 := by
      rw [hXY_eq]; dsimp [Q]; rw [mat2_mul, mat2_zero]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [zero_mul, mul_zero, add_zero, zero_add]
      exacts [by rw [← mul_assoc _ v u, hcv, zero_mul], hcv]
    refine hX_inv.add_of_mul_sq_eq_zero_of_mul_mul_eq_zero hY_inv
      (by rw [_root_.sq, ← mul_assoc X Y Y]; dsimp [Y]; rw [← mul_assoc (X * Y) Q, hXYQ, zero_mul])
      (by rw [hXY_eq, hX_eq_mat, mat2_mul, mat2_zero]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp)
  exact isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero hp hpN2_1mp h11 h22
end Section2
end Papers.arxiv_2203_07568
