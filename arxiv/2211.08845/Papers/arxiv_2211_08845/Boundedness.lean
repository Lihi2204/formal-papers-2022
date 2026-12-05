/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma and Ajay K. Sharma,
   "Compact and order bounded sum of weighted differentiation composition operators",
   arXiv:2211.08845v1, https://arxiv.org/abs/2211.08845. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08845.KernelEstimates

/-!
# Boundedness of $S_{\vec{u},\tau}^n$ (Section 3, Theorem 1)

This module formalizes Section 3 of Aakriti Sharma and Ajay K. Sharma,
*"Compact and order bounded sum of weighted differentiation composition operators"*
(`arXiv:2211.08845v1`), characterizing boundedness of $S_{\vec{u},\tau}^n : X \to H_\nu^\infty$:

1. **Part (A) (`theorem_1A_hInfty`, `theorem_1A_growth`)**: equivalence of conditions
   `(a) ↔ (b) ↔ (c) ↔ (d) ↔ (e)` for $X = H^\infty(\mathbb{D})$ ($\gamma = 0$) and
   $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$, $\gamma = \alpha$).
2. **Part (B) (`theorem_1B_bergman`, `theorem_1B_hardy`)**: equivalence of conditions
   `(a) ↔ (b) ↔ (c) ↔ (d)` for $X = A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$, $\alpha > -1$,
   $\gamma = (\alpha + 2)/p$) and $X = H^p(\mathbb{D})$ ($0 < p < \infty$, $\gamma = 1/p$).

## Main declarations

* `Papers.arxiv_2211_08845.MapsIntoWeightedBanachBounded`
* `Papers.arxiv_2211_08845.HasBoundedMoebiusTestNorm`
* `Papers.arxiv_2211_08845.HasBoundedMonomialWeightedNorm`
* `Papers.arxiv_2211_08845.theorem_1A_hInfty`
* `Papers.arxiv_2211_08845.theorem_1A_growth`
* `Papers.arxiv_2211_08845.theorem_1B_bergman`
* `Papers.arxiv_2211_08845.theorem_1B_hardy`

## Source correspondence

* `Sum_of_WCO.tex` (`arXiv:2211.08845v1`):
  - Section 3, Theorem 1 (, lines 146–314):
    - Part (A) (`(a)–(e)`): `theorem_1A_hInfty`, `theorem_1A_growth`.
    - Part (B) (`(a)–(d)`): `theorem_1B_bergman`, `theorem_1B_hardy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08845

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-- Condition (a) of Theorem 1: $S_{\vec{u},\tau}^n$ maps $X$ into $H_\nu^\infty(\mathbb{D})$ as a
bounded operator. -/
def MapsIntoWeightedBanachBounded {X : Type*} [FunLike X ℂ ℂ] [Bornology X]
    (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ) (ν : ℂ → ℝ) [IsDiskWeight ν] : Prop :=
  ∃ T : X → DiskWeightedBanachSpace ν,
    (∀ (f : X) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z) ∧ IsBoundedDiskOperator T

/-- Condition (d) of Theorem 1: $\sup_{a \in \mathbb{D}} \|S_{\vec{u},\tau}^n(f_a \sigma_a^k)
\|_{H_\nu^\infty} < \infty$ for all $0 \le k \le n$. -/
def HasBoundedMoebiusTestNorm (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ)
    (n : ℕ) : Prop :=
  ∀ k ≤ n, ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℂ), a ∈ ball (0 : ℂ) 1 →
    ∀ z ∈ ball (0 : ℂ) 1,
      ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a) z‖ ≤ M

/-- Repaired condition (e) of Theorem 1:
$\sup_{m \in \mathbb{N}} \max(1, m^\gamma) \|S_{\vec{u},\tau}^n(p_m)\|_{H_\nu^\infty} < \infty$
where $p_m(z) = z^m$ (including $m = 0$ when $\gamma > 0$). -/
def HasBoundedMonomialWeightedNorm (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ)
    (n : ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
    ν z * (max 1 ((m : ℝ) ^ γ) * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖) ≤ M

/-- Congruence of `sumWeightedDiffComp` when two functions agree on `Metric.ball (0 : ℂ) 1`. -/
theorem sumWeightedDiffComp_congr_ball (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) (n : ℕ) {f g : ℂ → ℂ}
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, f w = g w) (z : ℂ) :
    sumWeightedDiffComp u τ n f z = sumWeightedDiffComp u τ n g z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp only [sumWeightedDiffComp_apply_of_mem _ _ _ _ hz]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hτz : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
    have hev : f =ᶠ[𝓝 (τ z)] g :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hτz) hfg
    exact hev.iteratedDeriv_eq k
  · simp [hz]

/-- Implication `(d) ⇒ (c)` in Theorem 1 (lines 230–301 of `Sum_of_WCO.tex`), proved by
downward induction from $k = n$ to $k = 0$ using the Möbius test functions
$g_k = f_{\tau(z)} \sigma_{\tau(z)}^k$. -/
theorem boundedness_d_imp_c {ν : ℂ → ℝ} [IsDiskWeight ν] (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) (n : ℕ)
    (hderiv : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ n →
      ∀ (a : ℂ), a ∈ ball (0 : ℂ) 1 → ∀ (i : ℕ), i ≤ n →
        ∀ w ∈ ball (0 : ℂ) 1,
          ‖iteratedDeriv i (diskKernelMoebiusPow γ k a) w‖ ≤
            C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + γ)))
    (hd : HasBoundedMoebiusTestNorm ν u τ γ n) :
    ∀ k ≤ n, HasBoundedDiskWeightQuotient ν u τ γ k := by
  obtain ⟨C, hC0, hderiv⟩ := hderiv
  suffices hdown : ∀ d : ℕ, d ≤ n → HasBoundedDiskWeightQuotient ν u τ γ (n - d) by
    intro k hk
    have heq : n - (n - k) = k := Nat.sub_sub_self hk
    rw [← heq]
    exact hdown (n - k) (Nat.sub_le n k)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd_le
    cases d with
    | zero =>
      rw [Nat.sub_zero]
      obtain ⟨Mn, hMn0, hMn⟩ := hd n le_rfl
      refine ⟨Mn / (n.factorial : ℝ), div_nonneg hMn0 (Nat.cast_nonneg _), fun z hz ↦ ?_⟩
      have hτz : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
      have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
      have hS_eq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ n (τ z)) z =
          u n z * iteratedDeriv n (diskKernelMoebiusPow γ n (τ z)) (τ z) := by
        rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz, Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range n,
            u i z * iteratedDeriv i (diskKernelMoebiusPow γ n (τ z)) (τ z) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hin : i < n := Finset.mem_range.mp hi
          rw [iteratedDeriv_diskKernelMoebiusPow_self_of_lt γ hin hτz, mul_zero]
        rw [hzero, zero_add]
      have hnorm_eq :
          ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ n (τ z)) z‖ =
            (n.factorial : ℝ) * diskWeightQuotient ν u τ γ n z := by
        rw [hS_eq, norm_mul, norm_iteratedDeriv_diskKernelMoebiusPow_self γ n hτz,
          diskWeightQuotient_def]
        ring
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      rw [le_div_iff₀' hfac_pos, ← hnorm_eq]
      exact hMn (τ z) hτz z hz
    | succ d =>
      set k : ℕ := n - (d + 1)
      have hk_le : k ≤ n := Nat.sub_le n (d + 1)
      have hhigher : ∀ i : ℕ, k < i → i ≤ n → HasBoundedDiskWeightQuotient ν u τ γ i := by
        intro i hki hin
        have heq : n - (n - i) = i := Nat.sub_sub_self hin
        rw [← heq]
        exact ih (n - i) (by omega) (by omega)
      choose Mi hMi0 hMi using fun i (hi : k < i ∧ i ≤ n) ↦ hhigher i hi.1 hi.2
      obtain ⟨Mk_test, hMk_test0, hMk_test⟩ := hd k hk_le
      set B : ℝ :=
        Mk_test + ∑ i ∈ Finset.Ioc k n, C * (if hi : k < i ∧ i ≤ n then Mi i hi else 0)
      have hB0 : 0 ≤ B := by
        refine add_nonneg hMk_test0 (Finset.sum_nonneg fun i _ ↦ ?_)
        split_ifs with hi
        · exact mul_nonneg hC0.le (hMi0 i hi)
        · exact mul_nonneg hC0.le le_rfl
      refine ⟨B / (k.factorial : ℝ), div_nonneg hB0 (Nat.cast_nonneg _), fun z hz ↦ ?_⟩
      have hτz : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
      have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
      have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
      have hsplit : sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z =
          u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z) +
            ∑ i ∈ (Finset.range (n + 1)).erase k,
              u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) := by
        rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz, ← Finset.add_sum_erase _ _ hk_mem]
      have htri : ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ ≤
          ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z‖ +
            ‖∑ i ∈ (Finset.range (n + 1)).erase k,
              u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
        have heq : u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z) =
            sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z -
              ∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) := by
          rw [hsplit, add_sub_cancel_right]
        rw [heq]
        exact norm_sub_le _ _
      have htail_bound :
          ν z * ‖∑ i ∈ (Finset.range (n + 1)).erase k,
              u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ ≤
            ∑ i ∈ Finset.Ioc k n, C * (if hi : k < i ∧ i ≤ n then Mi i hi else 0) := by
        have hsub_eq : (Finset.range (n + 1)).erase k =
            Finset.range k ∪ Finset.Ioc k n := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdisj : Disjoint (Finset.range k) (Finset.Ioc k n) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_range, Finset.mem_Ioc] at hi1 hi2
          omega
        rw [hsub_eq, Finset.sum_union hdisj]
        have hlow_zero : ∑ i ∈ Finset.range k,
            u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [iteratedDeriv_diskKernelMoebiusPow_self_of_lt γ (Finset.mem_range.mp hi) hτz,
            mul_zero]
        rw [hlow_zero, zero_add]
        calc ν z * ‖∑ i ∈ Finset.Ioc k n,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖
            ≤ ν z * ∑ i ∈ Finset.Ioc k n,
                ‖u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
              gcongr
              exact norm_sum_le _ _
          _ = ∑ i ∈ Finset.Ioc k n,
                ν z * (‖u i z‖ * ‖iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul]
          _ ≤ ∑ i ∈ Finset.Ioc k n,
                C * (if hi : k < i ∧ i ≤ n then Mi i hi else 0) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi' : k < i ∧ i ≤ n := Finset.mem_Ioc.mp hi
              rw [dite_eq_left_of_eq_true (eq_true hi')]
              have hd_i := hderiv k hk_le (τ z) hτz i hi'.2 (τ z) hτz
              calc ν z * (‖u i z‖ * ‖iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖)
                  ≤ ν z * (‖u i z‖ * (C * (1 - ‖τ z‖ ^ 2) ^ (-((i : ℝ) + γ)))) := by gcongr
                _ = C * diskWeightQuotient ν u τ γ i z := by
                    rw [diskWeightQuotient_def]
                    ring
                _ ≤ C * Mi i hi' := by
                    gcongr
                    exact hMi i hi' z hz
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      rw [le_div_iff₀' hfac_pos]
      have hnorm_lhs : (k.factorial : ℝ) * diskWeightQuotient ν u τ γ k z =
          ν z * ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
        rw [norm_mul, norm_iteratedDeriv_diskKernelMoebiusPow_self γ k hτz, diskWeightQuotient_def]
        ring
      rw [hnorm_lhs]
      calc ν z * ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖
          ≤ ν z * (‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z‖ +
              ‖∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖) := by
            gcongr
        _ = ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z‖ +
              ν z * ‖∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by ring
        _ ≤ Mk_test + ∑ i ∈ Finset.Ioc k n,
              C * (if hi : k < i ∧ i ≤ n then Mi i hi else 0) :=
            add_le_add (hMk_test (τ z) hτz z hz) htail_bound

/-- Implication `(b) ⇒ (a)` in Theorem 1: constructs the bounded operator
$S_{\vec{u},\tau}^n : X \to H_\nu^\infty(\mathbb{D})$ from `HasBoundedDiskWeightSum`. -/
theorem boundedness_b_imp_a {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X] [Bornology X]
    [FunLike X ℂ ℂ] {ν : ℂ → ℝ} [IsDiskWeight ν] {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ)
    (hX_holo : ∀ f : X, DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hX_zero : ∀ z : ℂ, (0 : X) z = 0)
    (hX_smul : ∀ (c : ℂ) (f : X) (z : ℂ), (c • f) z = c * f z)
    (hX_bdd : ∀ s : Set X, Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ C)
    (hX_norm_nonneg : ∀ x : X, 0 ≤ ‖x‖)
    (hX_norm_zero : ∀ x : X, ‖x‖ = 0 → x = 0)
    (hX_norm_smul : ∀ (c : ℂ) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖)
    (hX_tri : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : X, ‖x - y‖ ≤ K * (‖x‖ + ‖y‖))
    (hderiv : ∃ C : ℝ, 0 < C ∧ ∀ (f : X) (k : ℕ), k ≤ n →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv k f z‖ ≤ C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)))
    (hb : HasBoundedDiskWeightSum ν u τ γ n) :
    MapsIntoWeightedBanachBounded (X := X) u τ n ν := by
  obtain ⟨C, hC0, hderiv⟩ := hderiv
  obtain ⟨M, hM0, hM⟩ := hb
  have hbound : ∀ (f : X) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
      ν z * ‖sumWeightedDiffComp u τ n f z‖ ≤ C * M * ‖f‖ := by
    intro f z hz
    have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
    rw [sumWeightedDiffComp_apply_of_mem u τ n f hz]
    calc ν z * ‖∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k f (τ z)‖
        ≤ ν z * ∑ k ∈ Finset.range (n + 1), ‖u k z * iteratedDeriv k f (τ z)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (n + 1), ν z * (‖u k z‖ * ‖iteratedDeriv k f (τ z)‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul]
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ν z * (‖u k z‖ * (C * ‖f‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hdk := hderiv f k hk_le (τ z) (hτ.mapsTo hz)
          gcongr
      _ = (C * ‖f‖) * ∑ k ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ k z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [diskWeightQuotient_def]
          ring
      _ ≤ (C * ‖f‖) * M := by
          gcongr
          · exact mul_nonneg hC0.le (hX_norm_nonneg f)
          · exact hM z hz
      _ = C * M * ‖f‖ := by ring
  let T : X → DiskWeightedBanachSpace ν := fun f ↦
    sumWeightedDiffCompWeighted u τ n ν hu hτ f (hX_holo f) (hbound f)
  have hT_apply : ∀ (f : X) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z := by
    intro f z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact sumWeightedDiffCompWeighted_apply_of_mem u τ n ν hu hτ f (hX_holo f) (hbound f) hz
    · rw [sumWeightedDiffCompWeighted_apply_of_notMem u τ n ν hu hτ f (hX_holo f) (hbound f) hz,
        sumWeightedDiffComp_apply_of_notMem u τ n f hz]
  refine ⟨T, hT_apply, ?_⟩
  rw [isBoundedDiskOperator_iff_norm_le]
  · refine ⟨C * M, mul_nonneg hC0.le hM0, fun f ↦ ?_⟩
    exact norm_sumWeightedDiffCompWeighted_le u τ n ν hu hτ f (hX_holo f) (hbound f)
  · ext z
    rw [hT_apply 0 z, DiskWeightedBanachSpace.zero_apply]
    have h0fun : ((0 : X) : ℂ → ℂ) = 0 := by
      ext w
      exact hX_zero w
    rw [h0fun, sumWeightedDiffComp_zero]
    rfl
  · intro c f
    ext z
    rw [hT_apply (c • f) z, DiskWeightedBanachSpace.smul_apply, hT_apply f z]
    have hcfun : ((c • f : X) : ℂ → ℂ) = c • (f : ℂ → ℂ) := by
      ext w
      exact hX_smul c f w
    rw [hcfun]
    exact sumWeightedDiffComp_smul u τ n c f z
  · exact hX_bdd
  · exact hX_norm_nonneg
  · exact hX_norm_zero
  · exact hX_norm_smul
  · exact hX_tri

/-- Theorem 1, Part (A) for $X = H^\infty(\mathbb{D})$ ($\gamma = 0$):
conditions `(a)`, `(b)`, `(c)`, `(d)`, and `(e)` are pairwise equivalent. -/
theorem theorem_1A_hInfty {ν : ℂ → ℝ} [IsDiskWeight ν] {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) :
    List.TFAE
      [ MapsIntoWeightedBanachBounded (X := DiskHInftySpace) u τ n ν
      , HasBoundedDiskWeightSum ν u τ 0 n
      , ∀ k ≤ n, HasBoundedDiskWeightQuotient ν u τ 0 k
      , HasBoundedMoebiusTestNorm ν u τ 0 n
      , HasBoundedMonomialWeightedNorm ν u τ 0 n ] := by
  tfae_have 1 → 5 := by
    rintro ⟨T, hT_apply, hT_bdd⟩
    rw [isBoundedDiskOperator_iff_norm_le] at hT_bdd
    · obtain ⟨C, hC0, hC⟩ := hT_bdd
      refine ⟨C, hC0, fun m z hz ↦ ?_⟩
      have heq : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z =
          sumWeightedDiffComp u τ n (DiskHInftySpace.monomial m) z :=
        sumWeightedDiffComp_congr_ball u hτ n
          (fun w hw ↦ (DiskHInftySpace.monomial_apply_of_mem m hw).symm) z
      rw [Real.rpow_zero, max_self, one_mul, heq, ← hT_apply]
      calc ν z * ‖T (DiskHInftySpace.monomial m) z‖
          ≤ ‖T (DiskHInftySpace.monomial m)‖ :=
            DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz
        _ ≤ C * ‖DiskHInftySpace.monomial m‖ := hC _
        _ = C := by rw [DiskHInftySpace.norm_monomial, mul_one]
    · ext z
      rw [hT_apply 0 z, DiskWeightedBanachSpace.zero_apply]
      have h0 : ((0 : DiskHInftySpace) : ℂ → ℂ) = 0 := by
        ext w; exact DiskWeightedBanachSpace.zero_apply w
      rw [h0, sumWeightedDiffComp_zero]; rfl
    · intro c f
      ext z
      rw [hT_apply (c • f) z, DiskWeightedBanachSpace.smul_apply, hT_apply f z]
      have hcf : ((c • f : DiskHInftySpace) : ℂ → ℂ) = c • (f : ℂ → ℂ) := by
        ext w; exact DiskWeightedBanachSpace.smul_apply c f w
      rw [hcf]
      exact sumWeightedDiffComp_smul u τ n c f z
    · intro (s : Set DiskHInftySpace)
      exact Metric.isBounded_iff.trans (by simp only [dist_eq_norm])
    · intro (f : DiskHInftySpace)
      exact norm_nonneg f
    · intro f hf
      exact norm_eq_zero.mp hf
    · intro c f
      exact norm_smul c f
    · exact ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
  tfae_have 5 → 4 := by
    rintro ⟨M, hM0, hM⟩ k hk
    refine ⟨(3 : ℝ) ^ k * M, mul_nonneg (by positivity) hM0, fun a ha z hz ↦ ?_⟩
    have hν_pos : 0 < ν z := IsDiskWeight.pos hz
    have hpt := norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_zero u hτ n k ha hz
      (div_nonneg hM0 hν_pos.le) fun m ↦ ?_
    · calc ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow 0 k a) z‖
          ≤ ν z * ((3 : ℝ) ^ k * (M / ν z)) := by gcongr
        _ = (3 : ℝ) ^ k * M := by field_simp [hν_pos.ne']
    · rw [le_div_iff₀' hν_pos]
      have h1 := hM m z hz
      rw [Real.rpow_zero, max_self, one_mul] at h1
      exact h1
  tfae_have 4 → 3 := by
    refine boundedness_d_imp_c u hτ 0 n ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_hInfty n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ ?_⟩
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow 0 k a) w =
        iteratedDeriv i (DiskHInftySpace.kernelMoebiusPow k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (DiskHInftySpace.kernelMoebiusPow_apply_of_mem k ha hu').symm
    rw [hcongr]
    calc ‖iteratedDeriv i (DiskHInftySpace.kernelMoebiusPow k ha) w‖
        ≤ C * ‖DiskHInftySpace.kernelMoebiusPow k ha‖ * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 0)) :=
          hC _ i hi w hw
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 0)) := by
          gcongr
          · exact Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
          · exact DiskHInftySpace.norm_kernelMoebiusPow_le k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 0)) := by ring
  tfae_have 3 ↔ 2 := (hasBoundedDiskWeightSum_iff_forall u hτ 0 n).symm
  tfae_have 2 → 1 :=
    boundedness_b_imp_a (X := DiskHInftySpace) hu hτ 0
      (fun f ↦ f.differentiableOn) (fun z ↦ DiskWeightedBanachSpace.zero_apply z)
      (fun c f z ↦ DiskWeightedBanachSpace.smul_apply c f z)
      (fun _ ↦ Metric.isBounded_iff.trans (by simp only [dist_eq_norm]))
      (fun f ↦ norm_nonneg f) (fun _ h ↦ norm_eq_zero.mp h)
      (fun c f ↦ norm_smul c f) ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
      (lemma_2_deriv_bound_hInfty n)
  tfae_finish

/-- Theorem 1, Part (A) for $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$,
$\gamma = \alpha$): conditions `(a)`, `(b)`, `(c)`, `(d)`, and `(e)` are pairwise equivalent. -/
theorem theorem_1A_growth {ν : ℂ → ℝ} [IsDiskWeight ν] {α : ℝ} (hα : 0 < α)
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) :
    List.TFAE
      [ MapsIntoWeightedBanachBounded (X := DiskGrowthSpace α) u τ n ν
      , HasBoundedDiskWeightSum ν u τ α n
      , ∀ k ≤ n, HasBoundedDiskWeightQuotient ν u τ α k
      , HasBoundedMoebiusTestNorm ν u τ α n
      , HasBoundedMonomialWeightedNorm ν u τ α n ] := by
  set Cmon : ℝ := max 1 ((2 : ℝ) ^ (2 * α) * ((Nat.ceil α).factorial : ℝ))
  have hCmon_pos : 0 < Cmon := by positivity
  tfae_have 1 → 5 := by
    rintro ⟨T, hT_apply, hT_bdd⟩
    rw [isBoundedDiskOperator_iff_norm_le] at hT_bdd
    · obtain ⟨C, hC0, hC⟩ := hT_bdd
      refine ⟨C * Cmon, mul_nonneg hC0 hCmon_pos.le, fun m z hz ↦ ?_⟩
      have heq : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z =
          sumWeightedDiffComp u τ n (DiskGrowthSpace.monomial α hα.le m) z :=
        sumWeightedDiffComp_congr_ball u hτ n
          (fun w hw ↦ (DiskGrowthSpace.monomial_apply_of_mem α hα.le m hw).symm) z
      rw [heq, ← hT_apply]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.cast_zero, Real.zero_rpow hα.ne', max_eq_left zero_le_one, one_mul]
        calc ν z * ‖T (DiskGrowthSpace.monomial α hα.le 0) z‖
            ≤ ‖T (DiskGrowthSpace.monomial α hα.le 0)‖ :=
              DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz
          _ ≤ C * ‖DiskGrowthSpace.monomial α hα.le 0‖ := hC _
          _ ≤ C * 1 := by
              gcongr
              exact DiskGrowthSpace.norm_monomial_le_one α hα.le 0
          _ ≤ C * Cmon := by
              gcongr
              exact le_max_left _ _
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hmax : max 1 ((m : ℝ) ^ α) = (m : ℝ) ^ α :=
          max_eq_right (Real.one_le_rpow hm_ge1 hα.le)
        rw [hmax]
        have h1 : ν z * ‖T (DiskGrowthSpace.monomial α hα.le m) z‖ ≤
            C * Cmon * (m : ℝ) ^ (-α) := by
          calc ν z * ‖T (DiskGrowthSpace.monomial α hα.le m) z‖
              ≤ ‖T (DiskGrowthSpace.monomial α hα.le m)‖ :=
                DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz
            _ ≤ C * ‖DiskGrowthSpace.monomial α hα.le m‖ := hC _
            _ ≤ C * ((2 : ℝ) ^ (2 * α) * ((Nat.ceil α).factorial : ℝ) * (m : ℝ) ^ (-α)) := by
                gcongr
                exact DiskGrowthSpace.norm_monomial_le_of_pos α hα.le hm1
            _ ≤ C * (Cmon * (m : ℝ) ^ (-α)) := by
                gcongr
                exact le_max_right _ _
            _ = C * Cmon * (m : ℝ) ^ (-α) := by ring
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        calc ν z * ((m : ℝ) ^ α *
              ‖T (DiskGrowthSpace.monomial α hα.le m) z‖)
            = (m : ℝ) ^ α * (ν z * ‖T (DiskGrowthSpace.monomial α hα.le m) z‖) := by ring
          _ ≤ (m : ℝ) ^ α * (C * Cmon * (m : ℝ) ^ (-α)) := by gcongr
          _ = C * Cmon * ((m : ℝ) ^ α * (m : ℝ) ^ (-α)) := by ring
          _ = C * Cmon := by
              rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    · ext z
      rw [hT_apply 0 z, DiskWeightedBanachSpace.zero_apply]
      have h0 : ((0 : DiskGrowthSpace α) : ℂ → ℂ) = 0 := by
        ext w; exact DiskWeightedBanachSpace.zero_apply w
      rw [h0, sumWeightedDiffComp_zero]; rfl
    · intro c f
      ext z
      rw [hT_apply (c • f) z, DiskWeightedBanachSpace.smul_apply, hT_apply f z]
      have hcf : ((c • f : DiskGrowthSpace α) : ℂ → ℂ) = c • (f : ℂ → ℂ) := by
        ext w; exact DiskWeightedBanachSpace.smul_apply c f w
      rw [hcf]
      exact sumWeightedDiffComp_smul u τ n c f z
    · intro (s : Set (DiskGrowthSpace α))
      exact Metric.isBounded_iff.trans (by simp only [dist_eq_norm])
    · intro (f : DiskGrowthSpace α)
      exact norm_nonneg f
    · intro f hf
      exact norm_eq_zero.mp hf
    · intro c f
      exact norm_smul c f
    · exact ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
  tfae_have 5 → 4 := by
    rintro ⟨M, hM0, hM⟩ k hk
    refine ⟨M + (2 : ℝ) ^ (α + 1) * Real.exp α * (3 : ℝ) ^ k * M,
      by positivity, fun a ha z hz ↦ ?_⟩
    have hν_pos : 0 < ν z := IsDiskWeight.pos hz
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have ha_sq_le1 : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    have hpt := norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_pos u hτ n hα k ha hz
      (div_nonneg hM0 hν_pos.le) fun m ↦ ?_
    · have h0_bound : ν z * ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ ≤ M := by
        have h0 := hM 0 z hz
        simp only [Nat.cast_zero, Real.zero_rpow hα.ne', max_eq_left zero_le_one, one_mul,
          pow_zero] at h0
        exact h0
      calc ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow α k a) z‖
          ≤ ν z * (‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ α *
              ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
              (2 : ℝ) ^ (α + 1) * Real.exp α * (3 : ℝ) ^ k * (M / ν z)) := by gcongr
        _ = ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ α *
              (ν z * ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖) +
              (2 : ℝ) ^ (α + 1) * Real.exp α * (3 : ℝ) ^ k * M := by
              field_simp [hν_pos.ne']
        _ ≤ 1 ^ k * 1 * M + (2 : ℝ) ^ (α + 1) * Real.exp α * (3 : ℝ) ^ k * M := by
              gcongr
              exact Real.rpow_le_one ha_pos.le ha_sq_le1 hα.le
        _ = M + (2 : ℝ) ^ (α + 1) * Real.exp α * (3 : ℝ) ^ k * M := by ring
    · rw [le_div_iff₀' hν_pos]
      have hm_le : (m : ℝ) ^ α ≤ max 1 ((m : ℝ) ^ α) := le_max_right _ _
      calc ν z * ((m : ℝ) ^ α * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖)
          ≤ ν z * (max 1 ((m : ℝ) ^ α) *
              ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖) := by gcongr
        _ ≤ M := hM m z hz
  tfae_have 4 → 3 := by
    refine boundedness_d_imp_c u hτ α n ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_growth hα.le n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ ?_⟩
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow α k a) w =
        iteratedDeriv i (DiskGrowthSpace.kernelMoebiusPow hα.le k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (DiskGrowthSpace.kernelMoebiusPow_apply_of_mem hα.le k ha hu').symm
    rw [hcongr]
    calc ‖iteratedDeriv i (DiskGrowthSpace.kernelMoebiusPow hα.le k ha) w‖
        ≤ C * ‖DiskGrowthSpace.kernelMoebiusPow hα.le k ha‖ *
            (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := hC _ i hi w hw
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := by
          gcongr
          · exact Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
          · exact DiskGrowthSpace.norm_kernelMoebiusPow_le hα.le k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := by ring
  tfae_have 3 ↔ 2 := (hasBoundedDiskWeightSum_iff_forall u hτ α n).symm
  tfae_have 2 → 1 :=
    boundedness_b_imp_a (X := DiskGrowthSpace α) hu hτ α
      (fun f ↦ f.differentiableOn) (fun z ↦ DiskWeightedBanachSpace.zero_apply z)
      (fun c f z ↦ DiskWeightedBanachSpace.smul_apply c f z)
      (fun _ ↦ Metric.isBounded_iff.trans (by simp only [dist_eq_norm]))
      (fun f ↦ norm_nonneg f) (fun _ h ↦ norm_eq_zero.mp h)
      (fun c f ↦ norm_smul c f) ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
      (lemma_2_deriv_bound_growth hα.le n)
  tfae_finish

/-- Theorem 1, Part (B) for $X = A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$,
$\alpha > -1$, $\gamma = (\alpha + 2)/p$): conditions `(a)`, `(b)`, `(c)`, and `(d)` are
pairwise equivalent. -/
theorem theorem_1B_bergman {ν : ℂ → ℝ} [IsDiskWeight ν] {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) :
    List.TFAE
      [ MapsIntoWeightedBanachBounded (X := NormalizedWeightedBergmanSpace p α) u τ n ν
      , HasBoundedDiskWeightSum ν u τ ((α + 2) / p) n
      , ∀ k ≤ n, HasBoundedDiskWeightQuotient ν u τ ((α + 2) / p) k
      , HasBoundedMoebiusTestNorm ν u τ ((α + 2) / p) n ] := by
  have hK_nn : 0 ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) := by positivity
  tfae_have 1 → 4 := by
    rintro ⟨T, hT_apply, hT_bdd⟩ k hk
    rw [isBoundedDiskOperator_iff_norm_le] at hT_bdd
    · obtain ⟨C, hC0, hC⟩ := hT_bdd
      refine ⟨C, hC0, fun a ha z hz ↦ ?_⟩
      have heq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow ((α + 2) / p) k a) z =
          sumWeightedDiffComp u τ n
            (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha) z :=
        sumWeightedDiffComp_congr_ball u hτ n
          (fun w hw ↦
            (NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem hp hα k ha hw).symm) z
      rw [heq, ← hT_apply]
      calc ν z * ‖T (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha) z‖
          ≤ ‖T (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha)‖ :=
            DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz
        _ ≤ C * ‖NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha‖ := hC _
        _ ≤ C * 1 := by
            gcongr
            exact NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le hp hα k ha
        _ = C := mul_one C
    · ext z
      rw [hT_apply 0 z, DiskWeightedBanachSpace.zero_apply]
      have h0 : ((0 : NormalizedWeightedBergmanSpace p α) : ℂ → ℂ) = 0 := by
        ext w; exact NormalizedWeightedBergmanSpace.zero_apply w
      rw [h0, sumWeightedDiffComp_zero]; rfl
    · intro c f
      ext z
      rw [hT_apply (c • f) z, DiskWeightedBanachSpace.smul_apply, hT_apply f z]
      have hcf : ((c • f : NormalizedWeightedBergmanSpace p α) : ℂ → ℂ) = c • (f : ℂ → ℂ) := by
        ext w; exact NormalizedWeightedBergmanSpace.smul_apply c f w
      rw [hcf]
      exact sumWeightedDiffComp_smul u τ n c f z
    · intro s
      exact NormalizedWeightedBergmanSpace.isBounded_iff
    · intro f
      exact NormalizedWeightedBergmanSpace.norm_nonneg f
    · intro f hf
      exact (NormalizedWeightedBergmanSpace.norm_eq_zero hp hα).mp hf
    · intro c f
      exact NormalizedWeightedBergmanSpace.norm_smul c f
    · exact ⟨max 2 ((2 : ℝ) ^ (1 / p - 1)), hK_nn,
        fun x y ↦ NormalizedWeightedBergmanSpace.norm_sub_le_general x 0 y |>.trans (by
          rw [sub_zero, zero_sub, NormalizedWeightedBergmanSpace.norm_neg])⟩
  tfae_have 4 → 3 := by
    refine boundedness_d_imp_c u hτ ((α + 2) / p) n ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_bergman hp hα n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ ?_⟩
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow ((α + 2) / p) k a) w =
        iteratedDeriv i (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem hp hα k ha hu').symm
    rw [hcongr]
    calc ‖iteratedDeriv i (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha) w‖
        ≤ C * ‖NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha‖ *
            (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := hC _ i hi w hw
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := by
          gcongr
          · exact Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
          · exact NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le hp hα k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := by ring
  tfae_have 3 ↔ 2 := (hasBoundedDiskWeightSum_iff_forall u hτ ((α + 2) / p) n).symm
  tfae_have 2 → 1 :=
    boundedness_b_imp_a (X := NormalizedWeightedBergmanSpace p α) hu hτ ((α + 2) / p)
      (fun f ↦ f.differentiableOn) (fun z ↦ NormalizedWeightedBergmanSpace.zero_apply z)
      (fun c f z ↦ NormalizedWeightedBergmanSpace.smul_apply c f z)
      (fun _ ↦ NormalizedWeightedBergmanSpace.isBounded_iff)
      (fun f ↦ NormalizedWeightedBergmanSpace.norm_nonneg f)
      (fun _ h ↦ (NormalizedWeightedBergmanSpace.norm_eq_zero hp hα).mp h)
      (fun c f ↦ NormalizedWeightedBergmanSpace.norm_smul c f)
      ⟨max 2 ((2 : ℝ) ^ (1 / p - 1)), hK_nn,
        fun x y ↦ NormalizedWeightedBergmanSpace.norm_sub_le_general x 0 y |>.trans (by
          rw [sub_zero, zero_sub, NormalizedWeightedBergmanSpace.norm_neg])⟩
      (lemma_2_deriv_bound_bergman hp hα n)
  tfae_finish

/-- Theorem 1, Part (B) for $X = H^p(\mathbb{D})$ ($0 < p < \infty$,
$\gamma = 1/p$): conditions `(a)`, `(b)`, `(c)`, and `(d)` are pairwise equivalent. -/
theorem theorem_1B_hardy {ν : ℂ → ℝ} [IsDiskWeight ν] {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) :
    List.TFAE
      [ MapsIntoWeightedBanachBounded (X := UnitDiscHardySpace p) u τ n ν
      , HasBoundedDiskWeightSum ν u τ (1 / p) n
      , ∀ k ≤ n, HasBoundedDiskWeightQuotient ν u τ (1 / p) k
      , HasBoundedMoebiusTestNorm ν u τ (1 / p) n ] := by
  have hK_nn : 0 ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) := by positivity
  have hX_tri : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : UnitDiscHardySpace p, ‖x - y‖ ≤ K * (‖x‖ + ‖y‖) := by
    refine ⟨max 2 ((2 : ℝ) ^ (1 / p - 1)), hK_nn, fun x y ↦ ?_⟩
    rw [sub_eq_add_neg]
    calc ‖x + -y‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖x‖ + ‖-y‖) :=
          UnitDiscHardySpace.norm_add_le_general x (-y)
      _ = max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖x‖ + ‖y‖) := by
          rw [UnitDiscHardySpace.norm_neg]
  tfae_have 1 → 4 := by
    rintro ⟨T, hT_apply, hT_bdd⟩ k hk
    rw [isBoundedDiskOperator_iff_norm_le] at hT_bdd
    · obtain ⟨C, hC0, hC⟩ := hT_bdd
      refine ⟨C, hC0, fun a ha z hz ↦ ?_⟩
      have heq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow (1 / p) k a) z =
          sumWeightedDiffComp u τ n (UnitDiscHardySpace.kernelMoebiusPow hp k ha) z :=
        sumWeightedDiffComp_congr_ball u hτ n
          (fun w hw ↦ (UnitDiscHardySpace.kernelMoebiusPow_apply hp k ha hw).symm) z
      rw [heq, ← hT_apply]
      calc ν z * ‖T (UnitDiscHardySpace.kernelMoebiusPow hp k ha) z‖
          ≤ ‖T (UnitDiscHardySpace.kernelMoebiusPow hp k ha)‖ :=
            DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz
        _ ≤ C * ‖UnitDiscHardySpace.kernelMoebiusPow hp k ha‖ := hC _
        _ ≤ C * 1 := by
            gcongr
            exact UnitDiscHardySpace.norm_kernelMoebiusPow_le hp k ha
        _ = C := mul_one C
    · ext z
      rw [hT_apply 0 z, DiskWeightedBanachSpace.zero_apply]
      have h0 : ((0 : UnitDiscHardySpace p) : ℂ → ℂ) = 0 := by
        ext w; exact UnitDiscHardySpace.zero_apply w
      rw [h0, sumWeightedDiffComp_zero]; rfl
    · intro c f
      ext z
      rw [hT_apply (c • f) z, DiskWeightedBanachSpace.smul_apply, hT_apply f z]
      have hcf : ((c • f : UnitDiscHardySpace p) : ℂ → ℂ) = c • (f : ℂ → ℂ) := by
        ext w; exact UnitDiscHardySpace.smul_apply c f w
      rw [hcf]
      exact sumWeightedDiffComp_smul u τ n c f z
    · intro s
      exact UnitDiscHardySpace.isBounded_iff
    · intro f
      exact UnitDiscHardySpace.norm_nonneg f
    · intro f hf
      exact UnitDiscHardySpace.norm_eq_zero.mp hf
    · intro c f
      exact UnitDiscHardySpace.norm_smul c f
    · exact hX_tri
  tfae_have 4 → 3 := by
    refine boundedness_d_imp_c u hτ (1 / p) n ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_hardy hp n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ ?_⟩
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow (1 / p) k a) w =
        iteratedDeriv i (UnitDiscHardySpace.kernelMoebiusPow hp k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (UnitDiscHardySpace.kernelMoebiusPow_apply hp k ha hu').symm
    rw [hcongr]
    calc ‖iteratedDeriv i (UnitDiscHardySpace.kernelMoebiusPow hp k ha) w‖
        ≤ C * ‖UnitDiscHardySpace.kernelMoebiusPow hp k ha‖ *
            (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := hC _ i hi w hw
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := by
          gcongr
          · exact Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
          · exact UnitDiscHardySpace.norm_kernelMoebiusPow_le hp k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := by ring
  tfae_have 3 ↔ 2 := (hasBoundedDiskWeightSum_iff_forall u hτ (1 / p) n).symm
  tfae_have 2 → 1 :=
    boundedness_b_imp_a (X := UnitDiscHardySpace p) hu hτ (1 / p)
      (fun f ↦ f.differentiableOn) (fun z ↦ UnitDiscHardySpace.zero_apply z)
      (fun c f z ↦ UnitDiscHardySpace.smul_apply c f z)
      (fun _ ↦ UnitDiscHardySpace.isBounded_iff)
      (fun f ↦ UnitDiscHardySpace.norm_nonneg f)
      (fun _ h ↦ UnitDiscHardySpace.norm_eq_zero.mp h)
      (fun c f ↦ UnitDiscHardySpace.norm_smul c f)
      hX_tri (lemma_2_deriv_bound_hardy hp n)
  tfae_finish

end Papers.arxiv_2211_08845
