module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05114.PrimePowDensity

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Sym.Card

/-!
# Subspace Moments, Polynomial-Ball Asymptotic Trichotomy, and Square Benchmark

This module formalizes the first- and second-moment bounds on low-rank lines in the Grassmannian
of Ferrers-supported matrix spaces, the polynomial-ball asymptotic density trichotomy, and the
characteristic-free `2 × 2` threshold benchmark from Gruica and Ravagnani's paper on the rook
theory of the Etzion–Silberstein conjecture. All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_one_of_natDegree_add_le`,
  `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_zero_of_add_two_le`,
  `Papers.«arxiv-2209.05114».limsup_ferrersRankDensityAt_le_half_of_add_one_eq`.
- `Papers.«arxiv-2209.05114».ferrersRankSpaceCount_full_two`,
  `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_full_two`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec:3}`):

- Polynomial-ball moment engine for `\label{thm:sparsedense}` and `\label{def:ball}`
  (`main.tex:1147–1200`):
  `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_one_of_natDegree_add_le`,
  `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_zero_of_add_two_le`,
  `Papers.«arxiv-2209.05114».limsup_ferrersRankDensityAt_le_half_of_add_one_eq`.
- Square `2 × 2` threshold benchmark (`main.tex:1220–1223`):
  `Papers.«arxiv-2209.05114».ferrersRankSpaceCount_full_two`,
  `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_full_two`.
-/

public section

open Filter Topology
open scoped Matrix Polynomial

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric

/-! ### Polynomial-ball first and second moment asymptotic trichotomy -/

section SubspaceMoments

private lemma card_filter_univ_eq_natCard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

private lemma card_containing_subspaces {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {B : FerrersBoard n m} {W : Submodule F (Matrix (Fin n) (Fin m) F)}
    (hWS : W ≤ B.supportedMatrices F) {w k : ℕ} (hdimW : Module.finrank F W = w) (hwk : w ≤ k)
    [DecidablePred fun U : Submodule F (Matrix (Fin n) (Fin m) F) ↦ W ≤ U] :
    ((grassmannSupported F B k).filter (fun U ↦ W ≤ U)).card =
      qBinom (Fintype.card F) (B.cells.card - w) (k - w) := by
  let P := fun U : Submodule F (Matrix (Fin n) (Fin m) F) ↦
    W ≤ U ∧ U ≤ B.supportedMatrices F ∧ Module.finrank F U = Module.finrank F W + (k - w)
  have heq : (grassmannSupported F B k).filter (fun U ↦ W ≤ U) =
      @Finset.filter _ P (Classical.decPred P) Finset.univ := by
    ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_grassmannSupported, P,
      hdimW, Nat.add_sub_of_le hwk]; tauto
  rw [heq, card_filter_univ_eq_natCard, Submodule.natCard_le_and_le_and_finrank_eq hWS (k - w),
    Nat.card_eq_fintype_card, B.finrank_supportedMatrices F, hdimW]

private lemma sum_lineCount {F : Type*} [Field F] [Fintype F] {n m k d : ℕ}
    (B : FerrersBoard n m) (hk : 1 ≤ k) :
    ∑ U ∈ grassmannSupported F B k, lineCount F B d U =
      (lowRankLines F B (d - 1)).card * qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) := by
  classical
  have h1 : ∀ U ∈ grassmannSupported F B k,
      lineCount F B d U = ∑ W ∈ lowRankLines F B (d - 1), if W ≤ U then 1 else 0 :=
    fun U _ ↦ lineCount_eq_sum F B d U
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ W ∈ lowRankLines F B (d - 1),
      (∑ U ∈ grassmannSupported F B k, if W ≤ U then 1 else 0) =
        qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) := fun W hW ↦ by
    rcases mem_lowRankLines.mp hW with ⟨hWS, hdimW, _⟩
    rw [← Finset.card_filter]; exact card_containing_subspaces hWS hdimW hk
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

private lemma card_badSubspaces_le {F : Type*} [Field F] [Fintype F] {n m k d : ℕ}
    (B : FerrersBoard n m) (hk : 1 ≤ k) :
    (badSubspaces F B k d).card ≤
      (lowRankLines F B (d - 1)).card * qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) := by
  calc (badSubspaces F B k d).card = ∑ _ ∈ badSubspaces F B k d, 1 := by simp
    _ ≤ ∑ U ∈ badSubspaces F B k d, lineCount F B d U :=
        Finset.sum_le_sum fun _ hU ↦ (mem_badSubspaces_iff.mp hU).2
    _ ≤ ∑ U ∈ grassmannSupported F B k, lineCount F B d U :=
        Finset.sum_le_sum_of_subset fun _ hU ↦ (mem_badSubspaces_iff.mp hU).1
    _ = _ := sum_lineCount B hk

private lemma finrank_sup_of_finrank_one_ne {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W₁ W₂ : Submodule F V} (h₁ : Module.finrank F W₁ = 1) (h₂ : Module.finrank F W₂ = 1)
    (hne : W₁ ≠ W₂) : Module.finrank F ↥(W₁ ⊔ W₂) = 2 := by
  have hle : Module.finrank F ↥(W₁ ⊓ W₂) ≤ 1 := (Submodule.finrank_mono inf_le_left).trans_eq h₁
  have h0 : Module.finrank F ↥(W₁ ⊓ W₂) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · exact h0
    · exact False.elim <| hne
        ((Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans h₁.symm)).symm.trans
          (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans h₂.symm)))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂; omega

private lemma sum_sq_lineCount_le {F : Type*} [Field F] [Fintype F] {n m k d : ℕ}
    (B : FerrersBoard n m) (hk : 1 ≤ k) :
    ∑ U ∈ grassmannSupported F B k, (lineCount F B d U) ^ 2 ≤
      (lowRankLines F B (d - 1)).card * qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) +
        (lowRankLines F B (d - 1)).card ^ 2 *
          (if 2 ≤ k then qBinom (Fintype.card F) (B.cells.card - 2) (k - 2) else 0) := by
  classical
  let L := lowRankLines F B (d - 1)
  let G := grassmannSupported F B k
  let c₂ : ℕ := if 2 ≤ k then qBinom (Fintype.card F) (B.cells.card - 2) (k - 2) else 0
  have hexp : ∀ U ∈ G, (lineCount F B d U) ^ 2 =
      ∑ W₁ ∈ L, ∑ W₂ ∈ L, if W₁ ≤ U ∧ W₂ ≤ U then 1 else 0 := fun U _ ↦ by
    rw [sq, lineCount_eq_sum F B d U, Finset.sum_mul]
    refine Finset.sum_congr rfl fun W₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₂ _ ↦ ?_
    by_cases h1 : W₁ ≤ U <;> by_cases h2 : W₂ ≤ U <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hswap : ∀ W₁ ∈ L, (∑ U ∈ G, ∑ W₂ ∈ L, if W₁ ≤ U ∧ W₂ ≤ U then 1 else 0) =
      ∑ W₂ ∈ L, (G.filter fun U ↦ W₁ ⊔ W₂ ≤ U).card := fun _ _ ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun W₂ _ ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext U; simp [sup_le_iff]
  rw [Finset.sum_congr rfl hswap]
  have hpair : ∀ W₁ ∈ L, ∀ W₂ ∈ L, (G.filter fun U ↦ W₁ ⊔ W₂ ≤ U).card ≤
      (if W₁ = W₂ then qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) else 0) + c₂ := by
    intro W₁ hW₁ W₂ hW₂
    rcases eq_or_ne W₁ W₂ with rfl | hne
    · simp only [↓reduceIte, sup_idem]
      rcases mem_lowRankLines.mp hW₁ with ⟨hWS, hdimW, _⟩
      rw [card_containing_subspaces hWS hdimW hk]; exact Nat.le_add_right _ _
    · simp only [hne, ↓reduceIte, zero_add]
      rcases mem_lowRankLines.mp hW₁ with ⟨hWS₁, hdim₁, _⟩
      rcases mem_lowRankLines.mp hW₂ with ⟨hWS₂, hdim₂, _⟩
      have hdim_sup := finrank_sup_of_finrank_one_ne hdim₁ hdim₂ hne
      by_cases hk2 : 2 ≤ k
      · simp only [c₂, hk2, ↓reduceIte]
        exact (card_containing_subspaces (sup_le hWS₁ hWS₂) hdim_sup hk2).le
      · simp only [c₂, hk2, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro U hU hle
        have := (mem_grassmannSupported.mp hU).2; have := Submodule.finrank_mono hle; omega
  calc ∑ W₁ ∈ L, ∑ W₂ ∈ L, (G.filter fun U ↦ W₁ ⊔ W₂ ≤ U).card
      ≤ ∑ W₁ ∈ L, ∑ W₂ ∈ L,
          ((if W₁ = W₂ then qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) else 0) + c₂) :=
        Finset.sum_le_sum fun W₁ hW₁ ↦ Finset.sum_le_sum fun W₂ hW₂ ↦ hpair W₁ hW₁ W₂ hW₂
    _ = (∑ W₁ ∈ L, ∑ W₂ ∈ L,
          if W₁ = W₂ then qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) else 0) +
        (∑ _ ∈ L, ∑ _ ∈ L, c₂) := by simp only [Finset.sum_add_distrib]
    _ = L.card * qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) + L.card ^ 2 * c₂ := by
        have hdiag : ∀ W₁ ∈ L, (∑ W₂ ∈ L,
            if W₁ = W₂ then qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) else 0) =
            qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) := fun _ hW₁ ↦ by simp [hW₁]
        rw [Finset.sum_congr rfl hdiag]; simp [sq, mul_assoc]

private lemma sq_firstMoment_le_bad_mul_secondMoment {F : Type*} [Field F] [Fintype F]
    {n m k d : ℕ} (B : FerrersBoard n m) (hk : 1 ≤ k) :
    ((lowRankLines F B (d - 1)).card *
        qBinom (Fintype.card F) (B.cells.card - 1) (k - 1)) ^ 2 ≤
      (badSubspaces F B k d).card *
        ((lowRankLines F B (d - 1)).card * qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) +
          (lowRankLines F B (d - 1)).card ^ 2 *
            (if 2 ≤ k then qBinom (Fintype.card F) (B.cells.card - 2) (k - 2) else 0)) := by
  let Bad := badSubspaces F B k d
  let G := grassmannSupported F B k
  have hsub : Bad ⊆ G := fun _ hU ↦ (mem_badSubspaces_iff.mp hU).1
  have hsum_eq : ∑ U ∈ Bad, lineCount F B d U = ∑ U ∈ G, lineCount F B d U := by
    refine Finset.sum_subset hsub fun U hUG hUB ↦ ?_
    have hnot : ¬ 1 ≤ lineCount F B d U := fun h1 ↦ hUB (mem_badSubspaces_iff.mpr ⟨hUG, h1⟩); omega
  have hsq_le : ∑ U ∈ Bad, (lineCount F B d U) ^ 2 ≤ ∑ U ∈ G, (lineCount F B d U) ^ 2 :=
    Finset.sum_le_sum_of_subset hsub
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) Bad (fun _ ↦ 1) (lineCount F B d)
  simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one] at hcs
  rw [hsum_eq, sum_lineCount B hk] at hcs
  exact hcs.trans (Nat.mul_le_mul_left Bad.card (hsq_le.trans (sum_sq_lineCount_le B hk)))

private lemma qBinom_step_real (q : PrimePow) {N k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    qBinom (q.1 : ℝ) N k * ((q.1 : ℝ) ^ k - 1) =
      qBinom (q.1 : ℝ) (N - 1) (k - 1) * ((q.1 : ℝ) ^ N - 1) := by
  rcases N with _ | n; · omega
  rcases k with _ | r; · omega
  simp only [Nat.add_sub_cancel]
  rcases lt_or_ge n r with hlt | hle
  · simp [qBinom_eq_zero_of_lt _ (Nat.succ_lt_succ hlt), qBinom_eq_zero_of_lt _ hlt]
  · rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one_ring]
    have hexp : (q.1 : ℝ) ^ (r + 1) * (q.1 : ℝ) ^ (n - r) = (q.1 : ℝ) ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    linear_combination qBinom (q.1 : ℝ) n r * hexp

private lemma qBinom_step_ratio_tendsto {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    Filter.Tendsto (fun q : PrimePow ↦
        (qBinom (q.1 : ℝ) N k / qBinom (q.1 : ℝ) (N - 1) (k - 1)) / (q.1 : ℝ) ^ (N - k))
      Filter.atTop (nhds 1) := by
  have hN1 : 1 ≤ N := hk.trans hkN
  have hinv : Filter.Tendsto (fun q : PrimePow ↦ (q.1 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_cast_primePow_atTop
  have hN_zero : Filter.Tendsto (fun q : PrimePow ↦ ((q.1 : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) := by
    simpa [zero_pow (by omega : N ≠ 0)] using hinv.pow N
  have hk_zero : Filter.Tendsto (fun q : PrimePow ↦ ((q.1 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) := by
    simpa [zero_pow (by omega : k ≠ 0)] using hinv.pow k
  have hlim : Filter.Tendsto
      (fun q : PrimePow ↦ (1 - ((q.1 : ℝ)⁻¹) ^ N) / (1 - ((q.1 : ℝ)⁻¹) ^ k))
      Filter.atTop (nhds 1) := by
    refine (((tendsto_const_nhds (x := (1 : ℝ))).sub hN_zero).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hk_zero) (by norm_num : (1 : ℝ) - 0 ≠ 0)).trans ?_
    norm_num
  refine hlim.congr fun q ↦ ?_
  have hx2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast two_le_primePow q
  have hx0 : (0 : ℝ) < (q.1 : ℝ) := by linarith
  have hqB1_pos : (0 : ℝ) < qBinom (q.1 : ℝ) (N - 1) (k - 1) := qBinom_pos hx0.le (by omega)
  have hxk1 : 0 < (q.1 : ℝ) ^ k - 1 := by
    have : (2 : ℝ) ≤ (q.1 : ℝ) ^ k :=
      (show (2 : ℝ) ≤ (q.1 : ℝ) ^ 1 by simpa using hx2).trans (pow_le_pow_right₀ (by linarith) hk)
    linarith
  have hdiv : qBinom (q.1 : ℝ) N k / qBinom (q.1 : ℝ) (N - 1) (k - 1) =
      ((q.1 : ℝ) ^ N - 1) / ((q.1 : ℝ) ^ k - 1) := by
    rw [div_eq_div_iff hqB1_pos.ne' hxk1.ne']; linarith [qBinom_step_real q hk hN1]
  rw [hdiv, inv_pow, inv_pow, show (q.1 : ℝ) ^ N = (q.1 : ℝ) ^ (N - k) * (q.1 : ℝ) ^ k by
    rw [← pow_add, Nat.sub_add_cancel hkN]]
  field_simp [hx0.ne', hxk1.ne']

private lemma tendsto_inv_pow_primePow (e : ℕ) :
    Filter.Tendsto (fun q : PrimePow ↦ ((q.1 : ℝ)⁻¹) ^ e)
      Filter.atTop (nhds (if e = 0 then (1 : ℝ) else 0)) := by
  have hinv := tendsto_inv_atTop_zero.comp tendsto_cast_primePow_atTop
  rcases eq_or_ne e 0 with rfl | hne
  · simp
  · simp only [hne, ↓reduceIte]; simpa [zero_pow hne] using hinv.pow e

/-- First-moment asymptotic density bound: whenever
`(haglundBallPoly B (d - 1)).natDegree + k ≤ B.cells.card`, the density
`ferrersRankDensityAt q B k d` tends to `1` as `q → +∞` along prime powers. -/
theorem tendsto_ferrersRankDensityAt_one_of_natDegree_add_le {n m k d : ℕ}
    {B : FerrersBoard n m} (hDk : (haglundBallPoly B (d - 1)).natDegree + k ≤ B.cells.card) :
    Filter.Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) Filter.atTop (nhds 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [ferrersRankDensityAt_zero_dim]; exact tendsto_const_nhds
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hkN : k ≤ B.cells.card := by omega
  set P := haglundBallPoly B (d - 1); set D := P.natDegree
  set N := B.cells.card; set rem := N - (D + k)
  have hinv : Filter.Tendsto (fun q : PrimePow ↦ (q.1 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_cast_primePow_atTop
  have hrat1 : Filter.Tendsto (fun q : PrimePow ↦ (1 - (q.1 : ℝ)⁻¹)⁻¹) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hqB_inv : Filter.Tendsto (fun q : PrimePow ↦
      ((qBinom (q.1 : ℝ) N k / qBinom (q.1 : ℝ) (N - 1) (k - 1)) / (q.1 : ℝ) ^ (N - k))⁻¹)
      Filter.atTop (nhds 1) := by
    simpa using (qBinom_step_ratio_tendsto hk1 hkN).inv₀ one_ne_zero
  have herr_zero : Filter.Tendsto
      (fun q : PrimePow ↦ ((lowRankLines (PrimePowField q) B (d - 1)).card : ℝ) *
        qBinom (q.1 : ℝ) (N - 1) (k - 1) / qBinom (q.1 : ℝ) N k) Filter.atTop (nhds 0) := by
    have hprod : Filter.Tendsto (fun q : PrimePow ↦
        (((((P.eval (q.1 : ℤ) : ℤ) : ℝ) / (q.1 : ℝ) ^ D - ((q.1 : ℝ)⁻¹) ^ D) *
          (1 - (q.1 : ℝ)⁻¹)⁻¹ * ((qBinom (q.1 : ℝ) N k / qBinom (q.1 : ℝ) (N - 1) (k - 1)) /
            (q.1 : ℝ) ^ (N - k))⁻¹) * ((q.1 : ℝ)⁻¹) ^ rem) * (q.1 : ℝ)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (((((tendsto_eval_intPoly_div_pow_primePow P).sub
        (tendsto_inv_pow_primePow D)).mul hrat1).mul hqB_inv).mul
        (tendsto_inv_pow_primePow rem)).mul hinv
    refine hprod.congr fun q ↦ ?_
    have hq2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast two_le_primePow q
    have hx0 : (0 : ℝ) < (q.1 : ℝ) := by linarith
    have hx1 : (q.1 : ℝ) - 1 ≠ 0 := by linarith
    have hqB0_ne : qBinom (q.1 : ℝ) N k ≠ 0 := (qBinom_pos hx0.le hkN).ne'
    have hqB1_ne : qBinom (q.1 : ℝ) (N - 1) (k - 1) ≠ 0 := (qBinom_pos hx0.le (by omega)).ne'
    have hL : ((lowRankLines (PrimePowField q) B (d - 1)).card : ℝ) =
        ((((P.eval (q.1 : ℤ) : ℤ) : ℝ) - 1) / ((q.1 : ℝ) - 1)) :=
      (eq_div_iff hx1).mpr (card_lowRankLines_cast_eq q B (d - 1))
    have hexp : (q.1 : ℝ) ^ (N - k) = (q.1 : ℝ) ^ D * (q.1 : ℝ) ^ rem := by
      rw [← pow_add]; congr 1; omega
    rw [hL, inv_pow, inv_pow, hexp]; field_simp [hx0.ne', hx1, hqB0_ne, hqB1_ne]
  have hlower : Filter.Tendsto
      (fun q : PrimePow ↦ 1 - ((lowRankLines (PrimePowField q) B (d - 1)).card : ℝ) *
        qBinom (q.1 : ℝ) (N - 1) (k - 1) / qBinom (q.1 : ℝ) N k) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub herr_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards with q
    rw [ferrersRankDensityAt_eq_one_sub q hkN]
    have hqB_pos : (0 : ℝ) < qBinom (q.1 : ℝ) N k := qBinom_pos (Nat.cast_nonneg _) hkN
    have hbad_le : ((badSubspaces (PrimePowField q) B k d).card : ℝ) ≤
        ((lowRankLines (PrimePowField q) B (d - 1)).card : ℝ) *
          qBinom (q.1 : ℝ) (N - 1) (k - 1) := by
      have h := card_badSubspaces_le (F := PrimePowField q) B hk1 (d := d)
      rw [card_primePowField] at h; rw [← qBinom_natCast]; exact_mod_cast h
    linarith [div_le_div_of_nonneg_right hbad_le hqB_pos.le]
  · filter_upwards with q; exact ferrersRankDensityAt_le_one q B k d

private lemma qBinom_second_moment_ratio_tendsto {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    Filter.Tendsto (fun q : PrimePow ↦ qBinom (q.1 : ℝ) N k *
        ((if 2 ≤ k then qBinom q.1 (N - 2) (k - 2) else 0 : ℕ) : ℝ) /
        qBinom (q.1 : ℝ) (N - 1) (k - 1) ^ 2)
      Filter.atTop (nhds (if 2 ≤ k then (1 : ℝ) else 0)) := by
  by_cases hk2 : 2 ≤ k
  · simp only [hk2, ↓reduceIte, qBinom_natCast]
    have h1 := qBinom_step_ratio_tendsto hk hkN
    have h2 := qBinom_step_ratio_tendsto (N := N - 1) (k := k - 1) (by omega) (by omega)
    rw [show N - 1 - (k - 1) = N - k by omega] at h2
    have hquot : Filter.Tendsto ((fun q : PrimePow ↦
          (qBinom (q.1 : ℝ) N k / qBinom (q.1 : ℝ) (N - 1) (k - 1)) / (q.1 : ℝ) ^ (N - k)) /
        (fun q : PrimePow ↦
          (qBinom (q.1 : ℝ) (N - 1) (k - 1) / qBinom (q.1 : ℝ) (N - 1 - 1) (k - 1 - 1)) /
            (q.1 : ℝ) ^ (N - k))) Filter.atTop (nhds 1) := by simpa using h1.div h2 one_ne_zero
    refine hquot.congr fun q ↦ ?_
    dsimp only [Pi.div_apply]
    have hx0 : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))
    have hpow_ne : ((q.1 : ℝ) ^ (N - k)) ≠ 0 := (pow_pos hx0 _).ne'
    have hq1_ne : qBinom (q.1 : ℝ) (N - 1) (k - 1) ≠ 0 := (qBinom_pos hx0.le (by omega)).ne'
    have hq2_ne : qBinom (q.1 : ℝ) (N - 2) (k - 2) ≠ 0 := (qBinom_pos hx0.le (by omega)).ne'
    rw [show N - 1 - 1 = N - 2 by omega, show k - 1 - 1 = k - 2 by omega]
    field_simp [hpow_ne, hq1_ne, hq2_ne]
  · simp only [hk2, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div]; exact tendsto_const_nhds

private noncomputable def secondMomentDenom {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) (q : PrimePow) : ℝ :=
  qBinom (q.1 : ℝ) B.cells.card k /
      (((lowRankLines (PrimePowField q) B (d - 1)).card : ℝ) *
        qBinom (q.1 : ℝ) (B.cells.card - 1) (k - 1)) +
    qBinom (q.1 : ℝ) B.cells.card k *
      ((if 2 ≤ k then qBinom q.1 (B.cells.card - 2) (k - 2) else 0 : ℕ) : ℝ) /
      qBinom (q.1 : ℝ) (B.cells.card - 1) (k - 1) ^ 2

private lemma eventually_card_lowRankLines_pos {n m r : ℕ} {B : FerrersBoard n m}
    (hD : 1 ≤ (haglundBallPoly B r).natDegree) :
    ∀ᶠ q : PrimePow in Filter.atTop, 0 < ((lowRankLines (PrimePowField q) B r).card : ℝ) := by
  have hlead_pos : (0 : ℝ) < ((haglundBallPoly B r).leadingCoeff : ℝ) := by
    exact_mod_cast leadingCoeff_haglundBallPoly_pos B r
  filter_upwards [(tendsto_card_lowRankLines_div_pow hD).eventually (Ioi_mem_nhds hlead_pos)]
    with q hq
  exact (div_pos_iff_of_pos_right
    (pow_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))) _)).mp hq

private lemma eventually_density_le_second_moment {n m k d : ℕ}
    {B : FerrersBoard n m} (hk : 1 ≤ k) (hkN : k ≤ B.cells.card)
    (hD : 1 ≤ (haglundBallPoly B (d - 1)).natDegree) :
    ∀ᶠ q : PrimePow in Filter.atTop,
      ferrersRankDensityAt q B k d ≤ 1 - 1 / secondMomentDenom B k d q := by
  filter_upwards [eventually_card_lowRankLines_pos (B := B) (r := d - 1) hD] with q hLpos
  have hx0 : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))
  let Lr : ℝ := ((lowRankLines (PrimePowField q) B (d - 1)).card : ℝ)
  let g0 : ℝ := qBinom (q.1 : ℝ) B.cells.card k
  let g1 : ℝ := qBinom (q.1 : ℝ) (B.cells.card - 1) (k - 1)
  let c2 : ℝ := ((if 2 ≤ k then qBinom q.1 (B.cells.card - 2) (k - 2) else 0 : ℕ) : ℝ)
  let b : ℝ := ((badSubspaces (PrimePowField q) B k d).card : ℝ)
  have hqB_pos : 0 < g0 := qBinom_pos hx0.le hkN
  have hqB1_pos : 0 < g1 := qBinom_pos hx0.le (by omega)
  have hcsR : (Lr * g1) ^ 2 ≤ b * (Lr * g1 + Lr ^ 2 * c2) := by
    have h := sq_firstMoment_le_bad_mul_secondMoment (F := PrimePowField q) B hk (d := d)
    rw [card_primePowField] at h
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, qBinom_natCast, Lr, g1, c2, b] using
      Nat.cast_le (α := ℝ).mpr h
  have hdenom_pos : 0 < secondMomentDenom B k d q := by
    rw [secondMomentDenom]
    exact add_pos_of_pos_of_nonneg (div_pos hqB_pos (mul_pos hLpos hqB1_pos))
      (div_nonneg (mul_nonneg hqB_pos.le (Nat.cast_nonneg _)) (sq_nonneg g1))
  have hdenom_eq : secondMomentDenom B k d q = g0 * (Lr * g1 + Lr ^ 2 * c2) / (Lr * g1) ^ 2 := by
    have hLr_ne : Lr ≠ 0 := hLpos.ne'
    have hg1_ne : g1 ≠ 0 := hqB1_pos.ne'
    rw [secondMomentDenom]; change g0 / (Lr * g1) + g0 * c2 / g1 ^ 2 = _
    field_simp [hLr_ne, hg1_ne]
  have hbad_ge : 1 / secondMomentDenom B k d q ≤ b / g0 := by
    rw [div_le_div_iff₀ hdenom_pos hqB_pos, one_mul, hdenom_eq, ← mul_div_assoc,
      le_div_iff₀ (sq_pos_of_pos (mul_pos hLpos hqB1_pos))]
    calc g0 * (Lr * g1) ^ 2
        ≤ g0 * (b * (Lr * g1 + Lr ^ 2 * c2)) := mul_le_mul_of_nonneg_left hcsR hqB_pos.le
      _ = b * (g0 * (Lr * g1 + Lr ^ 2 * c2)) := by ring
  rw [ferrersRankDensityAt_eq_one_sub q hkN]
  change 1 - b / g0 ≤ 1 - 1 / secondMomentDenom B k d q; linarith

private lemma tendsto_secondMomentDenom {n m k d : ℕ}
    {B : FerrersBoard n m} (hkN : k ≤ B.cells.card)
    (hDk : B.cells.card + 1 ≤ (haglundBallPoly B (d - 1)).natDegree + k) :
    Filter.Tendsto (secondMomentDenom B k d) Filter.atTop
      (nhds (((haglundBallPoly B (d - 1)).leadingCoeff : ℝ)⁻¹ *
          (if (haglundBallPoly B (d - 1)).natDegree - 1 + k - B.cells.card = 0
            then (1 : ℝ) else 0) +
        (if 2 ≤ k then (1 : ℝ) else 0))) := by
  set P := haglundBallPoly B (d - 1)
  set D := P.natDegree
  set N := B.cells.card
  set mExp := D - 1 + k - N
  have hD_le : D ≤ N := haglundBallPoly_natDegree_le_card B (d - 1)
  have hk1 : 1 ≤ k := by omega
  have hD1 : 1 ≤ D := by omega
  have hlead_ne : (P.leadingCoeff : ℝ) ≠ 0 := by
    exact_mod_cast (leadingCoeff_haglundBallPoly_pos B (d - 1)).ne'
  have hA : Filter.Tendsto
      (fun q : PrimePow ↦ qBinom (q.1 : ℝ) N k /
        (((lowRankLines (PrimePowField q) B (d - 1)).card : ℝ) *
          qBinom (q.1 : ℝ) (N - 1) (k - 1)))
      Filter.atTop (nhds ((P.leadingCoeff : ℝ)⁻¹ * (if mExp = 0 then (1 : ℝ) else 0))) := by
    have hprod : Filter.Tendsto (fun q : PrimePow ↦
        ((qBinom (q.1 : ℝ) N k / qBinom (q.1 : ℝ) (N - 1) (k - 1)) / (q.1 : ℝ) ^ (N - k)) *
          (((lowRankLines (PrimePowField q) B (d - 1)).card : ℝ) / (q.1 : ℝ) ^ (D - 1))⁻¹ *
          ((q.1 : ℝ)⁻¹) ^ mExp)
        Filter.atTop (nhds ((P.leadingCoeff : ℝ)⁻¹ * (if mExp = 0 then (1 : ℝ) else 0))) := by
      simpa using ((qBinom_step_ratio_tendsto hk1 hkN).mul
        ((tendsto_card_lowRankLines_div_pow hD1).inv₀ hlead_ne)).mul
        (tendsto_inv_pow_primePow mExp)
    refine hprod.congr' ?_
    filter_upwards [eventually_card_lowRankLines_pos (B := B) (r := d - 1) hD1] with q hLpos
    have hx0 : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))
    have hq1_ne : qBinom (q.1 : ℝ) (N - 1) (k - 1) ≠ 0 := (qBinom_pos hx0.le (by omega)).ne'
    have hexp_eq : (q.1 : ℝ) ^ (N - k) * (q.1 : ℝ) ^ mExp = (q.1 : ℝ) ^ (D - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [inv_pow, inv_div]; field_simp [hx0.ne', hLpos.ne', hq1_ne]; rw [← hexp_eq]; ring
  exact (hA.add (qBinom_second_moment_ratio_tendsto hk1 hkN)).congr fun _ ↦ rfl

/-- Second-moment asymptotic sparseness bound: whenever `k ≤ B.cells.card` and
`B.cells.card + 2 ≤ (haglundBallPoly B (d - 1)).natDegree + k`, the density
`ferrersRankDensityAt q B k d` tends to `0` as `q → +∞` along prime powers. -/
theorem tendsto_ferrersRankDensityAt_zero_of_add_two_le {n m k d : ℕ}
    {B : FerrersBoard n m} (hk : k ≤ B.cells.card)
    (hDk : B.cells.card + 2 ≤ (haglundBallPoly B (d - 1)).natDegree + k) :
    Filter.Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) Filter.atTop (nhds 0) := by
  have hD_le := haglundBallPoly_natDegree_le_card B (d - 1)
  have hk2 : 2 ≤ k := by omega
  have hD1 : 1 ≤ (haglundBallPoly B (d - 1)).natDegree := by omega
  have hm_ne : (haglundBallPoly B (d - 1)).natDegree - 1 + k - B.cells.card ≠ 0 := by omega
  have hsum : Filter.Tendsto (secondMomentDenom B k d) Filter.atTop (nhds 1) := by
    simpa [hm_ne, hk2] using tendsto_secondMomentDenom (B := B) (d := d) hk (by omega)
  have hupper : Filter.Tendsto (fun q : PrimePow ↦ 1 - 1 / secondMomentDenom B k d q)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div hsum one_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_
    (eventually_density_le_second_moment (by omega) hk hD1)
  filter_upwards with q; exact ferrersRankDensityAt_nonneg q B k d

/-- Second-moment critical-threshold bound: whenever `k ≤ B.cells.card` and
`B.cells.card + 1 = (haglundBallPoly B (d - 1)).natDegree + k`, the upper limit
`Filter.limsup (fun q ↦ ferrersRankDensityAt q B k d) Filter.atTop` is at most `1 / 2`. -/
theorem limsup_ferrersRankDensityAt_le_half_of_add_one_eq {n m k d : ℕ}
    {B : FerrersBoard n m} (hk : k ≤ B.cells.card)
    (hDk : B.cells.card + 1 = (haglundBallPoly B (d - 1)).natDegree + k) :
    Filter.limsup (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) Filter.atTop ≤ 1 / 2 := by
  set P := haglundBallPoly B (d - 1)
  have hD_le : P.natDegree ≤ B.cells.card := haglundBallPoly_natDegree_le_card B (d - 1)
  have hk1 : 1 ≤ k := by omega
  have hD1 : 1 ≤ P.natDegree := by omega
  have hm0 : P.natDegree - 1 + k - B.cells.card = 0 := by omega
  have hlead_ge1 : (1 : ℝ) ≤ (P.leadingCoeff : ℝ) := by
    exact_mod_cast (leadingCoeff_haglundBallPoly_pos B (d - 1) : 1 ≤ P.leadingCoeff)
  have hlead_pos : (0 : ℝ) < (P.leadingCoeff : ℝ) := by linarith
  let c2_lim : ℝ := if 2 ≤ k then 1 else 0
  let denom_lim : ℝ := (P.leadingCoeff : ℝ)⁻¹ + c2_lim
  have hc2_bounds : 0 ≤ c2_lim ∧ c2_lim ≤ 1 := by
    dsimp only [c2_lim]; split_ifs <;> constructor <;> norm_num
  have hdenom_pos : 0 < denom_lim := add_pos_of_pos_of_nonneg (inv_pos.mpr hlead_pos) hc2_bounds.1
  have hdenom_le2 : denom_lim ≤ 2 := by linarith [inv_le_one_of_one_le₀ hlead_ge1, hc2_bounds.2]
  let c_lim : ℝ := 1 - 1 / denom_lim
  have hc_le_half : c_lim ≤ 1 / 2 := by
    have hge := one_div_le_one_div_of_le hdenom_pos hdenom_le2
    change 1 - 1 / denom_lim ≤ 1 / 2; linarith
  have hsum : Filter.Tendsto (secondMomentDenom B k d) Filter.atTop (nhds denom_lim) := by
    simpa [P, hm0, denom_lim, c2_lim] using tendsto_secondMomentDenom hk hDk.le
  have hupper : Filter.Tendsto (fun q : PrimePow ↦ 1 - 1 / secondMomentDenom B k d q)
      Filter.atTop (nhds c_lim) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div hsum hdenom_pos.ne')
  by_contra hgt
  push Not at hgt
  let Lsup := Filter.limsup (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) Filter.atTop
  have hcmid : c_lim < (Lsup + 1 / 2) / 2 := by change 1 / 2 < Lsup at hgt; linarith
  have hev_v := hupper.eventually (Iio_mem_nhds hcmid)
  have hev_u : ∀ᶠ q : PrimePow in Filter.atTop,
      ferrersRankDensityAt q B k d ≤ (Lsup + 1 / 2) / 2 := by
    filter_upwards [eventually_density_le_second_moment hk1 hk hD1, hev_v] with q h1 h2
    exact h1.trans (le_of_lt h2)
  have hle_mid : Lsup ≤ (Lsup + 1 / 2) / 2 :=
    Filter.limsup_le_of_le (isCoboundedUnder_ferrersRankDensityAt B k d) hev_u
  change 1 / 2 < Lsup at hgt; linarith

end SubspaceMoments

/-! ### Square threshold benchmark on `FerrersBoard.full 2 2` -/

section FullTwoBenchmark

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private def mat2 {F : Type*} (x y z w : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then x else y) else (if j = 0 then z else w)

private lemma mat2_det {F : Type*} [CommRing F] (x y z w : F) :
    (mat2 x y z w).det = x * w - y * z := by rw [Matrix.det_fin_two]; rfl

private lemma mat2_linearComb {F : Type*} [CommRing F] (x y a b c d : F) :
    x • mat2 1 a 0 b + y • mat2 0 c 1 d = mat2 x (x * a + y * c) y (x * b + y * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma rank_two_iff_det_ne_zero {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    2 ≤ M.rank ↔ M.det ≠ 0 := by
  constructor
  · intro hge
    have hle : M.rank ≤ 2 := by simpa using Matrix.rank_le_width M
    have hr : M.rank = Fintype.card (Fin 2) := by rw [Fintype.card_fin]; omega
    have hsurj : Function.Surjective M.mulVecLin := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr
    have hinj : Function.Injective M.mulVec := LinearMap.injective_iff_surjective.mpr hsurj
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  · intro hdet; have hr : M.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
    omega

private lemma isFerrersRankSpace_full_two_iff {F : Type*} [Field F]
    {C : Submodule F (Matrix (Fin 2) (Fin 2) F)} :
    IsFerrersRankSpace F (FerrersBoard.full 2 2) 2 C ↔ ∀ M ∈ C, M ≠ 0 → M.det ≠ 0 := by
  rw [isFerrersRankSpace_iff]
  exact ⟨fun h M hM hne ↦ (rank_two_iff_det_ne_zero M).mp (h.2 M hM hne),
    fun h ↦ ⟨fun _ _ _ _ hm ↦ False.elim (hm (FerrersBoard.mem_full 2 2 _)),
      fun M hM hne ↦ (rank_two_iff_det_ne_zero M).mpr (h M hM hne)⟩⟩

private def spanFullTwo {F : Type*} [Field F] (p : F × F × F × F) :
    Submodule F (Matrix (Fin 2) (Fin 2) F) :=
  Submodule.span F {mat2 1 p.1 0 p.2.1, mat2 0 p.2.2.1 1 p.2.2.2}

private lemma mem_spanFullTwo_iff {F : Type*} [Field F] {p : F × F × F × F}
    {M : Matrix (Fin 2) (Fin 2) F} :
    M ∈ spanFullTwo p ↔ M = M 0 0 • mat2 1 p.1 0 p.2.1 + M 1 0 • mat2 0 p.2.2.1 1 p.2.2.2 := by
  rw [spanFullTwo, Submodule.mem_span_pair]
  refine ⟨?_, fun h ↦ ⟨M 0 0, M 1 0, h.symm⟩⟩
  rintro ⟨x, y, rfl⟩
  have h00 : (x • mat2 1 p.1 0 p.2.1 + y • mat2 0 p.2.2.1 1 p.2.2.2) 0 0 = x := by simp [mat2]
  have h10 : (x • mat2 1 p.1 0 p.2.1 + y • mat2 0 p.2.2.1 1 p.2.2.2) 1 0 = y := by simp [mat2]
  rw [h00, h10]

private lemma finrank_spanFullTwo {F : Type*} [Field F] (p : F × F × F × F) :
    Module.finrank F (spanFullTwo p) = 2 := by
  let v : Fin 2 → Matrix (Fin 2) (Fin 2) F := ![mat2 1 p.1 0 p.2.1, mat2 0 p.2.2.1 1 p.2.2.2]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h00 := congr_fun (congr_fun hg 0) 0; have h10 := congr_fun (congr_fun hg 1) 0
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.zero_apply, mat2, Matrix.of_apply, ↓reduceIte, fin2_one_ne_zero,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h00 h10
    fin_cases i <;> assumption
  have hrange : Set.range v = {mat2 1 p.1 0 p.2.1, mat2 0 p.2.2.1 1 p.2.2.2} := by
    ext X; simp only [Set.mem_range, Fin.exists_fin_two, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [spanFullTwo, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma spanFullTwo_injective {F : Type*} [Field F] :
    Function.Injective (spanFullTwo (F := F)) := by
  intro p₁ p₂ h
  have hm₁ : mat2 1 p₁.1 0 p₁.2.1 ∈ spanFullTwo p₂ :=
    h ▸ Submodule.subset_span (Set.mem_insert _ _)
  have hm₂ : mat2 0 p₁.2.2.1 1 p₁.2.2.2 ∈ spanFullTwo p₂ :=
    h ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have heq₁ := mem_spanFullTwo_iff.mp hm₁; have heq₂ := mem_spanFullTwo_iff.mp hm₂
  rw [show (mat2 (1 : F) p₁.1 0 p₁.2.1) 0 0 = 1 from rfl,
    show (mat2 (1 : F) p₁.1 0 p₁.2.1) 1 0 = 0 from rfl, one_smul, zero_smul, add_zero] at heq₁
  rw [show (mat2 (0 : F) p₁.2.2.1 1 p₁.2.2.2) 0 0 = 0 from rfl,
    show (mat2 (0 : F) p₁.2.2.1 1 p₁.2.2.2) 1 0 = 1 from rfl, zero_smul, one_smul, zero_add] at heq₂
  rcases p₁ with ⟨a₁, b₁, c₁, d₁⟩; rcases p₂ with ⟨a₂, b₂, c₂, d₂⟩
  have ha : a₁ = a₂ := congr_fun (congr_fun heq₁ 0) 1
  have hb : b₁ = b₂ := congr_fun (congr_fun heq₁ 1) 1
  have hc : c₁ = c₂ := congr_fun (congr_fun heq₂ 0) 1
  have hd : d₁ = d₂ := congr_fun (congr_fun heq₂ 1) 1
  subst ha hb hc hd; rfl

private def isAnisotropicTuple {F : Type*} [Field F] (p : F × F × F × F) : Prop :=
  p.2.1 ≠ 0 ∧ ∀ t : F, t ^ 2 + p.2.1⁻¹ * (p.2.2.2 - p.1) * t - p.2.1⁻¹ * p.2.2.1 ≠ 0

private lemma isFerrersRankSpace_spanFullTwo_iff {F : Type*} [Field F] {p : F × F × F × F} :
    IsFerrersRankSpace F (FerrersBoard.full 2 2) 2 (spanFullTwo p) ↔ isAnisotropicTuple p := by
  rcases p with ⟨a, b, c, d⟩
  rw [isFerrersRankSpace_full_two_iff]; dsimp only [isAnisotropicTuple]
  constructor
  · intro h
    have hm1_mem : mat2 (1 : F) a 0 b ∈ spanFullTwo (a, b, c, d) :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hm1_ne : mat2 (1 : F) a 0 b ≠ 0 := fun h0 ↦
      one_ne_zero (α := F) (by simpa [mat2] using congr_fun (congr_fun h0 0) 0)
    have hb : b ≠ 0 := by
      have hdet := h _ hm1_mem hm1_ne; rwa [mat2_det, one_mul, mul_zero, sub_zero] at hdet
    refine ⟨hb, fun t ht ↦ ?_⟩
    let M := t • mat2 (1 : F) a 0 b + (1 : F) • mat2 (0 : F) c 1 d
    have hM_ne : M ≠ 0 := fun h0 ↦
      one_ne_zero (α := F) (by simpa [M, mat2, fin2_one_ne_zero] using congr_fun (congr_fun h0 1) 0)
    have hdet := h M (Submodule.mem_span_pair.mpr ⟨t, 1, rfl⟩) hM_ne
    rw [show M = mat2 t (t * a + 1 * c) 1 (t * b + 1 * d) from mat2_linearComb t 1 a b c d,
      mat2_det] at hdet
    exact hdet (by rw [show t * (t * b + 1 * d) - (t * a + 1 * c) * 1 =
      b * (t ^ 2 + b⁻¹ * (d - a) * t - b⁻¹ * c) by field_simp [hb]; ring, ht, mul_zero])
  · rintro ⟨hb, hroot⟩ M hM hne
    have hMeq := mem_spanFullTwo_iff.mp hM
    set x := M 0 0; set y := M 1 0
    rw [hMeq, mat2_linearComb, mat2_det]
    rcases eq_or_ne y 0 with hy0 | hy
    · have hx : x ≠ 0 := fun hx0 ↦ hne (by rw [hMeq, hx0, hy0, zero_smul, zero_smul, add_zero])
      rw [hy0, show x * (x * b + 0 * d) - (x * a + 0 * c) * 0 = b * x ^ 2 by ring]
      exact mul_ne_zero hb (pow_ne_zero 2 hx)
    · rw [show x * (x * b + y * d) - (x * a + y * c) * y =
          b * y ^ 2 * ((x * y⁻¹) ^ 2 + b⁻¹ * (d - a) * (x * y⁻¹) - b⁻¹ * c) by
        field_simp [hb, hy]; ring]
      exact mul_ne_zero (mul_ne_zero hb (pow_ne_zero 2 hy)) (hroot (x * y⁻¹))

private lemma exists_spanFullTwo_of_good {F : Type*} [Field F]
    {C : Submodule F (Matrix (Fin 2) (Fin 2) F)}
    (hC : IsFerrersRankSpace F (FerrersBoard.full 2 2) 2 C)
    (hdim : Module.finrank F C = 2) : ∃ p : F × F × F × F, spanFullTwo p = C := by
  have hdetC := isFerrersRankSpace_full_two_iff.mp hC
  let col0 : C →ₗ[F] F × F :=
    { toFun M := (M.1 0 0, M.1 1 0), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hinj : Function.Injective col0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro M hker; by_contra hMne
    have h00 : M.1 0 0 = 0 := congrArg Prod.fst hker
    have h10 : M.1 1 0 = 0 := congrArg Prod.snd hker
    exact hdetC M.1 M.2 (fun h0 ↦ hMne (Subtype.ext h0))
      (by rw [Matrix.det_fin_two, h00, h10, zero_mul, mul_zero, sub_self])
  have hfin_eq : Module.finrank F C = Module.finrank F (F × F) := by
    rw [hdim, Module.finrank_prod, Module.finrank_self]
  obtain ⟨N₁, hN₁⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
    hinj) (1, 0)
  obtain ⟨N₂, hN₂⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
    hinj) (0, 1)
  have hN₁_eq : N₁.1 = mat2 1 (N₁.1 0 1) 0 (N₁.1 1 1) := by
    have h00 : N₁.1 0 0 = 1 := congrArg Prod.fst hN₁
    have h10 : N₁.1 1 0 = 0 := congrArg Prod.snd hN₁
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, h00, h10]
  have hN₂_eq : N₂.1 = mat2 0 (N₂.1 0 1) 1 (N₂.1 1 1) := by
    have h00 : N₂.1 0 0 = 0 := congrArg Prod.fst hN₂
    have h10 : N₂.1 1 0 = 1 := congrArg Prod.snd hN₂
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, h00, h10]
  let p : F × F × F × F := (N₁.1 0 1, N₁.1 1 1, N₂.1 0 1, N₂.1 1 1)
  refine ⟨p, Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_spanFullTwo p).trans hdim.symm)⟩
  rw [spanFullTwo, Submodule.span_le]; rintro M (rfl | hsingle)
  · exact hN₁_eq ▸ N₁.2
  · rw [Set.mem_singleton_iff] at hsingle; exact hsingle ▸ hN₂_eq ▸ N₂.2

private lemma two_mul_choose_succ_two (n : ℕ) : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; ring

private def vietaMap (F : Type*) [Field F] : Sym2 F → F × F :=
  Sym2.lift ⟨fun r₁ r₂ ↦ (-(r₁ + r₂), r₁ * r₂), fun r₁ r₂ ↦ by simp [add_comm, mul_comm]⟩

private lemma vietaMap_injective {F : Type*} [Field F] : Function.Injective (vietaMap F) := by
  intro z₁ z₂ h
  induction z₁ using Sym2.ind with
  | _ r₁ r₂ =>
    induction z₂ using Sym2.ind with
    | _ s₁ s₂ =>
      simp only [vietaMap, Sym2.lift_mk, Prod.mk.injEq, neg_inj] at h
      rcases h with ⟨hsum, hprod⟩
      have hfac : (r₁ - s₁) * (r₁ - s₂) = 0 := by linear_combination r₁ * hsum - hprod
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have hr1 := sub_eq_zero.mp h1; rw [hr1, show r₂ = s₂ by linear_combination hsum - hr1]
      · have hr1 := sub_eq_zero.mp h2
        rw [hr1, show r₂ = s₁ by linear_combination hsum - hr1, Sym2.eq_swap]

private lemma two_mul_card_rootless (F : Type*) [Field F] [Fintype F] :
    2 * Nat.card {uv : F × F // ∀ t : F, t ^ 2 + uv.1 * t + uv.2 ≠ 0} =
      Fintype.card F * (Fintype.card F - 1) := by
  classical
  set q := Fintype.card F
  let P : F × F → Prop := fun uv ↦ ∀ t : F, t ^ 2 + uv.1 * t + uv.2 ≠ 0
  rw [Nat.card_eq_fintype_card]; change 2 * Fintype.card {uv : F × F // P uv} = q * (q - 1)
  rw [Fintype.card_subtype, Finset.filter_congr_decidable]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F × F))) P
  rw [Finset.card_univ, Fintype.card_prod, ← sq] at hpart
  have himg : (Finset.univ.filter fun uv : F × F ↦ ¬ P uv) = Finset.univ.image (vietaMap F) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_forall, Classical.not_not,
      Finset.mem_image]
    refine ⟨fun ⟨r₁, hr₁⟩ ↦ ⟨s(r₁, -u - r₁), by
      simp only [vietaMap, Sym2.lift_mk, Prod.mk.injEq]
      exact ⟨by ring, by linear_combination -hr₁⟩⟩, ?_⟩
    rintro ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ r₁ r₂ =>
      simp only [vietaMap, Sym2.lift_mk, Prod.mk.injEq] at hz
      rcases hz with ⟨rfl, rfl⟩; exact ⟨r₁, by ring⟩
  have hcard_hasRoot : 2 * (Finset.univ.filter fun uv : F × F ↦ ¬ P uv).card = (q + 1) * q := by
    rw [himg, Finset.card_image_of_injective _ vietaMap_injective, Finset.card_univ, Sym2.card]
    exact two_mul_choose_succ_two q
  have hq1 : 1 ≤ q := Fintype.card_pos
  have h2part : 2 * (Finset.univ.filter P).card +
      2 * (Finset.univ.filter fun uv : F × F ↦ ¬ P uv).card = 2 * q ^ 2 := by linarith
  rw [hcard_hasRoot] at h2part; zify [hq1] at h2part ⊢; linarith

/-- Over every finite field `F` of cardinality `q = Fintype.card F`, the count of `2`-dimensional
`[full 2 2, 2]`-spaces satisfies `2 * ferrersRankSpaceCount F (full 2 2) 2 2 = q ^ 2 * (q - 1) ^ 2`.
-/
theorem ferrersRankSpaceCount_full_two (F : Type*) [Field F] [Fintype F] :
    2 * ferrersRankSpaceCount F (FerrersBoard.full 2 2) 2 2 =
      Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 2 := by
  classical
  set q := Fintype.card F
  have hbij1 : ferrersRankSpaceCount F (FerrersBoard.full 2 2) 2 2 =
      Nat.card {p : F × F × F × F // isAnisotropicTuple p} := by
    rw [ferrersRankSpaceCount_def]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun p : {p : F × F × F × F // isAnisotropicTuple p} ↦
        ⟨spanFullTwo p.1, isFerrersRankSpace_spanFullTwo_iff.mpr p.2, finrank_spanFullTwo p.1⟩)
      ⟨fun _ _ h ↦ Subtype.ext (spanFullTwo_injective (congrArg Subtype.val h)), ?_⟩)).symm
    rintro ⟨C, hC, hdim⟩; obtain ⟨p, rfl⟩ := exists_spanFullTwo_of_good hC hdim
    exact ⟨⟨p, isFerrersRankSpace_spanFullTwo_iff.mp hC⟩, rfl⟩
  have hbij2 : Nat.card {p : F × F × F × F // isAnisotropicTuple p} =
      Nat.card ({b : F // b ≠ 0} × F × {uv : F × F // ∀ t : F, t ^ 2 + uv.1 * t + uv.2 ≠ 0}) :=
    Nat.card_congr
      { toFun p := (⟨p.1.2.1, p.2.1⟩, p.1.1,
          ⟨(p.1.2.1⁻¹ * (p.1.2.2.2 - p.1.1), -(p.1.2.1⁻¹ * p.1.2.2.1)),
            fun t ↦ by simpa [sub_eq_add_neg] using p.2.2 t⟩)
        invFun x := ⟨(x.2.1, x.1.1, -(x.1.1 * x.2.2.1.2), x.2.1 + x.1.1 * x.2.2.1.1),
          ⟨x.1.2, fun t ↦ by
            have hb := x.1.2
            rw [sub_eq_add_neg, add_sub_cancel_left, inv_mul_cancel_left₀ hb,
              mul_neg, neg_neg, inv_mul_cancel_left₀ hb]; exact x.2.2.2 t⟩⟩
        left_inv p := by
          rcases p with ⟨⟨a, b, c, d⟩, hb, _⟩; ext <;> dsimp only
          · rw [mul_neg, neg_neg, mul_inv_cancel_left₀ hb]
          · rw [mul_inv_cancel_left₀ hb, add_sub_cancel]
        right_inv x := by
          rcases x with ⟨⟨b, hb⟩, a, ⟨⟨u, v⟩, _⟩⟩; ext <;> dsimp only
          · rw [add_sub_cancel_left, inv_mul_cancel_left₀ hb]
          · rw [mul_neg, neg_neg, inv_mul_cancel_left₀ hb] }
  have hcard_nz : Nat.card {b : F // b ≠ 0} = q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  rw [hbij1, hbij2, Nat.card_prod, Nat.card_prod, hcard_nz, Nat.card_eq_fintype_card]
  calc 2 * ((q - 1) * (q * Nat.card {uv : F × F // ∀ t : F, t ^ 2 + uv.1 * t + uv.2 ≠ 0}))
      = (q - 1) * q * (2 * Nat.card {uv : F × F // ∀ t : F, t ^ 2 + uv.1 * t + uv.2 ≠ 0}) := by
        ring
    _ = (q - 1) * q * (q * (q - 1)) := by rw [two_mul_card_rootless F]
    _ = q ^ 2 * (q - 1) ^ 2 := by ring

private lemma qBinom_four_two_real (x : ℝ) : qBinom x 4 2 = (x ^ 2 + 1) * (x ^ 2 + x + 1) := by
  simp only [qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ]; ring

/-- As `q → +∞` along prime powers, `ferrersRankDensityAt q (full 2 2) 2 2` tends to `1 / 2`,
witnessing that optimal `[full 2 2, 2]`-spaces are neither sparse nor dense. -/
theorem tendsto_ferrersRankDensityAt_full_two :
    Filter.Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q (FerrersBoard.full 2 2) 2 2)
      Filter.atTop (nhds (1 / 2)) := by
  have hinv : Filter.Tendsto (fun q : PrimePow ↦ (q.1 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_cast_primePow_atTop
  have hsq : Filter.Tendsto (fun q : PrimePow ↦ ((q.1 : ℝ)⁻¹) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have hnum : Filter.Tendsto (fun q : PrimePow ↦ (1 / 2 : ℝ) * (1 - (q.1 : ℝ)⁻¹) ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2).const_mul (1 / 2 : ℝ)
  have hden : Filter.Tendsto
      (fun q : PrimePow ↦ (1 + ((q.1 : ℝ)⁻¹) ^ 2) * (1 + (q.1 : ℝ)⁻¹ + ((q.1 : ℝ)⁻¹) ^ 2))
      Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hsq).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).add hsq)
  have hrat : Filter.Tendsto
      ((fun q : PrimePow ↦ (1 / 2 : ℝ) * (1 - (q.1 : ℝ)⁻¹) ^ 2) /
        (fun q : PrimePow ↦ (1 + ((q.1 : ℝ)⁻¹) ^ 2) * (1 + (q.1 : ℝ)⁻¹ + ((q.1 : ℝ)⁻¹) ^ 2)))
      Filter.atTop (nhds (1 / 2)) := by simpa using hnum.div hden one_ne_zero
  refine hrat.congr fun q ↦ ?_
  dsimp only [Pi.div_apply]; let x : ℝ := (q.1 : ℝ)
  have hx0 : 0 < x := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))
  have hq1 : 1 ≤ q.1 := Nat.one_le_of_lt (two_le_primePow q)
  have hcount : (ferrersRankSpaceCount (PrimePowField q) (FerrersBoard.full 2 2) 2 2 : ℝ) =
      (1 / 2 : ℝ) * x ^ 2 * (x - 1) ^ 2 := by
    have hnat := ferrersRankSpaceCount_full_two (PrimePowField q); rw [card_primePowField] at hnat
    have hR := congrArg (Nat.cast (R := ℝ)) hnat; push_cast [hq1] at hR
    change 2 * _ = x ^ 2 * (x - 1) ^ 2 at hR; linarith
  have hcards : (FerrersBoard.full 2 2).cells.card = 4 := FerrersBoard.card_cells_full 2 2
  rw [ferrersRankDensityAt_def, ferrersRankDensity_def, card_primePowField, hcards, hcount,
    qBinom_natCast, qBinom_four_two_real]
  change (1 / 2 : ℝ) * (1 - x⁻¹) ^ 2 / ((1 + (x⁻¹) ^ 2) * (1 + x⁻¹ + (x⁻¹) ^ 2)) =
    (1 / 2 : ℝ) * x ^ 2 * (x - 1) ^ 2 / ((x ^ 2 + 1) * (x ^ 2 + x + 1))
  have hden1 : x ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : x ^ 2 + x + 1 ≠ 0 := by positivity
  have hden3 : 1 + (x⁻¹) ^ 2 ≠ 0 := by positivity
  have hden4 : 1 + x⁻¹ + (x⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [hx0.ne', hden1, hden2, hden3, hden4]

end FullTwoBenchmark

end Papers.arxiv_2209_05114
