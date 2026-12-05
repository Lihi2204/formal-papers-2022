module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SidorenkoConjecture
public import Papers.arxiv_2208_02045.Defs

import PaperLib.Combinatorics.DenseGraphLimits.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.Basic
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

/-!
# Sidorenko Graphs and Disjoint Unions of Common Pairs

This module formalizes Section 2 ("Sidorenko Graphs and Disjoint Unions") of
Natalie Behague, Natasha Morrison, and Jonathan A. Noel, *Common Pairs of Graphs*
(`arXiv:2208.02045`).

## Main declarations

- `Papers.arxiv_2208_02045.bernoulli_inequality`: Bernoulli's inequality `(1 + x) ^ r ≥ 1 + r * x`
  for `1 + x ≥ 0` and `r ≥ 1`.
- `Papers.arxiv_2208_02045.isCommonPair_of_isSidorenko`: every pair of nonempty-edge Sidorenko
  graphs is `(p₁, p₂)`-common for all positive `p₁ + p₂ = 1`.
- `Papers.arxiv_2208_02045.commonSet_eq_Ioo_of_isSidorenko`: for nonempty-edge Sidorenko graphs
  `H₁` and `H₂`, the commonality set `commonSet H₁ H₂` equals the full open interval `(0, 1)`.
- `Papers.arxiv_2208_02045.isCommonPair_sigmaGraph`: if `F₁, …, Fₛ` (`s ≥ 1`) are nonempty-edge
  graphs with the same number of edges and each `(Fᵢ, H)` is `(p₁, p₂)`-common, then
  `(⊔ i, Fᵢ, H)` is `(p₁, p₂)`-common.
- `Papers.arxiv_2208_02045.isCommonPair_replicateGraph`: if `(H₁, H₂)` is `(p₁, p₂)`-common,
  then `(s₁ · H₁, s₂ · H₂)` is `(p₁, p₂)`-common for all positive integers `s₁, s₂ ≥ 1`.

## Source correspondence

- `common1.tex:853-857` -> `bernoulli_inequality`.
- `common1.tex:808, 859-866` -> `isCommonPair_of_isSidorenko`.
- `common1.tex:798` (`\pi(H_1, H_2) = (0, 1)` via `th:Sid`) -> `commonSet_eq_Ioo_of_isSidorenko`.
- `common1.tex:871-890` -> `isCommonPair_sigmaGraph`.
- `common1.tex:894-897` -> `isCommonPair_replicateGraph`.

## Formalization Notes

In `common1.tex:873` (`th:unions`) and `common1.tex:878`, the source writes `$t\geq 1$` and
`$1\leq i\leq t$` where `$s$` is the index count of `$F_1,\dots,F_s$`; this typographical slip
is corrected to `s ≥ 1` in `isCommonPair_sigmaGraph`.
-/

public section

namespace Papers.arxiv_2208_02045

open Filter MeasureTheory Set
open TauCeti.DenseGraphLimits

open scoped Topology unitInterval

/-- **Bernoulli's inequality**: if `0 ≤ 1 + x` and `1 ≤ r`, then `1 + r * x ≤ (1 + x) ^ r`. -/
theorem bernoulli_inequality {x r : ℝ} (hx : 0 ≤ 1 + x) (hr : 1 ≤ r) :
    1 + r * x ≤ (1 + x) ^ r :=
  one_add_mul_self_le_rpow_one_add (by linarith) hr

/-- Every Sidorenko graph satisfies `t(K₂, W) ^ e(H) ≤ t(H, W)` for every graphon `W`. -/
theorem homDensity_top_fin_two_pow_le_of_isSidorenko
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : H.IsSidorenko) (W : Graphon Ω μ) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W ^ H.edgeFinset.card ≤ homDensity H W := by
  have hae1 : ∀ᵐ G ∂infiniteSampleLaw W,
      Tendsto (fun n ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (G.restrictFin n))
        atTop (𝓝 (homDensity (⊤ : SimpleGraph (Fin 2)) W)) :=
    tendsto_homDensityFin_infiniteSampleLaw_ae W (⊤ : SimpleGraph (Fin 2))
  have hae2 : ∀ᵐ G ∂infiniteSampleLaw W,
      Tendsto (fun n ↦ homDensityFin H (G.restrictFin n))
        atTop (𝓝 (homDensity H W)) :=
    tendsto_homDensityFin_infiniteSampleLaw_ae W H
  have hae : ∀ᵐ G ∂infiniteSampleLaw W,
      Tendsto (fun n ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (G.restrictFin (n + 1)) ^
          H.edgeFinset.card)
        atTop (𝓝 (homDensity (⊤ : SimpleGraph (Fin 2)) W ^ H.edgeFinset.card)) ∧
      Tendsto (fun n ↦ homDensityFin H (G.restrictFin (n + 1)))
        atTop (𝓝 (homDensity H W)) := by
    filter_upwards [hae1, hae2] with G hG1 hG2
    exact ⟨((tendsto_add_atTop_iff_nat 1).2 hG1).pow H.edgeFinset.card,
      (tendsto_add_atTop_iff_nat 1).2 hG2⟩
  obtain ⟨G, hG1, hG2⟩ := hae.exists
  exact le_of_tendsto_of_tendsto hG1 hG2
    (Eventually.of_forall fun n ↦ hH.homDensityFin_le (G.restrictFin (n + 1)))

private lemma add_div_edge_mul_pow_le_of_pow_le {p y t : ℝ} {e : ℕ}
    (hp : 0 < p) (hpy : 0 ≤ p + y) (he : 1 ≤ e) (hpow : (p + y) ^ e ≤ t) :
    p / (e : ℝ) + y ≤ t / ((e : ℝ) * p ^ (e - 1)) := by
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hdiv : 0 ≤ 1 + y / p := by
    have hEq : 1 + y / p = (p + y) / p := by
      field_simp [hp.ne']
    rw [hEq]
    exact div_nonneg hpy hp.le
  have hbern : 1 + (e : ℝ) * (y / p) ≤ (1 + y / p) ^ e := by
    simpa only [Real.rpow_natCast] using bernoulli_inequality hdiv he1
  have hpow_fac : (p + y) ^ e = p ^ e * (1 + y / p) ^ e := by
    rw [← mul_pow]
    congr 1
    field_simp [hp.ne']
  have hpow_succ : p ^ e = p ^ (e - 1) * p := by
    calc p ^ e = p ^ (e - 1 + 1) := by congr 1; omega
      _ = p ^ (e - 1) * p := pow_succ p (e - 1)
  have hden : 0 < (e : ℝ) * p ^ (e - 1) := by positivity
  have h1 : p / (e : ℝ) + y ≤ (p + y) ^ e / ((e : ℝ) * p ^ (e - 1)) := by
    rw [hpow_fac, hpow_succ]
    have hmul : p * (1 + (e : ℝ) * (y / p)) / (e : ℝ) ≤
        (p ^ (e - 1) * p * (1 + y / p) ^ e) / ((e : ℝ) * p ^ (e - 1)) := by
      have h1' : p * (1 + (e : ℝ) * (y / p)) / (e : ℝ) =
          (p ^ (e - 1) * p * (1 + (e : ℝ) * (y / p))) / ((e : ℝ) * p ^ (e - 1)) := by
        have hp0 : p ^ (e - 1) ≠ 0 := (pow_pos hp (e - 1)).ne'
        field_simp [hp0, heR.ne']
      rw [h1']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbern (by positivity)) hden.le
    have hLHS : p * (1 + (e : ℝ) * (y / p)) / (e : ℝ) = p / (e : ℝ) + y := by
      field_simp [hp.ne', heR.ne']
    rwa [hLHS] at hmul
  exact h1.trans (div_le_div_of_nonneg_right hpow hden.le)

/-- **Sidorenko pairs are common**: if `H₁` and `H₂` are nonempty-edge Sidorenko graphs and
`p₁, p₂ > 0` satisfy `p₁ + p₂ = 1`, then `(H₁, H₂)` is `(p₁, p₂)`-common. -/
theorem isCommonPair_of_isSidorenko {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hH₁ne : H₁ ≠ ⊥) (hH₂ne : H₂ ≠ ⊥) (hH₁ : H₁.IsSidorenko) (hH₂ : H₂.IsSidorenko)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1) :
    IsCommonPair H₁ H₂ p₁ p₂ := by
  refine (isCommonPair_def H₁ H₂ p₁ p₂).mpr ⟨hp₁, hp₂, hsum, hH₁ne, hH₂ne, ?_⟩
  intro W₁ W₂ hW₁₂
  have he₁ : 1 ≤ H₁.edgeFinset.card :=
    Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hH₁ne)
  have he₂ : 1 ≤ H₂.edgeFinset.card :=
    Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hH₂ne)
  have hcompl : W₂ = W₁.compl :=
    Graphon.ext fun a b ↦ by linarith [hW₁₂ a b, W₁.compl_apply a b]
  set x : ℝ := homDensity (⊤ : SimpleGraph (Fin 2)) W₁ - p₁
  have hk2_1 : homDensity (⊤ : SimpleGraph (Fin 2)) W₁ = p₁ + x := by ring
  have hk2_2 : homDensity (⊤ : SimpleGraph (Fin 2)) W₂ = p₂ - x := by
    rw [hcompl, homDensity_top_fin_two_compl]
    linarith [hsum]
  have hnonneg1 : 0 ≤ p₁ + x := by
    rw [← hk2_1]
    exact homDensity_nonneg _ _
  have hnonneg2 : 0 ≤ p₂ + (-x) := by
    have h0 : 0 ≤ homDensity (⊤ : SimpleGraph (Fin 2)) W₂ := homDensity_nonneg _ _
    linarith [h0, hk2_2]
  have hsid1 : (p₁ + x) ^ H₁.edgeFinset.card ≤ homDensity H₁ W₁ := by
    rw [← hk2_1]
    exact homDensity_top_fin_two_pow_le_of_isSidorenko H₁ hH₁ W₁
  have hsid2 : (p₂ + (-x)) ^ H₂.edgeFinset.card ≤ homDensity H₂ W₂ := by
    have h2 := homDensity_top_fin_two_pow_le_of_isSidorenko H₂ hH₂ W₂
    rw [hk2_2] at h2
    linarith [show (p₂ + (-x)) ^ H₂.edgeFinset.card = (p₂ - x) ^ H₂.edgeFinset.card by ring]
  have hb1 := add_div_edge_mul_pow_le_of_pow_le hp₁ hnonneg1 he₁ hsid1
  have hb2 := add_div_edge_mul_pow_le_of_pow_le hp₂ hnonneg2 he₂ hsid2
  linarith

/-- For any two nonempty-edge Sidorenko graphs `H₁` and `H₂`, their commonality set
`commonSet H₁ H₂` equals the entire open interval `(0, 1)`. -/
theorem commonSet_eq_Ioo_of_isSidorenko {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hH₁ne : H₁ ≠ ⊥) (hH₂ne : H₂ ≠ ⊥) (hH₁ : H₁.IsSidorenko) (hH₂ : H₂.IsSidorenko) :
    commonSet H₁ H₂ = Set.Ioo 0 1 := by
  refine Set.Subset.antisymm (commonSet_subset_Ioo H₁ H₂) fun p hp ↦ ?_
  rw [mem_commonSet]
  exact isCommonPair_of_isSidorenko hH₁ne hH₂ne hH₁ hH₂ hp.1 (sub_pos.mpr hp.2) (by ring)

/-- **Disjoint unions of common pairs**: if `s ≥ 1`, `F₁, …, Fₛ` and `H` are nonempty-edge graphs
with `e(Fᵢ) = e(F₀)` for all `i`, and every `(Fᵢ, H)` is `(p₁, p₂)`-common, then
`(⊔ i, Fᵢ, H)` is `(p₁, p₂)`-common. -/
theorem isCommonPair_sigmaGraph {s : ℕ} (hs : 1 ≤ s) {V : Fin s → Type*} [∀ i, Fintype (V i)]
    (F : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (F i).Adj]
    {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1)
    (hFne : ∀ i, F i ≠ ⊥) (hHne : H ≠ ⊥)
    (hsame : ∀ i, (F i).edgeFinset.card = (F ⟨0, hs⟩).edgeFinset.card)
    (hcomm : ∀ i, IsCommonPair (F i) H p₁ p₂) :
    IsCommonPair (sigmaGraph F) H p₁ p₂ := by
  set k : ℕ := (F ⟨0, hs⟩).edgeFinset.card
  have hk_pos : 0 < k := Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr (hFne ⟨0, hs⟩))
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hcard_sigma : (sigmaGraph F).edgeFinset.card = s * k := by
    rw [card_edgeFinset_sigmaGraph]
    simp_rw [hsame]
    simp [k]
  have hsigma_ne : sigmaGraph F ≠ ⊥ := by
    rw [← SimpleGraph.edgeFinset_nonempty, ← Finset.card_pos, hcard_sigma]
    exact Nat.mul_pos hs hk_pos
  refine (isCommonPair_def (sigmaGraph F) H p₁ p₂).mpr
    ⟨hp₁, hp₂, hsum, hsigma_ne, hHne, fun W₁ W₂ hW₁₂ ↦ ?_⟩
  let S : Finset ℝ :=
    Finset.univ.image fun i : Fin s ↦ homDensity (F i) W₁ / ((k : ℝ) * p₁ ^ (k - 1))
  have hS_ne : S.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  let m : ℝ := S.min' hS_ne
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  set x : ℝ := -(p₁ / (k : ℝ)) + m
  have hm_nonneg : 0 ≤ m := by
    dsimp only [m]
    rw [← hi₀]
    exact div_nonneg (homDensity_nonneg _ _) (by positivity)
  have hpx_nonneg : 0 ≤ p₁ / (k : ℝ) + x := by
    have heq : p₁ / (k : ℝ) + x = m := by simp only [x]; ring
    rwa [heq]
  have hterm_ge : ∀ i : Fin s,
      (k : ℝ) * p₁ ^ (k - 1) * (p₁ / (k : ℝ) + x) ≤ homDensity (F i) W₁ := by
    intro i
    have hm_le : m ≤ homDensity (F i) W₁ / ((k : ℝ) * p₁ ^ (k - 1)) :=
      Finset.min'_le S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hden : 0 < (k : ℝ) * p₁ ^ (k - 1) := by positivity
    have heq : p₁ / (k : ℝ) + x = m := by simp only [x]; ring
    rw [heq, mul_comm]
    exact (le_div_iff₀ hden).mp hm_le
  have hprod_ge :
      ((k : ℝ) * p₁ ^ (k - 1) * (p₁ / (k : ℝ) + x)) ^ s ≤ homDensity (sigmaGraph F) W₁ := by
    rw [homDensity_sigmaGraph]
    have hnonneg : 0 ≤ (k : ℝ) * p₁ ^ (k - 1) * (p₁ / (k : ℝ) + x) :=
      mul_nonneg (by positivity) hpx_nonneg
    calc ((k : ℝ) * p₁ ^ (k - 1) * (p₁ / (k : ℝ) + x)) ^ s
        = ∏ _i : Fin s, ((k : ℝ) * p₁ ^ (k - 1) * (p₁ / (k : ℝ) + x)) := by
          simp
      _ ≤ ∏ i : Fin s, homDensity (F i) W₁ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hnonneg) (fun i _ ↦ hterm_ge i)
  have hF3 : p₂ / (H.edgeFinset.card : ℝ) - x ≤
      homDensity H W₂ / ((H.edgeFinset.card : ℝ) * p₂ ^ (H.edgeFinset.card - 1)) := by
    have hci := (hcomm i₀).le_of_sum_eq_one hW₁₂
    rw [hsame i₀] at hci
    have hm_eq : homDensity (F i₀) W₁ / ((k : ℝ) * p₁ ^ (k - 1)) = p₁ / (k : ℝ) + x := by
      rw [hi₀]
      simp only [x]
      ring
    change p₁ / (k : ℝ) + p₂ / (H.edgeFinset.card : ℝ) ≤
      homDensity (F i₀) W₁ / ((k : ℝ) * p₁ ^ (k - 1)) +
      homDensity H W₂ / ((H.edgeFinset.card : ℝ) * p₂ ^ (H.edgeFinset.card - 1)) at hci
    linarith [hci, hm_eq]
  have hbase : 0 ≤ 1 + x * (k : ℝ) / p₁ := by
    have heq : 1 + x * (k : ℝ) / p₁ = ((k : ℝ) / p₁) * (p₁ / (k : ℝ) + x) := by
      field_simp [hp₁.ne', hkR.ne']
    rw [heq]
    exact mul_nonneg (div_nonneg hkR.le hp₁.le) hpx_nonneg
  have hbern : 1 + (s : ℝ) * (x * (k : ℝ) / p₁) ≤ (1 + x * (k : ℝ) / p₁) ^ s := by
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    simpa only [Real.rpow_natCast] using bernoulli_inequality hbase hsR
  have hLHS_id : (k : ℝ) * p₁ ^ (k - 1) * (p₁ / (k : ℝ) + x) =
      p₁ ^ k * (1 + x * (k : ℝ) / p₁) := by
    have hkpow : p₁ ^ k = p₁ ^ (k - 1) * p₁ := by
      calc p₁ ^ k = p₁ ^ (k - 1 + 1) := by congr 1; omega
        _ = p₁ ^ (k - 1) * p₁ := pow_succ p₁ (k - 1)
    rw [hkpow]
    field_simp [hp₁.ne', hkR.ne']
  have hpow_sk : ((k : ℝ) * p₁ ^ (k - 1) * (p₁ / (k : ℝ) + x)) ^ s =
      p₁ ^ (s * k) * (1 + x * (k : ℝ) / p₁) ^ s := by
    rw [hLHS_id, mul_pow, ← pow_mul, mul_comm k s]
  have hsk_pos : 0 < s * k := Nat.mul_pos hs hk_pos
  have hden : 0 < ((s * k : ℕ) : ℝ) * p₁ ^ (s * k - 1) := by positivity
  have hF1 : p₁ / ((s * k : ℕ) : ℝ) + x ≤
      homDensity (sigmaGraph F) W₁ / (((s * k : ℕ) : ℝ) * p₁ ^ (s * k - 1)) := by
    have hpow_sk_succ : p₁ ^ (s * k) = p₁ ^ (s * k - 1) * p₁ := by
      calc p₁ ^ (s * k) = p₁ ^ (s * k - 1 + 1) := by congr 1; omega
        _ = p₁ ^ (s * k - 1) * p₁ := pow_succ p₁ (s * k - 1)
    have h1 : p₁ / ((s * k : ℕ) : ℝ) + x ≤
        ((k : ℝ) * p₁ ^ (k - 1) * (p₁ / (k : ℝ) + x)) ^ s /
          (((s * k : ℕ) : ℝ) * p₁ ^ (s * k - 1)) := by
      rw [hpow_sk, hpow_sk_succ]
      have hp_ne : p₁ ^ (s * k - 1) ≠ 0 := (pow_pos hp₁ (s * k - 1)).ne'
      have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      have hLHS' : p₁ / ((s * k : ℕ) : ℝ) + x =
          (p₁ ^ (s * k - 1) * p₁ * (1 + (s : ℝ) * (x * (k : ℝ) / p₁))) /
            (((s * k : ℕ) : ℝ) * p₁ ^ (s * k - 1)) := by
        push_cast
        field_simp [hp₁.ne', hkR.ne', hp_ne, hs_ne]
      rw [hLHS']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbern (by positivity)) hden.le
    exact h1.trans (div_le_div_of_nonneg_right hprod_ge hden.le)
  rw [hcard_sigma]
  linarith [hF1, hF3]

/-- **Replicate disjoint unions preserve commonality**: if `(H₁, H₂)` is `(p₁, p₂)`-common and
`s₁, s₂ ≥ 1`, then `(s₁ · H₁, s₂ · H₂)` is `(p₁, p₂)`-common. -/
theorem isCommonPair_replicateGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {p₁ p₂ : ℝ}
    (hcomm : IsCommonPair H₁ H₂ p₁ p₂) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    IsCommonPair (replicateGraph s₁ H₁) (replicateGraph s₂ H₂) p₁ p₂ := by
  have hp₁ := hcomm.pos_left
  have hp₂ := hcomm.pos_right
  have hsum := hcomm.add_eq_one
  have hH₁ne := hcomm.ne_bot_left
  have hH₂ne := hcomm.ne_bot_right
  have hstep1 : IsCommonPair (sigmaGraph (fun _ : Fin s₁ ↦ H₁)) H₂ p₁ p₂ :=
    isCommonPair_sigmaGraph hs₁ (fun _ : Fin s₁ ↦ H₁) H₂ hp₁ hp₂ hsum
      (fun _ ↦ hH₁ne) hH₂ne (fun _ ↦ rfl) (fun _ ↦ hcomm)
  have hrep1 : IsCommonPair (replicateGraph s₁ H₁) H₂ p₁ p₂ :=
    (isCommonPair_congr (replicateGraphIsoSigmaGraph s₁ H₁) SimpleGraph.Iso.refl p₁ p₂).mpr hstep1
  have hrep1_symm : IsCommonPair H₂ (replicateGraph s₁ H₁) p₂ p₁ :=
    (isCommonPair_symm _ _ _ _).mp hrep1
  have hstep2 : IsCommonPair (sigmaGraph (fun _ : Fin s₂ ↦ H₂)) (replicateGraph s₁ H₁) p₂ p₁ :=
    isCommonPair_sigmaGraph hs₂ (fun _ : Fin s₂ ↦ H₂) (replicateGraph s₁ H₁) hp₂ hp₁
      (by linarith) (fun _ ↦ hH₂ne) hrep1.ne_bot_left (fun _ ↦ rfl) (fun _ ↦ hrep1_symm)
  have hrep2 : IsCommonPair (replicateGraph s₂ H₂) (replicateGraph s₁ H₁) p₂ p₁ :=
    (isCommonPair_congr (replicateGraphIsoSigmaGraph s₂ H₂) SimpleGraph.Iso.refl p₂ p₁).mpr hstep2
  exact (isCommonPair_symm _ _ _ _).mp hrep2

end Papers.arxiv_2208_02045
