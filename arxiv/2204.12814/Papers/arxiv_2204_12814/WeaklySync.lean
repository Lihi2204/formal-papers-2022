/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12814.WeaklySyncBuild

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Weakly Synchronizing Markov Decision Processes

This module formalizes Section 4 of Doyen and van den Bogaard (`arXiv:2204.12814`):

* Sure weakly synchronizing characterization (`[DMS19, Lemma 18]`) and **Lemma 4**
  (`lem:sure-weakly`): if `d₀ ∉ ⟨⟨1⟩⟩_sure^weakly(T)`, then for every strategy `σ`, at most `2^n`
  distributions in `M^σ` are `1`-synchronized in `T`.
* **Lemma 5** (`lem:ls-weakly`) and `[DMS19, Theorem 7]`: equivalence of limit-sure and
  almost-sure weakly synchronizing and characterization via `∃ T' ⊆ T, d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')
  ∧ T' ∈ ⟨⟨1⟩⟩_limit^event(Pre(T'))`.
* **Theorem 2** (`theo:epsilon-weakly`): if `d₀ ∉ ⟨⟨1⟩⟩_almost^weakly(T)`, then for every
  strategy `σ`, at most `N_w = 2^n` distributions in `M^σ` are strictly `(1 - ε_w)`-synchronized
  in `T`, where `ε_w = α₀ · α^((n + 2) · 4^n) / n^(2^n + 1)`.

## Main results

* `MDP.mem_winRegion_weakly_sure_iff` (`[DMS19, Lemma 18]`): sure weakly synchronizing
  characterization via `S ⊆ T`, `Supp(d₀) ⊆ Pre^k(S)`, and `S ⊆ Pre^r(S)` (`r ≥ 1`).
* `MDP.not_sure_weakly_card_le` (**Lemma 4**): at most `2^n` positions satisfy `M_i^σ(T) = 1`.
* `MDP.not_weakly_cond_bound`: Theorem 2's quantitative bound under the negation of Lemma 5's
  right-hand side.
* `MDP.winRegion_weakly_limit_eq_almost` (`[DMS19, Theorem 7]`):
  `⟨⟨1⟩⟩_limit^weakly(T) = ⟨⟨1⟩⟩_almost^weakly(T)`.
* `MDP.mem_winRegion_weakly_almost_iff` (**Lemma 5**): `d₀ ∈ ⟨⟨1⟩⟩_almost^weakly(T)` iff there
  exists `T' ⊆ T` with `d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')` and `T' ∈ ⟨⟨1⟩⟩_limit^event(Pre T')`.
* `MDP.not_almost_weakly_bound` (**Theorem 2**): at most `2^n` positions satisfy
  `M_i^σ(T) > 1 - ε_w`.
-/

open Filter
open scoped ENNReal

public section

namespace Papers.arxiv_2204_12814

section SureWeakly

variable {Q A : Type*}

private theorem exists_repeat_of_sure_weakly_aux [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (σ : Strategy Q A) {i₁ i₂ : ℕ} (hlt : i₁ < i₂)
    (h1 : probMass (M.dist d₀ σ i₁) T = 1)
    (hsupp : (M.dist d₀ σ i₁).support = (M.dist d₀ σ i₂).support) :
    ∃ S ⊆ T, (∃ k : ℕ, d₀.support ⊆ (M.pre^[k]) S) ∧ (∃ r : ℕ, 1 ≤ r ∧ S ⊆ (M.pre^[r]) S) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  let S := (M.dist d₀ σ i₁).support
  have hST : S ⊆ T := (probMass_eq_one_iff _ _).mp h1
  have hd₀_ev : d₀ ∈ M.winRegion .event .sure S := by
    rw [M.mem_winRegion_sure_iff]
    refine ⟨σ, isSyncSeq_event_iff.mpr ⟨i₁, isPSynchronized_iff.mpr ?_⟩⟩
    rw [(probMass_eq_one_iff _ _).mpr (subset_refl S)]
  obtain ⟨k, hk⟩ := (M.mem_winRegion_event_sure_iff d₀ S).mp hd₀_ev
  obtain ⟨σ', hσ'⟩ := M.exists_strategy_dist_shift d₀ σ i₁
  have hshift : M.dist (M.dist d₀ σ i₁) σ' (i₂ - i₁) = M.dist d₀ σ i₂ := by
    rw [hσ', Nat.add_sub_cancel' (le_of_lt hlt)]
  have hS1 : probMass (M.dist (M.dist d₀ σ i₁) σ' (i₂ - i₁)) S = 1 := by
    rw [hshift, probMass_eq_one_iff, ← hsupp]
  have hS0 : probMass (M.dist (M.dist d₀ σ i₁) σ' (i₂ - i₁)) Sᶜ = 0 := by
    linarith [probMass_add_compl (M.dist (M.dist d₀ σ i₁) σ' (i₂ - i₁)) S]
  have hesc := M.probMass_compl_pre_iter_le (M.dist d₀ σ i₁) σ' S (i₂ - i₁)
  rw [hS0] at hesc
  have hpos : 0 < M.minPosProb ^ (i₂ - i₁) := pow_pos M.minPosProb_pos _
  have hc0 : probMass (M.dist d₀ σ i₁) ((M.pre^[i₂ - i₁]) S)ᶜ = 0 := by
    nlinarith [probMass_nonneg (M.dist d₀ σ i₁) ((M.pre^[i₂ - i₁]) S)ᶜ]
  have h1pre : probMass (M.dist d₀ σ i₁) ((M.pre^[i₂ - i₁]) S) = 1 := by
    linarith [probMass_add_compl (M.dist d₀ σ i₁) ((M.pre^[i₂ - i₁]) S)]
  have hSsub : S ⊆ (M.pre^[i₂ - i₁]) S := (probMass_eq_one_iff _ _).mp h1pre
  exact ⟨S, hST, ⟨k, hk⟩, ⟨i₂ - i₁, by omega, hSsub⟩⟩

/-- `[DMS19, Lemma 18]`: Sure weakly synchronizing characterization. -/
theorem MDP.mem_winRegion_weakly_sure_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .weakly .sure T ↔
      ∃ S ⊆ T, (∃ k : ℕ, d₀.support ⊆ (M.pre^[k]) S) ∧
        (∃ r : ℕ, 1 ≤ r ∧ S ⊆ (M.pre^[r]) S) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  constructor
  · intro hwin
    rw [M.mem_winRegion_sure_iff] at hwin
    rcases hwin with ⟨σ, hσ⟩
    rw [isSyncSeq_weakly_iff] at hσ
    let pos : ℕ → ℕ := Nat.rec
      (Classical.choose (hσ 0))
      (fun _ prev => Classical.choose (hσ (prev + 1)))
    have hpos_strict : StrictMono pos := by
      refine strictMono_nat_of_lt_succ fun j => ?_
      have hge := (Classical.choose_spec (hσ (pos j + 1))).1
      exact Nat.lt_of_succ_le hge
    have hpos_one : ∀ j, probMass (M.dist d₀ σ (pos j)) T = 1 := by
      intro j
      cases j with
      | zero =>
        have h := (Classical.choose_spec (hσ 0)).2
        rw [isPSynchronized_iff] at h
        exact le_antisymm (probMass_le_one _ _) h
      | succ j =>
        have h := (Classical.choose_spec (hσ (pos j + 1))).2
        rw [isPSynchronized_iff] at h
        exact le_antisymm (probMass_le_one _ _) h
    have hnotinj : ¬ Function.Injective (fun j : ℕ => (M.dist d₀ σ (pos j)).support) := fun hinj =>
      (not_finite_iff_infinite.mpr inferInstance) (Finite.of_injective _ hinj)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨j₁, j₂, heq, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact exists_repeat_of_sure_weakly_aux M d₀ T σ (hpos_strict hlt) (hpos_one j₁) heq
    · exact exists_repeat_of_sure_weakly_aux M d₀ T σ (hpos_strict hgt) (hpos_one j₂) heq.symm
  · rintro ⟨S, hST, ⟨k, hk⟩, ⟨r, hr, hSr⟩⟩
    obtain ⟨f₀, hf₀⟩ := M.exists_markov_pre_countdown S k
    obtain ⟨fr, hfr⟩ := M.exists_markov_pre_countdown S r
    let f : ℕ → Q → PMF A := fun t q => if t < k then f₀ t q else fr ((t - k) % r) q
    have hpre : ∀ j ≤ k,
        M.dist d₀ (Strategy.ofMarkov f) j = M.dist d₀ (Strategy.ofMarkov f₀) j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [M.dist_ofMarkov_succ, ih (Nat.le_of_succ_le hj), M.dist_ofMarkov_succ]
        have hlt : j < k := Nat.lt_of_succ_le hj
        simp [f, hlt]
    have hstep_r : ∀ c j, j ≤ r →
        M.dist d₀ (Strategy.ofMarkov f) (k + c * r + j) =
          M.dist (M.dist d₀ (Strategy.ofMarkov f) (k + c * r)) (Strategy.ofMarkov fr) j := by
      intro c j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← Nat.add_assoc, M.dist_ofMarkov_succ, ih (Nat.le_of_succ_le hj), M.dist_ofMarkov_succ]
        have hnotlt : ¬ k + c * r + j < k := by omega
        have hmod : (k + c * r + j - k) % r = j := by
          have hsub : k + c * r + j - k = j + c * r := by omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_of_succ_le hj)]
        simp [f, hnotlt, hmod]
    have hcycle : ∀ c : ℕ, probMass (M.dist d₀ (Strategy.ofMarkov f) (k + c * r)) S = 1 := by
      intro c
      induction c with
      | zero =>
        simp only [zero_mul, add_zero, hpre k le_rfl]
        have h1 : probMass d₀ ((M.pre^[k]) S) = 1 := (probMass_eq_one_iff d₀ _).mpr hk
        exact le_antisymm (probMass_le_one _ _) (by linarith [hf₀ d₀])
      | succ c ih =>
        have hadd : k + (c + 1) * r = k + c * r + r := by ring
        rw [hadd, hstep_r c r le_rfl]
        have h1 : probMass (M.dist d₀ (Strategy.ofMarkov f) (k + c * r)) ((M.pre^[r]) S) = 1 := by
          rw [probMass_eq_one_iff]
          exact ((probMass_eq_one_iff _ _).mp ih).trans hSr
        have hle_fr := hfr (M.dist d₀ (Strategy.ofMarkov f) (k + c * r))
        exact le_antisymm (probMass_le_one _ _) (by linarith)
    rw [M.mem_winRegion_sure_iff]
    refine ⟨Strategy.ofMarkov f, isSyncSeq_weakly_iff.mpr fun N => ?_⟩
    refine ⟨k + N * r, ?_, isPSynchronized_iff.mpr ?_⟩
    · have : N ≤ N * r := Nat.le_mul_of_pos_right N (by omega)
      omega
    · have h1 := hcycle N
      have hle := probMass_mono (M.dist d₀ (Strategy.ofMarkov f) (k + N * r)) hST
      linarith

/-- **Lemma 4 (`lem:sure-weakly`)**: If `d₀` is not sure weakly synchronizing in `T`, then under
every strategy `σ`, at most `2^n` distributions in `M^σ` are `1`-synchronized in `T`. -/
theorem MDP.not_sure_weakly_card_le [Fintype Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hnot : d₀ ∉ M.winRegion .weakly .sure T)
    (σ : Strategy Q A) :
    {i : ℕ | probMass (M.dist d₀ σ i) T = 1}.Finite ∧
      {i : ℕ | probMass (M.dist d₀ σ i) T = 1}.ncard ≤ 2 ^ Fintype.card Q := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let E : Set ℕ := {i : ℕ | probMass (M.dist d₀ σ i) T = 1}
  let g : E → Finset Q := fun i => Finset.univ.filter (· ∈ (M.dist d₀ σ i.1).support)
  have hinj : Function.Injective g := by
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    apply Subtype.ext
    by_contra hne
    have hsupp : (M.dist d₀ σ i₁).support = (M.dist d₀ σ i₂).support := by
      ext q
      have := Finset.ext_iff.mp heq q
      simpa [g] using this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot ((M.mem_winRegion_weakly_sure_iff d₀ T).mpr
        (exists_repeat_of_sure_weakly_aux M d₀ T σ hlt hi₁ hsupp))
    · exact hnot ((M.mem_winRegion_weakly_sure_iff d₀ T).mpr
        (exists_repeat_of_sure_weakly_aux M d₀ T σ hgt hi₂ hsupp.symm))
  have hfin : E.Finite := Set.finite_coe_iff.mp (Finite.of_injective g hinj)
  refine ⟨hfin, ?_⟩
  let _ : Fintype E := hfin.fintype
  have hcard : Fintype.card E ≤ Fintype.card (Finset Q) := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_finset] at hcard
  rw [Set.ncard_eq_toFinset_card E hfin]
  have heq_card : hfin.toFinset.card = Fintype.card E := by rw [Set.Finite.card_toFinset]
  omega

end SureWeakly

section Theorem2Induction

variable {Q A : Type*}

/-- Quantitative bound of **Theorem 2** under the negation of Lemma 5's condition: if no `T' ⊆ T`
satisfies both `d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')` and `T' ∈ ⟨⟨1⟩⟩_limit^event(Pre T')`, then for every
strategy `σ`, at most `2^n` distributions in `M^σ` are strictly `(1 - ε_w)`-synchronized in `T`. -/
theorem MDP.not_weakly_cond_bound [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q)
    (hcond : ¬ ∃ T' ⊆ T, d₀ ∈ M.winRegion .event .limit T' ∧ M.winSet .event .limit (M.pre T') T')
    (σ : Strategy Q A) :
    let n := Fintype.card Q
    let εw := minPosDistProb d₀ * M.minPosProb ^ ((n + 2) * 4 ^ n) / (n : ℝ) ^ (2 ^ n + 1)
    {i : ℕ | 1 - εw < probMass (M.dist d₀ σ i) T}.Finite ∧
      {i : ℕ | 1 - εw < probMass (M.dist d₀ σ i) T}.ncard ≤ 2 ^ n := by
  classical
  set n := Fintype.card Q
  set α := M.minPosProb
  set α₀ := minPosDistProb d₀
  set εw := α₀ * α ^ ((n + 2) * 4 ^ n) / (n : ℝ) ^ (2 ^ n + 1)
  have hα_pos : 0 < α := M.minPosProb_pos
  have hα_le1 : α ≤ 1 := M.minPosProb_le_one
  have hα₀_pos : 0 < α₀ := minPosDistProb_pos d₀
  have hα₀_le1 : α₀ ≤ 1 := minPosDistProb_le_one d₀
  have hn_pos : 1 ≤ n := Fintype.card_pos
  by_cases hn1 : n = 1
  · have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    by_cases hT : q₀ ∈ T
    · exfalso
      apply hcond
      have hTun : T = Set.univ := by
        ext q; rw [Subsingleton.elim q q₀]; simpa using hT
      have hpre_un : M.pre T = Set.univ := by
        ext q
        simp only [Set.mem_univ, iff_true]
        obtain ⟨a⟩ := ‹Nonempty A›
        exact M.mem_pre_iff.mpr ⟨a, by rw [hTun]; exact Set.subset_univ _⟩
      have hall_lim : ∀ d : PMF Q, d ∈ M.winRegion .event .limit Set.univ := by
        intro d
        rw [M.mem_winRegion_limit_iff]
        intro ε hε
        obtain ⟨a⟩ := ‹Nonempty A›
        refine ⟨Strategy.ofPure fun _ => a, isSyncSeq_event_iff.mpr ⟨0, isPSynchronized_iff.mpr ?_⟩⟩
        rw [MDP.dist_zero, probMass_univ]; linarith
      refine ⟨T, subset_refl T, ?_, ?_⟩
      · rw [hTun]; exact hall_lim d₀
      · rw [M.winSet_iff, hpre_un]
        refine ⟨PMF.pure q₀, ?_, hall_lim (PMF.pure q₀)⟩
        ext q; rw [Subsingleton.elim q q₀]; simp [hT]
    · have hTe : T = ∅ := by
        ext q; rw [Subsingleton.elim q q₀]; simp [hT]
      have hα1 : α = 1 := by
        apply le_antisymm hα_le1
        refine M.le_minPosProb fun q a q' _ => ?_
        have hq' : M.delta q a q' = 1 := by
          have h1 := (M.delta q a).tsum_coe
          rw [tsum_fintype, Fintype.sum_subsingleton _ q'] at h1
          exact h1
        simp [hq']
      have hα₀1 : α₀ = 1 := by
        apply le_antisymm hα₀_le1
        refine le_minPosDistProb d₀ fun q _ => ?_
        have hq : d₀ q = 1 := by
          have h1 := d₀.tsum_coe
          rw [tsum_fintype, Fintype.sum_subsingleton _ q] at h1
          exact h1
        simp [hq]
      have hεw1 : εw = 1 := by simp [εw, hn1, hα1, hα₀1]
      have hemp : {i : ℕ | 1 - εw < probMass (M.dist d₀ σ i) T} = ∅ := by
        ext i; simp [hTe, hεw1, probMass_empty]
      dsimp only
      rw [hemp]; simp
  · have hn2 : 2 ≤ n := by omega
    have hnR_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
    set F := (n + 1) * 2 ^ n
    let z : ℕ → ℝ := fun k => (α₀ / (n : ℝ)) * (α ^ (F + 1) / (n : ℝ)) ^ k
    have hz_pos : ∀ k, 0 < z k := fun k =>
      mul_pos (div_pos hα₀_pos hnR_pos) (pow_pos (div_pos (pow_pos hα_pos _) hnR_pos) k)
    have hz_anti : Antitone z := by
      refine antitone_nat_of_succ_le fun k => ?_
      have hratio : α ^ (F + 1) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hnR_pos]
        exact (pow_le_one₀ (le_of_lt hα_pos) hα_le1).trans (by linarith)
      simp only [z, pow_succ]
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (le_of_lt (hz_pos k)) hratio
    have hεw_le_z : εw ≤ z (2 ^ n) := by
      have hexp : (F + 1) * 2 ^ n ≤ (n + 2) * 4 ^ n := by
        have h4 : (2 ^ n) * (2 ^ n) = 4 ^ n := by
          rw [← mul_pow]; norm_num
        have h2le4 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
        calc (F + 1) * 2 ^ n
            = (n + 1) * (2 ^ n * 2 ^ n) + 2 ^ n := by simp only [F]; ring
          _ = (n + 1) * 4 ^ n + 2 ^ n := by rw [h4]
          _ ≤ (n + 1) * 4 ^ n + 4 ^ n := Nat.add_le_add_left h2le4 _
          _ = (n + 2) * 4 ^ n := by ring
      have hpow : α ^ ((n + 2) * 4 ^ n) ≤ α ^ ((F + 1) * 2 ^ n) :=
        pow_le_pow_of_le_one (le_of_lt hα_pos) hα_le1 hexp
      have hzeq : z (2 ^ n) = α₀ * α ^ ((F + 1) * 2 ^ n) / (n : ℝ) ^ (2 ^ n + 1) := by
        simp only [z, div_pow]
        rw [← pow_mul, pow_succ]
        field_simp [ne_of_gt hnR_pos]
      rw [hzeq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (le_of_lt hα₀_pos))
        (pow_nonneg (le_of_lt hnR_pos) _)
    have hnz_eq : ∀ k, (n : ℝ) * z (k + 1) = z k * α ^ (F + 1) := by
      intro k
      simp only [z, pow_succ]
      field_simp [ne_of_gt hnR_pos]
    have hstep_ind : ∀ k ≤ 2 ^ n, ∀ pos : Fin k → ℕ, StrictMono pos →
        (∀ j : Fin k, 1 - εw < probMass (M.dist d₀ σ (pos j)) T) →
        ∃ sets : Fin k → Set Q,
          (∀ j : Fin k, (sets j).Nonempty ∧ sets j ⊆ T) ∧
          Function.Injective sets ∧
          (∀ j : Fin k, ∀ i > pos j,
            probMass (M.dist d₀ σ i) (sets j) ≤ 1 - z (j.1 + 1) * α ^ (F + 1)) := by
      intro k
      induction k with
      | zero =>
        intro _ _ _ _
        exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      | succ k ih =>
        intro hk pos hstrict hpos_sync
        let pos' : Fin k → ℕ := fun j => pos j.castSucc
        have hstrict' : StrictMono pos' :=
          fun a b hab => hstrict (Fin.castSucc_lt_castSucc_iff.mpr hab)
        have hpos_sync' : ∀ j : Fin k, 1 - εw < probMass (M.dist d₀ σ (pos' j)) T :=
          fun j => hpos_sync j.castSucc
        obtain ⟨sets', hsets'_ne, hsets'_inj, hsets'_bd⟩ :=
          ih (Nat.le_of_succ_le hk) pos' hstrict' hpos_sync'
        let lastIdx : Fin (k + 1) := Fin.last k
        let dlast := M.dist d₀ σ (pos lastIdx)
        have hdlast_sync : 1 - εw < probMass dlast T := hpos_sync lastIdx
        let Tnew : Set Q := {q | q ∈ T ∧ z (k + 1) < (dlast q).toReal}
        have hεw_le_zk1 : εw ≤ z (k + 1) := hεw_le_z.trans (hz_anti hk)
        have hTnew_ne : Tnew.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hall_le : ∀ q ∈ T, (dlast q).toReal ≤ z (k + 1) := by
            intro q hqT
            by_contra hgt
            push Not at hgt
            have : q ∈ Tnew := ⟨hqT, hgt⟩
            rw [hemp] at this
            exact this
          have hsum_le : probMass dlast T ≤ (n : ℝ) * z (k + 1) := by
            rw [probMass_eq_sum]
            calc ∑ q : Q, (if q ∈ T then (dlast q).toReal else 0)
                ≤ ∑ _q : Q, z (k + 1) := by
                  refine Finset.sum_le_sum fun q _ => ?_
                  split_ifs with hqT
                  · exact hall_le q hqT
                  · exact le_of_lt (hz_pos (k + 1))
              _ = (n : ℝ) * z (k + 1) := by simp [n]
          have hnz_le_half : (n : ℝ) * z (k + 1) ≤ 1 / 2 := by
            rw [hnz_eq k]
            have hz0 : z k ≤ z 0 := hz_anti (Nat.zero_le k)
            have hz0_val : z 0 = α₀ / (n : ℝ) := by simp [z]
            have hz0_half : z 0 ≤ 1 / 2 := by
              rw [hz0_val, div_le_div_iff₀ hnR_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
            have hp1 : α ^ (F + 1) ≤ 1 := pow_le_one₀ (le_of_lt hα_pos) hα_le1
            nlinarith [hz_pos k]
          have hεw_lt_half : εw < 1 / 2 := by
            have h1 : εw ≤ z (k + 1) := hεw_le_zk1
            have h2 : z (k + 1) ≤ (n : ℝ) * z (k + 1) / 2 := by
              have : 2 * z (k + 1) ≤ (n : ℝ) * z (k + 1) :=
                mul_le_mul_of_nonneg_right hnR_ge2 (le_of_lt (hz_pos (k + 1)))
              linarith
            linarith
          linarith
        have hTnew_sub : Tnew ⊆ T := fun _ h => h.1
        have hTnew_mass : 1 - z k * α ^ (F + 1) < probMass dlast Tnew := by
          have hdiff_le : probMass dlast (T \ Tnew) ≤ ((n : ℝ) - 1) * z (k + 1) := by
            rcases hTnew_ne with ⟨qstar, hqstar⟩
            rw [probMass_eq_sum]
            have hfilt :
                ∑ q : Q, (if q ∈ T \ Tnew then (dlast q).toReal else 0) =
                  ∑ q ∈ Finset.univ.filter (· ∈ T \ Tnew), (dlast q).toReal := by
              rw [Finset.sum_filter]
            rw [hfilt]
            have hcard_le : (Finset.univ.filter (· ∈ T \ Tnew)).card ≤ n - 1 := by
              have hnotmem : qstar ∉ Finset.univ.filter (· ∈ T \ Tnew) := by
                simp [hqstar]
              have hss : Finset.univ.filter (· ∈ T \ Tnew) ⊆ Finset.univ.erase qstar := by
                intro x hx
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
                rintro rfl; exact hnotmem hx
              have := Finset.card_le_card hss
              simpa [Finset.card_erase_of_mem, n] using this
            calc ∑ q ∈ Finset.univ.filter (· ∈ T \ Tnew), (dlast q).toReal
                ≤ ∑ _q ∈ Finset.univ.filter (· ∈ T \ Tnew), z (k + 1) := by
                  refine Finset.sum_le_sum fun q hq => ?_
                  rw [Finset.mem_filter] at hq
                  by_contra hgt
                  push Not at hgt
                  exact hq.2.2 ⟨hq.2.1, hgt⟩
              _ = ((Finset.univ.filter (· ∈ T \ Tnew)).card : ℝ) * z (k + 1) := by simp
              _ ≤ ((n - 1 : ℕ) : ℝ) * z (k + 1) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
                    (le_of_lt (hz_pos (k + 1)))
              _ = ((n : ℝ) - 1) * z (k + 1) := by rw [Nat.cast_sub hn_pos, Nat.cast_one]
          have hdisj : Disjoint Tnew (T \ Tnew) := disjoint_sdiff_self_right
          have hunion : Tnew ∪ (T \ Tnew) = T := Set.union_sdiff_cancel hTnew_sub
          have hadd := probMass_union_disjoint dlast hdisj
          rw [hunion] at hadd
          have hnz := hnz_eq k
          linarith
        have hTnew_ne_prev : ∀ j : Fin k, Tnew ≠ sets' j := by
          intro j heq
          have hlt_pos : pos' j < pos lastIdx := hstrict (Fin.castSucc_lt_last j)
          have hbd := hsets'_bd j (pos lastIdx) hlt_pos
          have hz_le : z k ≤ z (j.1 + 1) := hz_anti (Nat.succ_le_of_lt j.2)
          have hmul_le : z k * α ^ (F + 1) ≤ z (j.1 + 1) * α ^ (F + 1) :=
            mul_le_mul_of_nonneg_right hz_le (pow_nonneg (le_of_lt hα_pos) _)
          rw [← heq] at hbd
          linarith
        have hd₀_lim_Tnew : d₀ ∈ M.winRegion .event .limit Tnew := by
          by_contra hnotlim
          have hthm1 := M.not_limit_event_bound d₀ Tnew hnotlim σ (pos lastIdx)
          have hzk_lt : z k * α ^ (F + 1) < α₀ * α ^ F := by
            have hz0 : z k ≤ z 0 := hz_anti (Nat.zero_le k)
            have hz0_val : z 0 = α₀ / (n : ℝ) := by simp [z]
            have hlt1 : α₀ / (n : ℝ) < α₀ := by
              rw [div_lt_iff₀ hnR_pos]
              nlinarith
            have hp_le : α ^ (F + 1) ≤ α ^ F :=
              pow_le_pow_of_le_one (le_of_lt hα_pos) hα_le1 (Nat.le_succ F)
            have h1 : z k * α ^ (F + 1) ≤ (α₀ / (n : ℝ)) * α ^ F := by
              calc z k * α ^ (F + 1) ≤ z 0 * α ^ F :=
                    mul_le_mul hz0 hp_le (pow_nonneg (le_of_lt hα_pos) _) (le_of_lt (hz_pos 0))
                _ = (α₀ / (n : ℝ)) * α ^ F := by rw [hz0_val]
            have h2 : (α₀ / (n : ℝ)) * α ^ F < α₀ * α ^ F :=
              mul_lt_mul_of_pos_right hlt1 (pow_pos hα_pos F)
            linarith
          change probMass dlast Tnew ≤ 1 - α₀ * α ^ F at hthm1
          linarith
        have hTnew_not_pre : ¬ M.winSet .event .limit (M.pre Tnew) Tnew := fun hpre =>
          hcond ⟨Tnew, hTnew_sub, hd₀_lim_Tnew, hpre⟩
        have hTnew_bd : ∀ i > pos lastIdx,
            probMass (M.dist d₀ σ i) Tnew ≤ 1 - z (k + 1) * α ^ (F + 1) := by
          intro i hi
          obtain ⟨σ', hσ'⟩ := M.exists_strategy_dist_shift d₀ σ (pos lastIdx)
          have hTnew_supp : Tnew ⊆ dlast.support := fun q hq => by
            rw [PMF.mem_support_iff]
            intro h0
            have hgt := hq.2
            simp [h0] at hgt
            linarith [hz_pos (k + 1)]
          have hrem2 := M.not_limit_event_bound_of_subset dlast hTnew_ne hTnew_supp (M.pre Tnew)
            hTnew_not_pre (fun q hq => le_of_lt hq.2) σ' (i - 1 - pos lastIdx)
          have hshift_eq : M.dist dlast σ' (i - 1 - pos lastIdx) = M.dist d₀ σ (i - 1) := by
            rw [hσ', Nat.add_sub_cancel' (by omega)]
          rw [hshift_eq] at hrem2
          have hcompl1 : z (k + 1) * α ^ F ≤ probMass (M.dist d₀ σ (i - 1)) (M.pre Tnew)ᶜ := by
            linarith [probMass_add_compl (M.dist d₀ σ (i - 1)) (M.pre Tnew)]
          have hesc := M.probMass_dist_add_compl_ge d₀ σ Tnew (i - 1) 1
          have hi_eq : i - 1 + 1 = i := by omega
          rw [hi_eq, Function.iterate_one, pow_one] at hesc
          have hge : z (k + 1) * α ^ (F + 1) ≤ probMass (M.dist d₀ σ i) Tnewᶜ := by
            calc z (k + 1) * α ^ (F + 1)
                = (z (k + 1) * α ^ F) * α := by rw [pow_succ]; ring
              _ ≤ probMass (M.dist d₀ σ (i - 1)) (M.pre Tnew)ᶜ * α :=
                  mul_le_mul_of_nonneg_right hcompl1 (le_of_lt hα_pos)
              _ ≤ probMass (M.dist d₀ σ i) Tnewᶜ := hesc
          linarith [probMass_add_compl (M.dist d₀ σ i) Tnew]
        let sets : Fin (k + 1) → Set Q := Fin.snoc sets' Tnew
        refine ⟨sets, ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [sets, hTnew_ne, hTnew_sub]
          · intro j'; simpa [sets] using hsets'_ne j'
        · intro j₁ j₂
          refine Fin.lastCases ?_ ?_ j₁ <;> refine Fin.lastCases ?_ ?_ j₂
          · intro _; rfl
          · intro j₂' heq
            simp only [sets, Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact absurd heq (hTnew_ne_prev j₂')
          · intro j₁' heq
            simp only [sets, Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact absurd heq.symm (hTnew_ne_prev j₁')
          · intro j₁' j₂' heq
            simp only [sets, Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (hsets'_inj heq)
        · intro j i
          refine Fin.lastCases ?_ ?_ j
          · intro hi
            simp only [sets, Fin.snoc_last, Fin.val_last]
            exact hTnew_bd i hi
          · intro j' hi
            simp only [sets, Fin.snoc_castSucc, Fin.val_castSucc]
            exact hsets'_bd j' i hi
    let E : Set ℕ := {i : ℕ | 1 - εw < probMass (M.dist d₀ σ i) T}
    have hno_2n : ¬ ∃ pos : Fin (2 ^ n) → ℕ, StrictMono pos ∧ ∀ j, pos j ∈ E := by
      rintro ⟨pos, hstrict, hmem⟩
      obtain ⟨sets, hne, hinj, _⟩ := hstep_ind (2 ^ n) le_rfl pos hstrict hmem
      let g : Fin (2 ^ n) → {s : Finset Q // s.Nonempty} := fun j =>
        ⟨Finset.univ.filter (· ∈ sets j), by
          rcases (hne j).1 with ⟨q, hq⟩
          exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩⟩
      have hginj : Function.Injective g := by
        intro j₁ j₂ heq
        apply hinj
        ext q
        have h1 := Finset.ext_iff.mp (congrArg Subtype.val heq) q
        simpa [g] using h1
      have hcard := Fintype.card_le_of_injective g hginj
      have hcard_ne : Fintype.card {s : Finset Q // s.Nonempty} = 2 ^ n - 1 := by
        have hne_eq : {s : Finset Q | s.Nonempty} = (Set.univ \ {(∅ : Finset Q)}) := by
          ext s; simp [Finset.nonempty_iff_ne_empty]
        have hcard_all : Fintype.card (Finset Q) = 2 ^ n := Fintype.card_finset
        have hsum := Fintype.card_subtype_compl (fun s : Finset Q => s.Nonempty)
        have hemp_card : Fintype.card {s : Finset Q // ¬ s.Nonempty} = 1 := by
          have : {s : Finset Q // ¬ s.Nonempty} ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ => ⟨∅, by simp⟩
              left_inv := fun ⟨s, hs⟩ => by
                apply Subtype.ext
                exact (Finset.not_nonempty_iff_eq_empty.mp hs).symm
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr this, Fintype.card_unit]
        omega
      rw [Fintype.card_fin, hcard_ne] at hcard
      have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have hfin : E.Finite := by
      by_contra hinf
      have hne_above : ∀ N : ℕ, ∃ i ≥ N, i ∈ E := by
        intro N
        by_contra hnone
        push Not at hnone
        have hsub : E ⊆ Set.Iio N := fun i hi => lt_of_not_ge fun hge => hnone i hge hi
        exact hinf ((Set.finite_Iio N).subset hsub)
      let seq : ℕ → ℕ := Nat.rec
        (Classical.choose (hne_above 0))
        (fun _ prev => Classical.choose (hne_above (prev + 1)))
      have hseq_strict : StrictMono seq := by
        refine strictMono_nat_of_lt_succ fun j => ?_
        exact Nat.lt_of_succ_le (Classical.choose_spec (hne_above (seq j + 1))).1
      have hseq_mem : ∀ j, seq j ∈ E := by
        intro j
        cases j with
        | zero => exact (Classical.choose_spec (hne_above 0)).2
        | succ j => exact (Classical.choose_spec (hne_above (seq j + 1))).2
      exact hno_2n ⟨fun j : Fin (2 ^ n) => seq j.1, fun a b hab => hseq_strict hab,
        fun j => hseq_mem j.1⟩
    refine ⟨hfin, ?_⟩
    by_contra hgt
    push Not at hgt
    have hcard_ge : 2 ^ n ≤ hfin.toFinset.card := by
      rw [Set.ncard_eq_toFinset_card E hfin] at hgt
      exact le_of_lt hgt
    let emb := hfin.toFinset.orderEmbOfFin rfl
    let pos : Fin (2 ^ n) → ℕ := fun j => emb ⟨j.1, lt_of_lt_of_le j.2 hcard_ge⟩
    have hpos_strict : StrictMono pos := fun a b hab => emb.strictMono hab
    have hpos_mem : ∀ j, pos j ∈ E := fun j =>
      (Set.Finite.mem_toFinset hfin).mp (Finset.orderEmbOfFin_mem hfin.toFinset rfl _)
    exact hno_2n ⟨pos, hpos_strict, hpos_mem⟩

end Theorem2Induction

section MainResults

variable {Q A : Type*}

/-- Limit-sure weakly synchronizing characterization: `d₀ ∈ ⟨⟨1⟩⟩_limit^weakly(T)` iff there
exists `T' ⊆ T` with `d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')` and `T' ∈ ⟨⟨1⟩⟩_limit^event(Pre T')`. -/
theorem MDP.mem_winRegion_weakly_limit_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .weakly .limit T ↔
      ∃ T' ⊆ T, d₀ ∈ M.winRegion .event .limit T' ∧ M.winSet .event .limit (M.pre T') T' := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  constructor
  · intro hlim
    by_contra hcond
    let n := Fintype.card Q
    let εw := minPosDistProb d₀ * M.minPosProb ^ ((n + 2) * 4 ^ n) / (n : ℝ) ^ (2 ^ n + 1)
    have hεw_pos : 0 < εw := by
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := Q)
      exact div_pos (mul_pos (minPosDistProb_pos d₀) (pow_pos M.minPosProb_pos _)) (pow_pos hn _)
    rw [M.mem_winRegion_limit_iff] at hlim
    obtain ⟨σ, hσ⟩ := hlim (εw / 2) (by linarith)
    rw [isSyncSeq_weakly_iff] at hσ
    have hfin := (M.not_weakly_cond_bound d₀ T hcond σ).1
    have hsub : {i : ℕ | 1 - εw < probMass (M.dist d₀ σ i) T}.Infinite := by
      intro hfin'
      obtain ⟨N, hN⟩ := hfin'.bddAbove
      obtain ⟨i, hi, hsync⟩ := hσ (N + 1)
      rw [isPSynchronized_iff] at hsync
      have hmem : i ∈ {i : ℕ | 1 - εw < probMass (M.dist d₀ σ i) T} := by
        change 1 - εw < probMass (M.dist d₀ σ i) T
        linarith
      have hle := hN hmem
      omega
    exact hsub hfin
  · intro hcond
    have halm := M.winAlmost_weakly_of_cond d₀ T hcond
    rw [M.mem_winRegion_almost_iff] at halm
    rw [M.mem_winRegion_limit_iff]
    rcases halm with ⟨σ, hσ⟩
    exact fun ε hε => ⟨σ, hσ ε hε⟩

/-- `[DMS19, Theorem 7]`: The limit-sure and almost-sure weakly synchronizing winning regions
coincide: `⟨⟨1⟩⟩_limit^weakly(T) = ⟨⟨1⟩⟩_almost^weakly(T)`. -/
theorem MDP.winRegion_weakly_limit_eq_almost [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    M.winRegion .weakly .limit T = M.winRegion .weakly .almost T := by
  refine Set.Subset.antisymm ?_ ?_
  · intro d₀ hd₀
    exact M.winAlmost_weakly_of_cond d₀ T ((M.mem_winRegion_weakly_limit_iff d₀ T).mp hd₀)
  · intro d₀ hd₀
    rw [M.mem_winRegion_almost_iff] at hd₀
    rw [M.mem_winRegion_limit_iff]
    rcases hd₀ with ⟨σ, hσ⟩
    exact fun ε hε => ⟨σ, hσ ε hε⟩

/-- **Lemma 5 (`lem:ls-weakly`)**: `d₀` is almost-sure (equivalently limit-sure) weakly
synchronizing in `T` iff there exists `T' ⊆ T` such that `d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')` and
`T' ∈ ⟨⟨1⟩⟩_limit^event(Pre T')`. -/
theorem MDP.mem_winRegion_weakly_almost_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .weakly .almost T ↔
      ∃ T' ⊆ T, d₀ ∈ M.winRegion .event .limit T' ∧ M.winSet .event .limit (M.pre T') T' := by
  rw [← M.winRegion_weakly_limit_eq_almost T]
  exact M.mem_winRegion_weakly_limit_iff d₀ T

/-- **Theorem 2 (`theo:epsilon-weakly`)**: If `d₀` is not almost-sure (equivalently limit-sure)
weakly synchronizing in `T`, then for every strategy `σ`, at most `N_w = 2^n` distributions in
`M^σ` are strictly `(1 - ε_w)`-synchronized in `T`, where
`ε_w = α₀ · α^((n + 2) · 4^n) / n^(2^n + 1)`. -/
theorem MDP.not_almost_weakly_bound [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hnot : d₀ ∉ M.winRegion .weakly .almost T)
    (σ : Strategy Q A) :
    let n := Fintype.card Q
    let εw := minPosDistProb d₀ * M.minPosProb ^ ((n + 2) * 4 ^ n) / (n : ℝ) ^ (2 ^ n + 1)
    {i : ℕ | 1 - εw < probMass (M.dist d₀ σ i) T}.Finite ∧
      {i : ℕ | 1 - εw < probMass (M.dist d₀ σ i) T}.ncard ≤ 2 ^ n := by
  have hcond : ¬ ∃ T' ⊆ T, d₀ ∈ M.winRegion .event .limit T' ∧
      M.winSet .event .limit (M.pre T') T' :=
    fun h => hnot ((M.mem_winRegion_weakly_almost_iff d₀ T).mpr h)
  exact M.not_weakly_cond_bound d₀ T hcond σ

end MainResults

end Papers.arxiv_2204_12814
