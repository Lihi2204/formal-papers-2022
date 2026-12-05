module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujan Pal, Jyotirmoy Poddar, "A Study Of
   Some Generalized Central Sets Theorem Along Phulara's Way", arXiv:2207.01247 (v3),
   https://arxiv.org/abs/2207.01247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01247.Defs
public import Papers.arxiv_2207_01247.NearZeroStoneCech
public import Papers.arxiv_2207_01247.NearZeroJSets

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hindman--Leader Central Sets Theorem Near Zero

This module formalizes Hindman and Leader's Central Sets Theorem near zero (Hindman--Leader
1999, Theorem 4.11; `arXiv:2207.01247v3`, `main.tex`,
Definition 1.3 and Theorem 1.4, lines 116–144) on `DensePosAddSubsemigroup` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `central_sets_theorem_near_zero`: `0`-indexed version on `ℕ` with `(a n : ℝ) < 1 / (n + 1)`
  and `f n ≤ n`.
- `central_sets_theorem_near_zero_pnat`: `1`-indexed (`ℕ+`) version matching the paper's indexing
  with `(a n : ℝ) < 1 / (n : ℝ)` and `f n ≤ n`.
- `exists_central_sets_near_zero_witness`: non-vacuity witness on
  `DensePosAddSubsemigroup.posRealSubsemigroup` and
  `DensePosAddSubsemigroup.posRatSubsemigroup` with a concrete summable family taking values in
  `S`, `-S`, and `{0}`.
-/

public section

namespace Papers.arxiv_2207_01247

open Filter Set Topology

section Helpers

private lemma add_finset_sum_mem_carrier {S : DensePosAddSubsemigroup} {ι : Type*}
    (K : Finset ι) (x : ℝ) (hx : x ∈ (S : Set ℝ)) (f : ι → ℝ)
    (hf : ∀ i ∈ K, f i ∈ (S : Set ℝ)) :
    x + ∑ i ∈ K, f i ∈ (S : Set ℝ) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_left_comm]
    exact S.carrier.add_mem' (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_range_one_half_pow_succ (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ (t + 1) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma exists_tail_bound {g : ℕ → ℝ} (hg_sum : Summable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ K : Finset ℕ, (∀ t ∈ K, T ≤ t) → ∑ t ∈ K, g t < ε := by
  have htend := hg_sum.hasSum.tendsto_sum_nat
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend).1 ((∑' t, g t) - ε) (sub_lt_self _ hε))
  refine ⟨T, fun K hK ↦ ?_⟩
  let M : ℕ := max T (K.sup id + 1)
  have hTM : Finset.range T ⊆ Finset.range M := Finset.range_mono (le_max_left _ _)
  have hKM : K ⊆ Finset.range M \ Finset.range T := fun t ht ↦ Finset.mem_sdiff.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
      (le_max_right _ _)), fun htT ↦ not_lt_of_ge (hK t ht) (Finset.mem_range.mp htT)⟩
  have hsum_le1 : ∑ t ∈ K, g t ≤ ∑ t ∈ Finset.range M \ Finset.range T, g t :=
    Finset.sum_le_sum_of_subset_of_nonneg hKM fun t _ _ ↦ hg_nonneg t
  have hsum_sdiff : ∑ t ∈ Finset.range M \ Finset.range T, g t =
      (∑ t ∈ Finset.range M, g t) - ∑ t ∈ Finset.range T, g t := by
    rw [← Finset.sum_sdiff hTM]; ring
  have hsum_le2 : ∑ t ∈ Finset.range M, g t ≤ ∑' t, g t :=
    hg_sum.sum_le_tsum (Finset.range M) fun t _ ↦ hg_nonneg t
  have hT_lt : (∑' t, g t) - ε < ∑ t ∈ Finset.range T, g t := hT T le_rfl
  linarith

end Helpers

section NearZeroCST

private lemma cst_near_zero_step {S : DensePosAddSubsemigroup} {A : Set S}
    {p : ZeroPlus S} (hp_min : AddSemigroup.IsMinimalIdempotentElem p)
    (hpA : A ∈ (p : Ultrafilter S)) {y : ℕ → ℕ → ℝ} (hy : IsNearZeroSummableFamily S y)
    (n bound : ℕ) (prevSums : Finset S)
    (hprev : ∀ b ∈ prevSums, b ∈ Ultrafilter.betaAddStar (p : Ultrafilter S) A) :
    ∃ (a_step : S) (H_step : Finset ℕ),
      (a_step : ℝ) < 1 / ((n : ℝ) + 1) ∧
      H_step.Nonempty ∧
      (∀ t ∈ H_step, bound < t) ∧
      (∀ l : ℕ, l ≤ n →
        ∃ w : S, (w : ℝ) = (a_step : ℝ) + ∑ t ∈ H_step, y l t ∧
          w ∈ Ultrafilter.betaAddStar (p : Ultrafilter S) A ∧
          ∀ b ∈ prevSums, b + w ∈ Ultrafilter.betaAddStar (p : Ultrafilter S) A) := by
  classical
  have hy' := isNearZeroSummableFamily_iff.mp hy
  have hp_idem : p + p = p := hp_min.add_self
  let Astar : Set S := Ultrafilter.betaAddStar (p : Ultrafilter S) A
  have hAstar_mem : Astar ∈ (p : Ultrafilter S) :=
    Ultrafilter.betaAddStar_mem_of_add_self (congrArg Subtype.val hp_idem) hpA
  let U : Set S := Astar ∩ ⋂ b ∈ prevSums, Set.leftAddPreimageSet b Astar
  have hU_mem : U ∈ (p : Ultrafilter S) := Filter.inter_mem hAstar_mem
    ((Filter.biInter_finset_mem prevSums).mpr fun b hb ↦
      leftAddPreimageSet_betaAddStar_mem_zeroPlus hp_idem (hprev b hb))
  have hU_jset : IsJSetNearZero S U :=
    (isCentralNearZero_iff.mpr ⟨p, hp_min, hU_mem⟩).isJSetNearZero
  let ε : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have hε : 0 < ε := by positivity
  let g : ℕ → ℝ := fun t ↦ ∑ l ∈ Finset.Iic n, |y l t|
  have hg_sum : Summable g := summable_sum fun l _ ↦ (hy' l).2
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨T, hT⟩ := exists_tail_bound hg_sum hg_nonneg hε
  let δ : ℕ → S := fun t ↦
    Classical.choose (S.exists_lt (show (0 : ℝ) < ε / 2 ^ (t + 1) by positivity))
  have hδ_lt : ∀ t : ℕ, (δ t : ℝ) < ε / 2 ^ (t + 1) := fun t ↦
    Classical.choose_spec (S.exists_lt (show (0 : ℝ) < ε / 2 ^ (t + 1) by positivity))
  let negIdx : ℕ → Finset ℕ := fun t ↦ (Finset.Iic n).filter fun l ↦ -y l t ∈ (S : Set ℝ)
  let u : ℕ → S := fun t ↦
    ⟨(δ t : ℝ) + ∑ l ∈ negIdx t, (-y l t),
      add_finset_sum_mem_carrier (negIdx t) (δ t : ℝ) (δ t).2 (fun l ↦ -y l t)
        fun l hl ↦ (Finset.mem_filter.mp hl).2⟩
  have hv_mem : ∀ (l : Fin (n + 1)) (t : ℕ), (u t : ℝ) + y l.1 t ∈ (S : Set ℝ) := by
    intro l t
    rcases (hy' l.1).1 t with hy_pos | hy_neg | hy_zero
    · exact S.carrier.add_mem' (u t).2 hy_pos
    · have hl_mem : l.1 ∈ negIdx t :=
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_of_lt_succ l.2), hy_neg⟩
      have hsum_eq :
          ∑ l' ∈ negIdx t, (-y l' t) = -y l.1 t + ∑ l' ∈ (negIdx t).erase l.1, (-y l' t) :=
        (Finset.add_sum_erase (negIdx t) (fun l' ↦ -y l' t) hl_mem).symm
      have hval : (u t : ℝ) + y l.1 t = (δ t : ℝ) + ∑ l' ∈ (negIdx t).erase l.1, (-y l' t) := by
        dsimp [u]
        rw [hsum_eq]
        ring
      rw [hval]
      exact add_finset_sum_mem_carrier ((negIdx t).erase l.1) (δ t : ℝ) (δ t).2
        (fun l' ↦ -y l' t) fun l' hl' ↦
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl')).2
    · rw [hy_zero, add_zero]
      exact (u t).2
  let v : Fin (n + 1) → ℕ → S := fun l t ↦ ⟨(u t : ℝ) + y l.1 t, hv_mem l t⟩
  have hneg_le_g : ∀ t : ℕ, ∑ l ∈ negIdx t, (-y l t) ≤ g t := fun t ↦
    (Finset.sum_le_sum fun l hl ↦ by
      rw [← abs_neg (y l t), abs_of_pos (S.pos _ (Finset.mem_filter.mp hl).2)]).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _)
  have hu_le : ∀ t : ℕ, (u t : ℝ) ≤ ε * (1 / 2 : ℝ) ^ (t + 1) + g t := fun t ↦ by
    have hlt := hδ_lt t
    rw [show ε / 2 ^ (t + 1) = ε * (1 / 2 : ℝ) ^ (t + 1) by simp [div_eq_mul_inv]] at hlt
    change (δ t : ℝ) + ∑ l ∈ negIdx t, (-y l t) ≤ _
    linarith [hneg_le_g t]
  have hpow_lim : Filter.Tendsto (fun t : ℕ ↦ ε * (1 / 2 : ℝ) ^ (t + 1)) Filter.atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.mul hpow
  have hu_lim : IsNearZeroSeq S u := by
    rw [isNearZeroSeq_iff]
    refine squeeze_zero (fun t ↦ (S.coe_pos _).le) hu_le ?_
    simpa using hpow_lim.add hg_sum.tendsto_atTop_zero
  have hv_lim : ∀ l : Fin (n + 1), IsNearZeroSeq S (v l) := fun l ↦ by
    rw [isNearZeroSeq_iff]
    have hv_le : ∀ t : ℕ, (v l t : ℝ) ≤ (u t : ℝ) + g t := fun t ↦ by
      have hyl : |y l.1 t| ≤ g t :=
        Finset.single_le_sum (f := fun l' ↦ |y l' t|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_Iic.mpr (Nat.le_of_lt_succ l.2))
      have hyl' : y l.1 t ≤ g t := (le_abs_self _).trans hyl
      change (u t : ℝ) + y l.1 t ≤ (u t : ℝ) + g t
      linarith
    refine squeeze_zero (fun t ↦ (S.coe_pos _).le) hv_le ?_
    simpa using (isNearZeroSeq_iff.mp hu_lim).add hg_sum.tendsto_atTop_zero
  let F : Finset (ℕ → S) := insert u (Finset.univ.image v)
  have hF : ∀ f ∈ F, IsNearZeroSeq S f := fun f hf ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hfimg
    · exact hu_lim
    · rcases Finset.mem_image.mp hfimg with ⟨l, _, rfl⟩
      exact hv_lim l
  obtain ⟨α, hα, H_step, hH, hH_gt, hmem⟩ :=
    (isJSetNearZero_iff_forall_min_gt S U).mp hU_jset F hF
      (1 / (2 * ((n : ℝ) + 1))) (by positivity) (max bound T)
  let a_step : S := α + DensePosAddSubsemigroup.nonemptyFinsetSum H_step hH u
  have hδ_sum : ∑ t ∈ H_step, (δ t : ℝ) < ε := by
    have hlt1 : ∑ t ∈ H_step, (δ t : ℝ) < ∑ t ∈ H_step, ε * (1 / 2 : ℝ) ^ (t + 1) :=
      Finset.sum_lt_sum_of_nonempty hH fun t _ ↦ by
        have hlt := hδ_lt t
        rwa [show ε / 2 ^ (t + 1) = ε * (1 / 2 : ℝ) ^ (t + 1) by simp [div_eq_mul_inv]] at hlt
    let N : ℕ := H_step.sup id + 1
    have hsub : H_step ⊆ Finset.range N := fun t ht ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
    have hle2 : ∑ t ∈ H_step, ε * (1 / 2 : ℝ) ^ (t + 1) ≤
        ∑ t ∈ Finset.range N, ε * (1 / 2 : ℝ) ^ (t + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum_N : ∑ t ∈ Finset.range N, ε * (1 / 2 : ℝ) ^ (t + 1) = ε * (1 - (1 / 2 : ℝ) ^ N) := by
      rw [← Finset.mul_sum, sum_range_one_half_pow_succ]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    have hle3 : ε * (1 - (1 / 2 : ℝ) ^ N) ≤ ε := by nlinarith
    linarith
  have hneg_sum : ∑ t ∈ H_step, ∑ l ∈ negIdx t, (-y l t) < ε := by
    have hle : ∑ t ∈ H_step, ∑ l ∈ negIdx t, (-y l t) ≤ ∑ t ∈ H_step, g t :=
      Finset.sum_le_sum fun t _ ↦ hneg_le_g t
    have hg_lt := hT H_step fun t ht ↦ le_trans (le_max_right bound T) (hH_gt t ht).le
    linarith
  have ha_lt : (a_step : ℝ) < 1 / ((n : ℝ) + 1) := by
    have ha_eq : (a_step : ℝ) =
        (α : ℝ) + (∑ t ∈ H_step, (δ t : ℝ)) + ∑ t ∈ H_step, ∑ l ∈ negIdx t, (-y l t) := by
      simp only [a_step, DensePosAddSubsemigroup.coe_add,
        DensePosAddSubsemigroup.coe_nonemptyFinsetSum]
      change (α : ℝ) + ∑ t ∈ H_step, ((δ t : ℝ) + ∑ l ∈ negIdx t, (-y l t)) = _
      rw [Finset.sum_add_distrib, add_assoc]
    have hε_eq : 1 / ((n : ℝ) + 1) = 1 / (2 * ((n : ℝ) + 1)) + ε + ε := by
      dsimp [ε]
      field_simp
      ring
    linarith
  refine ⟨a_step, H_step, ha_lt, hH, fun t ht ↦ lt_of_le_of_lt (le_max_left bound T) (hH_gt t ht),
    fun l hl ↦ ?_⟩
  let l' : Fin (n + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
  let w : S := α + DensePosAddSubsemigroup.nonemptyFinsetSum H_step hH (v l')
  have hwU : w ∈ U :=
    hmem (v l') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ l')))
  have hw_eq : (w : ℝ) = (a_step : ℝ) + ∑ t ∈ H_step, y l t := by
    simp only [w, a_step, DensePosAddSubsemigroup.coe_add,
      DensePosAddSubsemigroup.coe_nonemptyFinsetSum]
    have hv_sum : ∑ t ∈ H_step, (v l' t : ℝ) = (∑ t ∈ H_step, (u t : ℝ)) + ∑ t ∈ H_step, y l t := by
      rw [← Finset.sum_add_distrib]
    rw [hv_sum, add_assoc]
  exact ⟨w, hw_eq, hwU.1, fun b hb ↦
    Set.mem_leftAddPreimageSet_iff.mp (Set.mem_iInter₂.mp hwU.2 b hb)⟩

/-- **Theorem 1.4** (`main.tex` lines 126–144; Hindman--Leader 1999, Theorem 4.11): Central Sets
Theorem near zero (`0`-indexed version on `ℕ`). Given a dense positive additive subsemigroup `S`,
a central set near zero `A ⊆ S`, and a summable family `y ∈ 𝓩` (`IsNearZeroSummableFamily S y`),
there exist sequences `a : ℕ → S` and `H : ℕ → Finset ℕ` with `(a n : ℝ) < 1 / (n + 1)`,
`(H n).Nonempty`, `max H n < min H (n + 1)`, `(a n : ℝ) + ∑ t ∈ H n, y l t ∈ S` for all `l ≤ n`,
and `∑ n ∈ F, ((a n : ℝ) + ∑ t ∈ H n, y (f n) t) ∈ (↑) '' A` for all `f : ℕ → ℕ` with `f n ≤ n`
and nonempty `F : Finset ℕ`. -/
theorem central_sets_theorem_near_zero
    {S : DensePosAddSubsemigroup} {A : Set S} (hA : IsCentralNearZero S A)
    {y : ℕ → ℕ → ℝ} (hy : IsNearZeroSummableFamily S y) :
    ∃ (a : ℕ → S) (H : ℕ → Finset ℕ),
      (∀ n : ℕ, (a n : ℝ) < 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (H n).Nonempty) ∧
      (∀ n : ℕ, ∀ t₁ ∈ H n, ∀ t₂ ∈ H (n + 1), t₁ < t₂) ∧
      (∀ (n : ℕ) (l : ℕ), l ≤ n → ((a n : ℝ) + ∑ t ∈ H n, y l t) ∈ (S : Set ℝ)) ∧
      (∀ (f : ℕ → ℕ), (∀ n : ℕ, f n ≤ n) → ∀ (F : Finset ℕ), F.Nonempty →
        (∑ n ∈ F, ((a n : ℝ) + ∑ t ∈ H n, y (f n) t)) ∈ ((↑) : S → ℝ) '' A) := by
  classical
  obtain ⟨p, hp_min, hpA⟩ := isCentralNearZero_iff.mp hA
  let Astar : Set S := Ultrafilter.betaAddStar (p : Ultrafilter S) A
  let term : ∀ {n : ℕ}, (Fin (n + 1) → S × Finset ℕ) → ℕ → Fin (n + 1) → ℝ :=
    fun pref l m ↦ ((pref m).1 : ℝ) + ∑ t ∈ (pref m).2, y l t
  let ValidPref (n : ℕ) :=
    {pref : Fin (n + 1) → S × Finset ℕ //
      (∀ m : Fin (n + 1), ((pref m).1 : ℝ) < 1 / ((m.1 : ℝ) + 1)) ∧
      (∀ m : Fin (n + 1), (pref m).2.Nonempty) ∧
      (∀ (m : ℕ) (hm : m + 1 ≤ n),
        ∀ t₁ ∈ (pref ⟨m, by omega⟩).2, ∀ t₂ ∈ (pref ⟨m + 1, by omega⟩).2, t₁ < t₂) ∧
      (∀ (m : Fin (n + 1)) (l : ℕ), l ≤ m.1 → term pref l m ∈ (S : Set ℝ)) ∧
      (∀ (F : Finset (Fin (n + 1))), F.Nonempty →
        ∀ (g : Fin (n + 1) → ℕ), (∀ m : Fin (n + 1), g m ≤ m.1) →
          ∃ b ∈ Astar, (b : ℝ) = ∑ m ∈ F, term pref (g m) m)}
  have hex0 : ValidPref 0 := by
    have hex := cst_near_zero_step hp_min hpA hy 0 0 ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _))
    let a₀ : S := hex.choose
    let H₀ : Finset ℕ := hex.choose_spec.choose
    have ha₀ : (a₀ : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) := hex.choose_spec.choose_spec.1
    have hH₀ : H₀.Nonempty := hex.choose_spec.choose_spec.2.1
    have hw₀ : ∀ l : ℕ, l ≤ 0 → ∃ w : S, (w : ℝ) = (a₀ : ℝ) + ∑ t ∈ H₀, y l t ∧
        w ∈ Astar ∧ ∀ b ∈ (∅ : Finset S), b + w ∈ Astar := hex.choose_spec.choose_spec.2.2.2
    refine ⟨fun _ ↦ (a₀, H₀), fun m ↦ by simpa [Fin.eq_zero m] using ha₀,
      fun _ ↦ hH₀, fun _ hm ↦ by omega, fun m l hl ↦ ?_, fun F hF g hg ↦ ?_⟩
    · have hm0 : m.1 = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ m.2)
      obtain ⟨w, hw_eq, _, _⟩ := hw₀ l (by omega)
      dsimp only [term]; rw [← hw_eq]; exact w.2
    · have hF0 : F = {0} := Finset.Subset.antisymm
        (fun x _ ↦ Finset.mem_singleton.mpr (Fin.eq_zero x))
        (Finset.singleton_subset_iff.mpr (by obtain ⟨x, hx⟩ := hF; rwa [Fin.eq_zero x] at hx))
      subst hF0
      obtain ⟨w, hw_eq, hwA, _⟩ := hw₀ (g 0) (by simpa using hg 0)
      exact ⟨w, hwA, by simpa [term] using hw_eq⟩
  let stepPref : ∀ n : ℕ, ValidPref n → ValidPref (n + 1) := fun n pref ↦ by
    let bound : ℕ := (pref.1 (Fin.last n)).2.sup id
    let prevFams : Finset (Finset (Fin (n + 1))) := Finset.univ.filter Finset.Nonempty
    let prevMaps : Finset (Fin (n + 1) → Fin (n + 1)) :=
      Finset.univ.filter fun g ↦ ∀ m : Fin (n + 1), (g m).1 ≤ m.1
    let prevWit : ∀ q : prevFams × prevMaps,
        ∃ b ∈ Astar, (b : ℝ) = ∑ m ∈ q.1.1, term pref.1 (q.2.1 m).1 m := fun q ↦
      pref.2.2.2.2.2 q.1.1 (Finset.mem_filter.mp q.1.2).2 (fun m ↦ (q.2.1 m).1)
        ((Finset.mem_filter.mp q.2.2).2)
    let prevSums : Finset S :=
      (prevFams.attach ×ˢ prevMaps.attach).image fun q ↦ (prevWit q).choose
    have hprev : ∀ b ∈ prevSums, b ∈ Astar := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨q, _, rfl⟩
      exact (prevWit q).choose_spec.1
    have hex := cst_near_zero_step hp_min hpA hy (n + 1) bound prevSums hprev
    let a_step : S := hex.choose
    let H_step : Finset ℕ := hex.choose_spec.choose
    have ha_step := hex.choose_spec.choose_spec.1
    have hH_step := hex.choose_spec.choose_spec.2.1
    have hH_gt := hex.choose_spec.choose_spec.2.2.1
    have hw_step := hex.choose_spec.choose_spec.2.2.2
    let p' : Fin (n + 2) → S × Finset ℕ := Fin.snoc pref.1 (a_step, H_step)
    have hterm_cast : ∀ (l : ℕ) (m : Fin (n + 1)),
        term p' l m.castSucc = term pref.1 l m := fun l m ↦ by
      dsimp [term, p']
      rw [Fin.snoc_castSucc]
    have hterm_last : ∀ l : ℕ,
        term p' l (Fin.last (n + 1)) = (a_step : ℝ) + ∑ t ∈ H_step, y l t := fun l ↦ by
      dsimp [term, p']
      rw [Fin.snoc_last]
    refine ⟨p', ?_, ?_, fun m hm t₁ ht₁ t₂ ht₂ ↦ ?_, fun m ↦ ?_, fun F hF g hg ↦ ?_⟩
    · intro m
      refine Fin.lastCases ?_ ?_ m
      · dsimp [p']; rw [Fin.snoc_last]; exact ha_step
      · intro j; dsimp [p']; rw [Fin.snoc_castSucc]; exact pref.2.1 j
    · intro m
      refine Fin.lastCases ?_ ?_ m
      · dsimp [p']; rw [Fin.snoc_last]; exact hH_step
      · intro j; dsimp [p']; rw [Fin.snoc_castSucc]; exact pref.2.2.1 j
    · by_cases hmn : m + 1 ≤ n
      · have h1 : p' ⟨m, by omega⟩ = pref.1 ⟨m, by omega⟩ :=
          Fin.snoc_castSucc _ _ ⟨m, by omega⟩
        have h2 : p' ⟨m + 1, by omega⟩ = pref.1 ⟨m + 1, by omega⟩ :=
          Fin.snoc_castSucc _ _ ⟨m + 1, by omega⟩
        rw [h1] at ht₁; rw [h2] at ht₂
        exact pref.2.2.2.1 m hmn t₁ ht₁ t₂ ht₂
      · have hmn_eq : m = n := by omega
        subst hmn_eq
        have h1 : p' ⟨m, by omega⟩ = pref.1 (Fin.last m) :=
          Fin.snoc_castSucc _ _ (Fin.last m)
        have h2 : p' ⟨m + 1, by omega⟩ = (a_step, H_step) := Fin.snoc_last _ _
        rw [h1] at ht₁; rw [h2] at ht₂
        exact lt_of_le_of_lt (Finset.le_sup (f := id) ht₁) (hH_gt t₂ ht₂)
    · refine Fin.lastCases (fun l hl' ↦ ?_) (fun j l hl' ↦ ?_) m
      · obtain ⟨w, hw_eq, _, _⟩ := hw_step l (by simpa using hl')
        rw [hterm_last, ← hw_eq]
        exact w.2
      · rw [hterm_cast]
        exact pref.2.2.2.2.1 j l (by simpa using hl')
    · have hpreimage_sum : ∀ (E : Finset (Fin (n + 2))), Fin.last (n + 1) ∉ E →
          let E₀ := E.preimage Fin.castSucc (Fin.castSucc_injective _).injOn
          E₀.image Fin.castSucc = E ∧
          ∑ m ∈ E, term p' (g m) m = ∑ j ∈ E₀, term pref.1 (g j.castSucc) j := by
        intro E hE E₀
        have himg : E₀.image Fin.castSucc = E := by
          ext x
          simp only [E₀, Finset.mem_image, Finset.mem_preimage]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · refine Fin.lastCases (fun hx ↦ absurd hx hE) (fun j hx ↦ ⟨j, hx, rfl⟩) x
        refine ⟨himg, ?_⟩
        conv_lhs => rw [← himg]
        rw [Finset.sum_image fun a _ b _ h ↦ Fin.castSucc_injective _ h]
        exact Finset.sum_congr rfl fun j _ ↦ hterm_cast (g j.castSucc) j
      by_cases hlast : Fin.last (n + 1) ∈ F
      · let F' : Finset (Fin (n + 2)) := F.erase (Fin.last (n + 1))
        let F₀ : Finset (Fin (n + 1)) :=
          F'.preimage Fin.castSucc (Fin.castSucc_injective _).injOn
        have hF'_props := hpreimage_sum F' (Finset.notMem_erase _ _)
        have hsplit :
            ∑ m ∈ F, term p' (g m) m =
              (∑ j ∈ F₀, term pref.1 (g j.castSucc) j) +
                term p' (g (Fin.last (n + 1))) (Fin.last (n + 1)) := by
          rw [← Finset.add_sum_erase F (fun m ↦ term p' (g m) m) hlast, hF'_props.2, add_comm]
        obtain ⟨w, hw_eq, hwA, hwb⟩ := hw_step (g (Fin.last (n + 1)))
          (by simpa using hg (Fin.last (n + 1)))
        rcases F₀.eq_empty_or_nonempty with hF₀emp | hF₀ne
        · exact ⟨w, hwA, by rw [hsplit, hF₀emp, Finset.sum_empty, zero_add, hterm_last, hw_eq]⟩
        · let g₀ : Fin (n + 1) → Fin (n + 1) := fun j ↦
            ⟨g j.castSucc, Nat.lt_succ_of_le ((hg j.castSucc).trans (Nat.le_of_lt_succ j.2))⟩
          let q₀ : prevFams × prevMaps :=
            (⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀ne⟩⟩,
             ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hg j.castSucc⟩⟩)
          let b₀ : S := (prevWit q₀).choose
          have hb₀_mem : b₀ ∈ prevSums :=
            Finset.mem_image.mpr
              ⟨q₀, Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩
          refine ⟨b₀ + w, hwb b₀ hb₀_mem, ?_⟩
          rw [DensePosAddSubsemigroup.coe_add, (prevWit q₀).choose_spec.2, hw_eq, hsplit,
            hterm_last]
      · have hF_props := hpreimage_sum F hlast
        have hF₀ne : (F.preimage Fin.castSucc (Fin.castSucc_injective _).injOn).Nonempty := by
          obtain ⟨x, hx⟩ := hF
          have hx' : x ∈ (F.preimage Fin.castSucc (Fin.castSucc_injective _).injOn).image
              Fin.castSucc := by rwa [hF_props.1]
          rcases Finset.mem_image.mp hx' with ⟨j, hj, _⟩
          exact ⟨j, hj⟩
        obtain ⟨b, hbA, hb_eq⟩ := pref.2.2.2.2.2 _ hF₀ne (fun j ↦ g j.castSucc)
          fun j ↦ hg j.castSucc
        exact ⟨b, hbA, by rw [hF_props.2, hb_eq]⟩
  let pref : ∀ n : ℕ, ValidPref n := Nat.rec hex0 stepPref
  have hpref_coh : ∀ (n m : ℕ) (hm : m ≤ n),
      (pref n).1 ⟨m, Nat.lt_succ_of_le hm⟩ = (pref m).1 (Fin.last m) := by
    intro n
    induction n with
    | zero => intro m hm; obtain rfl : m = 0 := Nat.le_zero.mp hm; rfl
    | succ n ihn =>
      intro m hm
      rcases Nat.le_succ_iff.mp hm with hle | rfl
      · change (stepPref n (pref n)).1 (⟨m, Nat.lt_succ_of_le hle⟩ : Fin (n + 1)).castSucc = _
        dsimp only [stepPref]; rw [Fin.snoc_castSucc]; exact ihn m hle
      · rfl
  let a : ℕ → S := fun n ↦ ((pref n).1 (Fin.last n)).1
  let H : ℕ → Finset ℕ := fun n ↦ ((pref n).1 (Fin.last n)).2
  refine ⟨a, H, fun n ↦ (pref n).2.1 (Fin.last n), fun n ↦ (pref n).2.2.1 (Fin.last n),
    fun n t₁ ht₁ t₂ ht₂ ↦ ?_, fun n l hl ↦ (pref n).2.2.2.2.1 (Fin.last n) l hl,
    fun f hf F hF ↦ ?_⟩
  · have hcoh := hpref_coh (n + 1) n (Nat.le_succ n)
    have ht₁' : t₁ ∈ ((pref (n + 1)).1 ⟨n, by omega⟩).2 := by
      change t₁ ∈ ((pref n).1 (Fin.last n)).2 at ht₁
      rwa [← hcoh] at ht₁
    exact (pref (n + 1)).2.2.2.1 n (le_refl _) t₁ ht₁' t₂ ht₂
  · let N : ℕ := F.sup id
    let F' : Finset (Fin (N + 1)) :=
      F.attach.image fun m ↦ ⟨m.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) m.2)⟩
    obtain ⟨b, hbAstar, hb_eq⟩ :=
      (pref N).2.2.2.2.2 F' (hF.attach.image _) (fun m ↦ f m.1) fun m ↦ hf m.1
    have hsum_eq :
        (∑ m ∈ F, ((a m : ℝ) + ∑ t ∈ H m, y (f m) t)) =
          ∑ j ∈ F', term (pref N).1 (f j.1) j := by
      refine Finset.sum_bij (fun m hm ↦ ⟨m, Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩)
        (fun m hm ↦ Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ _ _ h ↦ Fin.ext_iff.mp h)
        (fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨⟨m, hm⟩, _, rfl⟩; exact ⟨m, hm, rfl⟩)
        fun m hm ↦ ?_
      dsimp only [a, H, term]
      rw [hpref_coh N m (Finset.le_sup (f := id) hm)]
    rw [hsum_eq, ← hb_eq]
    exact ⟨b, Ultrafilter.betaAddStar_subset (p : Ultrafilter S) A hbAstar, rfl⟩

/-- **Theorem 1.4** (`main.tex` lines 126–144; Hindman--Leader 1999, Theorem 4.11): Central Sets
Theorem near zero (`1`-indexed version on `ℕ+`), with `(a n : ℝ) < 1 / (n : ℝ)` and `f n ≤ n`. -/
theorem central_sets_theorem_near_zero_pnat
    {S : DensePosAddSubsemigroup} {A : Set S} (hA : IsCentralNearZero S A)
    {y : ℕ → ℕ → ℝ} (hy : IsNearZeroSummableFamily S y) :
    ∃ (a : ℕ+ → S) (H : ℕ+ → Finset ℕ+),
      (∀ n : ℕ+, (a n : ℝ) < 1 / (n : ℝ)) ∧
      (∀ n : ℕ+, (H n).Nonempty) ∧
      (∀ n : ℕ+, ∀ t₁ ∈ H n, ∀ t₂ ∈ H (n + 1), t₁ < t₂) ∧
      (∀ (n l : ℕ+), l ≤ n → ((a n : ℝ) + ∑ t ∈ H n, y (l : ℕ) (t : ℕ)) ∈ (S : Set ℝ)) ∧
      (∀ (f : ℕ+ → ℕ+), (∀ n : ℕ+, f n ≤ n) → ∀ (F : Finset ℕ+), F.Nonempty →
        (∑ n ∈ F, ((a n : ℝ) + ∑ t ∈ H n, y (f n : ℕ) (t : ℕ))) ∈ ((↑) : S → ℝ) '' A) := by
  let y' : ℕ → ℕ → ℝ := fun i t ↦ y (i + 1) (t + 1)
  have hy' : IsNearZeroSummableFamily S y' := by
    rw [isNearZeroSummableFamily_iff] at hy ⊢
    intro i
    exact ⟨fun t ↦ (hy (i + 1)).1 (t + 1), (summable_nat_add_iff 1).mpr (hy (i + 1)).2⟩
  obtain ⟨a₀, H₀, ha₀, hH₀, hH₀_lt, hS₀, hFS₀⟩ := central_sets_theorem_near_zero hA hy'
  let a : ℕ+ → S := fun n ↦ a₀ ((n : ℕ) - 1)
  let H : ℕ+ → Finset ℕ+ := fun n ↦ (H₀ ((n : ℕ) - 1)).image Nat.succPNat
  have hsum_eq : ∀ (n l : ℕ+),
      ∑ t ∈ H n, y (l : ℕ) (t : ℕ) = ∑ s ∈ H₀ ((n : ℕ) - 1), y' ((l : ℕ) - 1) s := fun n l ↦ by
    simp only [H, Finset.sum_image fun s₁ _ s₂ _ h ↦ Nat.succPNat_injective h]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [y', Nat.sub_add_cancel l.pos]
  refine ⟨a, H, fun n ↦ ?_, fun n ↦ (hH₀ ((n : ℕ) - 1)).image Nat.succPNat,
    fun n t₁ ht₁ t₂ ht₂ ↦ ?_, fun n l hl ↦ ?_, fun f hf F hF ↦ ?_⟩
  · have hlt := ha₀ ((n : ℕ) - 1)
    have hcast : (((n : ℕ) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel n.pos
    rwa [hcast] at hlt
  · rcases Finset.mem_image.mp ht₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨s₂, hs₂, rfl⟩
    have hidx : ((n + 1 : ℕ+) : ℕ) - 1 = ((n : ℕ) - 1) + 1 := by
      have := n.pos; simp only [PNat.add_coe, PNat.one_coe]; omega
    rw [hidx] at hs₂
    exact Nat.succPNat_lt_succPNat.mpr (hH₀_lt ((n : ℕ) - 1) s₁ hs₁ s₂ hs₂)
  · rw [hsum_eq n l]
    exact hS₀ ((n : ℕ) - 1) ((l : ℕ) - 1) (Nat.sub_le_sub_right hl 1)
  · let f₀ : ℕ → ℕ := fun m ↦ (f ⟨m + 1, Nat.succ_pos m⟩ : ℕ) - 1
    have hf₀ : ∀ m : ℕ, f₀ m ≤ m := fun m ↦ by
      have hle : (f ⟨m + 1, Nat.succ_pos m⟩ : ℕ) ≤ m + 1 := hf ⟨m + 1, Nat.succ_pos m⟩
      dsimp [f₀]; omega
    let F₀ : Finset ℕ := F.image fun n : ℕ+ ↦ (n : ℕ) - 1
    have hinj : Set.InjOn (fun n : ℕ+ ↦ (n : ℕ) - 1) F := fun n₁ _ n₂ _ h ↦
      PNat.eq (by have := n₁.pos; have := n₂.pos; dsimp only at h; omega)
    have hF_sum :
        (∑ n ∈ F, ((a n : ℝ) + ∑ t ∈ H n, y (f n : ℕ) (t : ℕ))) =
          ∑ m ∈ F₀, ((a₀ m : ℝ) + ∑ s ∈ H₀ m, y' (f₀ m) s) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hsum_eq n (f n)]
      have hf₀_eq : f₀ ((n : ℕ) - 1) = (f n : ℕ) - 1 :=
        congrArg (fun x : ℕ+ ↦ (f x : ℕ) - 1) (PNat.eq (Nat.sub_add_cancel n.pos))
      rw [hf₀_eq]
    rw [hF_sum]
    exact hFS₀ f₀ hf₀ F₀ (hF.image _)

end NearZeroCST

section NonVacuityWitness

/-- Concrete non-vacuity witness for `central_sets_theorem_near_zero` and
`central_sets_theorem_near_zero_pnat` on `DensePosAddSubsemigroup.posRealSubsemigroup` and
`DensePosAddSubsemigroup.posRatSubsemigroup`, with a summable family `y` taking positive (`S`),
negative (`-S`), and zero values. -/
theorem exists_central_sets_near_zero_witness :
    let y : ℕ → ℕ → ℝ := fun i t ↦
      if t % 3 = 0 then (1 : ℝ) / (2 ^ (t + 1) * ((i : ℝ) + 1))
      else if t % 3 = 1 then -(1 : ℝ) / (2 ^ (t + 1) * ((i : ℝ) + 1))
      else 0
    (y 0 0 ∈ (DensePosAddSubsemigroup.posRatSubsemigroup : Set ℝ) ∧
      -y 0 1 ∈ (DensePosAddSubsemigroup.posRatSubsemigroup : Set ℝ) ∧
      y 0 2 = 0) ∧
    (IsCentralNearZero DensePosAddSubsemigroup.posRealSubsemigroup
        {x : DensePosAddSubsemigroup.posRealSubsemigroup | (x : ℝ) < 1} ∧
      IsNearZeroSummableFamily DensePosAddSubsemigroup.posRealSubsemigroup y ∧
      ∃ (a : ℕ → DensePosAddSubsemigroup.posRealSubsemigroup) (H : ℕ → Finset ℕ),
        (∀ n : ℕ, (a n : ℝ) < 1 / ((n : ℝ) + 1)) ∧
        (∀ n : ℕ, (H n).Nonempty) ∧
        (∀ n : ℕ, ∀ t₁ ∈ H n, ∀ t₂ ∈ H (n + 1), t₁ < t₂) ∧
        (∀ (n : ℕ) (l : ℕ), l ≤ n →
          ((a n : ℝ) + ∑ t ∈ H n, y l t) ∈
            (DensePosAddSubsemigroup.posRealSubsemigroup : Set ℝ)) ∧
        (∀ (f : ℕ → ℕ), (∀ n : ℕ, f n ≤ n) → ∀ (F : Finset ℕ), F.Nonempty →
          (∑ n ∈ F, ((a n : ℝ) + ∑ t ∈ H n, y (f n) t)) ∈
            ((↑) : DensePosAddSubsemigroup.posRealSubsemigroup → ℝ) ''
              {x : DensePosAddSubsemigroup.posRealSubsemigroup | (x : ℝ) < 1})) ∧
    (IsCentralNearZero DensePosAddSubsemigroup.posRatSubsemigroup
        {x : DensePosAddSubsemigroup.posRatSubsemigroup | (x : ℝ) < 1} ∧
      IsNearZeroSummableFamily DensePosAddSubsemigroup.posRatSubsemigroup y ∧
      ∃ (a : ℕ+ → DensePosAddSubsemigroup.posRatSubsemigroup) (H : ℕ+ → Finset ℕ+),
        (∀ n : ℕ+, (a n : ℝ) < 1 / (n : ℝ)) ∧
        (∀ n : ℕ+, (H n).Nonempty) ∧
        (∀ n : ℕ+, ∀ t₁ ∈ H n, ∀ t₂ ∈ H (n + 1), t₁ < t₂) ∧
        (∀ (n l : ℕ+), l ≤ n →
          ((a n : ℝ) + ∑ t ∈ H n, y (l : ℕ) (t : ℕ)) ∈
            (DensePosAddSubsemigroup.posRatSubsemigroup : Set ℝ)) ∧
        (∀ (f : ℕ+ → ℕ+), (∀ n : ℕ+, f n ≤ n) → ∀ (F : Finset ℕ+), F.Nonempty →
          (∑ n ∈ F, ((a n : ℝ) + ∑ t ∈ H n, y (f n : ℕ) (t : ℕ))) ∈
            ((↑) : DensePosAddSubsemigroup.posRatSubsemigroup → ℝ) ''
              {x : DensePosAddSubsemigroup.posRatSubsemigroup | (x : ℝ) < 1})) := by
  dsimp only
  let y : ℕ → ℕ → ℝ := fun i t ↦
    if t % 3 = 0 then (1 : ℝ) / (2 ^ (t + 1) * ((i : ℝ) + 1))
    else if t % 3 = 1 then -(1 : ℝ) / (2 ^ (t + 1) * ((i : ℝ) + 1))
    else 0
  have hden_le : ∀ i t : ℕ, (2 : ℝ) ^ t ≤ 2 ^ (t + 1) * ((i : ℝ) + 1) := fun i t ↦ by
    have h1 : (1 : ℝ) ≤ 2 * ((i : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) i]
    calc (2 : ℝ) ^ t = (2 : ℝ) ^ t * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ t * (2 * ((i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num) t)
      _ = 2 ^ (t + 1) * ((i : ℝ) + 1) := by ring
  have hy_rat : IsNearZeroSummableFamily DensePosAddSubsemigroup.posRatSubsemigroup y := by
    rw [isNearZeroSummableFamily_iff]
    intro i
    refine ⟨fun t ↦ ?_, ?_⟩
    · dsimp [y]
      split_ifs
      · exact Or.inl ⟨by positivity, (1 : ℚ) / (2 ^ (t + 1) * ((i : ℚ) + 1)), by push_cast; rfl⟩
      · refine Or.inr (Or.inl ⟨by
            rw [show -(-(1 : ℝ) / (2 ^ (t + 1) * ((i : ℝ) + 1))) =
              1 / (2 ^ (t + 1) * ((i : ℝ) + 1)) by ring]
            positivity,
          (1 : ℚ) / (2 ^ (t + 1) * ((i : ℚ) + 1)), by push_cast; ring⟩)
      · exact Or.inr (Or.inr rfl)
    · refine summable_geometric_two.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun t ↦ ?_
      dsimp [y]
      split_ifs
      · rw [abs_of_pos (by positivity), one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) (hden_le i t)
      · rw [show -(1 : ℝ) / (2 ^ (t + 1) * ((i : ℝ) + 1)) =
            -(1 / (2 ^ (t + 1) * ((i : ℝ) + 1))) by ring, abs_neg, abs_of_pos (by positivity),
          one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) (hden_le i t)
      · simp
  have hy_rat' := isNearZeroSummableFamily_iff.mp hy_rat
  have hy_real : IsNearZeroSummableFamily DensePosAddSubsemigroup.posRealSubsemigroup y := by
    rw [isNearZeroSummableFamily_iff]
    intro i
    refine ⟨fun t ↦ ?_, (hy_rat' i).2⟩
    rcases (hy_rat' i).1 t with h1 | h2 | h3
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr h3)
  have hcent : ∀ S : DensePosAddSubsemigroup, IsCentralNearZero S {x : S | (x : ℝ) < 1} := fun S ↦
    isCentralNearZero_iff.mpr
      (let ⟨e, he⟩ := exists_isMinimalIdempotentElem_zeroPlus S; ⟨e, he, e.2 1 zero_lt_one⟩)
  have hval0 : y 0 0 ∈ (DensePosAddSubsemigroup.posRatSubsemigroup : Set ℝ) :=
    ⟨by dsimp [y]; norm_num, (1 : ℚ) / 2, by dsimp [y]; norm_num⟩
  have hval1 : -y 0 1 ∈ (DensePosAddSubsemigroup.posRatSubsemigroup : Set ℝ) :=
    ⟨by dsimp [y]; norm_num, (1 : ℚ) / 4, by dsimp [y]; norm_num⟩
  exact ⟨⟨hval0, hval1, by simp⟩,
    ⟨hcent _, hy_real, central_sets_theorem_near_zero (hcent _) hy_real⟩,
    ⟨hcent _, hy_rat, central_sets_theorem_near_zero_pnat (hcent _) hy_rat⟩⟩

end NonVacuityWitness

end Papers.arxiv_2207_01247
