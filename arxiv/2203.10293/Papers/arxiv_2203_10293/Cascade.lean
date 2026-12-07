module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. L. Polyakov, "A note on the Canonical
   Ramsey Theorem and Ramsey ultrafilters", arXiv:2203.10293 (v2),
   https://arxiv.org/abs/2203.10293. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2203_10293.CascadeBase
public import Papers.arxiv_2203_10293.Defs
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade and Shift Machinery for the Canonical Partition Theorem

This module formalizes the cascade construction, geometric-series bounds, extrusion, and shift
lemmas from Section 1 of N. L. Polyakov, *"A note on the Canonical Ramsey Theorem and Ramsey
ultrafilters"* (`arXiv:2203.10293v2`), under standard Lean axioms, building on `CascadeBase`:

1. **Cascades & extrusion**: `exists_local_cascade_step`, `IsTCascade`, `IsCascade`,
   `exists_cascade_of_seq`, geometric-series gap-radius bounds, downward intersection closure,
   `IsFullCascade`, `mem_fullCascade_last_iff`, `mBound`, `exists_fullCascade_inter_set_eq`,
   `exists_fullCascade_inter_eq`.
2. **Shift lemmas**: `relArrowPQ_shift_local`, `relEquivQ_shift_local`, `relEquivQ_shift`.

## Main declarations

- `exists_local_cascade_step`, `IsTCascade`, `IsCascade`, `exists_cascade_of_seq`.
- `gapRadius_cascade_sharp_bound`, `gapRadius_cascade_bound`, `two_mul_gapRadius_cascade_lt`,
  `exists_counterexample_leftbord_two`, `inter_cascade_succ_subset`, `mem_cascade_of_mem_last`.
- `IsFullCascade`, `mem_fullCascade_last_iff`, `mBound`, `exists_fullCascade_inter_set_eq`,
  `exists_fullCascade_inter_eq`.
- `relArrowPQ_shift_local`, `relEquivQ_shift_local`, `relEquivQ_shift`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:2203.10293v2`,
lines 286–508):
- Fact , Definition , and Fact :
  `exists_local_cascade_step`, `IsTCascade`, `IsCascade`, `exists_cascade_of_seq`.
- Fact  (Items 1 and 2): `gapRadius_cascade_sharp_bound`,
  `gapRadius_cascade_bound`, `two_mul_gapRadius_cascade_lt`, `exists_counterexample_leftbord_two`,
  `inter_cascade_succ_subset`, `mem_cascade_of_mem_last`.
- Definition , Fact , and Fact
  : `IsFullCascade`, `mem_fullCascade_last_iff`, `mBound`,
  `exists_fullCascade_inter_set_eq`, `exists_fullCascade_inter_eq`.
- Facts  and : `relArrowPQ_shift_local`,
  `relEquivQ_shift_local`, `relEquivQ_shift`.

## Formalization Notes

- For `n = 2`, the bound $r(\bm x_0, \bm x_i) < n^t / 2$ asserted for all $t$-cascades in
  Section 1 (`arXiv:2203.10293v2`, line 338) fails (`exists_counterexample_leftbord_two`:
  $n = 2$, $t = 2$, $l = 1$, $r(\bm x_0, \bm x_1) = 2$). The sharp bound
  $(n^2 - 1) r(\bm x_0, \bm x_i) < n^{t+1}$ (`gapRadius_cascade_bound`) holds for all $n \ge 2$,
  implies $2 r(\bm x_0, \bm x_i) < n^t$ for $n \ge 3$ (`two_mul_gapRadius_cascade_lt`), and suffices
  for all downstream results at $n \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2203_10293

/-! ### 1. Local Cascade Step, Cascades, Geometric Bounds, and Extrusion -/

section Cascades

private lemma i_le_finsetNth {s : Finset ℕ} : ∀ {i : ℕ}, i < s.card → i ≤ finsetNth s i
  | 0, _ => Nat.zero_le _
  | i + 1, hi => Nat.succ_le_of_lt (lt_of_le_of_lt (i_le_finsetNth (Nat.lt_of_succ_lt hi))
    (finsetNth_strictMono s (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)))

private lemma finsetNth_add_card_sub_le {s : Finset ℕ} {m : ℕ} (hs : (s : Set ℕ) ⊆ Set.Iio m) :
    ∀ k : ℕ, ∀ {i : ℕ}, i < s.card → s.card - i ≤ k → finsetNth s i + (s.card - i) ≤ m
  | 0, _, hi, hk => by omega
  | k + 1, i, hi, hk => by
    by_cases hlast : i + 1 = s.card
    · have hm : finsetNth s i < m := hs (finsetNth_mem hi); omega
    · have hi1 : i + 1 < s.card := lt_of_le_of_ne hi hlast
      have := finsetNth_add_card_sub_le hs k hi1 (by omega)
      have := finsetNth_strictMono s hi hi1 (Nat.lt_succ_self i); omega

private lemma setNth_ncard_inter_Iio {X : Set ℕ} (hX : X.Infinite) {u : ℕ} (hu : u ∈ X) :
    setNth X ((X ∩ Set.Iio u).ncard) = u := by
  obtain ⟨k, rfl⟩ := setNth_surj_of_infinite hX hu; rw [ncard_inter_Iio_setNth hX k]

private lemma choose_two_n_ge_six {n : ℕ} (hn : 2 ≤ n) : 6 ≤ Nat.choose (2 * n) n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : Nat.choose (2 * (k + 1)) (k + 1) =
        Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
      simpa [Nat.mul_add, Nat.add_assoc] using Nat.choose_succ_succ (2 * k + 1) k
    have h2 := Nat.choose_symm_half k
    have h3 : Nat.choose (2 * k) k ≤ Nat.choose (2 * k + 1) k := by
      rcases k with _ | k'; · omega
      rw [Nat.choose_succ_succ (2 * (k' + 1)) k']; exact Nat.le_add_left _ _
    omega

private lemma ap_step_le {a k₁ k₂ s : ℕ} (hlt : a + k₁ * s < a + k₂ * s) :
    s ≤ (a + k₂ * s) - (a + k₁ * s) := by
  have : k₁ < k₂ := by by_contra hk; have := Nat.mul_le_mul_right s (by omega : k₂ ≤ k₁); omega
  have h1 := Nat.mul_le_mul_right s (by omega : 1 ≤ k₂ - k₁); rw [one_mul, Nat.sub_mul] at h1; omega

private lemma img_eq_of_finsetNth_eq {p u : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hp : p.card = n) (hu : u.card = n) (h : ∀ k < n, f (finsetNth p k) = finsetNth u k) :
    p.image f = u := by
  rw [← image_finsetNth_range p, Finset.image_image, hp]
  conv_rhs => rw [← image_finsetNth_range u, hu]
  ext b; simp only [Finset.mem_image, Finset.mem_range, Function.comp_apply]
  exact ⟨fun ⟨k, hk, he⟩ ↦ ⟨k, hk, h k hk ▸ he⟩, fun ⟨k, hk, he⟩ ↦ ⟨k, hk, (h k hk).symm ▸ he⟩⟩

/-- Local cascade step: given `n ≥ 2`, `l ≥ 1`, `X.Infinite`, `x ∈ [X^-]^n` with
`sparsity X x ≥ n ^ (2 * l)`, and `p, q ∈ [2n]^n`, there exists `y ∈ [X^-]^n` with
`sparsity X y ≥ n ^ (2 * l - 2)`, `gapRadius X x y ≤ n ^ (2 * l - 1)`, and `RelArrowPQ X n p q x y`.
-/
theorem exists_local_cascade_step {X : Set ℕ} {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (hX : X.Infinite) {x p q : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (n ^ (2 * l) : WithTop ℕ) ≤ sparsity X x)
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hq : q ∈ Finset.kSubsets (Set.Iio (2 * n)) n) :
    ∃ y ∈ Finset.kSubsets (minusMin X) n, (n ^ (2 * l - 2) : WithTop ℕ) ≤ sparsity X y ∧
      gapRadius X x y ≤ n ^ (2 * l - 1) ∧ RelArrowPQ X n p q x y := by
  classical
  rw [Finset.mem_kSubsets] at hx hp hq
  have hsp_nat : ((n ^ (2 * l) : ℕ) : WithTop ℕ) ≤ sparsity X x := by rw [Nat.cast_pow]; exact hsp
  have hp_bd : ∀ i < n, i ≤ finsetNth p i ∧ finsetNth p i + (n - i) ≤ 2 * n := fun i hi ↦
    ⟨i_le_finsetNth (hp.2 ▸ hi), by
      have h := finsetNth_add_card_sub_le hp.1 n (hp.2 ▸ hi) (hp.2 ▸ Nat.sub_le _ _)
      rwa [hp.2] at h⟩
  let step := n ^ (2 * l - 2); have hstep_pos : 1 ≤ step := Nat.one_le_pow _ _ (by omega)
  have hpow1_eq : n ^ (2 * l - 1) = n * step := by
    rw [show 2 * l - 1 = (2 * l - 2) + 1 by omega, pow_succ']
  have hstep_mul : (n + 1) * step ≤ n ^ (2 * l) :=
    (Nat.mul_le_mul_right step (by nlinarith : n + 1 ≤ n * n)).trans_eq
      (by rw [show 2 * l = (2 * l - 2) + 2 by omega, pow_add, pow_two]; ring)
  let j : ℕ → ℕ := fun i ↦ (X ∩ Set.Iio (finsetNth x i)).ncard
  have hj_setNth : ∀ i < n, setNth X (j i) = finsetNth x i := fun i hi ↦
    setNth_ncard_inter_Iio hX (minusMin_subset X (hx.1 (finsetNth_mem (hx.2 ▸ hi))))
  have hj0_ge : n ^ (2 * l) ≤ j 0 := by
    have h0 := finsetNth_mem (hx.2 ▸ (by omega : 0 < n))
    have hle := le_setDist_of_le_sparsity hsp_nat (minElem_mem_plusMin X x)
      (subset_plusMin X x h0) (Ne.symm (mem_minusMin.mp (hx.1 h0)).2)
    rw [minElem_def, ← hj_setNth 0 (by omega), setDist_setNth hX] at hle; omega
  have hj_gap : ∀ i, i + 1 < n → j i + n ^ (2 * l) ≤ j (i + 1) := fun i hi ↦ by
    have hi0 : i < n := Nat.lt_of_succ_lt hi
    have hlt := finsetNth_strictMono x (hx.2 ▸ hi0) (hx.2 ▸ hi) (Nat.lt_add_one i)
    have hle := le_setDist_of_le_sparsity hsp_nat (subset_plusMin X x (finsetNth_mem (hx.2 ▸ hi0)))
      (subset_plusMin X x (finsetNth_mem (hx.2 ▸ hi))) hlt.ne
    rw [← hj_setNth i hi0, ← hj_setNth (i + 1) hi, setDist_setNth hX] at hle
    have := (setNth_lt_iff_lt hX (i := j i) (j := j (i + 1))).mp
      (by rw [hj_setNth i hi0, hj_setNth (i + 1) hi]; exact hlt); omega
  have hj_step : ∀ {i k}, i < k → k < n → j i + n ^ (2 * l) ≤ j k := fun {i k} hik hk ↦ by
    induction k, hik using Nat.le_induction with
    | base => exact hj_gap i hk
    | succ m _ ih => have := ih (by omega); have := hj_gap m hk; omega
  let gapCount : ℕ → ℕ := fun i ↦
    if i + 1 < n then finsetNth p (i + 1) - finsetNth p i else 2 * n - finsetNth p (n - 1)
  have hgap_pos : ∀ i < n, 1 ≤ gapCount i := fun i hi ↦ by
    dsimp [gapCount]; split_ifs with hin
    · have := finsetNth_strictMono p (hp.2 ▸ hi) (hp.2 ▸ hin) (Nat.lt_add_one i); omega
    · have := (hp_bd (n - 1) (by omega)).2; omega
  have hgap_le : ∀ i < n, gapCount i ≤ n + 1 := fun i hi ↦ by
    dsimp [gapCount]; split_ifs with hin
    · have := (hp_bd i hi).1; have := (hp_bd (i + 1) hin).2; omega
    · have := (hp_bd (n - 1) (by omega)).1; omega
  let block0 := (Finset.Icc 1 (finsetNth p 0)).image (· * step)
  let blockS : ℕ → Finset ℕ := fun i ↦ (Finset.range (gapCount i)).image (fun k ↦ j i + k * step)
  have hb0_card : block0.card = finsetNth p 0 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.mul_right_cancel hstep_pos h),
      Nat.card_Icc]; omega
  have hbS_card : ∀ i, (blockS i).card = gapCount i := fun i ↦ by
    rw [Finset.card_image_of_injective _
      (fun _ _ h ↦ Nat.mul_right_cancel hstep_pos (Nat.add_left_cancel h)), Finset.card_range]
  have hb0_bd : ∀ u ∈ block0, step ≤ u ∧ u ≤ n * step := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩; rw [Finset.mem_Icc] at hk
    have := (hp_bd 0 (by omega)).2
    exact ⟨Nat.le_mul_of_pos_left _ hk.1, Nat.mul_le_mul_right _ (by omega)⟩
  have hbS_bd : ∀ i < n, ∀ u ∈ blockS i, j i ≤ u ∧ u ≤ j i + n * step := fun i hi u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk
    have := hgap_le i hi
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _⟩
  have hb0_lt_S : ∀ i < n, ∀ u ∈ block0, ∀ v ∈ blockS i, u + step ≤ v := fun i hi u hu v hv ↦ by
    have := (hb0_bd u hu).2; have := (hbS_bd i hi v hv).1
    have hji : (n + 1) * step ≤ j i := (Nat.zero_le i).eq_or_lt.elim (· ▸ hstep_mul.trans hj0_ge)
      fun hi0 ↦ by have := hj_step hi0 hi; omega
    have : n * step + step = (n + 1) * step := by ring
    omega
  have hbS_lt_S : ∀ {i k}, i < k → k < n → ∀ u ∈ blockS i, ∀ v ∈ blockS k, u + step ≤ v :=
    fun {i k} hik hk u hu v hv ↦ by
    have := (hbS_bd i (by omega) u hu).2; have := (hbS_bd k hk v hv).1
    have := hj_step hik hk; have : j i + n * step + step = j i + (n + 1) * step := by ring
    omega
  let Iz := block0 ∪ (Finset.range n).biUnion blockS
  have hdisj_S : Set.PairwiseDisjoint (Finset.range n : Set ℕ) blockS := fun a ha b hb hab ↦ by
    rw [Finset.coe_range, Set.mem_Iio] at ha hb; change Disjoint (blockS a) (blockS b)
    rw [Finset.disjoint_left]; intro u hua hub; rcases lt_or_gt_of_ne hab with h1 | h2
    · have := hbS_lt_S h1 hb u hua u hub; omega
    · have := hbS_lt_S h2 ha u hub u hua; omega
  have hdisj_0 : ∀ m ≤ n, Disjoint block0 ((Finset.range m).biUnion blockS) := fun m _ ↦
    Finset.disjoint_left.mpr fun u hu0 huS ↦ by
      rcases Finset.mem_biUnion.mp huS with ⟨i, hi, hui⟩
      have := hb0_lt_S i (by rw [Finset.mem_range] at hi; omega) u hu0 u hui; omega
  have hcard_pref : ∀ m ≤ n, (block0 ∪ (Finset.range m).biUnion blockS).card =
      if m < n then finsetNth p m else 2 * n := fun m hm ↦ by
    rw [Finset.card_union_of_disjoint (hdisj_0 m hm), hb0_card, Finset.card_biUnion fun a ha b hb ↦
      hdisj_S (Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by have := Finset.mem_range.mp (Finset.mem_coe.mp ha); omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by have := Finset.mem_range.mp (Finset.mem_coe.mp hb); omega)))]
    induction m with
    | zero => simp [show 0 < n by omega]
    | succ k ih =>
      have hk : k < n := by omega
      rw [Finset.sum_range_succ, ← add_assoc, ih hk.le, ite_eq_left hk, hbS_card]
      dsimp [gapCount]; split_ifs with hkn
      · have := (finsetNth_strictMono p (hp.2 ▸ hk) (hp.2 ▸ hkn) (Nat.lt_add_one k)).le; omega
      · have := (hp_bd (n - 1) (by omega)).2; rw [show k = n - 1 by omega]; omega
  have hIz_card : Iz.card = 2 * n := by simpa [Iz] using hcard_pref n le_rfl
  let z := Iz.image (setNth X)
  have hz_card : z.card = 2 * n := by
    rw [Finset.card_image_of_injective _ (setNth_inj hX), hIz_card]
  have hIz_pos : ∀ w ∈ Iz, step ≤ w := fun w hw ↦ (Finset.mem_union.mp hw).elim
    (fun h ↦ (hb0_bd w h).1) fun h ↦ by
      rcases Finset.mem_biUnion.mp h with ⟨i, hi, hwi⟩; rw [Finset.mem_range] at hi
      have := (hbS_bd i hi w hwi).1; have : step ≤ j 0 := by
        have : step ≤ (n + 1) * step := Nat.le_mul_of_pos_left _ (by omega); omega
      rcases (Nat.zero_le i).eq_or_lt with rfl | hi0; · omega
      have := hj_step hi0 hi; omega
  have hz_sub : (z : Set ℕ) ⊆ minusMin X := fun _ hu ↦ let ⟨w, hw, hwz⟩ := Finset.mem_image.mp hu
    hwz ▸ (minusMin_eq_setOf_setNth hX).symm ▸ ⟨w, hstep_pos.trans (hIz_pos w hw), rfl⟩
  have hIz_gap : ∀ u ∈ insert 0 Iz, ∀ v ∈ insert 0 Iz, u < v → step ≤ v - u :=
    fun u hu v hv huv ↦ by
    rcases Finset.mem_insert.mp hu with rfl | huIz <;>
      rcases Finset.mem_insert.mp hv with rfl | hvIz
    · exact absurd huv (lt_irrefl 0)
    · have := hIz_pos v hvIz; omega
    · omega
    · rcases Finset.mem_union.mp huIz with hu0 | huS <;>
        rcases Finset.mem_union.mp hvIz with hv0 | hvS
      · rcases Finset.mem_image.mp hu0 with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hv0 with ⟨k₂, _, rfl⟩
        simpa using ap_step_le (a := 0) (k₁ := k₁) (k₂ := k₂) (s := step) (by simpa using huv)
      · rcases Finset.mem_biUnion.mp hvS with ⟨i, hi, hvi⟩; rw [Finset.mem_range] at hi
        have := hb0_lt_S i hi u hu0 v hvi; omega
      · rcases Finset.mem_biUnion.mp huS with ⟨i, hi, hui⟩; rw [Finset.mem_range] at hi
        have := hb0_lt_S i hi v hv0 u hui; omega
      · rcases Finset.mem_biUnion.mp huS with ⟨i₁, hi₁, hui⟩
        rcases Finset.mem_biUnion.mp hvS with ⟨i₂, hi₂, hvi⟩; rw [Finset.mem_range] at hi₁ hi₂
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have := hbS_lt_S hlt hi₂ u hui v hvi; omega
        · rcases Finset.mem_image.mp hui with ⟨k₁, -, rfl⟩
          rcases Finset.mem_image.mp hvi with ⟨k₂, -, rfl⟩; exact ap_step_le huv
        · have := hbS_lt_S hgt hi₁ v hvi u hui; omega
  have hsp_z : (n ^ (2 * l - 2) : WithTop ℕ) ≤ sparsity X z := by
    rw [← Nat.cast_pow, sparsity_ge_coe_iff_of_lt]; intro a ha b hb hab
    have lift : ∀ c ∈ plusMin X z, c ∈ (insert 0 Iz).image (setNth X) := fun c hc ↦
      (mem_plusMin.mp hc).elim (· ▸ Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩)
        fun hcz ↦ let ⟨w, hw, hwz⟩ := Finset.mem_image.mp hcz
          Finset.mem_image.mpr ⟨w, Finset.mem_insert_of_mem hw, hwz⟩
    rcases Finset.mem_image.mp (lift a ha) with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp (lift b hb) with ⟨v, hv, rfl⟩
    rw [setDist_setNth hX]; have := hIz_gap u hu v hv ((setNth_lt_iff_lt hX).mp hab)
    change step ≤ Int.natAbs ((u : ℤ) - v); omega
  have hr_z : gapRadius X x z ≤ n ^ (2 * l - 1) := by
    rw [gapRadius_le_iff, hpow1_eq]; intro u hu; rcases Finset.mem_sdiff.mp hu with ⟨huz, hux⟩
    rcases Finset.mem_image.mp huz with ⟨w, hwIz, rfl⟩
    rcases Finset.mem_union.mp hwIz with hw0 | hwS
    · have := (hb0_bd w hw0).2; have := (hb0_bd w hw0).1
      have hm_lt : minElem X < setNth X w := by rw [minElem_def, setNth_lt_iff_lt hX]; omega
      have hle := setDist_le_of_le_of_le (X := X) (le_maxLtPlusMin (minElem_mem_plusMin X x) hm_lt)
        (maxLtPlusMin_lt hm_lt).le le_rfl; rw [minElem_def, setDist_setNth hX] at hle; omega
    · rcases Finset.mem_biUnion.mp hwS with ⟨i, hi, hwi⟩; rw [Finset.mem_range] at hi
      rcases Finset.mem_image.mp hwi with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk
      have hk_pos : 1 ≤ k := by
        by_contra hk0; rw [show k = 0 by omega, zero_mul, add_zero, hj_setNth i hi] at hux
        exact hux (finsetNth_mem (hx.2 ▸ hi))
      have hxi_lt : finsetNth x i < setNth X (j i + k * step) := by
        rw [← hj_setNth i hi, setNth_lt_iff_lt hX]; have := Nat.mul_pos hk_pos hstep_pos; omega
      have hmem_xi := finsetNth_mem (hx.2 ▸ hi)
      have hm_lt := lt_trans (minElem_lt_of_mem_minusMin hX (hx.1 hmem_xi)) hxi_lt
      have hle := setDist_le_of_le_of_le (X := X)
        (le_maxLtPlusMin (subset_plusMin X x hmem_xi) hxi_lt)
        (maxLtPlusMin_lt hm_lt).le le_rfl; rw [← hj_setNth i hi, setDist_setNth hX] at hle
      have := hgap_le i hi; have := Nat.mul_le_mul_right step (by omega : k ≤ n); omega
  have hstep_i : ∀ i < n, finsetNth z (finsetNth p i) = finsetNth x i := fun i hi ↦ by
    have hji : j i ∈ blockS i :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hgap_pos i hi), by simp⟩
    have hmem_z : finsetNth x i ∈ z := by
      rw [← hj_setNth i hi]; exact Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hji⟩))
    have hfilt_Iz : Iz.filter (· < j i) = block0 ∪ (Finset.range i).biUnion blockS := by
      ext w; simp only [Finset.mem_filter, Iz, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_range]
      refine ⟨fun ⟨hw, hwlt⟩ ↦ hw.elim Or.inl (fun ⟨m, hm, hwm⟩ ↦ Or.inr ⟨m, ?_, hwm⟩),
        fun h ↦ ⟨h.elim Or.inl (fun ⟨m, hm, hwm⟩ ↦ Or.inr ⟨m, by omega, hwm⟩), ?_⟩⟩
      · by_contra hm_ge; rcases (not_lt.mp hm_ge).eq_or_lt with rfl | hlt
        · have := (hbS_bd i hi w hwm).1; omega
        · have := hbS_lt_S hlt hm (j i) hji w hwm; omega
      · rcases h with hw0 | ⟨m, hm, hwm⟩
        · have := hb0_lt_S i hi w hw0 (j i) hji; omega
        · have := hbS_lt_S hm hi w hwm (j i) hji; omega
    have himg : z.filter (· < finsetNth x i) = (Iz.filter (· < j i)).image (setNth X) := by
      ext u; simp only [z, Finset.mem_filter, Finset.mem_image]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨w, hw, rfl⟩, hult⟩
        exact ⟨w, ⟨hw, (setNth_lt_iff_lt hX).mp (by simpa [hj_setNth i hi] using hult)⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hwlt⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by rw [← hj_setNth i hi, setNth_lt_iff_lt hX]; exact hwlt⟩
    rw [← finsetNth_card_filter_lt hmem_z, himg, Finset.card_image_of_injective _ (setNth_inj hX),
      hfilt_Iz, hcard_pref i hi.le, ite_eq_left hi]
  let y := q.image (finsetNth z)
  have hyz : y ⊆ z := fun _ ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨_, hk, rfl⟩; exact finsetNth_mem (hz_card ▸ hq.1 hk)
  exact ⟨y, Finset.mem_kSubsets.mpr ⟨(Finset.coe_subset.mpr hyz).trans hz_sub,
    by rw [card_image_finsetNth (hz_card ▸ hq.1), hq.2]⟩,
    (sparsity_anti hyz).trans' hsp_z, (gapRadius_mono hyz).trans hr_z,
    ⟨z, Finset.mem_kSubsets.mpr ⟨hz_sub.trans (minusMin_subset X), hz_card⟩,
      img_eq_of_finsetNth_eq hp.2 hx.2 hstep_i, rfl⟩⟩

/-- A sequence `xs : Fin (l + 1) → Finset ℕ` of length `l ≥ 1` is a `t`-cascade (`t ≥ 1`) for
`(X, n, P, Q)` if every `xs i` lies in `Finset.kSubsets (minusMin X) n` and every step `i : Fin l`
satisfies `sparsity X (xs i.castSucc) ≥ n ^ (t - 2 * i)` (guarded at `1` when `t < 2 * i`),
`gapRadius X (xs i.castSucc) (xs i.succ) ≤ n ^ (t - 2 * i - 1)` (guarded at `0` when
`t < 2 * i + 1`), and `RelEquivQ X n P Q (xs i.castSucc) (xs i.succ)`. -/
def IsTCascade (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ))
    (l t : ℕ) (xs : Fin (l + 1) → Finset ℕ) : Prop :=
  1 ≤ l ∧ 1 ≤ t ∧ (∀ i : Fin (l + 1), xs i ∈ Finset.kSubsets (minusMin X) n) ∧
  (∀ i : Fin l,
    (if 2 * i.1 ≤ t then (n ^ (t - 2 * i.1) : WithTop ℕ) else 1) ≤ sparsity X (xs i.castSucc) ∧
    (if 2 * i.1 + 1 ≤ t then gapRadius X (xs i.castSucc) (xs i.succ) ≤ n ^ (t - 2 * i.1 - 1)
      else gapRadius X (xs i.castSucc) (xs i.succ) = 0) ∧
    RelEquivQ X n P Q (xs i.castSucc) (xs i.succ))
/-- Definitional equality for `IsTCascade`. -/
lemma isTCascade_def (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ))
    (l t : ℕ) (xs : Fin (l + 1) → Finset ℕ) : IsTCascade X n P Q l t xs =
      (1 ≤ l ∧ 1 ≤ t ∧ (∀ i : Fin (l + 1), xs i ∈ Finset.kSubsets (minusMin X) n) ∧
      (∀ i : Fin l,
        (if 2 * i.1 ≤ t then (n ^ (t - 2 * i.1) : WithTop ℕ) else 1) ≤
          sparsity X (xs i.castSucc) ∧
        (if 2 * i.1 + 1 ≤ t then gapRadius X (xs i.castSucc) (xs i.succ) ≤ n ^ (t - 2 * i.1 - 1)
          else gapRadius X (xs i.castSucc) (xs i.succ) = 0) ∧
        RelEquivQ X n P Q (xs i.castSucc) (xs i.succ))) := by rfl
/-- Characterization for `IsTCascade`. -/
@[simp, grind =]
lemma isTCascade_iff {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {l t : ℕ} {xs : Fin (l + 1) → Finset ℕ} : IsTCascade X n P Q l t xs ↔
      1 ≤ l ∧ 1 ≤ t ∧ (∀ i : Fin (l + 1), xs i ∈ Finset.kSubsets (minusMin X) n) ∧
      (∀ i : Fin l,
        (if 2 * i.1 ≤ t then (n ^ (t - 2 * i.1) : WithTop ℕ) else 1) ≤
          sparsity X (xs i.castSucc) ∧
        (if 2 * i.1 + 1 ≤ t then gapRadius X (xs i.castSucc) (xs i.succ) ≤ n ^ (t - 2 * i.1 - 1)
          else gapRadius X (xs i.castSucc) (xs i.succ) = 0) ∧
        RelEquivQ X n P Q (xs i.castSucc) (xs i.succ)) := by rfl

/-- A sequence `xs` is a cascade if it is a `t`-cascade for some `t : ℕ`. -/
def IsCascade (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ))
    (l : ℕ) (xs : Fin (l + 1) → Finset ℕ) : Prop := ∃ t : ℕ, IsTCascade X n P Q l t xs
/-- Definitional equality for `IsCascade`. -/
lemma isCascade_def (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ))
    (l : ℕ) (xs : Fin (l + 1) → Finset ℕ) :
    IsCascade X n P Q l xs = ∃ t : ℕ, IsTCascade X n P Q l t xs := by rfl
/-- Characterization for `IsCascade`. -/
@[simp, grind =]
lemma isCascade_iff {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {l : ℕ} {xs : Fin (l + 1) → Finset ℕ} :
    IsCascade X n P Q l xs ↔ ∃ t : ℕ, IsTCascade X n P Q l t xs := by rfl

/-- Existence of a `(2 * l)`-cascade realizing a given sequence of `(p_i, q_i)` transitions. -/
theorem exists_cascade_of_seq {X : Set ℕ} {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (hX : X.Infinite) {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} :
    ∀ {x : Finset ℕ} (pq : Fin l → Finset ℕ × Finset ℕ),
      x ∈ Finset.kSubsets (minusMin X) n → (n ^ (2 * l) : WithTop ℕ) ≤ sparsity X x →
      (∀ i : Fin l, (pq i).1 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧
        (pq i).2 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧ Q ⊆ QSet n P (pq i).1 (pq i).2) →
      ∃ xs : Fin (l + 1) → Finset ℕ, IsTCascade X n P Q l (2 * l) xs ∧ xs 0 = x ∧
        ∀ i : Fin l, RelArrowPQ X n (pq i).1 (pq i).2 (xs i.castSucc) (xs i.succ) := by
  induction l, hl using Nat.le_induction with
  | base =>
    intro x pq hx hsp hpq; obtain ⟨hp0, hq0, hQ0⟩ := hpq 0
    obtain ⟨y, hy, _, hry, hrel⟩ := exists_local_cascade_step hn le_rfl hX hx hsp hp0 hq0
    exact ⟨Fin.cons x (fun _ ↦ y), ⟨le_rfl, by omega, fun i ↦ by fin_cases i <;> assumption,
      fun i ↦ by
        fin_cases i
        exact ⟨by simpa using hsp, by simpa using hry, ⟨_, hp0, _, hq0, hQ0, hrel⟩⟩⟩,
      rfl, fun i ↦ by fin_cases i; exact hrel⟩
  | succ k hk ih =>
    intro x pq hx hsp hpq; obtain ⟨hp0, hq0, hQ0⟩ := hpq 0
    obtain ⟨x₁, hx₁, hsp₁, hrx₁, hrel0⟩ :=
      exists_local_cascade_step hn (by omega : 1 ≤ k + 1) hX hx hsp hp0 hq0
    obtain ⟨ys, hys_cas, hys0, hys_rel⟩ := ih (fun i ↦ pq i.succ) hx₁
      (by simpa only [show 2 * (k + 1) - 2 = 2 * k by omega] using hsp₁) (fun i ↦ hpq i.succ)
    refine ⟨Fin.cons x ys, ⟨by omega, by omega, Fin.cases hx (fun j ↦ hys_cas.2.2.1 j), ?_⟩,
      rfl, Fin.cases (by simpa [hys0] using hrel0) (fun j ↦ by simpa using hys_rel j)⟩
    refine Fin.cases ⟨by simpa using hsp, ?_,
      ⟨_, hp0, _, hq0, hQ0, by simpa [hys0] using hrel0⟩⟩ (fun j ↦ ?_)
    · rw [Fin.val_zero, ite_eq_left (by omega : 2 * 0 + 1 ≤ 2 * (k + 1))]
      simpa [hys0] using hrx₁
    have hstep := hys_cas.2.2.2 j
    have h1 : 2 * j.succ.1 ≤ 2 * (k + 1) := by rw [Fin.val_succ]; omega
    have h2 : 2 * j.succ.1 + 1 ≤ 2 * (k + 1) := by rw [Fin.val_succ]; omega
    have h3 : 2 * j.1 ≤ 2 * k := by omega
    have h4 : 2 * j.1 + 1 ≤ 2 * k := by omega
    rw [ite_eq_left h3, ite_eq_left h4] at hstep
    rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, ite_eq_left h1, ite_eq_left h2,
      show 2 * (k + 1) - 2 * j.succ.1 = 2 * k - 2 * j.1 by rw [Fin.val_succ]; omega]
    exact hstep

/-- Sharp geometric-series bound for `t`-cascades valid for all `n ≥ 2`. -/
theorem gapRadius_cascade_sharp_bound {X : Set ℕ} {n l t : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {xs : Fin (l + 1) → Finset ℕ} (hc : IsTCascade X n P Q l t xs) :
    ∀ i : Fin (l + 1),
      (n ^ 2 - 1) * gapRadius X (xs 0) (xs i) ≤ n ^ (t + 1) - n ^ (t + 1 - 2 * i.1) := by
  intro ⟨k, hk⟩; induction k with
  | zero => simp [gapRadius_eq_zero_of_subset Finset.Subset.rfl]
  | succ m ihm =>
    let m0 : Fin l := ⟨m, by omega⟩
    have hsucc : m0.succ = ⟨m + 1, hk⟩ := rfl
    have htri := gapRadius_triangle hX (x := xs 0) (y := xs m0.castSucc) (z := xs m0.succ)
      (Finset.mem_kSubsets.mp (hc.2.2.1 m0.succ)).1
    rw [hsucc] at htri
    have hih : (n ^ 2 - 1) * gapRadius X (xs 0) (xs m0.castSucc) ≤
        n ^ (t + 1) - n ^ (t + 1 - 2 * m) := ihm (Nat.lt_of_succ_lt hk)
    have hstep := (hc.2.2.2 m0).2.1
    by_cases hm : 2 * m + 1 ≤ t
    · rw [ite_eq_left hm] at hstep
      rw [hsucc] at hstep
      have hmul : (n ^ 2 - 1) * gapRadius X (xs 0) (xs ⟨m + 1, hk⟩) ≤
          (n ^ 2 - 1) * gapRadius X (xs 0) (xs m0.castSucc) + (n ^ 2 - 1) * n ^ (t - 2 * m - 1) :=
        by
        rw [← Nat.mul_add]; exact (Nat.mul_le_mul_left _ htri).trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left hstep _))
      have hpow_step : (n ^ 2 - 1) * n ^ (t - 2 * m - 1) =
          n ^ (t + 1 - 2 * m) - n ^ (t + 1 - 2 * (m + 1)) := by
        rw [show t - 2 * m - 1 = t + 1 - 2 * (m + 1) by omega,
          show t + 1 - 2 * m = (t + 1 - 2 * (m + 1)) + 2 by omega, pow_add,
          mul_comm (n ^ (t + 1 - 2 * (m + 1))) (n ^ 2), Nat.mul_sub_right_distrib, one_mul]
      have hm1 := Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : t + 1 - 2 * m ≤ t + 1)
      have hm2 := Nat.pow_le_pow_right (by omega : 1 ≤ n)
        (by omega : t + 1 - 2 * (m + 1) ≤ t + 1 - 2 * m)
      exact hmul.trans (by rw [hpow_step]; dsimp; omega)
    · rw [ite_eq_right hm, hsucc] at hstep
      have hle_gap : gapRadius X (xs 0) (xs ⟨m + 1, hk⟩) ≤ gapRadius X (xs 0) (xs m0.castSucc) :=
        htri.trans (by omega)
      have hpow_le : n ^ (t + 1 - 2 * (m + 1)) ≤ n ^ (t + 1 - 2 * m) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : t + 1 - 2 * (m + 1) ≤ t + 1 - 2 * m)
      have hmul := (Nat.mul_le_mul_left (n ^ 2 - 1) hle_gap).trans hih
      dsimp; omega

/-- Repaired geometric-series bound valid for all `n ≥ 2`. -/
theorem gapRadius_cascade_bound {X : Set ℕ} {n l t : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {xs : Fin (l + 1) → Finset ℕ} (hc : IsTCascade X n P Q l t xs) (i : Fin (l + 1)) :
    (n ^ 2 - 1) * gapRadius X (xs 0) (xs i) < n ^ (t + 1) := by
  have := gapRadius_cascade_sharp_bound hn hX hc i
  have : 0 < n ^ (t + 1 - 2 * i.1) := Nat.pow_pos (by omega)
  have := Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : t + 1 - 2 * i.1 ≤ t + 1); omega

/-- For `n ≥ 3`, `2 * gapRadius X (xs 0) (xs i) < n ^ t` holds for every `t`-cascade. -/
theorem two_mul_gapRadius_cascade_lt {X : Set ℕ} {n l t : ℕ} (hn : 3 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {xs : Fin (l + 1) → Finset ℕ} (hc : IsTCascade X n P Q l t xs) (i : Fin (l + 1)) :
    2 * gapRadius X (xs 0) (xs i) < n ^ t := by
  have hbound := gapRadius_cascade_bound (by omega : 2 ≤ n) hX hc i
  have : 2 * n + 1 ≤ n ^ 2 := by nlinarith
  have heq : n * (2 * gapRadius X (xs 0) (xs i)) = (2 * n) * gapRadius X (xs 0) (xs i) := by ring
  have h1 : n * (2 * gapRadius X (xs 0) (xs i)) < n * n ^ t :=
    heq.trans_lt ((Nat.mul_le_mul_right _ (by omega)).trans_lt (hbound.trans_eq (pow_succ' n t)))
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma setNth_univ_eq (k : ℕ) : setNth Set.univ k = k := by
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  induction k with
  | zero => exact Nat.eq_zero_of_le_zero (minElem_le hinf (Set.mem_univ 0))
  | succ m ih =>
    have hgt : m < setNth Set.univ (m + 1) := by
      simpa [ih] using (setNth_lt_iff_lt hinf).mpr (Nat.lt_succ_self m)
    have hle : setNth Set.univ (m + 1) ≤ m + 1 := by
      by_contra hlt; obtain ⟨r, hr⟩ := setNth_surj_of_infinite hinf (Set.mem_univ (m + 1))
      have h1 := (setNth_lt_iff_lt hinf (i := r) (j := m + 1)).mp (by rw [hr]; omega)
      have h2 := (setNth_lt_iff_lt hinf (i := m) (j := r)).mp (by rw [ih, hr]; omega)
      omega
    omega

/-- Counterexample at `n = 2` showing that `2 * gapRadius < n ^ t` fails in general. -/
theorem exists_counterexample_leftbord_two :
    ∃ (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ)) (xs : Fin 2 → Finset ℕ),
      IsPartition P (Finset.kSubsets Set.univ 2) ∧ Q ∈ canonPartition 2 P ∧
      Finset.kSubsets Set.univ 4 ⊆ Q ∧ IsTCascade Set.univ 2 P Q 1 2 xs ∧
      ¬ (2 * gapRadius Set.univ (xs 0) (xs 1) < 2 ^ 2) := by
  classical
  let P : Set (Set (Finset ℕ)) := {Finset.kSubsets Set.univ 2}
  let Q := atomPiece 2 P (fun _ ↦ true)
  let xs : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {4, 8} else {6, 10}
  have hP : IsPartition P (Finset.kSubsets Set.univ 2) := ⟨by simp [P], fun A hA B hB hne ↦ by
    rw [Set.mem_singleton_iff] at hA hB; exact absurd (hA.trans hB.symm) hne⟩
  have hQ_eq : Q = Finset.kSubsets Set.univ 4 := (atomPiece_subset 2 P _).antisymm fun z hz ↦
    mem_atomPiece_iff.mpr ⟨hz, fun p hp q hq ↦ iff_of_true rfl ⟨hz, Finset.kSubsets Set.univ 2, rfl,
      Finset.mem_kSubsets.mpr ⟨Set.subset_univ _, (by
        rw [Finset.mem_kSubsets] at hp hz; rw [card_image_finsetNth (hz.2 ▸ hp.1), hp.2])⟩,
      Finset.mem_kSubsets.mpr ⟨Set.subset_univ _, (by
        rw [Finset.mem_kSubsets] at hq hz; rw [card_image_finsetNth (hz.2 ▸ hq.1), hq.2])⟩⟩⟩
  have hQ_mem : Q ∈ canonPartition 2 P := mem_canonPartition_iff.mpr
    ⟨hQ_eq ▸ Finset.nonempty_kSubsets (Set.infinite_univ (α := ℕ)) 4, fun _ ↦ true, rfl⟩
  have hmin0 : minElem Set.univ = 0 := setNth_univ_eq 0
  have hdist_univ : ∀ a b : ℕ, setDist Set.univ a b = Int.natAbs ((a : ℤ) - b) := fun a b ↦ by
    simpa [setNth_univ_eq] using setDist_setNth (Set.infinite_univ (α := ℕ)) a b
  have hxs0_eq : xs 0 = {4, 8} := by simp [xs]
  have hxs1_eq : xs 1 = {6, 10} := by simp [xs]
  have hxs0_mem : xs 0 ∈ Finset.kSubsets (minusMin Set.univ) 2 := Finset.mem_kSubsets.mpr
    ⟨fun a ha ↦ by rw [hxs0_eq] at ha; simp only [mem_minusMin, hmin0, Set.mem_univ, true_and,
      Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha ⊢; rcases ha with rfl | rfl <;>
      omega, by rw [hxs0_eq]; decide⟩
  have hxs1_mem : xs 1 ∈ Finset.kSubsets (minusMin Set.univ) 2 := Finset.mem_kSubsets.mpr
    ⟨fun a ha ↦ by rw [hxs1_eq] at ha; simp only [mem_minusMin, hmin0, Set.mem_univ, true_and,
      Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha ⊢; rcases ha with rfl | rfl <;>
      omega, by rw [hxs1_eq]; decide⟩
  have h0mem : ∀ u ∈ plusMin Set.univ (xs 0), u = 0 ∨ u = 4 ∨ u = 8 := fun u hu ↦ by
    simpa [hxs0_eq, mem_plusMin, hmin0] using hu
  have hsp0 : ((2 ^ 2 : ℕ) : WithTop ℕ) ≤ sparsity Set.univ (xs 0) := by
    rw [sparsity_ge_coe_iff_of_lt]; intro u hu v hv _; rw [hdist_univ]
    rcases h0mem u hu with rfl | rfl | rfl <;> rcases h0mem v hv with rfl | rfl | rfl <;> omega
  have hr01 : gapRadius Set.univ (xs 0) (xs 1) = 2 := by
    have hmax : ∀ b a : ℕ, a ∈ plusMin Set.univ (xs 0) → a < b →
        (∀ u ∈ plusMin Set.univ (xs 0), u < b → u ≤ a) → maxLtPlusMin Set.univ (xs 0) b = a :=
      fun b a ha hab hle ↦ (maxLtPlusMin_eq_iff (by rw [hmin0]; omega)).mpr ⟨ha, hab, hle⟩
    have h6 := hmax 6 4 (by simp [hxs0_eq]) (by omega)
      (fun u hu _ ↦ by rcases h0mem u hu with rfl | rfl | rfl <;> omega)
    have h10 := hmax 10 8 (by simp [hxs0_eq]) (by omega)
      (fun u hu _ ↦ by rcases h0mem u hu with rfl | rfl | rfl <;> omega)
    rw [gapRadius_def, show xs 1 \ xs 0 = {6, 10} by rw [hxs0_eq, hxs1_eq]; decide,
      Finset.sup_insert, Finset.sup_singleton, h6, h10, hdist_univ, hdist_univ]; decide
  have hrel01 : RelEquivQ Set.univ 2 P Q (xs 0) (xs 1) :=
    (relEquivQ_iff_partEquiv (Set.infinite_univ (α := ℕ)) hQ_mem hQ_eq.ge
      (Finset.kSubsets_mono (minusMin_subset _) hxs0_mem)
      (Finset.kSubsets_mono (minusMin_subset _) hxs1_mem)).mpr
      ⟨Finset.kSubsets Set.univ 2, rfl, Finset.kSubsets_mono (minusMin_subset _) hxs0_mem,
        Finset.kSubsets_mono (minusMin_subset _) hxs1_mem⟩
  exact ⟨P, Q, xs, hP, hQ_mem, hQ_eq.ge, ⟨le_rfl, by omega, fun i ↦ by fin_cases i <;> assumption,
    fun i ↦ by
      fin_cases i
      refine ⟨?_, by simp [hr01], hrel01⟩
      dsimp
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsp0⟩, by simp [hr01]⟩

/-- Downward intersection closure along any `t`-cascade for all `n ≥ 2`. -/
theorem inter_cascade_succ_subset {X : Set ℕ} {n l t : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {xs : Fin (l + 1) → Finset ℕ} (hc : IsTCascade X n P Q l t xs) (i : Fin l) :
    xs 0 ∩ xs i.succ ⊆ xs 0 ∩ xs i.castSucc := fun a ha ↦ by
  rcases Finset.mem_inter.mp ha with ⟨ha0, hais⟩; refine Finset.mem_inter.mpr ⟨ha0, ?_⟩
  by_contra hnot
  have hi_pos : 1 ≤ i.1 := by
    by_contra hi0; exact hnot ((Fin.ext (by dsimp; omega) : i.castSucc = 0) ▸ ha0)
  have hma := minElem_lt_of_mem_minusMin hX ((Finset.mem_kSubsets.mp (hc.2.2.1 0)).1 ha0)
  let b := maxLtPlusMin X (xs i.castSucc) a; have hba : b < a := maxLtPlusMin_lt hma
  have hstep := (hc.2.2.2 i).2.1
  by_cases hi : 2 * i.1 + 1 ≤ t
  · rw [ite_eq_left hi] at hstep
    have hba_le : setDist X b a ≤ n ^ (t - 2 * i.1 - 1) :=
      (setDist_maxLtPlusMin_le_gapRadius hais hnot).trans hstep
    have hsp0 : ((n ^ t : ℕ) : WithTop ℕ) ≤ sparsity X (xs 0) := by
      have h0 := (hc.2.2.2 ⟨0, hc.1⟩).1
      rw [ite_eq_left (by simp : 2 * (⟨0, hc.1⟩ : Fin l).1 ≤ t)] at h0
      simpa using h0
    have hb_not_0 : b ∉ plusMin X (xs 0) := fun hb0 ↦ by
      have := le_setDist_of_le_sparsity hsp0 hb0 (subset_plusMin X (xs 0) ha0) hba.ne
      have := Nat.pow_lt_pow_right (by omega : 1 < n) (by omega : t - 2 * i.1 - 1 < t); omega
    have hb_cast : b ∈ xs i.castSucc :=
      (mem_plusMin.mp (maxLtPlusMin_mem X (xs i.castSucc) a)).elim (fun h ↦ absurd (by
        change maxLtPlusMin X (xs i.castSucc) a ∈ plusMin X (xs 0)
        rw [h]; exact minElem_mem_plusMin X (xs 0)) hb_not_0) id
    have hmb :=
      minElem_lt_of_mem_minusMin hX ((Finset.mem_kSubsets.mp (hc.2.2.1 i.castSucc)).1 hb_cast)
    let c := maxLtPlusMin X (xs 0) b; have hcb : c < b := maxLtPlusMin_lt hmb
    have hcb_le : setDist X c b ≤ gapRadius X (xs 0) (xs i.castSucc) :=
      setDist_maxLtPlusMin_le_gapRadius hb_cast (fun h ↦ hb_not_0 (subset_plusMin X (xs 0) h))
    have hsharp : (n ^ 2 - 1) * gapRadius X (xs 0) (xs i.castSucc) ≤
        n ^ (t + 1) - n ^ (t + 1 - 2 * i.1) := by
      simpa using gapRadius_cascade_sharp_bound hn hX hc i.castSucc
    have hpow_step : (n ^ 2 - 1) * n ^ (t - 2 * i.1 - 1) =
        n ^ (t + 1 - 2 * i.1) - n ^ (t - 2 * i.1 - 1) := by
      rw [show t + 1 - 2 * i.1 = (t - 2 * i.1 - 1) + 2 by omega, pow_add,
        mul_comm (n ^ (t - 2 * i.1 - 1)) (n ^ 2), Nat.mul_sub_right_distrib, one_mul]
    have hbound_ca : (n ^ 2 - 1) * setDist X c a < n ^ (t + 1) := by
      have hmul : (n ^ 2 - 1) * setDist X c a ≤
          (n ^ 2 - 1) * gapRadius X (xs 0) (xs i.castSucc) +
            (n ^ 2 - 1) * n ^ (t - 2 * i.1 - 1) := by
        rw [setDist_add_of_le hcb.le hba.le, Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hcb_le) (Nat.mul_le_mul_left _ hba_le)
      have := Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : t + 1 - 2 * i.1 ≤ t + 1)
      have :=
        Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : t - 2 * i.1 - 1 ≤ t + 1 - 2 * i.1)
      have : 0 < n ^ (t - 2 * i.1 - 1) := Nat.pow_pos (by omega); omega
    have hn_lt : n ^ (t + 1) ≤ (n ^ 2 - 1) * n ^ t := by
      have : n + 1 ≤ n ^ 2 := by nlinarith
      rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    have hca_lt := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound_ca hn_lt)
    have hca_ge : n ^ t ≤ setDist X c a := le_setDist_of_le_sparsity hsp0
      (maxLtPlusMin_mem X (xs 0) b) (subset_plusMin X (xs 0) ha0) (lt_trans hcb hba).ne
    omega
  · rw [ite_eq_right hi] at hstep
    have hb_X : b ∈ X := plusMin_subset_of_subset hX
      ((Finset.mem_kSubsets.mp (hc.2.2.1 i.castSucc)).1.trans (minusMin_subset X))
      (maxLtPlusMin_mem X (xs i.castSucc) a)
    have hpos : 0 < setDist X b a := setDist_pos_of_lt hb_X hba
    have hle0 : setDist X b a ≤ gapRadius X (xs i.castSucc) (xs i.succ) :=
      setDist_maxLtPlusMin_le_gapRadius hais hnot
    omega

/-- Any element lying in both `xs 0` and `xs ⟨l, _⟩` of a `t`-cascade belongs to every `xs k`. -/
theorem mem_cascade_of_mem_last {X : Set ℕ} {n l t : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {xs : Fin (l + 1) → Finset ℕ} (hc : IsTCascade X n P Q l t xs) {a : ℕ}
    (ha0 : a ∈ xs 0) (hal : a ∈ xs ⟨l, Nat.lt_succ_self l⟩) : ∀ k : Fin (l + 1), a ∈ xs k := by
  have hrev : ∀ d ≤ l, a ∈ xs ⟨l - d, by omega⟩ := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hal
    | succ m ih =>
      intro hm; let i : Fin l := ⟨l - (m + 1), by omega⟩
      have his : i.succ = ⟨l - m, by omega⟩ := Fin.ext (by simp [i]; omega)
      exact (Finset.mem_inter.mp (inter_cascade_succ_subset hn hX hc i
        (Finset.mem_inter.mpr ⟨ha0, his ▸ ih (by omega)⟩))).2
  intro ⟨k, hk⟩
  exact (Fin.ext (by simp; omega) : (⟨l - (l - k), by omega⟩ : Fin (l + 1)) = ⟨k, hk⟩) ▸
    hrev (l - k) (by omega)

/-- A `t`-cascade augmented with transition pairs `(p_i, q_i)` covering every distinct pair `(p, q)`
with `Q ⊆ QSet n P p q` in contiguous runs of length at least `n`. -/
def IsFullCascade (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ))
    (l t : ℕ) (xs : Fin (l + 1) → Finset ℕ) (pq : Fin l → Finset ℕ × Finset ℕ) : Prop :=
  IsTCascade X n P Q l t xs ∧
  (∀ i : Fin l, (pq i).1 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧
    (pq i).2 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧ Q ⊆ QSet n P (pq i).1 (pq i).2 ∧
    RelArrowPQ X n (pq i).1 (pq i).2 (xs i.castSucc) (xs i.succ)) ∧
  (∀ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n, ∀ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
    p ≠ q → Q ⊆ QSet n P p q → ∃ i : Fin l, pq i = (p, q) ∨ pq i = (q, p)) ∧
  (∀ j : Fin l, ∃ j₀ j₁ : Fin l,
    j₀ ≤ j ∧ j ≤ j₁ ∧ n - 1 ≤ j₁.1 - j₀.1 ∧ ∀ k : Fin l, j₀ ≤ k → k ≤ j₁ → pq k = pq j₀)
/-- Definitional equality for `IsFullCascade`. -/
lemma isFullCascade_def (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ))) (Q : Set (Finset ℕ))
    (l t : ℕ) (xs : Fin (l + 1) → Finset ℕ) (pq : Fin l → Finset ℕ × Finset ℕ) :
    IsFullCascade X n P Q l t xs pq = (IsTCascade X n P Q l t xs ∧
      (∀ i : Fin l, (pq i).1 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧
        (pq i).2 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧ Q ⊆ QSet n P (pq i).1 (pq i).2 ∧
        RelArrowPQ X n (pq i).1 (pq i).2 (xs i.castSucc) (xs i.succ)) ∧
      (∀ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n, ∀ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
        p ≠ q → Q ⊆ QSet n P p q → ∃ i : Fin l, pq i = (p, q) ∨ pq i = (q, p)) ∧
      (∀ j : Fin l, ∃ j₀ j₁ : Fin l, j₀ ≤ j ∧ j ≤ j₁ ∧ n - 1 ≤ j₁.1 - j₀.1 ∧
        ∀ k : Fin l, j₀ ≤ k → k ≤ j₁ → pq k = pq j₀)) := by rfl
/-- Characterization for `IsFullCascade`. -/
@[simp, grind =]
lemma isFullCascade_iff {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {l t : ℕ} {xs : Fin (l + 1) → Finset ℕ} {pq : Fin l → Finset ℕ × Finset ℕ} :
    IsFullCascade X n P Q l t xs pq ↔ IsTCascade X n P Q l t xs ∧
      (∀ i : Fin l, (pq i).1 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧
        (pq i).2 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧ Q ⊆ QSet n P (pq i).1 (pq i).2 ∧
        RelArrowPQ X n (pq i).1 (pq i).2 (xs i.castSucc) (xs i.succ)) ∧
      (∀ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n, ∀ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
        p ≠ q → Q ⊆ QSet n P p q → ∃ i : Fin l, pq i = (p, q) ∨ pq i = (q, p)) ∧
      (∀ j : Fin l, ∃ j₀ j₁ : Fin l, j₀ ≤ j ∧ j ≤ j₁ ∧ n - 1 ≤ j₁.1 - j₀.1 ∧
        ∀ k : Fin l, j₀ ≤ k → k ≤ j₁ → pq k = pq j₀) := by rfl

private lemma strictMonoOn_orbit_lt {f : ℕ → ℕ} {D : Set ℕ} (hf : StrictMonoOn f D)
    {a : ℕ → ℕ} {m : ℕ} (hs : ∀ r ≤ m, a r ∈ D ∧ f (a r) = a (r + 1)) :
    (a 1 < a 0 → ∀ r ≤ m + 1, a r + r ≤ a 0 ∧ (r ≤ m → a (r + 1) < a r)) ∧
    (a 0 < a 1 → ∀ r ≤ m + 1, a 0 + r ≤ a r ∧ (r ≤ m → a r < a (r + 1))) := by
  refine ⟨fun h0 r ↦ ?_, fun h0 r ↦ ?_⟩ <;> induction r with
  | zero => exact fun _ ↦ ⟨by omega, fun _ ↦ h0⟩
  | succ r ih =>
    intro hr; obtain ⟨_, hlt⟩ := ih (by omega)
    refine ⟨by have := hlt (by omega); omega, fun hr1 ↦ ?_⟩
    have ha := hs r (by omega); have hb := hs (r + 1) hr1
    first
    | exact (hb.2 ▸ ha.2 ▸ hf hb.1 ha.1 (hlt (by omega)))
    | exact (ha.2 ▸ hb.2 ▸ hf ha.1 hb.1 (hlt (by omega)))

/-- Extrusion property for full cascades. -/
theorem mem_fullCascade_last_iff {X : Set ℕ} {n l t : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    {xs : Fin (l + 1) → Finset ℕ} {pq : Fin l → Finset ℕ × Finset ℕ}
    (hfull : IsFullCascade X n P Q l t xs pq) (i : Fin n) :
    finsetNth (xs 0) i.1 ∈ xs ⟨l, Nat.lt_succ_self l⟩ ↔ i ∈ IQ n P Q := by
  classical
  obtain ⟨hc, hpq, hcov, hrep⟩ := hfull
  have hcard : ∀ k : Fin (l + 1), (xs k).card = n := fun k ↦ (Finset.mem_kSubsets.mp (hc.2.2.1 k)).2
  refine ⟨fun hal ↦ ?_, fun hi ↦ ?_⟩
  · by_contra hi_not; rw [mem_IQ] at hi_not; push Not at hi_not
    obtain ⟨p, hp, q, hq, hQ, hi_not_pq⟩ := hi_not
    obtain ⟨m, hm⟩ := hcov p hp q hq (fun heq ↦ hi_not_pq (by rw [mem_I_pq, heq])) hQ
    have hm_not : i ∉ I_pq n (pq m).1 (pq m).2 := hm.elim (fun h ↦ by simpa [h] using hi_not_pq)
      (fun h ↦ by simpa [h, I_pq_comm] using hi_not_pq)
    let S := Finset.univ.filter (fun k : Fin l ↦ i ∉ I_pq n (pq k).1 (pq k).2)
    have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_not⟩⟩
    let j := S.min' hSne
    have hj_not : i ∉ I_pq n (pq j).1 (pq j).2 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hj_min : ∀ k : Fin l, k < j → i ∈ I_pq n (pq k).1 (pq k).2 := fun k hkj ↦ by
      by_contra hk
      exact absurd (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
        (not_le_of_gt hkj)
    have ha_mem := mem_cascade_of_mem_last hn hX hc (finsetNth_mem ((hcard 0).symm ▸ i.2)) hal
    let θ : Fin (l + 1) → ℕ := fun k ↦ ((xs k).filter (· < finsetNth (xs 0) i.1)).card
    have hθ_lt : ∀ k : Fin (l + 1), θ k < n := fun k ↦ hcard k ▸ card_filter_lt_lt_card (ha_mem k)
    have hθ_eq : ∀ k : Fin (l + 1), finsetNth (xs k) (θ k) = finsetNth (xs 0) i.1 :=
      fun k ↦ finsetNth_card_filter_lt (ha_mem k)
    have hprefix : ∀ d (hd : d ≤ j.1),
        finsetNth (xs ⟨d, Nat.lt_succ_of_le (hd.trans j.2.le)⟩) i.1 = finsetNth (xs 0) i.1 :=
      fun d ↦ by induction d with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr; let k : Fin l := ⟨r, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans j.2.le)⟩
        exact ((mem_I_pq_iff_finsetNth_eq (hpq k).1 (hpq k).2.1 (hpq k).2.2.2 i).mp
          (hj_min k (Fin.lt_def.mpr (by dsimp [k]; omega)))).symm.trans (ih (by omega))
    have hθ_j : θ j.castSucc = i.1 :=
      (finsetNth_eq_iff_eq ((hcard _).symm ▸ hθ_lt _) ((hcard _).symm ▸ i.2)).mp
        ((hθ_eq j.castSucc).trans (hprefix j.1 le_rfl).symm)
    obtain ⟨j₀, j₁, hj0j, hjj1, hlen, hconst⟩ := hrep j
    have hj0_eq : j₀ = j := le_antisymm hj0j (by
      by_contra hltj; exact hj_not ((hconst j hj0j hjj1) ▸ hj_min j₀ (lt_of_not_ge hltj)))
    subst hj0_eq; let p' := (pq j).1; let q' := (pq j).2
    have hp' := (hpq j).1; have hq' := (hpq j).2.1
    have hmono := strictMonoOn_phiPQ (q := q') (Finset.mem_kSubsets.mp hp').2
    let θ_at : ℕ → ℕ := fun r ↦ if h : j.1 + r ≤ l then θ ⟨j.1 + r, by omega⟩ else 0
    have hθ_at_eq : ∀ {r} (h : j.1 + r ≤ l), θ_at r = θ ⟨j.1 + r, by omega⟩ :=
      fun h ↦ dite_eq_left h
    have hθ_at_0 : θ_at 0 = i.1 :=
      (hθ_at_eq (by omega)).trans ((congrArg θ (Fin.ext (by simp))).trans hθ_j)
    have hstep_phi : ∀ r ≤ j₁.1 - j.1,
        θ_at r ∈ domPhi n p' q' ∧ phiPQ p' q' (θ_at r) = θ_at (r + 1) := fun r hr ↦ by
      let m' : Fin l := ⟨j.1 + r, by omega⟩
      have hm'_eq :=
        hconst m' (Fin.mk_le_mk.mpr (Nat.le_add_right _ _)) (Fin.mk_le_mk.mpr (by omega))
      have hres := (finsetNth_eq_iff_phiPQ hp' hq'
        (by simpa [p', q', hm'_eq] using (hpq m').2.2.2) (hθ_lt m'.castSucc) (hθ_lt m'.succ)).mp
        ((hθ_eq m'.castSucc).trans (hθ_eq m'.succ).symm)
      have hc1 : θ m'.castSucc = θ_at r :=
        (congrArg θ (Fin.ext (by simp [m']))).trans (hθ_at_eq (by omega)).symm
      have hc2 : θ m'.succ = θ_at (r + 1) :=
        (congrArg θ (Fin.ext (by simp [m']; omega))).trans (hθ_at_eq (by omega)).symm
      rwa [hc1, hc2] at hres
    have hstep0 := hstep_phi 0 (by omega); rw [hθ_at_0] at hstep0
    have horb := strictMonoOn_orbit_lt hmono hstep_phi
    rcases lt_trichotomy (phiPQ p' q' i.1) i.1 with hlt_phi | heq_phi | hgt_phi
    · have := (horb.1 (by simpa [hθ_at_0, ← hstep0.2] using hlt_phi) (j₁.1 - j.1 + 1) le_rfl).1
      have := i.2; omega
    · exact hj_not ((mem_I_pq_iff_phiPQ hp' hq' i).mpr ⟨hstep0.1, heq_phi⟩)
    · have h1 := (horb.2 (by simpa [hθ_at_0, ← hstep0.2] using hgt_phi) (j₁.1 - j.1 + 1) le_rfl).1
      have h2 : θ_at (j₁.1 - j.1 + 1) < n := by rw [hθ_at_eq (by omega)]; exact hθ_lt _
      omega
  · have hstep_eq : ∀ k ≤ l, ∀ hk' : k < l + 1,
        finsetNth (xs ⟨k, hk'⟩) i.1 = finsetNth (xs 0) i.1 := fun k ↦ by induction k with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro hm hk'; let m' : Fin l := ⟨m, hm⟩
        exact ((mem_I_pq_iff_finsetNth_eq (hpq m').1 (hpq m').2.1 (hpq m').2.2.2 i).mp
          (IQ_subset_I_pq (hpq m').1 (hpq m').2.1 (hpq m').2.2.1 hi)).symm.trans
          (ih (Nat.lt_of_succ_le hm).le (by omega))
    rw [← hstep_eq l le_rfl (Nat.lt_succ_self l)]
    exact finsetNth_mem ((hcard ⟨l, Nat.lt_succ_self l⟩).symm ▸ i.2)

/-- Sparsity threshold `mBound n = n ^ (n * C(2n, n) * (C(2n, n) - 1))`. -/
def mBound (n : ℕ) : ℕ := n ^ (n * Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1))
/-- Definitional equality for `mBound`. -/
lemma mBound_def (n : ℕ) :
    mBound n = n ^ (n * Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1)) := by rfl

/-- Existence of a full `(2 * l)`-cascade whose terminal intersection with `xs 0` is
`{(xs 0)_{[i]} | i ∈ IQ n P Q}` (set form). -/
theorem exists_fullCascade_inter_set_eq {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hQ : Q ∈ canonPartition n P)
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) :
    ∃ (l : ℕ) (xs : Fin (l + 1) → Finset ℕ),
      2 * l = n * Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1) ∧
      IsTCascade X n P Q l (2 * l) xs ∧ xs 0 = x ∧
      ((xs 0 ∩ xs ⟨l, Nat.lt_succ_self l⟩ : Finset ℕ) : Set ℕ) =
        (fun i : Fin n ↦ finsetNth (xs 0) i.1) '' IQ n P Q := by
  classical
  let K := (Finset.range (2 * n)).powersetCard n; let E := K.powersetCard 2
  have hK_mem : ∀ {p : Finset ℕ}, p ∈ K ↔ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n := fun {p} ↦ by
    simp [K, Finset.mem_powersetCard, Finset.mem_kSubsets, Finset.subset_iff, Set.subset_def]
  have hE_even : 2 * E.card = Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1) := by
    rw [Finset.card_powersetCard, show K.card = Nat.choose (2 * n) n by
      simp [K, Finset.card_powersetCard, Finset.card_range], Nat.choose_two_right]
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd' (Nat.choose (2 * n) n) with ⟨k, hk | hk⟩
    · exact ⟨k * (Nat.choose (2 * n) n - 1), by rw [hk]; ring⟩
    · exact ⟨Nat.choose (2 * n) n * k, by rw [hk, Nat.add_sub_cancel]; ring⟩
  have hE_pos : 1 ≤ E.card := by
    have := choose_two_n_ge_six hn; have : 5 ≤ Nat.choose (2 * n) n - 1 := by omega
    have : 2 ≤ Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1) := by nlinarith
    omega
  let l := n * E.card; have hl_eq : l = E.card * n := Nat.mul_comm n E.card
  have h2l : 2 * l = n * Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1) := by
    rw [show 2 * l = n * (2 * E.card) by dsimp [l]; ring, hE_even]; ring
  let p₀ := Finset.range n
  have hp₀ : p₀ ∈ Finset.kSubsets (Set.Iio (2 * n)) n := Finset.mem_kSubsets.mpr ⟨fun a ha ↦ by
    simp only [p₀, Finset.coe_range, Set.mem_Iio] at ha ⊢; omega, Finset.card_range n⟩
  obtain ⟨_, S, rfl⟩ := mem_canonPartition_iff.mp hQ
  have hQ_p₀ := (atomPiece_subset n P S).trans (QSet_self hP hp₀).ge
  let eEquiv := E.equivFin.symm
  let pairOf : Fin E.card → Finset ℕ × Finset ℕ := fun k ↦
    have he2 : (eEquiv k).1.card = 2 := (Finset.mem_powersetCard.mp (eEquiv k).2).2
    let p := (Finset.card_eq_two.mp he2).choose
    let q := (Finset.card_eq_two.mp he2).choose_spec.choose
    if atomPiece n P S ⊆ QSet n P p q then (p, q) else (p₀, p₀)
  have hm_div : ∀ m : Fin l, m.1 / n < E.card := fun m ↦ Nat.div_lt_of_lt_mul m.2
  let pq : Fin l → Finset ℕ × Finset ℕ := fun m ↦ pairOf ⟨m.1 / n, hm_div m⟩
  have hpq_ok : ∀ m : Fin l, (pq m).1 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧
      (pq m).2 ∈ Finset.kSubsets (Set.Iio (2 * n)) n ∧
      atomPiece n P S ⊆ QSet n P (pq m).1 (pq m).2 := fun m ↦ by
    dsimp [pq, pairOf]; split_ifs with hsub
    · have he := (eEquiv ⟨m.1 / n, hm_div m⟩).2; have hesub := (Finset.mem_powersetCard.mp he).1
      have hspec :=
        (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2).choose_spec.choose_spec.2
      exact ⟨hK_mem.mp (hesub ((Finset.ext_iff.mp hspec _).mpr (Finset.mem_insert_self _ _))),
        hK_mem.mp (hesub ((Finset.ext_iff.mp hspec _).mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), hsub⟩
    · exact ⟨hp₀, hp₀, hQ_p₀⟩
  obtain ⟨xs, hcas, hxs0, hrel⟩ := exists_cascade_of_seq hn (Nat.mul_pos (by omega) hE_pos) hX pq
    hx (by simpa only [mBound_def, ← h2l, Nat.cast_pow] using hsp) hpq_ok
  have hcov : ∀ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
      ∀ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n, p ≠ q → atomPiece n P S ⊆ QSet n P p q →
      ∃ m : Fin l, pq m = (p, q) ∨ pq m = (q, p) := fun p hp q hq hpq_ne hsub ↦ by
    let e : Finset (Finset ℕ) := {p, q}
    have heE : e ∈ E := Finset.mem_powersetCard.mpr ⟨fun r hr ↦ (Finset.mem_insert.mp hr).elim
      (· ▸ hK_mem.mpr hp) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hK_mem.mpr hq),
      Finset.card_pair hpq_ne⟩
    let k := E.equivFin ⟨e, heE⟩; have hk_eq : eEquiv k = ⟨e, heE⟩ := E.equivFin.symm_apply_apply _
    let m : Fin l := ⟨k.1 * n,
      show k.1 * n < l from hl_eq ▸ Nat.mul_lt_mul_of_pos_right k.2 (by omega)⟩
    refine ⟨m, ?_⟩
    have he2 : (eEquiv k).1.card = 2 := (Finset.mem_powersetCard.mp (eEquiv k).2).2
    let a := (Finset.card_eq_two.mp he2).choose
    let b := (Finset.card_eq_two.mp he2).choose_spec.choose
    have hab_ne := (Finset.card_eq_two.mp he2).choose_spec.choose_spec.1
    have hset : ({a, b} : Finset (Finset ℕ)) = {p, q} := by
      rw [← (Finset.card_eq_two.mp he2).choose_spec.choose_spec.2, hk_eq]
    have hcases : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
      have ha_m : a ∈ ({p, q} : Finset (Finset ℕ)) := hset ▸ Finset.mem_insert_self _ _
      have hb_m : b ∈ ({p, q} : Finset (Finset ℕ)) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp ha_m with ha' | ha' <;>
        rcases Finset.mem_insert.mp hb_m with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab_ne
      · exact Or.inl ⟨ha', Finset.mem_singleton.mp hb'⟩
      · exact Or.inr ⟨Finset.mem_singleton.mp ha', hb'⟩
      · exact absurd ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm) hab_ne
    have hsub_ab : atomPiece n P S ⊆ QSet n P a b := hcases.elim
      (fun ⟨ha', hb'⟩ ↦ ha' ▸ hb' ▸ hsub) (fun ⟨ha', hb'⟩ ↦ ha' ▸ hb' ▸ (QSet_comm n P p q ▸ hsub))
    have hfin : (⟨m.1 / n, hm_div m⟩ : Fin E.card) = k := Fin.ext (Nat.mul_div_left k.1 (by omega))
    have hpqm : pq m = (a, b) := by dsimp [pq]; rw [hfin]; dsimp [pairOf]; simp [a, b, hsub_ab]
    rw [hpqm]; exact hcases.elim (fun ⟨ha', hb'⟩ ↦ Or.inl (by rw [ha', hb']))
      (fun ⟨ha', hb'⟩ ↦ Or.inr (by rw [ha', hb']))
  have hrep : ∀ j : Fin l, ∃ j₀ j₁ : Fin l,
      j₀ ≤ j ∧ j ≤ j₁ ∧ n - 1 ≤ j₁.1 - j₀.1 ∧ ∀ k : Fin l, j₀ ≤ k → k ≤ j₁ → pq k = pq j₀ := by
    intro j; let q0 := j.1 / n
    let j₀ : Fin l := ⟨q0 * n,
      show q0 * n < l from hl_eq ▸ Nat.mul_lt_mul_of_pos_right (hm_div j) (by omega)⟩
    let j₁ : Fin l := ⟨q0 * n + (n - 1), show q0 * n + (n - 1) < l from hl_eq ▸
      (show q0 * n + (n - 1) < (q0 + 1) * n by rw [Nat.add_mul, one_mul]; omega).trans_le
        (Nat.mul_le_mul_right n (hm_div j))⟩
    refine ⟨j₀, j₁, Fin.mk_le_mk.mpr (Nat.div_mul_le_self j.1 n), Fin.mk_le_mk.mpr ?_,
      by simp [j₀, j₁], fun k hk0 hk1 ↦ ?_⟩
    · have := Nat.div_add_mod' j.1 n; have := Nat.mod_lt j.1 (by omega : 0 < n)
      dsimp [q0] at *; omega
    · have h1 : q0 ≤ k.1 / n := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr hk0
      have h2 : k.1 / n < q0 + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr
        (by rw [Nat.add_mul, one_mul]; have : k.1 ≤ q0 * n + (n - 1) := hk1; omega)
      have h3 : k.1 / n = j₀.1 / n := by
        rw [show j₀.1 / n = q0 from Nat.mul_div_left q0 (by omega)]; omega
      dsimp [pq]; congr 1; exact Fin.ext h3
  have hfull : IsFullCascade X n P (atomPiece n P S) l (2 * l) xs pq :=
    ⟨hcas, fun m ↦ ⟨(hpq_ok m).1, (hpq_ok m).2.1, (hpq_ok m).2.2, hrel m⟩, hcov, hrep⟩
  refine ⟨l, xs, h2l, hcas, hxs0, ?_⟩; ext a
  simp only [Finset.mem_coe, Finset.mem_inter, Set.mem_image]
  have hcard0 : (xs 0).card = n := (Finset.mem_kSubsets.mp (hcas.2.2.1 0)).2
  refine ⟨fun ⟨ha0, hal⟩ ↦ ?_, fun ⟨idx, hidx, he⟩ ↦
    ⟨he ▸ finsetNth_mem (idx.2.trans_eq hcard0.symm),
      he ▸ (mem_fullCascade_last_iff hn hX hfull idx).mpr hidx⟩⟩
  let idx : Fin n := ⟨((xs 0).filter (· < a)).card, (card_filter_lt_lt_card ha0).trans_eq hcard0⟩
  exact ⟨idx, (mem_fullCascade_last_iff hn hX hfull idx).mp
    (by simpa [idx, finsetNth_card_filter_lt ha0] using hal), finsetNth_card_filter_lt ha0⟩

/-- Finset-image version of `exists_fullCascade_inter_set_eq`. -/
theorem exists_fullCascade_inter_eq {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hQ : Q ∈ canonPartition n P)
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) :
    ∃ (l : ℕ) (xs : Fin (l + 1) → Finset ℕ),
      2 * l = n * Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1) ∧
      IsTCascade X n P Q l (2 * l) xs ∧ xs 0 = x ∧
      xs 0 ∩ xs ⟨l, Nat.lt_succ_self l⟩ =
        (IQ n P Q).toFinite.toFinset.image (fun i : Fin n ↦ finsetNth (xs 0) i.1) := by
  obtain ⟨l, xs, h2l, hcas, hxs0, hset⟩ := exists_fullCascade_inter_set_eq hn hX hP hQ hx hsp
  refine ⟨l, xs, h2l, hcas, hxs0, ?_⟩; rw [← Finset.coe_inj, hset]; ext a; simp

end Cascades

/-! ### 2. Shift Lemmas -/

section ShiftLemmas

private lemma card_filter_lt_replace {z z₀ z₀' : Finset ℕ} {b : ℕ} (hsub : z₀ ⊆ z)
    (hdisj : Disjoint (z \ z₀) z₀') (hcard : (z₀'.filter (· < b)).card = (z₀.filter (· < b)).card) :
    (((z \ z₀) ∪ z₀').filter (· < b)).card = (z.filter (· < b)).card := by
  have hdj0 : Disjoint (z \ z₀) z₀ := disjoint_sdiff_self_left
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hcard]
  conv_rhs => rw [← Finset.sdiff_union_of_subset hsub, Finset.filter_union,
    Finset.card_union_of_disjoint (hdj0.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma image_finsetNth_subset {p z u : Finset ℕ} {n : ℕ} (hp : (p : Set ℕ) ⊆ Set.Iio (2 * n))
    (hz : z.card = 2 * n) (himg : p.image (finsetNth z) = u) : u ⊆ z := fun _ hb ↦ by
  rw [← himg] at hb; rcases Finset.mem_image.mp hb with ⟨_, hk, rfl⟩
  exact finsetNth_mem (hz ▸ hp hk)

private lemma rank_finsetNth_eq {p z u : Finset ℕ} {n k : ℕ}
    (hp : (p : Set ℕ) ⊆ Set.Iio (2 * n)) (hpc : p.card = n) (hz : z.card = 2 * n)
    (hu : u.card = n) (himg : p.image (finsetNth z) = u) (hk : k < n) :
    (z.filter (· < finsetNth u k)).card = finsetNth p k := by
  have hnth : finsetNth z (finsetNth p k) = finsetNth u k := by
    rw [← himg, finsetNth_image_finsetNth (hz ▸ hp) (hpc ▸ hk)]
  have huk : finsetNth u k ∈ z := image_finsetNth_subset hp hz himg (finsetNth_mem (hu ▸ hk))
  have heq := finsetNth_card_filter_lt huk; conv_rhs at heq => rw [← hnth]
  exact (finsetNth_eq_iff_eq (hz ▸ card_filter_lt_lt_card huk)
    (hz ▸ hp (finsetNth_mem (hpc ▸ hk)))).mp heq

/-- Local shift lemma: shifting `finsetNth x i.1 ∉ y` down into `(a, x_{[i]}]` while keeping
`setDist X a x_new ≥ 2 * n` preserves `RelArrowPQ X n p q · y`. -/
theorem relArrowPQ_shift_local {X : Set ℕ} {n : ℕ} (hX : X.Infinite) {p q x y : Finset ℕ}
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hq : q ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hx : x ∈ Finset.kSubsets (minusMin X) n) (hy : y ∈ Finset.kSubsets (minusMin X) n)
    (hrel : RelArrowPQ X n p q x y) (i : Fin n) (hnotmem : finsetNth x i.1 ∉ y)
    {x_new : ℕ} (hx_new_X : x_new ∈ X)
    (hgt : maxLtPlusMin X (x ∪ y) (finsetNth x i.1) < x_new) (hle : x_new ≤ finsetNth x i.1)
    (hdist : 2 * n ≤ setDist X (maxLtPlusMin X (x ∪ y) (finsetNth x i.1)) x_new) :
    RelArrowPQ X n p q (insert x_new (x.erase (finsetNth x i.1))) y := by
  classical
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [Finset.insert_erase (finsetNth_mem ((Finset.mem_kSubsets.mp hx).2 ▸ i.2))]; exact hrel
  let xi := finsetNth x i.1; let a := maxLtPlusMin X (x ∪ y) xi
  change a < x_new at hgt; change 2 * n ≤ setDist X a x_new at hdist
  obtain ⟨z, hz, hp_img, hq_img⟩ := hrel; rw [Finset.mem_kSubsets] at hp hq hx hy hz
  have hxi_x : xi ∈ x := finsetNth_mem (hx.2 ▸ i.2)
  have hxz := image_finsetNth_subset hp.1 hz.2 hp_img
  have hyz := image_finsetNth_subset hq.1 hz.2 hq_img
  have ha_lt : a < xi := maxLtPlusMin_lt (minElem_lt_of_mem_minusMin hX (hx.1 hxi_x))
  have ha_X : a ∈ X := plusMin_subset_of_subset hX (by
    rw [Finset.coe_union, Set.union_subset_iff]
    exact ⟨hx.1.trans (minusMin_subset X), hy.1.trans (minusMin_subset X)⟩)
    (maxLtPlusMin_mem X _ xi)
  let m := (X ∩ Set.Iio a).ncard; let r := (X ∩ Set.Iio x_new).ncard
  have hm_eq := setNth_ncard_inter_Iio hX ha_X; have hr_eq := setNth_ncard_inter_Iio hX hx_new_X
  have hmr_dist : m + 2 * n ≤ r := by
    rw [← hm_eq, ← hr_eq, setDist_setNth hX] at hdist
    have := (setNth_lt_iff_lt hX (i := m) (j := r)).mp (by rw [hm_eq, hr_eq]; exact hgt); omega
  let z₀ := z.filter (fun u ↦ a ≤ u ∧ u ≤ xi)
  have hxi_z₀ : xi ∈ z₀ := Finset.mem_filter.mpr ⟨hxz hxi_x, ha_lt.le, le_rfl⟩
  have hz₀_le : z₀.card ≤ 2 * n := hz.2 ▸ Finset.card_le_card (Finset.filter_subset _ z)
  let base := if a ∈ z then m else m + 1
  let seg := (Finset.range (z₀.card - 1)).image (fun t ↦ setNth X (base + t))
  let z₀' := insert x_new seg
  have hseg_lt : ∀ u ∈ seg, u < x_new := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩; rw [Finset.mem_range] at ht
    rw [← hr_eq, setNth_lt_iff_lt hX]; dsimp [base]; split_ifs with haz
    · have : 2 ≤ z₀.card := Finset.one_lt_card.mpr
        ⟨a, Finset.mem_filter.mpr ⟨haz, le_rfl, ha_lt.le⟩, xi, hxi_z₀, ha_lt.ne⟩; omega
    · omega
  have hseg_card : seg.card = z₀.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ ht ↦ by have := setNth_inj hX ht; omega),
      Finset.card_range]
  have hz₀'_card : z₀'.card = z₀.card := by
    have : 1 ≤ z₀.card := Finset.card_pos.mpr ⟨xi, hxi_z₀⟩
    rw [Finset.card_insert_of_notMem (fun h ↦ (lt_irrefl x_new) (hseg_lt x_new h)), hseg_card]
    omega
  have hz₀'_range : ∀ u ∈ z₀', a ≤ u ∧ u ≤ x_new := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hs
    · exact ⟨hgt.le, le_rfl⟩
    · rcases Finset.mem_image.mp hs with ⟨t, _, rfl⟩; refine ⟨?_, (hseg_lt _ hs).le⟩
      rw [← hm_eq, setNth_le_iff_le hX]; dsimp [base]; split_ifs <;> omega
  have hdisj : Disjoint (z \ z₀) z₀' := Finset.disjoint_left.mpr fun u hu hu' ↦
    let ⟨huz, huz₀⟩ := Finset.mem_sdiff.mp hu; let ⟨hau, hux⟩ := hz₀'_range u hu'
    huz₀ (Finset.mem_filter.mpr ⟨huz, hau, hux.trans hle⟩)
  let z' := (z \ z₀) ∪ z₀'
  have hz'_sub : (z' : Set ℕ) ⊆ X := fun u hu ↦ (Finset.mem_union.mp (Finset.mem_coe.mp hu)).elim
    (fun h ↦ hz.1 (Finset.mem_sdiff.mp h).1) (fun h ↦ (Finset.mem_insert.mp h).elim (· ▸ hx_new_X)
      fun h2 ↦ let ⟨_, _, ht⟩ := Finset.mem_image.mp h2; ht ▸ setNth_mem hX _)
  have hz'_card : z'.card = 2 * n := by
    have hc := Finset.card_sdiff_add_card_inter z z₀
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ z)] at hc
    rw [Finset.card_union_of_disjoint hdisj, hz₀'_card, hc, hz.2]
  have hrank_eq : ∀ b ∈ (x ∪ y) \ {xi}, (z'.filter (· < b)).card = (z.filter (· < b)).card :=
    fun b hb ↦ by
    rcases Finset.mem_sdiff.mp hb with ⟨hbxy, hb_ne⟩
    refine card_filter_lt_replace (Finset.filter_subset _ z) hdisj ?_
    rcases lt_or_gt_of_ne (fun h ↦ hb_ne (Finset.mem_singleton.mpr h)) with hlt_b | hgt_b
    · have := le_maxLtPlusMin (subset_plusMin X (x ∪ y) hbxy) hlt_b
      rw [Finset.filter_eq_empty_iff.mpr (fun u hu ↦ by have := (hz₀'_range u hu).1; omega),
        Finset.filter_eq_empty_iff.mpr (fun u hu ↦ by have := (Finset.mem_filter.mp hu).2.1; omega)]
    · rw [Finset.filter_eq_self.mpr (fun u hu ↦ by have := (hz₀'_range u hu).2; omega),
        Finset.filter_eq_self.mpr (fun u hu ↦ by have := (Finset.mem_filter.mp hu).2.2; omega),
        hz₀'_card]
  have hrank_xnew : (z'.filter (· < x_new)).card = (z.filter (· < xi)).card := by
    have hdiff : (z \ z₀).filter (· < x_new) = (z \ z₀).filter (· < xi) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_sdiff, z₀]
      exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'.trans hlt⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩,
        (show u < a from by by_contra hua'; exact h2 ⟨h1, not_lt.mp hua', h3.le⟩).trans hgt⟩⟩
    have hz₀_lt : z₀.filter (· < xi) = z₀.erase xi := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase, z₀]
      exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h3.ne, h1, h2, h3.le⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h2, h3, h4⟩,
        lt_of_le_of_ne h4 h1⟩⟩
    have hz₀'_lt : z₀'.filter (· < x_new) = seg := by
      ext u; simp only [Finset.mem_filter, z₀', Finset.mem_insert]
      exact ⟨fun ⟨h, h'⟩ ↦ h.elim (fun h1 ↦ absurd (h1 ▸ h') (lt_irrefl _)) id,
        fun h ↦ ⟨Or.inr h, hseg_lt u h⟩⟩
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hdiff, hz₀'_lt, hseg_card]
    conv_rhs => rw [← Finset.sdiff_union_of_subset
      (Finset.filter_subset (fun u ↦ a ≤ u ∧ u ≤ xi) z), Finset.filter_union,
      Finset.card_union_of_disjoint ((disjoint_sdiff_self_left : Disjoint (z \ z₀) z₀).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hz₀_lt,
      Finset.card_erase_of_mem hxi_z₀]
  have hmem_z' : ∀ b ∈ (x ∪ y) \ {xi}, b ∈ z' := fun b hb ↦ by
    rcases Finset.mem_sdiff.mp hb with ⟨hbxy, hb_ne⟩
    have hbz : b ∈ z := (Finset.mem_union.mp hbxy).elim (fun h ↦ hxz h) (fun h ↦ hyz h)
    by_cases haz : a = b
    · subst haz; by_cases haz0 : a ∈ z₀
      · have : 2 ≤ z₀.card := Finset.one_lt_card.mpr ⟨a, haz0, xi, hxi_z₀, ha_lt.ne⟩
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨0, Finset.mem_range.mpr (by omega),
            by have haz' := (Finset.filter_subset _ z) haz0; simpa [base, haz'] using hm_eq⟩))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbz, haz0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbz, fun hmem ↦ by
        obtain ⟨_, hbxi⟩ := (Finset.mem_filter.mp hmem).2
        have := le_maxLtPlusMin (subset_plusMin X (x ∪ y) hbxy)
          (lt_of_le_of_ne hbxi (fun h ↦ hb_ne (Finset.mem_singleton.mpr h))); omega⟩)
  have hstep_i : ∀ k < n, finsetNth z' (finsetNth p k) =
      if k = i.1 then x_new else finsetNth x k := fun k hk ↦ by
    have hcard_eq := rank_finsetNth_eq hp.1 hp.2 hz.2 hx.2 hp_img hk
    split_ifs with hki
    · subst hki; rw [← hcard_eq, ← hrank_xnew,
        finsetNth_card_filter_lt (Finset.mem_union_right _ (Finset.mem_insert_self _ _))]
    · have hms : finsetNth x k ∈ (x ∪ y) \ {xi} := Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ (finsetNth_mem (hx.2 ▸ hk)), Finset.notMem_singleton.mpr
          (fun heq ↦ hki ((finsetNth_eq_iff_eq (hx.2 ▸ hk) (hx.2 ▸ i.2)).mp heq))⟩
      rw [← hcard_eq, ← hrank_eq _ hms, finsetNth_card_filter_lt (hmem_z' _ hms)]
  have hp_img' : p.image (finsetNth z') = insert x_new (x.erase xi) := by
    rw [← image_finsetNth_range p, Finset.image_image, hp.2]; ext b
    simp only [Finset.mem_image, Finset.mem_range, Function.comp_apply, Finset.mem_insert,
      Finset.mem_erase]; refine ⟨fun ⟨k, hk, he⟩ ↦ ?_, ?_⟩
    · rw [← he, hstep_i k hk]; split_ifs with hki; · exact Or.inl rfl
      exact Or.inr ⟨fun heq ↦ hki ((finsetNth_eq_iff_eq (hx.2 ▸ hk) (hx.2 ▸ i.2)).mp heq),
        finsetNth_mem (hx.2 ▸ hk)⟩
    · rintro (rfl | ⟨hne, hbx⟩); · exact ⟨i.1, i.2, by simp [hstep_i i.1 i.2]⟩
      have hk_lt : (x.filter (· < b)).card < n := hx.2 ▸ card_filter_lt_lt_card hbx
      have hkne : (x.filter (· < b)).card ≠ i.1 :=
        fun heq ↦ hne (by rw [← finsetNth_card_filter_lt hbx]; exact congrArg (finsetNth x) heq)
      exact ⟨_, hk_lt, by simp [hstep_i _ hk_lt, hkne, finsetNth_card_filter_lt hbx]⟩
  have hstep_k : ∀ k < n, finsetNth z' (finsetNth q k) = finsetNth y k := fun k hk ↦ by
    have hyk := finsetNth_mem (hy.2 ▸ hk)
    have hms : finsetNth y k ∈ (x ∪ y) \ {xi} := Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ hyk, Finset.notMem_singleton.mpr (fun heq ↦
        hnotmem (show finsetNth x i.1 ∈ y from by change xi ∈ y; rw [← heq]; exact hyk))⟩
    rw [← rank_finsetNth_eq hq.1 hq.2 hz.2 hy.2 hq_img hk, ← hrank_eq _ hms,
      finsetNth_card_filter_lt (hmem_z' _ hms)]
  exact ⟨z', Finset.mem_kSubsets.mpr ⟨hz'_sub, hz'_card⟩, hp_img',
    img_eq_of_finsetNth_eq hq.2 hy.2 hstep_k⟩

/-- Equivalence consequence of the local shift lemma. -/
theorem relEquivQ_shift_local {X : Set ℕ} {n : ℕ} (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hQ : Q ∈ canonPartition n P)
    (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {p q x y : Finset ℕ}
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n) (hq : q ∈ Finset.kSubsets (Set.Iio (2 * n)) n)
    (hQpq : Q ⊆ QSet n P p q) (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hy : y ∈ Finset.kSubsets (minusMin X) n) (hrel : RelArrowPQ X n p q x y) (i : Fin n)
    (hnotmem : finsetNth x i.1 ∉ y) {x_new : ℕ} (hx_new_X : x_new ∈ X)
    (hgt : maxLtPlusMin X (x ∪ y) (finsetNth x i.1) < x_new) (hle : x_new ≤ finsetNth x i.1)
    (hdist : 2 * n ≤ setDist X (maxLtPlusMin X (x ∪ y) (finsetNth x i.1)) x_new) :
    RelEquivQ X n P Q (insert x_new (x.erase (finsetNth x i.1))) x :=
  relEquivQ_trans hP hX hQ hXQ ⟨p, hp, q, hq, hQpq,
    relArrowPQ_shift_local hX hp hq hx hy hrel i hnotmem hx_new_X hgt hle hdist⟩
    (relEquivQ_symm ⟨p, hp, q, hq, hQpq, hrel⟩)

/-- Global shift lemma: for `n ≥ 2`, shifting an unfixed coordinate `i ∉ IQ n P Q` down inside its
gap interval while keeping sparsity `≥ mBound n` preserves `RelEquivQ`. -/
theorem relEquivQ_shift {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hQ : Q ∈ canonPartition n P)
    (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {x y : Finset ℕ}
    (hx : x ∈ Finset.kSubsets (minusMin X) n) (i : Fin n) (hi : i ∉ IQ n P Q)
    {a : ℕ} (haX : a ∈ X) (hy_eq : y = insert a (x.erase (finsetNth x i.1)))
    (hspx : (mBound n : WithTop ℕ) ≤ sparsity X x) (hspy : (mBound n : WithTop ℕ) ≤ sparsity X y)
    (hbetw : (if i.1 = 0 then minElem X < a else finsetNth x (i.1 - 1) < a) ∧
      a ≤ finsetNth x i.1) : RelEquivQ X n P Q x y := by
  classical
  subst hy_eq
  obtain ⟨l, xs, h2l, hcas, hxs0, hinter⟩ := exists_fullCascade_inter_set_eq hn hX hP hQ hx hspx
  let xl := xs ⟨l, Nat.lt_succ_self l⟩; have hxl_mem := hcas.2.2.1 ⟨l, Nat.lt_succ_self l⟩
  have hx_card : x.card = n := (Finset.mem_kSubsets.mp hx).2
  have hxi_not_xl : finsetNth x i.1 ∉ xl := fun hm ↦ by
    have hin : finsetNth (xs 0) i.1 ∈ ((xs 0 ∩ xl : Finset ℕ) : Set ℕ) := Finset.mem_coe.mpr
      (Finset.mem_inter.mpr ⟨finsetNth_mem (i.2.trans_eq
        (Finset.mem_kSubsets.mp (hcas.2.2.1 0)).2.symm), by rwa [hxs0]⟩)
    rw [hinter, Set.mem_image] at hin; rcases hin with ⟨j, hj, hj_eq⟩
    exact hi ((Fin.ext ((finsetNth_eq_iff_eq (j.2.trans_eq hx_card.symm)
      (i.2.trans_eq hx_card.symm)).mp (by simpa [hxs0] using hj_eq))) ▸ hj)
  have hrel_chain : ∀ k (hk : k ≤ l), RelEquivQ X n P Q (xs 0) (xs ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k; induction k with
    | zero =>
      intro _; rw [Fin.mk_zero, hxs0]
      exact relEquivQ_refl hP hX hQ hXQ (Finset.kSubsets_mono (minusMin_subset X) hx)
    | succ m ih =>
      intro hm; exact relEquivQ_trans hP hX hQ hXQ (ih (Nat.le_of_succ_le hm))
        (hcas.2.2.2 ⟨m, hm⟩).2.2
  obtain ⟨p, hp, q, hq, hQpq, harrow⟩ := hxs0 ▸ hrel_chain l le_rfl
  let xi := finsetNth x i.1; let u := maxLtPlusMin X (x ∪ xl) xi; let b := maxLtPlusMin X x xi
  have hmin_lt_xi := minElem_lt_of_mem_minusMin hX
    ((Finset.mem_kSubsets.mp hx).1 (finsetNth_mem (i.2.trans_eq hx_card.symm)))
  have hb_eq : b = if i.1 = 0 then minElem X else finsetNth x (i.1 - 1) := by
    rw [maxLtPlusMin_eq_iff hmin_lt_xi]; split_ifs with hi0
    · refine ⟨minElem_mem_plusMin X x, hmin_lt_xi, fun w hw hwx ↦ (mem_plusMin.mp hw).elim
        (· ▸ le_rfl) (fun hwx' ↦ ?_)⟩
      have := (finsetNth_zero_eq_min' ⟨w, hwx'⟩).symm ▸ Finset.min'_le x w hwx'
      change w < finsetNth x i.1 at hwx; rw [hi0] at hwx; omega
    · have him1 : i.1 - 1 < n := by omega
      have hmem1 := finsetNth_mem (him1.trans_eq hx_card.symm)
      refine ⟨subset_plusMin X x hmem1, finsetNth_strictMono x (him1.trans_eq hx_card.symm)
        (i.2.trans_eq hx_card.symm) (by omega), fun w hw hwx ↦ (mem_plusMin.mp hw).elim
          (· ▸ (minElem_lt_of_mem_minusMin hX ((Finset.mem_kSubsets.mp hx).1 hmem1)).le)
          (fun hwx' ↦ ?_)⟩
      have hidx : (x.filter (· < w)).card < n := (card_filter_lt_lt_card hwx').trans_eq hx_card
      have := (finsetNth_lt_iff_lt (hidx.trans_eq hx_card.symm) (i.2.trans_eq hx_card.symm)).mp
        ((finsetNth_card_filter_lt hwx').symm ▸ hwx)
      rw [← finsetNth_card_filter_lt hwx', finsetNth_le_iff_le
        (hidx.trans_eq hx_card.symm) (him1.trans_eq hx_card.symm)]; omega
  have hba_lt : b < a := by rw [hb_eq]; split_ifs with hi0 <;> simpa [hi0] using hbetw.1
  have hbu_le : b ≤ u := le_maxLtPlusMin
    (plusMin_mono Finset.subset_union_left (maxLtPlusMin_mem X x xi)) (maxLtPlusMin_lt hmin_lt_xi)
  have hu_lt_xi : u < xi := maxLtPlusMin_lt hmin_lt_xi
  have hb_in_y : b ∈ plusMin X (insert a (x.erase xi)) := by
    rw [hb_eq]; split_ifs with hi0; · exact minElem_mem_plusMin X _
    have him1 : i.1 - 1 < n := by omega
    exact subset_plusMin X _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨(finsetNth_strictMono x (him1.trans_eq hx_card.symm) (i.2.trans_eq hx_card.symm)
        (by omega)).ne, finsetNth_mem (him1.trans_eq hx_card.symm)⟩))
  have hdist_bu_le : setDist X b u ≤ gapRadius X x xl := by
    by_cases hux : u ∈ plusMin X x
    · rw [le_antisymm hbu_le (le_maxLtPlusMin hux hu_lt_xi), setDist_self]; exact Nat.zero_le _
    · have hbu_lt : b < u := lt_of_le_of_ne hbu_le (fun h ↦ hux (h ▸ maxLtPlusMin_mem X x xi))
      have hu_mem := maxLtPlusMin_mem X (x ∪ xl) xi; rw [plusMin_union, Finset.mem_union] at hu_mem
      have hu_xl : u ∈ xl := hu_mem.elim (fun h ↦ absurd h hux) (fun h ↦ (mem_plusMin.mp h).elim
        (fun h' ↦ absurd (by
          change maxLtPlusMin X (x ∪ xl) xi ∈ plusMin X x
          rw [h']; exact minElem_mem_plusMin X x) hux) id)
      have hmax_u : maxLtPlusMin X x u = b :=
        (maxLtPlusMin_eq_iff (lt_of_le_of_lt (le_maxLtPlusMin (minElem_mem_plusMin X x)
          hmin_lt_xi) hbu_lt)).mpr ⟨maxLtPlusMin_mem X x xi, hbu_lt,
          fun _ hw hwu ↦ le_maxLtPlusMin hw (hwu.trans hu_lt_xi)⟩
      exact hmax_u ▸ setDist_maxLtPlusMin_le_gapRadius hu_xl (fun h ↦ hux (subset_plusMin X x h))
  have hdist_add : setDist X b u + 2 * n ≤ mBound n := by
    have hsharp : (n ^ 2 - 1) * gapRadius X x xl < n ^ (2 * l + 1) := by
      simpa [hxs0, xl] using
        gapRadius_cascade_bound hn hX hcas ⟨l, by omega⟩
    have hm_ge_n4 : n ^ 4 ≤ mBound n := by
      have := choose_two_n_ge_six hn; have : 5 ≤ Nat.choose (2 * n) n - 1 := by omega
      have : 12 ≤ Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1) := by nlinarith
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h1 : (n ^ 2 - 1) * setDist X b u < n * mBound n :=
      (Nat.mul_le_mul_left _ hdist_bu_le).trans_lt
        (hsharp.trans_eq (by rw [pow_succ', mBound_def, h2l]))
    have h2 : (n ^ 2 - 1) * (2 * n) ≤ (n ^ 2 - n - 1) * mBound n := by
      have hn2 : 2 * n ≤ n ^ 2 := by nlinarith
      have hle2 : n ^ 2 * (2 * n) ≤ n ^ 4 := by
        rw [mul_comm (n ^ 2) (2 * n)]; exact (Nat.mul_le_mul_right _ hn2).trans_eq (by ring)
      have : n + 2 ≤ n ^ 2 := by nlinarith
      exact ((Nat.mul_le_mul_right _ (Nat.sub_le (n ^ 2) 1)).trans hle2).trans
        (hm_ge_n4.trans ((one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (by omega))))
    have h3 : (n ^ 2 - 1) * (setDist X b u + 2 * n) < (n ^ 2 - 1) * mBound n := by
      have : n + 1 ≤ n ^ 2 := by nlinarith
      have : (n ^ 2 - n - 1) * mBound n + n * mBound n = (n ^ 2 - 1) * mBound n := by
        rw [← Nat.add_mul, show n ^ 2 - n - 1 + n = n ^ 2 - 1 by omega]
      rw [Nat.mul_add]; omega
    exact (Nat.lt_of_mul_lt_mul_left h3).le
  have hdist_lt_ba := hdist_add.trans (le_setDist_of_le_sparsity hspy hb_in_y
    (subset_plusMin X _ (Finset.mem_insert_self _ _)) hba_lt.ne)
  have hua_lt : u < a := by
    by_contra hua; have := setDist_le_of_le_of_le (X := X) le_rfl hba_lt.le (not_lt.mp hua); omega
  have hua_dist : 2 * n ≤ setDist X u a := by
    rw [setDist_add_of_le hbu_le hua_lt.le] at hdist_lt_ba; omega
  exact relEquivQ_symm (relEquivQ_shift_local hX hP hQ hXQ hp hq hQpq hx hxl_mem harrow i
    hxi_not_xl haX hua_lt hbetw.2 hua_dist)

end ShiftLemmas

end Papers.arxiv_2203_10293
