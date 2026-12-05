module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Walker, "Integer Sets of Large
   Harmonic Sum Which Avoid Long Arithmetic Progressions", arXiv:2203.06045v2,
   https://arxiv.org/abs/2203.06045v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06045.ModularAP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Harmonic Sums of Shifted Kempner Sets and Approximation Theorems

Formalizes Section 2 of Alexander Walker, *Integer Sets of Large Harmonic Sum Which Avoid Long
Arithmetic Progressions* (`arXiv:2203.06045v2`), together with convergence of Kempner harmonic
series:

* **Kempner series convergence**: For $b \ge 2$ and $S \subsetneq [0, b - 1]$, the harmonic
  series of $\mathcal{K}(S, b) + 1$ converges (`summable_harmonic_shiftOne_kempnerSet`).
* **Theorem 2.1 (`thm:kempner_approximation`)**: For any $k \ge 2$, any `k`-free set $S$ of
  positive integers with a convergent harmonic series, and any $\varepsilon > 0$, there exists a
  `k`-free Kempner set $\mathcal{K}$ such that $\mathcal{H}(\mathcal{K} + 1) > \mathcal{H}(S) -
  \varepsilon$ (`exists_kempnerSet_harmonicSum_gt`).
* **Lemma 2.2 (`shift_harmonic`)**: For any set $S$ of positive integers with a convergent
  harmonic series and any $n \in \mathbb{N}$,
  $\sum_{s \in S} \frac{1}{s + n} = \sum_{s \in S} \frac{1}{s} +
  \sum_{s \notin S,\, s > 0} \frac{n}{s(s + n)} - H_n$ (`harmonicSum_shiftSet_eq`).

## Main declarations

* `summable_harmonic_shiftOne_kempnerSet`: convergence of $\mathcal{H}(\mathcal{K}(S, b) + 1)$
  for $S \subsetneq [0, b - 1]$.
* `exists_kempnerSet_harmonicSum_gt`: Theorem 2.1 (`thm:kempner_approximation`).
* `harmonic_eq_tsum_one_div_mul_add`, `harmonicSum_shiftSet_eq`: Lemma 2.2 (`shift_harmonic`).

## Source correspondence

Compiled `arXiv:2203.06045v2` manuscript `kfree_harmonic_sums_2025.tex`:
* Section 2, Theorem 2.1 (`\label{thm:kempner_approximation}`):
  `exists_kempnerSet_harmonicSum_gt`.
* Section 2, Lemma 2.2 (`\label{shift_harmonic}`):
  `harmonic_eq_tsum_one_div_mul_add`, `harmonicSum_shiftSet_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06045

open Finset Filter Set
open scoped BigOperators Topology

section KempnerConvergence

private lemma indicator_nonneg_of_nonneg {α : Type*} (s : Set α) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (x : α) : 0 ≤ s.indicator f x := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]; exact hf x hx
  · rw [Set.indicator_of_notMem hx]

/-- Finset of natural numbers constructed from `0` by `L` base-`b` digit-append steps from `D`. -/
private noncomputable def kempnerExactWords (D : Finset ℕ) (b : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | L + 1 =>
    by
      classical
      exact ((kempnerExactWords D b L) ×ˢ D).image fun p ↦ b * p.1 + p.2

private lemma card_kempnerExactWords_le (D : Finset ℕ) (b : ℕ) :
    ∀ L : ℕ, (kempnerExactWords D b L).card ≤ D.card ^ L
  | 0 => by simp [kempnerExactWords]
  | L + 1 => by
    classical
    dsimp only [kempnerExactWords]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul_right _ (card_kempnerExactWords_le D b L)

private lemma mem_kempnerExactWords_digits_length {D : Finset ℕ} {b : ℕ} (hb : 1 < b) :
    ∀ n : ℕ, n ∈ kempnerSet (D : Set ℕ) b →
      n ∈ kempnerExactWords D b (Nat.digits b n).length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hmem
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [kempnerExactWords]
    · have hdig : Nat.digits b n = (n % b) :: Nat.digits b (n / b) :=
        Nat.digits_eq_cons_digits_div hb hn0
      have hlen : (Nat.digits b n).length = (Nat.digits b (n / b)).length + 1 := by
        rw [hdig, List.length_cons]
      have hmodD : n % b ∈ D := by
        have h1 : n % b ∈ (D : Set ℕ) := hmem (n % b) (by rw [hdig]; exact List.mem_cons_self)
        exact Finset.mem_coe.mp h1
      have hdiv_mem : n / b ∈ kempnerSet (D : Set ℕ) b := fun d hd ↦
        hmem d (by rw [hdig]; exact List.mem_cons_of_mem _ hd)
      have hdiv_lt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hb
      have hrec := ih (n / b) hdiv_lt hdiv_mem
      rw [hlen]
      classical
      dsimp only [kempnerExactWords]
      refine Finset.mem_image.mpr ⟨(n / b, n % b), Finset.mem_product.mpr ⟨hrec, hmodD⟩, ?_⟩
      exact Nat.div_add_mod n b

private lemma digits_length_le_of_lt_pow {b n M : ℕ} (hb : 1 < b) (hn : n < b ^ M) :
    (Nat.digits b n).length ≤ M := by
  induction M generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp
  | succ M ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hdig : Nat.digits b n = (n % b) :: Nat.digits b (n / b) :=
        Nat.digits_eq_cons_digits_div hb hn0
      rw [hdig, List.length_cons, Nat.add_le_add_iff_right]
      refine ih ?_
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hn

private lemma summable_nat_add_two_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun l : ℕ ↦ ((l + 2 : ℕ) : ℝ) * q ^ l := by
  rcases eq_or_ne q 0 with rfl | hq_ne
  · refine summable_of_ne_finset_zero (s := {0}) fun l hl ↦ ?_
    have hl0 : l ≠ 0 := by simpa using hl
    simp [hl0]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_ne)
    let r : ℝ := (1 + q) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt_one : r < 1 := by dsimp [r]; linarith
    have hq_sub_pos : 0 < 1 - q := sub_pos.mpr hq1
    let N₀ : ℕ := Nat.ceil (3 / (1 - q)) + 1
    refine summable_of_ratio_norm_eventually_le (r := r) hr_lt_one ?_
    filter_upwards [eventually_ge_atTop N₀] with l hl
    have hpos_l : (0 : ℝ) < ((l + 2 : ℕ) : ℝ) * q ^ l := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos_l.le, pow_succ]
    have hratio : ((l + 1 + 2 : ℕ) : ℝ) / ((l + 2 : ℕ) : ℝ) ≤ (1 + q) / (2 * q) := by
      have hl_ge : 3 / (1 - q) ≤ (l : ℝ) := by
        have h1 : 3 / (1 - q) ≤ (Nat.ceil (3 / (1 - q)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (3 / (1 - q)) : ℝ) ≤ (l : ℝ) := by
          exact_mod_cast (by dsimp [N₀] at hl; omega : Nat.ceil (3 / (1 - q)) ≤ l)
        linarith
      have hmul_l : 3 ≤ (1 - q) * (l : ℝ) := by
        have h := (div_le_iff₀ hq_sub_pos).mp hl_ge
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    calc
      ((l + 1 + 2 : ℕ) : ℝ) * (q ^ l * q) =
          (((l + 1 + 2 : ℕ) : ℝ) / ((l + 2 : ℕ) : ℝ)) * (((l + 2 : ℕ) : ℝ) * q ^ l) * q := by
        field_simp
      _ ≤ ((1 + q) / (2 * q)) * (((l + 2 : ℕ) : ℝ) * q ^ l) * q := by gcongr
      _ = r * (((l + 2 : ℕ) : ℝ) * q ^ l) := by
        dsimp only [r]
        field_simp

/-- **Convergence of Kempner harmonic series**: for `2 ≤ b` and `S ⊂ Set.Iio b`, the harmonic
series of `shiftSet 1 (kempnerSet S b)` is summable. -/
theorem summable_harmonic_shiftOne_kempnerSet {b : ℕ} (hb : 2 ≤ b) {S : Set ℕ}
    (hS : S ⊂ Set.Iio b) :
    Summable fun n : ℕ ↦
      (shiftSet 1 (kempnerSet S b) ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n := by
  classical
  let D : Finset ℕ := (Finset.range b).filter (· ∈ S)
  have hSD : ∀ d, d ∈ S ↔ d ∈ D := fun d ↦ by
    simp only [D, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hd ↦ ⟨hS.1 hd, hd⟩, fun h ↦ h.2⟩
  have hD_card_lt : D.card < b := by
    have hsub : D ⊆ Finset.range b := Finset.filter_subset _ _
    refine lt_of_le_of_ne ((Finset.card_le_card hsub).trans (by simp)) fun heq ↦ ?_
    have hDrange : D = Finset.range b :=
      Finset.eq_of_subset_of_card_le hsub (by simp [heq])
    apply hS.2
    intro x hx
    have hx_range : x ∈ Finset.range b := Finset.mem_range.mpr hx
    rw [← hDrange] at hx_range
    exact (hSD x).mpr hx_range
  let f : ℕ → ℝ := fun n ↦
    (shiftSet 1 (kempnerSet S b) ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦
    indicator_nonneg_of_nonneg _ (fun m _ ↦ by positivity) n
  by_cases hD0 : D = ∅
  · refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
    have hn1 : n ≠ 1 := by simpa using hn
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    obtain ⟨⟨k, hkS, hkn⟩, _⟩ := hmem
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hlast := Nat.getLast_digit_ne_zero b hk_ne
      have hlast_mem := hkS _ (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hk_ne))
      have hlast_D := (hSD _).mp hlast_mem
      simp [hD0] at hlast_D
    dsimp only at hkn
    exact hn1 (by omega)
  have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD0)
  let q : ℝ := (D.card : ℝ) / (b : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one (by positivity)]
    exact_mod_cast hD_card_lt
  let C : ℝ := (D.card : ℝ) * ∑' l : ℕ, ((l + 2 : ℕ) : ℝ) * q ^ l
  refine @summable_of_sum_range_le _ C hf_nonneg fun N ↦ ?_
  have hN_le_pow : N ≤ b ^ N := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left hb N)
  have hsub_range :
      ∑ n ∈ Finset.range N, f n ≤
        ∑ l ∈ Finset.range (N + 1),
          ∑ m ∈ (Finset.Ico (b ^ l) (b ^ (l + 1))).filter
            (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b), (1 : ℝ) / (m : ℝ) := by
    let P : Finset ℕ := (Finset.range (N + 1)).biUnion fun l ↦
      (Finset.Ico (b ^ l) (b ^ (l + 1))).filter (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b)
    have hle_P : ∑ n ∈ Finset.range N, f n ≤ ∑ m ∈ P, (1 : ℝ) / (m : ℝ) := by
      calc
        ∑ n ∈ Finset.range N, f n
          ≤ ∑ n ∈ (Finset.range N).filter (fun n ↦ n ∈ shiftSet 1 (kempnerSet S b) ∩ Set.Ioi 0),
              (1 : ℝ) / (n : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun n _ ↦ ?_
            by_cases hn : n ∈ shiftSet 1 (kempnerSet S b) ∩ Set.Ioi 0
            · simp [f, hn]
            · simp [f, hn]
        _ ≤ ∑ m ∈ P, (1 : ℝ) / (m : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
            rw [Finset.mem_filter, Finset.mem_range] at hm
            obtain ⟨⟨k, hkS, rfl⟩, hkpos⟩ := hm.2
            have hkN : k + 1 < N := hm.1
            have hkD : k ∈ kempnerSet (D : Set ℕ) b := fun d hd ↦
              Finset.mem_coe.mpr ((hSD d).mp (hkS d hd))
            have hlt_pow : k + 1 < b ^ (N + 1) := by
              have : b ^ N < b ^ (N + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self N)
              omega
            have hex_l : ∃ l ∈ Finset.range (N + 1), b ^ l ≤ k + 1 ∧ k + 1 < b ^ (l + 1) := by
              clear hm hkS hkpos hkD hkN hN_le_pow
              induction N with
              | zero =>
                refine ⟨0, Finset.mem_range.mpr (by decide), by simp, ?_⟩
                simpa using hlt_pow
              | succ M ih =>
                by_cases hmid : k + 1 < b ^ (M + 1)
                · obtain ⟨l, hl_mem, hl_lo, hl_hi⟩ := ih hmid
                  exact ⟨l, Finset.mem_range.mpr (by
                    have := Finset.mem_range.mp hl_mem; omega), hl_lo, hl_hi⟩
                · refine ⟨M + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_, hlt_pow⟩
                  omega
            obtain ⟨l, hl_mem, hl_lo, hl_hi⟩ := hex_l
            refine Finset.mem_biUnion.mpr ⟨l, hl_mem, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_Ico, add_tsub_cancel_right]
            exact ⟨⟨hl_lo, hl_hi⟩, hkD⟩
    refine hle_P.trans ?_
    dsimp only [P]
    induction (Finset.range (N + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h_ui := Finset.sum_union_inter
        (s₁ := (Finset.Ico (b ^ a) (b ^ (a + 1))).filter
          (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b))
        (s₂ := s.biUnion fun l ↦
          (Finset.Ico (b ^ l) (b ^ (l + 1))).filter (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b))
        (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))
      have h_inter_nn : 0 ≤ ∑ m ∈
          ((Finset.Ico (b ^ a) (b ^ (a + 1))).filter
            (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b)) ∩
          (s.biUnion fun l ↦
            (Finset.Ico (b ^ l) (b ^ (l + 1))).filter (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b)),
          (1 : ℝ) / (m : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
  have hblock : ∀ l : ℕ,
      (∑ m ∈ (Finset.Ico (b ^ l) (b ^ (l + 1))).filter
        (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b), (1 : ℝ) / (m : ℝ)) ≤
      (D.card : ℝ) * (((l + 2 : ℕ) : ℝ) * q ^ l) := by
    intro l
    let Bl := (Finset.Ico (b ^ l) (b ^ (l + 1))).filter
      (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b)
    let Wl := (Finset.range (l + 2)).biUnion fun r ↦ kempnerExactWords D b r
    have hBl_card : Bl.card ≤ (l + 2) * D.card ^ (l + 1) := by
      have hinj : Set.InjOn (fun m ↦ m - 1) (Bl : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        have h1 : 1 ≤ m₁ := le_trans (Nat.one_le_pow l b (by omega))
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1).1
        have h2 : 1 ≤ m₂ := le_trans (Nat.one_le_pow l b (by omega))
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1).1
        omega
      have himg_sub : Bl.image (fun m ↦ m - 1) ⊆ Wl := by
        intro k hk
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hm_ico, hk_mem⟩ := Finset.mem_filter.mp hm
        have hm_lt : m < b ^ (l + 1) := (Finset.mem_Ico.mp hm_ico).2
        have hk_lt : m - 1 < b ^ (l + 1) := by omega
        have hlen_le := digits_length_le_of_lt_pow (by omega) hk_lt
        refine Finset.mem_biUnion.mpr ⟨(Nat.digits b (m - 1)).length,
          Finset.mem_range.mpr (by omega), ?_⟩
        exact mem_kempnerExactWords_digits_length (by omega) (m - 1) hk_mem
      have hcard_le1 : Bl.card ≤ Wl.card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg_sub
      have hcard_le2 : Wl.card ≤ (l + 2) * D.card ^ (l + 1) := by
        calc
          Wl.card ≤ ∑ r ∈ Finset.range (l + 2), (kempnerExactWords D b r).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ r ∈ Finset.range (l + 2), D.card ^ r :=
            Finset.sum_le_sum fun r _ ↦ card_kempnerExactWords_le D b r
          _ ≤ ∑ _r ∈ Finset.range (l + 2), D.card ^ (l + 1) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            exact Nat.pow_le_pow_right hD_pos
              (by have := Finset.mem_range.mp hr; omega)
          _ = (l + 2) * D.card ^ (l + 1) := by simp
      exact hcard_le1.trans hcard_le2
    have hterm_le : ∀ m ∈ Bl, (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / ((b ^ l : ℕ) : ℝ) := by
      intro m hm
      have hm_ge : b ^ l ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hb_pow_pos : (0 : ℝ) < ((b ^ l : ℕ) : ℝ) := by positivity
      exact one_div_le_one_div_of_le hb_pow_pos (by exact_mod_cast hm_ge)
    calc
      (∑ m ∈ Bl, (1 : ℝ) / (m : ℝ))
        ≤ ∑ _m ∈ Bl, (1 : ℝ) / ((b ^ l : ℕ) : ℝ) := Finset.sum_le_sum hterm_le
      _ = (Bl.card : ℝ) * ((1 : ℝ) / ((b ^ l : ℕ) : ℝ)) := by simp
      _ ≤ (((l + 2) * D.card ^ (l + 1) : ℕ) : ℝ) * ((1 : ℝ) / ((b ^ l : ℕ) : ℝ)) := by
        gcongr
      _ = (D.card : ℝ) * (((l + 2 : ℕ) : ℝ) * q ^ l) := by
        dsimp only [q]
        push_cast
        rw [pow_succ', div_pow]
        field_simp
  calc
    ∑ n ∈ Finset.range N, f n
      ≤ ∑ l ∈ Finset.range (N + 1),
          ∑ m ∈ (Finset.Ico (b ^ l) (b ^ (l + 1))).filter
            (fun m ↦ m - 1 ∈ kempnerSet (D : Set ℕ) b), (1 : ℝ) / (m : ℝ) := hsub_range
    _ ≤ ∑ l ∈ Finset.range (N + 1), (D.card : ℝ) * (((l + 2 : ℕ) : ℝ) * q ^ l) :=
        Finset.sum_le_sum fun l _ ↦ hblock l
    _ = (D.card : ℝ) * ∑ l ∈ Finset.range (N + 1), ((l + 2 : ℕ) : ℝ) * q ^ l := by
        rw [Finset.mul_sum]
    _ ≤ C := by
        dsimp only [C]
        gcongr
        exact (summable_nat_add_two_mul_geometric hq0 hq1).sum_le_tsum (Finset.range (N + 1))
          (fun _ _ ↦ by positivity)

end KempnerConvergence

section Theorem2_1

/-- **Theorem 2.1 (`thm:kempner_approximation`)**: Let `k ≥ 2` and let `S` be a `k`-free set of
positive integers with a convergent harmonic series. Given `ε > 0`, there exists a `k`-free
Kempner set $\mathcal{K} = \mathcal{K}(D, b)$ such that
$\mathcal{H}(\mathcal{K} + 1) > \mathcal{H}(S) - \varepsilon$. -/
theorem exists_kempnerSet_harmonicSum_gt {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ}
    (hS_pos : ∀ x ∈ S, 0 < x) (hS_free : IsAPFree k S)
    (hS_sum : Summable fun n : ℕ ↦
      (S ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : ℕ) (D : Set ℕ),
      3 ≤ b ∧ D ⊂ Set.Iio b ∧ 0 ∈ D ∧
        IsAPFree k (kempnerSet D b) ∧
        IsAPFree k (shiftSet 1 (kempnerSet D b)) ∧
        harmonicSum S - ε < harmonicSum (shiftSet 1 (kempnerSet D b)) := by
  classical
  let f : ℕ → ℝ := fun n ↦
    (S ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n
  have htend := hS_sum.tendsto_sum_tsum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend ε hε
  have hpartial_gt : harmonicSum S - ε < ∑ n ∈ Finset.range N₀, f n := by
    have hdist := hN₀ N₀ le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_lt] at hdist
    rw [harmonicSum_def]
    linarith
  by_cases hex : ∃ s ∈ S, s < N₀
  · let F : Finset ℕ := (Finset.range N₀).filter (· ∈ S)
    have hF_ne : F.Nonempty := by
      obtain ⟨s, hsS, hsN⟩ := hex
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsN, hsS⟩⟩
    have hF_sum : ∑ n ∈ Finset.range N₀, f n = ∑ s ∈ F, (1 : ℝ) / (s : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hnS : n ∈ S
      · have hn0 : 0 < n := hS_pos n hnS
        simp [f, hnS, hn0]
      · simp [f, hnS]
    let m₀ : ℕ := F.min' hF_ne
    have hm₀_mem : m₀ ∈ F := Finset.min'_mem F hF_ne
    have hm₀_pos : 1 ≤ m₀ := hS_pos m₀ (Finset.mem_filter.mp hm₀_mem).2
    have hm₀_le : ∀ s ∈ F, m₀ ≤ s := fun s hs ↦ Finset.min'_le F s hs
    have hs_lt_N₀ : ∀ s ∈ F, s < N₀ := fun s hs ↦
      Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    let Dfin : Finset ℕ := F.image (fun s ↦ s - m₀)
    let D : Set ℕ := (Dfin : Set ℕ)
    have h0D : 0 ∈ D := by
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m₀, hm₀_mem, ?_⟩)
      simp
    have hD_Icc : D ⊆ Set.Icc 0 N₀ := by
      intro d hd
      obtain ⟨s, hsF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd)
      exact ⟨Nat.zero_le _, le_trans (Nat.sub_le s m₀) (Nat.le_of_lt (hs_lt_N₀ s hsF))⟩
    have hD_free : IsAPFree k D := by
      intro a d hd hap
      refine hS_free (a + m₀) d hd fun j hj ↦ ?_
      obtain ⟨s, hsF, hs_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hap j hj))
      have hm₀s : m₀ ≤ s := hm₀_le s hsF
      have heq_s : a + m₀ + j * d = s := by omega
      rw [heq_s]
      exact (Finset.mem_filter.mp hsF).2
    let b : ℕ := max (k + 1) (2 * N₀ + 1)
    have hb_ge3 : 3 ≤ b := by
      have : 2 * N₀ + 1 ≤ b := le_max_right _ _
      have : 1 < N₀ := lt_of_le_of_lt hm₀_pos (hs_lt_N₀ m₀ hm₀_mem)
      omega
    have hb_gt_2N₀ : 2 * N₀ < b := by
      have : 2 * N₀ + 1 ≤ b := le_max_right _ _
      omega
    have hD_ssub : D ⊂ Set.Iio b := by
      refine ⟨fun d hd ↦ ?_, fun hsub ↦ ?_⟩
      · have hd_le : d ≤ N₀ := (Set.mem_Icc.mp (hD_Icc hd)).2
        exact Set.mem_Iio.mpr (by omega)
      · have hmem : N₀ + 1 ∈ D := hsub (Set.mem_Iio.mpr (by omega))
        have hle : N₀ + 1 ≤ N₀ := (Set.mem_Icc.mp (hD_Icc hmem)).2
        omega
    have hD_mod : IsAPModFree k b D :=
      isAPModFree_of_isAPFree_of_two_mul_lt hD_Icc hD_free hb_gt_2N₀
    have hK_free : IsAPFree k (kempnerSet D b) :=
      isAPFree_kempnerSet hb_ge3 hD_ssub h0D hD_mod
    have hK1_free : IsAPFree k (shiftSet 1 (kempnerSet D b)) :=
      isAPFree_shiftSet.mpr hK_free
    refine ⟨b, D, hb_ge3, hD_ssub, h0D, hK_free, hK1_free, ?_⟩
    let φ : ℕ → ℕ := fun s ↦ (s - m₀) + 1
    have hφ_inj : Set.InjOn φ (F : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 : m₀ ≤ s₁ := hm₀_le s₁ hs₁
      have h2 : m₀ ≤ s₂ := hm₀_le s₂ hs₂
      dsimp only [φ] at heq
      omega
    have hφ_mem : ∀ s ∈ F, φ s ∈ shiftSet 1 (kempnerSet D b) ∩ Set.Ioi 0 := by
      intro s hsF
      have hdD : s - m₀ ∈ D := Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hsF, rfl⟩)
      have hd_lt : s - m₀ < b := hD_ssub.1 hdD
      refine ⟨⟨s - m₀, mem_kempnerSet_of_lt hd_lt hdD, rfl⟩, ?_⟩
      dsimp only [φ]
      exact Set.mem_Ioi.mpr (by omega)
    have hsum_F_le :
        ∑ s ∈ F, (1 : ℝ) / (s : ℝ) ≤ harmonicSum (shiftSet 1 (kempnerSet D b)) := by
      calc
        ∑ s ∈ F, (1 : ℝ) / (s : ℝ)
          ≤ ∑ s ∈ F, (1 : ℝ) / (φ s : ℝ) := by
            refine Finset.sum_le_sum fun s hsF ↦ ?_
            have hm₀s : m₀ ≤ s := hm₀_le s hsF
            have hφ_pos : (0 : ℝ) < (φ s : ℝ) := by dsimp [φ]; positivity
            have hφ_le : (φ s : ℝ) ≤ (s : ℝ) := by
              dsimp only [φ]
              have hnat : (s - m₀) + 1 ≤ s := by
                dsimp only [m₀] at hm₀_pos hm₀s ⊢
                omega
              exact_mod_cast hnat
            exact one_div_le_one_div_of_le hφ_pos hφ_le
        _ = ∑ m ∈ F.image φ, (1 : ℝ) / (m : ℝ) := by
            symm
            exact Finset.sum_image hφ_inj
        _ = ∑ m ∈ F.image φ,
              (shiftSet 1 (kempnerSet D b) ∩ Set.Ioi 0).indicator
                (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) m := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            obtain ⟨s, hsF, rfl⟩ := Finset.mem_image.mp hm
            exact (Set.indicator_of_mem (hφ_mem s hsF) (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))).symm
        _ ≤ harmonicSum (shiftSet 1 (kempnerSet D b)) := by
            rw [harmonicSum_def]
            exact (summable_harmonic_shiftOne_kempnerSet (by omega : 2 ≤ b) hD_ssub).sum_le_tsum
              (F.image φ) (fun n _ ↦ indicator_nonneg_of_nonneg _ (fun m _ ↦ by positivity) n)
    linarith
  · push Not at hex
    have hsum_zero : ∑ n ∈ Finset.range N₀, f n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnN : n < N₀ := Finset.mem_range.mp hn
      have hnS : n ∉ S := fun hnS ↦ not_lt_of_ge (hex n hnS) hnN
      simp [f, hnS]
    have hK_sub_zero : kempnerSet ({0} : Set ℕ) 3 ⊆ {0} := by
      intro n hn
      by_contra hn0
      have hlast := Nat.getLast_digit_ne_zero 3 hn0
      have hlast_mem := hn _ (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hn0))
      simp only [Set.mem_singleton_iff] at hlast_mem
      exact hlast hlast_mem
    have hK_free : IsAPFree k (kempnerSet ({0} : Set ℕ) 3) := by
      refine IsAPFree.mono hK_sub_zero ?_
      intro a d hd hap
      have h0 : a + 0 * d = 0 := hap 0 (by omega)
      have h1 : a + 1 * d = 0 := hap 1 (by omega)
      omega
    have hK1_free : IsAPFree k (shiftSet 1 (kempnerSet ({0} : Set ℕ) 3)) :=
      isAPFree_shiftSet.mpr hK_free
    have hD_ssub : ({0} : Set ℕ) ⊂ Set.Iio 3 := by
      refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Set.mem_singleton_iff] at hx
        subst hx
        simp
      · have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := hsub (by simp)
        simp only [Set.mem_singleton_iff] at h1
        omega
    have hH_nonneg : 0 ≤ harmonicSum (shiftSet 1 (kempnerSet ({0} : Set ℕ) 3)) :=
      tsum_nonneg fun n ↦ indicator_nonneg_of_nonneg _ (fun m _ ↦ by positivity) n
    refine ⟨3, {0}, by decide, hD_ssub, by simp, hK_free, hK1_free, ?_⟩
    linarith

end Theorem2_1

section Lemma2_2

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, u i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun N ↦ ∑ i ∈ insert a s, u i N) =
        fun N ↦ u a N + ∑ i ∈ s, u i N := by
      funext N
      exact Finset.sum_insert ha
    rw [hsum]
    simpa using (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma sum_Icc_one_div_mul_add (n N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ))) =
      (harmonic n : ℝ) - ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((N : ℝ) + (j : ℝ)) := by
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 1 > 0), Finset.sum_empty, Nat.cast_zero,
      zero_add]
    have hharm : (harmonic n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) := by
      rw [harmonic]
      push_cast
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_Ico.mp hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ h; omega
      · intro j hj
        have := Finset.mem_Icc.mp hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; simp [one_div]
    linarith
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotMem, ih]
    have htail :
        (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((N : ℝ) + (j : ℝ))) -
          (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + (j : ℝ))) =
        (n : ℝ) / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + (n : ℝ))) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hsplit1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsplit2 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        conv_lhs =>
          lhs
          rw [hsplit1, Finset.sum_insert (by simp)]
        conv_lhs =>
          rhs
          rw [hsplit2, Finset.sum_insert (by simp; omega)]
        have hshift :
            ∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / ((N : ℝ) + (j : ℝ)) =
              ∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + (j : ℝ)) := by
          refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
          · intro j hj; have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j₁ hj₁ j₂ hj₂ h
            have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega
          · intro k hk; have := Finset.mem_Icc.mp hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj
            have hj2 := (Finset.mem_Icc.mp hj).1
            have hj_eq : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : j = j - 1 + 1)
            push_cast
            rw [hj_eq]
            ring_nf
        rw [hshift]
        push_cast
        have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hNn : (0 : ℝ) < (N : ℝ) + 1 + (n : ℝ) := by positivity
        calc
          (1 / ((N : ℝ) + 1) + ∑ j ∈ Finset.Icc 1 (n - 1), 1 / ((N : ℝ) + 1 + (j : ℝ))) -
              (1 / ((N : ℝ) + 1 + (n : ℝ)) +
                ∑ j ∈ Finset.Icc 1 (n - 1), 1 / ((N : ℝ) + 1 + (j : ℝ)))
            = 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + (n : ℝ)) := by ring
          _ = (n : ℝ) / (((N : ℝ) + 1) * ((N : ℝ) + 1 + (n : ℝ))) := by
            field_simp
            ring
    linarith

private lemma hasSum_harmonic_kernel (n : ℕ) :
    HasSum ((Set.Ioi 0).indicator
      (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ))))) (harmonic n : ℝ) := by
  let g : ℕ → ℝ := (Set.Ioi 0).indicator
    (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ))))
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m ↦
    indicator_nonneg_of_nonneg _ (fun k _ ↦ by positivity) m
  have htend_tail :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((N : ℝ) + (j : ℝ)))
        atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (Finset.Icc 1 n)
      (fun j N ↦ (1 : ℝ) / ((N : ℝ) + (j : ℝ))) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have heq : (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + (j : ℝ))) =
        (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ fun N : ℕ ↦ N + (j - 1) := by
      funext N
      have hj_eq : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : j = j - 1 + 1)
      simp only [Function.comp_apply, Nat.cast_add, hj_eq, add_assoc]
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (j - 1))
  have htend_partial :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), g m) atTop (𝓝 (harmonic n : ℝ)) := by
    have heq : (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), g m) =
        fun N : ℕ ↦ (harmonic n : ℝ) - ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((N : ℝ) + (j : ℝ)) := by
      funext N
      have hfilt :
          ∑ m ∈ Finset.range (N + 1), g m =
            ∑ m ∈ (Finset.range (N + 1)).filter (0 < ·),
              (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : 0 < m <;> simp [g, hm]
      have hset : (Finset.range (N + 1)).filter (0 < ·) = Finset.Icc 1 N := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hfilt, hset, sum_Icc_one_div_mul_add]
    rw [heq]
    simpa using tendsto_const_nhds.sub htend_tail
  have htend_range :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, g m) atTop (𝓝 (harmonic n : ℝ)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact htend_partial
  exact (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg (harmonic n : ℝ)).mpr htend_range

/-- Telescoping identity from the proof of Lemma 2.2 (`shift_harmonic`):
$H_n = \sum_{m=1}^\infty \frac{n}{m(m+n)}$. -/
theorem harmonic_eq_tsum_one_div_mul_add (n : ℕ) :
    (harmonic n : ℝ) =
      ∑' m : ℕ, (Set.Ioi 0).indicator
        (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) m :=
  (hasSum_harmonic_kernel n).tsum_eq.symm

/-- **Lemma 2.2 (`shift_harmonic`)**: Let `S` be a set of positive integers with a convergent
harmonic series and let `H_n` denote the `n`-th harmonic number. Then
$\sum_{s \in S} \frac{1}{s + n} = \sum_{s \in S} \frac{1}{s} +
\sum_{s \notin S,\, s > 0} \frac{n}{s(s + n)} - H_n$. -/
theorem harmonicSum_shiftSet_eq {n : ℕ} {S : Set ℕ}
    (hS_pos : ∀ x ∈ S, 0 < x)
    (hS_sum : Summable fun m : ℕ ↦
      (S ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) m) :
    harmonicSum (shiftSet n S) =
      harmonicSum S +
        (∑' m : ℕ, (Set.Ioi 0 \ S).indicator
          (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) m) -
        (harmonic n : ℝ) := by
  have hharm_sum := (hasSum_harmonic_kernel n).summable
  have hshift_eq_tsum :
      harmonicSum (shiftSet n S) =
        ∑' m : ℕ, (S ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + (n : ℝ))) m := by
    rw [harmonicSum_def]
    refine tsum_eq_tsum_of_ne_zero_bij (fun x ↦ x.1 + n) ?_ ?_ ?_
    · intro x₁ x₂ h
      exact Subtype.ext (Nat.add_right_cancel h)
    · intro m hm
      rw [Function.mem_support, Set.indicator_apply_ne_zero] at hm
      obtain ⟨⟨s, hsS, rfl⟩, _⟩ := hm.1
      have hs0 : 0 < s := hS_pos s hsS
      refine ⟨⟨s, ?_⟩, rfl⟩
      rw [Function.mem_support, Set.indicator_apply_ne_zero]
      exact ⟨⟨hsS, hs0⟩, ne_of_gt (by positivity)⟩
    · intro x
      have hx : x.1 ∈ S ∩ Set.Ioi 0 := by
        have hx_supp := x.2
        rw [Function.mem_support, Set.indicator_apply_ne_zero] at hx_supp
        exact hx_supp.1
      have hpos : 0 < x.1 := Set.mem_Ioi.mp hx.2
      have hshift_mem : x.1 + n ∈ shiftSet n S ∩ Set.Ioi 0 :=
        ⟨⟨x.1, hx.1, rfl⟩, Set.mem_Ioi.mpr (by omega)⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hshift_mem]
      push_cast
      rfl
  have hshift_sum :
      Summable fun m : ℕ ↦
        (S ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + (n : ℝ))) m := by
    refine hS_sum.of_nonneg_of_le
      (fun m ↦ indicator_nonneg_of_nonneg _ (fun k _ ↦ by positivity) m)
      (fun m ↦ ?_)
    by_cases hm : m ∈ S ∩ Set.Ioi 0
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Set.mem_Ioi.mp hm.2
      exact one_div_le_one_div_of_le hm_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · simp [hm]
  have hdiff :
      harmonicSum S - harmonicSum (shiftSet n S) =
        ∑' m : ℕ, (S ∩ Set.Ioi 0).indicator
          (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) m := by
    rw [harmonicSum_def, hshift_eq_tsum, ← hS_sum.tsum_sub hshift_sum]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m ∈ S ∩ Set.Ioi 0
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Set.mem_Ioi.mp hm.2
      have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
      field_simp
      ring
    · simp [hm]
  have hsplit :
      (harmonic n : ℝ) =
        (∑' m : ℕ, (S ∩ Set.Ioi 0).indicator
          (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) m) +
        (∑' m : ℕ, (Set.Ioi 0 \ S).indicator
          (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) m) := by
    rw [harmonic_eq_tsum_one_div_mul_add]
    have hsum1 : Summable fun m : ℕ ↦
        (S ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) m := by
      have h1 := hharm_sum.indicator (S ∩ Set.Ioi 0)
      have heq :
          (S ∩ Set.Ioi 0).indicator
            ((Set.Ioi 0).indicator fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) =
          (S ∩ Set.Ioi 0).indicator
            (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) := by
        funext m
        by_cases hm : m ∈ S ∩ Set.Ioi 0
        · simp [hm, hm.2]
        · simp [hm]
      rwa [heq] at h1
    have hsum2 : Summable fun m : ℕ ↦
        (Set.Ioi 0 \ S).indicator (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) m := by
      have h2 := hharm_sum.indicator (Set.Ioi 0 \ S)
      have heq :
          (Set.Ioi 0 \ S).indicator
            ((Set.Ioi 0).indicator fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) =
          (Set.Ioi 0 \ S).indicator
            (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) := by
        funext m
        by_cases hm : m ∈ Set.Ioi 0 \ S
        · simp [hm, hm.1]
        · simp [hm]
      rwa [heq] at h2
    rw [← hsum1.tsum_add hsum2]
    refine tsum_congr fun m ↦ ?_
    by_cases hm0 : m ∈ Set.Ioi 0
    · by_cases hmS : m ∈ S
      · have h1 : m ∈ S ∩ Set.Ioi 0 := ⟨hmS, hm0⟩
        have h2 : m ∉ Set.Ioi 0 \ S := fun h ↦ h.2 hmS
        simp [hm0, h1, h2]
      · have h1 : m ∉ S ∩ Set.Ioi 0 := fun h ↦ hmS h.1
        have h2 : m ∈ Set.Ioi 0 \ S := ⟨hm0, hmS⟩
        simp [hm0, h1, h2]
    · have h1 : m ∉ S ∩ Set.Ioi 0 := fun h ↦ hm0 h.2
      have h2 : m ∉ Set.Ioi 0 \ S := fun h ↦ hm0 h.1
      simp [hm0, h1, h2]
  linarith

end Lemma2_2

end Papers.arxiv_2203_06045
