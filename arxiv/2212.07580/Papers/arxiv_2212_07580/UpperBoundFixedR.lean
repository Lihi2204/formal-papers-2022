module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper bound on rainbow matchings for fixed uniformity

This module proves the fixed-uniformity upper bound for the Aharoni--Berger rainbow matching
problem on `r`-uniform hypergraphs: given `N ≥ (t * r + t) ^ r` matchings `M_1, ..., M_N` of size
`t` in an `r`-uniform hypergraph (`r ≥ 2`, `t ≥ 2`), there exists a rainbow matching of size `t`.

The argument combines three purely combinatorial steps:

1. **Greedy spread extraction** (`Papers.arxiv_2212_07580.exists_spread_decomp`): repeatedly
   extracts a maximal subset `S` satisfying `|G| ≤ |G(S)| * B ^ |S|` and removes `G(S)` until the
   remaining edge family `F_end` has size at most `B ^ r`.
2. **Dollar counting and Hall's marriage theorem**
   (`Papers.arxiv_2212_07580.exists_distinct_colors_of_sum_inv_le_one`): double-counting unit
   weights distributed from `F_end` to color classes finds a matching `M_j` whose intersection with
   `F_end` has reciprocal color-multiplicity sum at most `1`, allowing Hall's theorem to assign
   distinct colors to those edges.
3. **Spread-core inductive replacement**
   (`Papers.arxiv_2212_07580.exists_partial_rainbowMatching_of_spread_decomp`): inductively
   replaces each remaining edge of `M_j` outside `F_end` using its dense spread core `(G, S)` to
   avoid previously used vertices and previously used matchings.

## Main declarations

* `Papers.arxiv_2212_07580.exists_spread_decomp`: greedy spread decomposition of a finite
  `r`-uniform family into a small remainder and maximal spread cores.
* `Papers.arxiv_2212_07580.exists_distinct_colors_of_sum_inv_le_one`: Hall's marriage step
  assigning distinct colors to edges whose reciprocal color-multiplicity sum is at most `1`.
* `Papers.arxiv_2212_07580.exists_partial_rainbowMatching_of_spread_decomp`: inductive
  construction of partial rainbow matchings extending `M_j ∩ F_end` through spread cores.
* `Papers.arxiv_2212_07580.exists_rainbowMatching_of_le_pow`: any `(t * r + t) ^ r` matchings of
  size `t` in an `r`-uniform hypergraph (`r ≥ 2`, `t ≥ 2`) admit a rainbow matching of size `t`.

## Source correspondence

Corresponds to Section 2 of
`main.tex`:

* `\label{eq-spread}` (greedy spread extraction):
  `Papers.arxiv_2212_07580.exists_spread_decomp`
* `\label{claim-edges-from-F-ell}`:
  `Papers.arxiv_2212_07580.exists_distinct_colors_of_sum_inv_le_one`
* `\label{claim-edges-outside-F-ell}`:
  `Papers.arxiv_2212_07580.exists_partial_rainbowMatching_of_spread_decomp`
* `\label{thm-fixed-r-with-bound}`:
  `Papers.arxiv_2212_07580.exists_rainbowMatching_of_le_pow`
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph Finset

variable {V : Type*}

/-! ### Greedy spread extraction -/

private lemma card_lt_of_spread [DecidableEq V] {r B : ℕ} {G : Finset (Finset V)} {S : Finset V}
    (hG : ∀ e ∈ G, e.card = r) (hG_gt : B ^ r < G.card)
    (hspread : G.card ≤ (G.filter (S ⊆ ·)).card * B ^ S.card) : S.card < r := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with hEq | hlt
  · have hsub : G.filter (S ⊆ ·) ⊆ {S} := by
      intro X hX
      rw [mem_filter] at hX
      rw [mem_singleton]
      exact (eq_of_subset_of_card_le hX.2 (by rw [hG X hX.1, hEq])).symm
    have hle1 : (G.filter (S ⊆ ·)).card ≤ 1 :=
      (card_le_card hsub).trans (by simp)
    have hle : G.card ≤ B ^ r := by
      calc G.card ≤ (G.filter (S ⊆ ·)).card * B ^ S.card := hspread
        _ ≤ 1 * B ^ S.card := Nat.mul_le_mul_right _ hle1
        _ = B ^ r := by rw [one_mul, hEq]
    omega
  · have hempty : G.filter (S ⊆ ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro X hX hSX
      have := card_le_card hSX
      rw [hG X hX] at this
      omega
    rw [hempty, card_empty, zero_mul] at hspread
    omega

private lemma exists_max_spread_core [DecidableEq V] {r B : ℕ} {F : Finset (Finset V)}
    (hF_gt : B ^ r < F.card) :
    ∃ S : Finset V,
      F.card ≤ (F.filter (S ⊆ ·)).card * B ^ S.card ∧
      ∀ v, v ∉ S → (F.filter (insert v S ⊆ ·)).card * B ^ (S.card + 1) < F.card := by
  let V₀ : Finset V := F.biUnion id
  let C : Finset (Finset V) :=
    V₀.powerset.filter (fun S ↦ F.card ≤ (F.filter (S ⊆ ·)).card * B ^ S.card)
  have hC_ne : C.Nonempty := by
    refine ⟨∅, mem_filter.2 ⟨empty_mem_powerset V₀, ?_⟩⟩
    simp
  obtain ⟨S, hS_mem, hS_max⟩ := exists_max_image C Finset.card hC_ne
  rw [mem_filter, mem_powerset] at hS_mem
  refine ⟨S, hS_mem.2, fun v hv ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hF_pos : 0 < F.card := lt_of_le_of_lt (Nat.zero_le _) hF_gt
  have hfilt_pos : 0 < (F.filter (insert v S ⊆ ·)).card := by
    by_contra h0
    push Not at h0
    have h0' : (F.filter (insert v S ⊆ ·)).card = 0 := Nat.eq_zero_of_le_zero h0
    rw [h0', zero_mul] at hle
    omega
  obtain ⟨X, hX⟩ := card_pos.1 hfilt_pos
  rw [mem_filter] at hX
  have hv_mem : v ∈ V₀ := mem_biUnion.2 ⟨X, hX.1, hX.2 (mem_insert_self v S)⟩
  have hins_mem : insert v S ∈ C := by
    rw [mem_filter, mem_powerset]
    refine ⟨insert_subset hv_mem hS_mem.1, ?_⟩
    rwa [card_insert_of_notMem hv]
  have hcard_le : (insert v S).card ≤ S.card := hS_max (insert v S) hins_mem
  rw [card_insert_of_notMem hv] at hcard_le
  omega

/-- Given a finite family `F` of `r`-element subsets of `V` and a base `B`, greedy extraction of
maximal subsets satisfying `|G| ≤ |G(S)| * B ^ |S|` yields a remainder `F_end ⊆ F` with
`|F_end| ≤ B ^ r` such that every edge `e ∈ F \ F_end` lies in a subfamily `G ⊆ F` with
`B ^ r < |G|` and a maximal spread core `S ⊆ e` of cardinality strictly less than `r`. -/
theorem exists_spread_decomp [DecidableEq V] {r B : ℕ}
    (F : Finset (Finset V)) (hF : ∀ e ∈ F, e.card = r) :
    ∃ F_end ⊆ F, F_end.card ≤ B ^ r ∧
      ∀ e ∈ F \ F_end, ∃ G ⊆ F, ∃ S ⊆ e,
        B ^ r < G.card ∧ S.card < r ∧
        G.card ≤ (G.filter (S ⊆ ·)).card * B ^ S.card ∧
        ∀ v, v ∉ S → (G.filter (insert v S ⊆ ·)).card * B ^ (S.card + 1) < G.card := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hle : F.card ≤ B ^ r
    · exact ⟨F, Subset.refl F, hle, fun e he ↦ by simp at he⟩
    · push Not at hle
      obtain ⟨S, hS_spread, hS_max⟩ := exists_max_spread_core hle
      have hS_lt : S.card < r := card_lt_of_spread hF hle hS_spread
      have hslice_pos : 0 < (F.filter (S ⊆ ·)).card := by
        by_contra h0
        push Not at h0
        have h0' : (F.filter (S ⊆ ·)).card = 0 := Nat.eq_zero_of_le_zero h0
        rw [h0', zero_mul] at hS_spread
        omega
      let F' : Finset (Finset V) := F \ F.filter (S ⊆ ·)
      have hF'_ssub : F' ⊂ F := by
        rw [ssubset_iff_subset_ne]
        refine ⟨sdiff_subset, fun hEq ↦ ?_⟩
        obtain ⟨X, hX⟩ := card_pos.1 hslice_pos
        have hXF : X ∈ F := (mem_filter.1 hX).1
        rw [← hEq] at hXF
        exact (mem_sdiff.1 hXF).2 hX
      have hF'_lt : F'.card < n := hn ▸ card_lt_card hF'_ssub
      have hF'_card : ∀ e ∈ F', e.card = r := fun e he ↦ hF e (sdiff_subset he)
      obtain ⟨F_end, hF_end_sub, hF_end_card, hF_end_cov⟩ := ih F'.card hF'_lt F' hF'_card rfl
      refine ⟨F_end, hF_end_sub.trans sdiff_subset, hF_end_card, fun e he ↦ ?_⟩
      rw [mem_sdiff] at he
      by_cases hSe : S ⊆ e
      · exact ⟨F, Subset.refl F, S, hSe, hle, hS_lt, hS_spread, hS_max⟩
      · have he' : e ∈ F' \ F_end := by
          rw [mem_sdiff, mem_sdiff, mem_filter]
          exact ⟨⟨he.1, fun h ↦ hSe h.2⟩, he.2⟩
        obtain ⟨G, hG_sub, S', hS'_sub, hG_gt, hS'_lt, hG_sp, hG_mx⟩ := hF_end_cov e he'
        exact ⟨G, hG_sub.trans sdiff_subset, S', hS'_sub, hG_gt, hS'_lt, hG_sp, hG_mx⟩

/-! ### Dollar counting and Hall's marriage step -/

/-- If `m` edges `eStar : Fin m → Finset V` each belong to at least one of the families
`M : Fin N → Finset (Finset V)` and the sum of reciprocals of their color multiplicities is at
most `1`, then there exist `m` distinct indices `idx : Fin m → Fin N` such that
`eStar h ∈ M (idx h)` for all `h`. -/
theorem exists_distinct_colors_of_sum_inv_le_one [DecidableEq V] {N m : ℕ}
    (M : Fin N → Finset (Finset V)) (eStar : Fin m → Finset V)
    (hpos : ∀ h, ∃ i, eStar h ∈ M i)
    (hsum : ∑ h : Fin m,
      (1 : ℚ) / ((Finset.univ.filter (fun i : Fin N ↦ eStar h ∈ M i)).card : ℚ) ≤ 1) :
    ∃ idx : Fin m → Fin N, Function.Injective idx ∧ ∀ h, eStar h ∈ M (idx h) := by
  let colors : Fin m → Finset (Fin N) := fun h ↦
    Finset.univ.filter (fun i : Fin N ↦ eStar h ∈ M i)
  have hhall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion colors).card := by
    intro s
    by_contra hlt
    push Not at hlt
    have hs_ne : s.Nonempty := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hlt)
    obtain ⟨h₀, hh₀⟩ := hs_ne
    obtain ⟨i₀, hi₀⟩ := hpos h₀
    have hi₀_mem : i₀ ∈ s.biUnion colors :=
      mem_biUnion.2 ⟨h₀, hh₀, mem_filter.2 ⟨mem_univ i₀, hi₀⟩⟩
    have hu_pos : (0 : ℚ) < ((s.biUnion colors).card : ℚ) :=
      Nat.cast_pos.2 (card_pos.2 ⟨i₀, hi₀_mem⟩)
    have hterm_le : ∀ h ∈ s,
        (1 : ℚ) / ((s.biUnion colors).card : ℚ) ≤ (1 : ℚ) / ((colors h).card : ℚ) := by
      intro h hh
      obtain ⟨ih, hih⟩ := hpos h
      have hc_pos : (0 : ℚ) < ((colors h).card : ℚ) :=
        Nat.cast_pos.2 (card_pos.2 ⟨ih, mem_filter.2 ⟨mem_univ ih, hih⟩⟩)
      have hc_le : ((colors h).card : ℚ) ≤ ((s.biUnion colors).card : ℚ) :=
        Nat.cast_le.2 (card_le_card (subset_biUnion_of_mem colors hh))
      exact one_div_le_one_div_of_le hc_pos hc_le
    have hsum_s : (s.card : ℚ) / ((s.biUnion colors).card : ℚ) ≤ 1 := by
      calc (s.card : ℚ) / ((s.biUnion colors).card : ℚ)
          = ∑ _h ∈ s, (1 : ℚ) / ((s.biUnion colors).card : ℚ) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ h ∈ s, (1 : ℚ) / ((colors h).card : ℚ) := sum_le_sum hterm_le
        _ ≤ ∑ h : Fin m, (1 : ℚ) / ((colors h).card : ℚ) :=
            sum_le_univ_sum_of_nonneg (fun h ↦ by positivity)
        _ ≤ 1 := hsum
    have hcard_le_q : (s.card : ℚ) ≤ ((s.biUnion colors).card : ℚ) := by
      rwa [div_le_one hu_pos] at hsum_s
    have hcard_le : s.card ≤ (s.biUnion colors).card := Nat.cast_le.1 hcard_le_q
    omega
  obtain ⟨idx, hinj, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' colors).1 hhall
  exact ⟨idx, hinj, fun h ↦ (mem_filter.1 (hmem h)).2⟩

private lemma exists_matching_sum_inv_le_one [DecidableEq V] {N : ℕ} (hN : 0 < N)
    (M : Fin N → Finset (Finset V)) {F_end : Finset (Finset V)}
    (hF_sub : ∀ e ∈ F_end, ∃ i, e ∈ M i) (hF_card : F_end.card ≤ N) :
    ∃ j : Fin N,
      ∑ e ∈ M j ∩ F_end,
        (1 : ℚ) / ((Finset.univ.filter (fun i : Fin N ↦ e ∈ M i)).card : ℚ) ≤ 1 := by
  let w : Finset V → ℚ := fun e ↦
    (1 : ℚ) / ((Finset.univ.filter (fun i : Fin N ↦ e ∈ M i)).card : ℚ)
  have htotal : ∑ i : Fin N, ∑ e ∈ M i ∩ F_end, w e = (F_end.card : ℚ) := by
    have hrew : ∀ i : Fin N,
        ∑ e ∈ M i ∩ F_end, w e = ∑ e ∈ F_end, if e ∈ M i then w e else 0 := by
      intro i
      rw [← sum_filter]
      congr 1
      ext e
      simp [and_comm]
    simp_rw [hrew]
    rw [sum_comm]
    have hinner : ∀ e ∈ F_end, (∑ i : Fin N, if e ∈ M i then w e else 0) = 1 := by
      intro e he
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      obtain ⟨i₀, hi₀⟩ := hF_sub e he
      have hc_ne : ((Finset.univ.filter (fun i : Fin N ↦ e ∈ M i)).card : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.ne_of_gt (card_pos.2 ⟨i₀, mem_filter.2 ⟨mem_univ i₀, hi₀⟩⟩))
      simp only [w, mul_one_div]
      exact div_self hc_ne
    rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul, mul_one]
  by_contra hnot
  push Not at hnot
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hgt : (N : ℚ) < ∑ i : Fin N, ∑ e ∈ M i ∩ F_end, w e := by
    calc (N : ℚ) = ∑ _i : Fin N, (1 : ℚ) := by simp
      _ < ∑ i : Fin N, ∑ e ∈ M i ∩ F_end, w e :=
        sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ hnot i)
  rw [htotal] at hgt
  have hle : (F_end.card : ℚ) ≤ (N : ℚ) := Nat.cast_le.2 hF_card
  linarith

/-! ### Spread-core inductive replacement -/

private lemma exists_disjoint_unused_edge_of_spread [DecidableEq V] {r t N h : ℕ}
    (H : UniformHypergraph r V) (M : Fin N → Finset (Finset V))
    (hM : ∀ i, M i ⊆ H.edges ∧ (M i : Set (Finset V)).Pairwise Disjoint ∧ (M i).card = t)
    (hr : 2 ≤ r) (ht : 2 ≤ t) (hh : h < t)
    {G : Finset (Finset V)} (hG_sub : ∀ X ∈ G, ∃ i, X ∈ M i)
    {S U : Finset V} (hSU : Disjoint S U) (hU_card : U.card ≤ t * r)
    (hG_gt : (t * r + t) ^ r < G.card)
    (hG_spread : G.card ≤ (G.filter (S ⊆ ·)).card * (t * r + t) ^ S.card)
    (hG_max : ∀ v, v ∉ S →
      (G.filter (insert v S ⊆ ·)).card * (t * r + t) ^ (S.card + 1) < G.card)
    (idx : Fin h → Fin N) :
    ∃ e ∈ G, Disjoint e U ∧ ∀ a : Fin h, e ∉ M (idx a) := by
  let B : ℕ := t * r + t
  have hG_edges : ∀ X ∈ G, X.card = r := by
    intro X hX
    obtain ⟨i, hi⟩ := hG_sub X hX
    exact H.edge_card X ((hM i).1 hi)
  have hS_lt : S.card < r := card_lt_of_spread hG_edges hG_gt hG_spread
  let slice : Finset (Finset V) := G.filter (S ⊆ ·)
  let good : Finset (Finset V) := slice.filter (fun X ↦ Disjoint X U)
  let bad : Finset (Finset V) := slice.filter (fun X ↦ ¬ Disjoint X U)
  have hsplit : good.card + bad.card = slice.card :=
    card_filter_add_card_filter_not (s := slice) (p := fun X ↦ Disjoint X U)
  have hbad_sub : bad ⊆ U.biUnion (fun v ↦ G.filter (insert v S ⊆ ·)) := by
    intro X hX
    rw [mem_filter] at hX
    have hXslice : X ∈ G ∧ S ⊆ X := mem_filter.1 hX.1
    rw [Finset.not_disjoint_iff] at hX
    obtain ⟨v, hvX, hvU⟩ := hX.2
    exact mem_biUnion.2 ⟨v, hvU, mem_filter.2 ⟨hXslice.1, insert_subset hvX hXslice.2⟩⟩
  have hbad_bound : bad.card * B ^ (S.card + 1) ≤ (t * r) * G.card := by
    calc bad.card * B ^ (S.card + 1)
        ≤ (U.biUnion (fun v ↦ G.filter (insert v S ⊆ ·))).card * B ^ (S.card + 1) :=
          Nat.mul_le_mul_right _ (card_le_card hbad_sub)
      _ ≤ (∑ v ∈ U, (G.filter (insert v S ⊆ ·)).card) * B ^ (S.card + 1) :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ v ∈ U, (G.filter (insert v S ⊆ ·)).card * B ^ (S.card + 1) := sum_mul ..
      _ ≤ ∑ _v ∈ U, G.card :=
          sum_le_sum (fun v hv ↦ le_of_lt (hG_max v (disjoint_right.1 hSU hv)))
      _ = U.card * G.card := by rw [sum_const, smul_eq_mul]
      _ ≤ (t * r) * G.card := Nat.mul_le_mul_right _ hU_card
  have htot_bound : G.card * B ≤ (good.card + bad.card) * B ^ (S.card + 1) := by
    rw [hsplit, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right B hG_spread
  have hgood_mul : t * G.card ≤ good.card * B ^ (S.card + 1) := by
    have h1 : t * G.card + bad.card * B ^ (S.card + 1) ≤
        good.card * B ^ (S.card + 1) + bad.card * B ^ (S.card + 1) := by
      calc t * G.card + bad.card * B ^ (S.card + 1)
          ≤ t * G.card + (t * r) * G.card := Nat.add_le_add_left hbad_bound _
        _ = G.card * B := by dsimp [B]; ring
        _ ≤ (good.card + bad.card) * B ^ (S.card + 1) := htot_bound
        _ = good.card * B ^ (S.card + 1) + bad.card * B ^ (S.card + 1) := by ring
    exact Nat.le_of_add_le_add_right h1
  have hgood_gt : t * B ^ (r - 1 - S.card) < good.card := by
    have hexp : S.card + 1 + (r - 1 - S.card) = r := by omega
    have hpow : B ^ r = B ^ (r - 1 - S.card) * B ^ (S.card + 1) := by
      rw [← pow_add, add_comm, hexp]
    have hstrict : (t * B ^ (r - 1 - S.card)) * B ^ (S.card + 1) <
        good.card * B ^ (S.card + 1) := by
      calc (t * B ^ (r - 1 - S.card)) * B ^ (S.card + 1)
          = t * B ^ r := by rw [hpow, mul_assoc]
        _ < t * G.card := Nat.mul_lt_mul_of_pos_left hG_gt (by omega)
        _ ≤ good.card * B ^ (S.card + 1) := hgood_mul
    exact Nat.lt_of_mul_lt_mul_right hstrict
  let used : Finset (Finset V) := Finset.univ.biUnion (fun a : Fin h ↦ M (idx a))
  have hused_lt : (good ∩ used).card < good.card := by
    by_cases hS_ne : S.Nonempty
    · have hsub : good ∩ used ⊆
          Finset.univ.biUnion (fun a : Fin h ↦ (M (idx a)).filter (S ⊆ ·)) := by
        intro X hX
        rw [mem_inter, mem_biUnion] at hX
        obtain ⟨a, _, ha⟩ := hX.2
        have hSX : S ⊆ X := (mem_filter.1 (mem_filter.1 hX.1).1).2
        exact mem_biUnion.2 ⟨a, mem_univ a, mem_filter.2 ⟨ha, hSX⟩⟩
      have hcard_one : ∀ a : Fin h, ((M (idx a)).filter (S ⊆ ·)).card ≤ 1 := by
        intro a
        rw [card_le_one]
        intro X hX Y hY
        rw [mem_filter] at hX hY
        by_contra hne
        have hdisj := (hM (idx a)).2.1 hX.1 hY.1 hne
        obtain ⟨s, hs⟩ := hS_ne
        exact disjoint_left.1 hdisj (hX.2 hs) (hY.2 hs)
      have hcap_le : (good ∩ used).card ≤ h := by
        calc (good ∩ used).card
            ≤ (Finset.univ.biUnion (fun a : Fin h ↦ (M (idx a)).filter (S ⊆ ·))).card :=
              card_le_card hsub
          _ ≤ ∑ a : Fin h, ((M (idx a)).filter (S ⊆ ·)).card := card_biUnion_le
          _ ≤ ∑ _a : Fin h, 1 := sum_le_sum (fun a _ ↦ hcard_one a)
          _ = h := by simp
      have hB_pow_pos : 1 ≤ B ^ (r - 1 - S.card) := Nat.one_le_pow _ _ (by dsimp [B]; omega)
      have ht_le : t ≤ t * B ^ (r - 1 - S.card) := Nat.le_mul_of_pos_right t hB_pow_pos
      omega
    · rw [not_nonempty_iff_eq_empty] at hS_ne
      have hcap_le : (good ∩ used).card ≤ h * t := by
        calc (good ∩ used).card ≤ used.card := card_le_card inter_subset_right
          _ ≤ ∑ a : Fin h, (M (idx a)).card := card_biUnion_le
          _ = ∑ _a : Fin h, t := sum_congr rfl (fun a _ ↦ (hM (idx a)).2.2)
          _ = h * t := by simp
      have hB_ge : t ≤ B ^ (r - 1 - S.card) := by
        rw [hS_ne, card_empty, Nat.sub_zero]
        calc t ≤ B := by dsimp [B]; omega
          _ = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ (r - 1) := Nat.pow_le_pow_right (by dsimp [B]; omega) (by omega)
      have hht_lt : h * t < t * B ^ (r - 1 - S.card) := by
        calc h * t < t * t := Nat.mul_lt_mul_of_pos_right hh (by omega)
          _ ≤ t * B ^ (r - 1 - S.card) := Nat.mul_le_mul_left t hB_ge
      omega
  have hnot_sub : ¬ good ⊆ used := by
    intro hsub
    rw [inter_eq_left.2 hsub] at hused_lt
    exact lt_irrefl _ hused_lt
  obtain ⟨e, he_good, he_not_used⟩ := not_subset.1 hnot_sub
  rw [mem_filter, mem_filter] at he_good
  refine ⟨e, he_good.1.1, he_good.2, fun a ha ↦ he_not_used ?_⟩
  exact mem_biUnion.2 ⟨a, mem_univ a, ha⟩

/-- Given matchings `M : Fin N → Finset (Finset V)` of size `t` in an `r`-uniform hypergraph `H`
(`2 ≤ r`, `2 ≤ t`) and a base matching `eStar : Fin t → Finset V` whose first `m` edges admit
distinct colors and whose remaining edges each lie in a dense maximal spread core `(G, S)` inside
`⋃ i, M i`, for every `h` with `m ≤ h ≤ t` there exist distinct colors `idx : Fin h → Fin N` and
edges `e a ∈ M (idx a)` such that `e 0, ..., e (h - 1), eStar h, ..., eStar (t - 1)` are pairwise
disjoint. -/
theorem exists_partial_rainbowMatching_of_spread_decomp [DecidableEq V] {r t N m : ℕ}
    (H : UniformHypergraph r V) (M : Fin N → Finset (Finset V))
    (hM : ∀ i, M i ⊆ H.edges ∧ (M i : Set (Finset V)).Pairwise Disjoint ∧ (M i).card = t)
    (hr : 2 ≤ r) (ht : 2 ≤ t)
    (eStar : Fin t → Finset V)
    (heStar_edges : ∀ k, eStar k ∈ H.edges)
    (heStar_disj : Pairwise (fun a b ↦ Disjoint (eStar a) (eStar b)))
    (hm : m ≤ t)
    (hbase : ∃ idx : Fin m → Fin N, Function.Injective idx ∧
      ∀ a : Fin m, eStar ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ ∈ M (idx a))
    (hspread : ∀ k : Fin t, m ≤ k.val →
      ∃ G : Finset (Finset V), (∀ X ∈ G, ∃ i, X ∈ M i) ∧
        ∃ S ⊆ eStar k,
          (t * r + t) ^ r < G.card ∧
          G.card ≤ (G.filter (S ⊆ ·)).card * (t * r + t) ^ S.card ∧
          ∀ v, v ∉ S →
            (G.filter (insert v S ⊆ ·)).card * (t * r + t) ^ (S.card + 1) < G.card)
    (h : ℕ) (hmh : m ≤ h) (hht : h ≤ t) :
    ∃ (idx : Fin h → Fin N) (e : Fin h → Finset V),
      Function.Injective idx ∧ (∀ a, e a ∈ M (idx a)) ∧
      Pairwise (fun a b : Fin t ↦
        Disjoint (if ha : a.val < h then e ⟨a.val, ha⟩ else eStar a)
          (if hb : b.val < h then e ⟨b.val, hb⟩ else eStar b)) := by
  induction h with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmh
    subst hm0
    refine ⟨Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, ?_⟩
    intro a b hab
    simp [heStar_disj hab]
  | succ h ih =>
    by_cases heq : m = h + 1
    · subst heq
      obtain ⟨idx, hinj, hmem⟩ := hbase
      refine ⟨idx, fun a ↦ eStar ⟨a.val, lt_of_lt_of_le a.isLt hm⟩, hinj, hmem, ?_⟩
      intro a b hab
      have hsimp : ∀ k : Fin t,
          (if hk : k.val < h + 1 then eStar ⟨k.val, lt_of_lt_of_le hk hm⟩ else eStar k) =
            eStar k := by
        intro k
        split_ifs with hk
        · rfl
        · rfl
      simpa only [hsimp] using heStar_disj hab
    · have hmh' : m ≤ h := by omega
      have hht' : h < t := by omega
      obtain ⟨idx, e, hinj, hmem, hdisj⟩ := ih hmh' (le_of_lt hht')
      let kh : Fin t := ⟨h, hht'⟩
      let cur : Fin t → Finset V := fun k ↦ if hk : k.val < h then e ⟨k.val, hk⟩ else eStar k
      have hcur_disj : Pairwise (fun a b ↦ Disjoint (cur a) (cur b)) := hdisj
      have hcur_kh : cur kh = eStar kh := by simp [cur, kh]
      have hcur_card : ∀ k : Fin t, (cur k).card = r := by
        intro k
        dsimp [cur]
        split_ifs with hk
        · exact H.edge_card _ ((hM (idx ⟨k.val, hk⟩)).1 (hmem ⟨k.val, hk⟩))
        · exact H.edge_card _ (heStar_edges k)
      obtain ⟨G, hG_sub, S, hS_sub, hG_gt, hG_spread, hG_max⟩ := hspread kh hmh'
      let U : Finset V := (Finset.univ.erase kh).biUnion cur
      have hSU : Disjoint S U := by
        rw [disjoint_right]
        intro v hvU hvS
        rw [mem_biUnion] at hvU
        obtain ⟨k, hk_mem, hvk⟩ := hvU
        have hne : kh ≠ k := (mem_erase.1 hk_mem).1.symm
        have hv_kh : v ∈ cur kh := by
          rw [hcur_kh]
          exact hS_sub hvS
        exact disjoint_left.1 (hcur_disj hne) hv_kh hvk
      have hU_card : U.card ≤ t * r := by
        calc U.card ≤ ∑ k ∈ Finset.univ.erase kh, (cur k).card := card_biUnion_le
          _ = ∑ _k ∈ Finset.univ.erase kh, r := sum_congr rfl (fun k _ ↦ hcur_card k)
          _ = (Finset.univ.erase kh).card * r := by rw [sum_const, smul_eq_mul]
          _ ≤ (Finset.univ : Finset (Fin t)).card * r :=
            Nat.mul_le_mul_right r (card_le_card (erase_subset kh univ))
          _ = t * r := by simp
      obtain ⟨eh, heh_G, heh_disj, heh_not_used⟩ :=
        exists_disjoint_unused_edge_of_spread H M hM hr ht hht' hG_sub hSU hU_card
          hG_gt hG_spread hG_max idx
      obtain ⟨ih_idx, hih_mem⟩ := hG_sub eh heh_G
      let idx' : Fin (h + 1) → Fin N := fun a ↦ if ha : a.val < h then idx ⟨a.val, ha⟩ else ih_idx
      let e' : Fin (h + 1) → Finset V := fun a ↦ if ha : a.val < h then e ⟨a.val, ha⟩ else eh
      have hinj' : Function.Injective idx' := by
        intro a b hab
        dsimp [idx'] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (Fin.mk.inj (hinj hab))
        · exfalso
          exact heh_not_used ⟨a.val, ha⟩ (hab ▸ hih_mem)
        · exfalso
          exact heh_not_used ⟨b.val, hb⟩ (hab.symm ▸ hih_mem)
        · exact Fin.ext (by omega)
      have hmem' : ∀ a : Fin (h + 1), e' a ∈ M (idx' a) := by
        intro a
        dsimp [idx', e']
        split_ifs with ha
        · exact hmem ⟨a.val, ha⟩
        · exact hih_mem
      have hcur'_eq : ∀ k : Fin t,
          (if hk : k.val < h + 1 then e' ⟨k.val, hk⟩ else eStar k) =
            if k = kh then eh else cur k := by
        intro k
        by_cases hk : k.val < h
        · have hne : k ≠ kh := fun hEq ↦ by subst hEq; simp [kh] at hk
          have hk1 : k.val < h + 1 := Nat.lt_succ_of_lt hk
          simp [e', cur, hk, hk1, hne]
        · by_cases hkeq : k = kh
          · subst hkeq
            simp [e', kh]
          · have hnot1 : ¬ k.val < h + 1 := by
              intro hlt
              exact hkeq (Fin.ext (by dsimp [kh]; omega))
            simp [cur, hk, hkeq, hnot1]
      refine ⟨idx', e', hinj', hmem', ?_⟩
      intro a b hab
      rw [hcur'_eq a, hcur'_eq b]
      split_ifs with ha hb
      · exact absurd (ha.trans hb.symm) hab
      · have hsub : cur b ⊆ U := subset_biUnion_of_mem cur (mem_erase.2 ⟨hb, mem_univ b⟩)
        exact disjoint_of_subset_right hsub heh_disj
      · have hsub : cur a ⊆ U := subset_biUnion_of_mem cur (mem_erase.2 ⟨ha, mem_univ a⟩)
        exact (disjoint_of_subset_right hsub heh_disj).symm
      · exact hcur_disj hab

/-! ### Main fixed-uniformity upper bound -/

/-- For `r ≥ 2` and `t ≥ 2`, any collection of `N ≥ (t * r + t) ^ r` matchings of size `t` in an
`r`-uniform hypergraph `H` admits a rainbow matching of size `t`: there exist `t` distinct matching
indices `idx : Fin t → Fin N` and pairwise disjoint edges `e k ∈ M (idx k)`. -/
theorem exists_rainbowMatching_of_le_pow {r t N : ℕ}
    (H : UniformHypergraph r V) (M : Fin N → Finset (Finset V))
    (hM : ∀ i, M i ⊆ H.edges ∧ (M i : Set (Finset V)).Pairwise Disjoint ∧ (M i).card = t)
    (hr : 2 ≤ r) (ht : 2 ≤ t) (hN : (t * r + t) ^ r ≤ N) :
    ∃ (idx : Fin t → Fin N) (e : Fin t → Finset V),
      Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
      Pairwise (fun a b ↦ Disjoint (e a) (e b)) := by
  classical
  let F : Finset (Finset V) := Finset.univ.biUnion M
  have hF_card : ∀ e ∈ F, e.card = r := by
    intro e he
    rw [mem_biUnion] at he
    obtain ⟨i, _, hi⟩ := he
    exact H.edge_card e ((hM i).1 hi)
  obtain ⟨F_end, hF_end_sub, hF_end_card, hF_end_cov⟩ :=
    exists_spread_decomp (B := t * r + t) F hF_card
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by omega)) hN
  have hF_end_inM : ∀ e ∈ F_end, ∃ i, e ∈ M i := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 (hF_end_sub he)
    exact ⟨i, hi⟩
  obtain ⟨j, hj_sum⟩ := exists_matching_sum_inv_le_one hN_pos M hF_end_inM (hF_end_card.trans hN)
  let A : Finset (Finset V) := M j ∩ F_end
  let Bset : Finset (Finset V) := M j \ F_end
  let m : ℕ := A.card
  have hAB_disj : Disjoint A Bset := disjoint_of_subset_left inter_subset_right disjoint_sdiff
  have hAB_union : A ∪ Bset = M j := by
    rw [union_comm]
    exact sdiff_union_inter (M j) F_end
  have hm_add : m + Bset.card = t := by
    calc m + Bset.card = (A ∪ Bset).card := (card_union_of_disjoint hAB_disj).symm
      _ = (M j).card := by rw [hAB_union]
      _ = t := (hM j).2.2
  have hm_le : m ≤ t := by omega
  have hBset_card : Bset.card = t - m := by omega
  let eA : Fin m ≃ A := A.equivFin.symm
  let eB : Fin (t - m) ≃ Bset := (Bset.equivFinOfCardEq hBset_card).symm
  let eStar : Fin t → Finset V := fun k ↦
    if hk : k.val < m then (eA ⟨k.val, hk⟩).1 else (eB ⟨k.val - m, by omega⟩).1
  have heStar_mem : ∀ k : Fin t, eStar k ∈ M j := by
    intro k
    dsimp [eStar]
    split_ifs with hk
    · exact (mem_inter.1 (eA ⟨k.val, hk⟩).2).1
    · exact (mem_sdiff.1 (eB ⟨k.val - m, by omega⟩).2).1
  have heStar_inj : Function.Injective eStar := by
    intro a b hab
    dsimp [eStar] at hab
    split_ifs at hab with ha hb hb
    · have hEq : eA ⟨a.val, ha⟩ = eA ⟨b.val, hb⟩ := Subtype.ext hab
      exact Fin.ext (Fin.mk.inj (eA.injective hEq))
    · exfalso
      exact disjoint_left.1 hAB_disj (eA ⟨a.val, ha⟩).2 (hab ▸ (eB ⟨b.val - m, by omega⟩).2)
    · exfalso
      exact disjoint_left.1 hAB_disj (eA ⟨b.val, hb⟩).2 (hab.symm ▸ (eB ⟨a.val - m, by omega⟩).2)
    · have hEq : eB ⟨a.val - m, by omega⟩ = eB ⟨b.val - m, by omega⟩ := Subtype.ext hab
      have hval : a.val - m = b.val - m := Fin.mk.inj (eB.injective hEq)
      exact Fin.ext (by omega)
  have heStar_edges : ∀ k : Fin t, eStar k ∈ H.edges := fun k ↦ (hM j).1 (heStar_mem k)
  have heStar_disj : Pairwise (fun a b ↦ Disjoint (eStar a) (eStar b)) :=
    fun _ _ hab ↦ (hM j).2.1 (heStar_mem _) (heStar_mem _) (heStar_inj.ne hab)
  have hbase : ∃ idx : Fin m → Fin N, Function.Injective idx ∧
      ∀ a : Fin m, eStar ⟨a.val, lt_of_lt_of_le a.isLt hm_le⟩ ∈ M (idx a) := by
    let eFirst : Fin m → Finset V := fun a ↦ eStar ⟨a.val, lt_of_lt_of_le a.isLt hm_le⟩
    have heFirst_eq : ∀ a : Fin m, eFirst a = (eA a).1 := by
      intro a
      simp [eFirst, eStar]
    have hpos : ∀ a : Fin m, ∃ i, eFirst a ∈ M i := fun a ↦ ⟨j, heStar_mem _⟩
    have hsum : ∑ a : Fin m,
        (1 : ℚ) / ((Finset.univ.filter (fun i : Fin N ↦ eFirst a ∈ M i)).card : ℚ) ≤ 1 := by
      have hrew : ∑ a : Fin m,
          (1 : ℚ) / ((Finset.univ.filter (fun i : Fin N ↦ eFirst a ∈ M i)).card : ℚ) =
          ∑ e ∈ A,
            (1 : ℚ) / ((Finset.univ.filter (fun i : Fin N ↦ e ∈ M i)).card : ℚ) := by
        simp_rw [heFirst_eq]
        rw [← sum_coe_sort A]
        exact Fintype.sum_equiv eA _ _ (fun _ ↦ rfl)
      rw [hrew]
      exact hj_sum
    exact exists_distinct_colors_of_sum_inv_le_one M eFirst hpos hsum
  have hspread : ∀ k : Fin t, m ≤ k.val →
      ∃ G : Finset (Finset V), (∀ X ∈ G, ∃ i, X ∈ M i) ∧
        ∃ S ⊆ eStar k,
          (t * r + t) ^ r < G.card ∧
          G.card ≤ (G.filter (S ⊆ ·)).card * (t * r + t) ^ S.card ∧
          ∀ v, v ∉ S →
            (G.filter (insert v S ⊆ ·)).card * (t * r + t) ^ (S.card + 1) < G.card := by
    intro k hk
    have hk_not_lt : ¬ k.val < m := not_lt.2 hk
    have hk_Bset : eStar k ∈ Bset := by
      simp [eStar, hk_not_lt]
    have hk_sdiff : eStar k ∈ F \ F_end := by
      rw [mem_sdiff] at hk_Bset ⊢
      exact ⟨mem_biUnion.2 ⟨j, mem_univ j, hk_Bset.1⟩, hk_Bset.2⟩
    obtain ⟨G, hG_sub, S, hS_sub, hG_gt, _, hG_sp, hG_mx⟩ := hF_end_cov (eStar k) hk_sdiff
    refine ⟨G, fun X hX ↦ ?_, S, hS_sub, hG_gt, hG_sp, hG_mx⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 (hG_sub hX)
    exact ⟨i, hi⟩
  obtain ⟨idx, e, hinj, hmem, hdisj⟩ :=
    exists_partial_rainbowMatching_of_spread_decomp H M hM hr ht eStar heStar_edges heStar_disj
      hm_le hbase hspread t hm_le (le_refl t)
  refine ⟨idx, e, hinj, hmem, fun a b hab ↦ ?_⟩
  simpa [a.isLt, b.isLt] using hdisj hab

end Papers.arxiv_2212_07580
