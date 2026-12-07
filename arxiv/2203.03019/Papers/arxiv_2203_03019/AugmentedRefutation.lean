module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Daneshpajouh, "A counterexample
   to a conjecture on the chromatic number of r-stable Kneser hypergraphs", arXiv:2203.03019 (v2),
   https://arxiv.org/abs/2203.03019. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03019.AugmentedFamily

/-!
# Exact Defect, Refutation of the Nonempty-`r`-Stable Conjecture, and Almost-`r`-Stable Evaluation

This module completes the analysis of `daneshpajouhHypergraph r` on `Fin (r * (2 * r - 1))` from
Hamid Reza Daneshpajouh, *A counterexample to a conjecture on the chromatic number of $r$-stable
Kneser hypergraphs* (`arXiv:2203.03019v2`) under standard Lean axioms.

We establish:
1. **Wrap-around clique block `C` and exact `r`-colorability defect**: `strideWrapBlock r` has
   cardinality `r + 1` and forms a `2`-edge clique in `daneshpajouhHypergraph r` disjoint from the
   unique at-most-`(r - 1)`-element hitting set of the interval blocks `strideIntervalBlock r i`,
   yielding `r ≤ (daneshpajouhHypergraph r).colorabilityDefect r` and the exact evaluation
   `(daneshpajouhHypergraph r).colorabilityDefect r = r`.
2. **Second proposition and refutation of the nonempty-`r`-stable conjecture**: for every `2 ≤ r`,
   `daneshpajouhHypergraph r` violates `FrickStableKneserBound r`, refuting
   `FrickNonemptyStableKneserConjecture`.
3. **Almost-`r`-stable comparison and `r = 3` (`n = 15`) check**: for `2 ≤ r`,
   `((daneshpajouhHypergraph r).almostSStableSub r).kneserHypergraph r` has chromatic number `2`,
   so `daneshpajouhHypergraph r` (`3 ≤ r`) satisfies `DaneshpajouhAlmostStableBound` and attains
   equality `1` in the conditional defect-slack bound, jointly verified at `r = 3` (`n = 15`).

## Main declarations

- **Wrap-around block and exact `r`-colorability defect**: `ncard_strideWrapBlock`,
  `two_subset_mem_daneshpajouhHypergraph_of_subset_strideWrapBlock`,
  `le_colorabilityDefect_daneshpajouhHypergraph`, `colorabilityDefect_daneshpajouhHypergraph`.
- **Second proposition and refutation**:
  `colorabilityDefect_ge_and_chromaticNumber_daneshpajouhHypergraph`,
  `not_frickStableKneserBound_daneshpajouhHypergraph`, `not_frickNonemptyStableKneserConjecture`.
- **Almost-`r`-stable comparison and `r = 3` counterexample**:
  `chromaticNumber_kneserHypergraph_almostSStableSub_daneshpajouhHypergraph`,
  `daneshpajouhAlmostStableBound_daneshpajouhHypergraph`,
  `ceil_colorabilityDefect_sub_chromaticNum_daneshpajouhHypergraph`,
  `daneshpajouhHypergraph_three_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2203.03019v2`):
  - Nonempty-`r`-stable conjecture motivation and second proposition (lines 148–155):
    `colorabilityDefect_ge_and_chromaticNumber_daneshpajouhHypergraph`,
    `not_frickStableKneserBound_daneshpajouhHypergraph`,
    `not_frickNonemptyStableKneserConjecture`.
  - Wrap-around clique block `C` and `cd_r(\mathcal{F}) \ge r` (lines 163–174):
    `ncard_strideWrapBlock`, `two_subset_mem_daneshpajouhHypergraph_of_subset_strideWrapBlock`,
    `le_colorabilityDefect_daneshpajouhHypergraph`, `colorabilityDefect_daneshpajouhHypergraph`.
  - Almost-`r`-stable conjecture comparison and slack equality (lines 179–201):
    `chromaticNumber_kneserHypergraph_almostSStableSub_daneshpajouhHypergraph`,
    `daneshpajouhAlmostStableBound_daneshpajouhHypergraph`,
    `ceil_colorabilityDefect_sub_chromaticNum_daneshpajouhHypergraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_03019

open Hypergraph
open scoped Finset Hypergraph

private lemma mul_lt_stride_bound {r j : ℕ} (hr : 1 ≤ r) (hj : j < 2 * r - 1) :
    j * r < r * (2 * r - 1) := by
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_left hj hr

/-! ### 1. Wrap-Around Clique Block `C` and Exact `r`-Colorability Defect -/

section WrapBlockAndDefect

/-- For `2 ≤ r`, `strideWrapBlock r` has cardinality `r + 1`. -/
theorem ncard_strideWrapBlock {r : ℕ} (hr : 2 ≤ r) : (strideWrapBlock r).ncard = r + 1 := by
  have hsplit : r * (2 * r - 1) = (2 * r - 2) * r + r := by
    have : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    rw [mul_comm, this, Nat.add_one_mul]
  let f : Fin (r + 1) → Fin (r * (2 * r - 1)) := fun k ↦
    if hk : k.val < r then ⟨(2 * r - 2) * r + k.val, by omega⟩
    else ⟨0, Nat.mul_pos (by omega) (by omega)⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦ by
    have hval := congrArg Fin.val hEq
    by_cases h₁ : k₁.val < r <;> by_cases h₂ : k₂.val < r
    · simp only [f, h₁, ↓reduceDIte, h₂] at hval; exact Fin.ext (by omega)
    · simp only [f, h₁, ↓reduceDIte, h₂] at hval
      have hpos : 0 < (2 * r - 2) * r := Nat.mul_pos (by omega) (by omega)
      omega
    · simp only [f, h₁, ↓reduceDIte, h₂] at hval
      have hpos : 0 < (2 * r - 2) * r := Nat.mul_pos (by omega) (by omega)
      omega
    · exact Fin.ext (by have := k₁.2; have := k₂.2; omega)
  have hrange : Set.range f = strideWrapBlock r := by
    ext x
    simp only [Set.mem_range, mem_strideWrapBlock_iff]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k.val < r
      · left; simp [f, hk]
      · right; simp [f, hk]
    · rintro (hge | h0)
      · have hxlt : x.val < (2 * r - 2) * r + r := hsplit ▸ x.2
        have hdiff : x.val - (2 * r - 2) * r < r := by omega
        refine ⟨⟨x.val - (2 * r - 2) * r, by omega⟩, ?_⟩
        simp only [f, hdiff, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      · refine ⟨⟨r, Nat.lt_succ_self r⟩, ?_⟩
        simp only [f, lt_irrefl, ↓reduceDIte]
        exact Fin.ext h0.symm
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

/-- For `2 ≤ r`, every `2`-element subset of `strideWrapBlock r` belongs to
`E(daneshpajouhHypergraph r)`. -/
theorem two_subset_mem_daneshpajouhHypergraph_of_subset_strideWrapBlock {r : ℕ} (hr : 2 ≤ r)
    {e : Set (Fin (r * (2 * r - 1)))} (he_sub : e ⊆ strideWrapBlock r)
    (he_card : e.ncard = 2) : e ∈ E(daneshpajouhHypergraph r) := by
  obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp he_card
  have hmain : ∀ {a b : Fin (r * (2 * r - 1))}, a ≠ b → a < b →
      ({a, b} : Set (Fin (r * (2 * r - 1)))) ⊆ strideWrapBlock r →
      ({a, b} : Set (Fin (r * (2 * r - 1)))) ∈ E(daneshpajouhHypergraph r) := by
    intro a b hab hlt hsub
    have ha := mem_strideWrapBlock_iff.mp (hsub (Set.mem_insert a {b}))
    have hb := mem_strideWrapBlock_iff.mp
      (hsub (Set.mem_insert_of_mem a (Set.mem_singleton b)))
    have hlt_val : a.val < b.val := hlt
    have hsplit : r * (2 * r - 1) = (2 * r - 2) * r + r := by
      have : 2 * r - 1 = (2 * r - 2) + 1 := by omega
      rw [mul_comm, this, Nat.add_one_mul (2 * r - 2) r]
    have hb_lt : b.val < (2 * r - 2) * r + r := hsplit ▸ b.2
    rcases ha with ha_ge | ha_0
    · refine mem_daneshpajouhHypergraph_edgeSet_iff.mpr (Or.inl
        ((pair_mem_nonStableTwoHypergraph_edgeSet_iff hab).mpr (Or.inl ?_)))
      rw [abs_sub_comm, abs_of_nonneg (by omega)]
      omega
    · rcases hb with hb_ge | hb_0
      · rcases eq_or_lt_of_le hb_ge with hb_eq | hb_gt
        · refine mem_daneshpajouhHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr ?_))
          rw [Set.pair_comm, mem_strideWrapPair_iff_of_two_le hr]
          have hb' : b = ⟨(2 * r - 2) * r, by rw [mul_comm]; gcongr <;> omega⟩ :=
            Fin.ext hb_eq.symm
          have ha' : a = ⟨0, Nat.mul_pos (by omega) (by omega)⟩ := Fin.ext ha_0
          rw [hb', ha']
        · refine mem_daneshpajouhHypergraph_edgeSet_iff.mpr (Or.inl
            ((pair_mem_nonStableTwoHypergraph_edgeSet_iff hab).mpr (Or.inr ?_)))
          rw [ha_0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by omega)]
          omega
      · omega
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · exact hmain huv hlt he_sub
  · rw [Set.pair_comm] at he_sub ⊢
    exact hmain huv.symm hlt he_sub

/-- For `2 ≤ r`, `r ≤ (daneshpajouhHypergraph r).colorabilityDefect r`. -/
theorem le_colorabilityDefect_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    r ≤ (daneshpajouhHypergraph r).colorabilityDefect r := by
  obtain ⟨S, _, hScard, hcol⟩ :=
    exists_subset_ncard_eq_colorabilityDefect (hasNonemptyEdges_daneshpajouhHypergraph hr) r
  rw [← hScard]
  by_contra hlt
  have hS_card : S.ncard ≤ r - 1 := by omega
  have hhit : ∀ i, i + 2 < 2 * r → (strideIntervalBlock r i ∩ S).Nonempty := fun i hi ↦
    inter_nonempty_of_clique_subset (Set.subset_univ _) (Set.toFinite _)
      (ncard_strideIntervalBlock hi)
      (fun _ he_sub he_card ↦
        two_subset_mem_daneshpajouhHypergraph_of_subset_strideIntervalBlock he_sub he_card)
      hcol
  have hdisj := disjoint_strideWrapBlock_of_hitting_strideIntervalBlock hr hS_card hhit
  obtain ⟨x, hxC, hxS⟩ := inter_nonempty_of_clique_subset (Set.subset_univ _) (Set.toFinite _)
    (ncard_strideWrapBlock hr)
    (fun _ he_sub he_card ↦
      two_subset_mem_daneshpajouhHypergraph_of_subset_strideWrapBlock hr he_sub he_card)
    hcol
  exact hdisj.le_bot ⟨hxS, hxC⟩

private lemma not_mem_daneshpajouhHypergraph_of_lt_of_mod_eq {r : ℕ} (hr : 2 ≤ r)
    {u v : Fin (r * (2 * r - 1))} (hlt : u < v) (hmod : u.val % r = v.val % r)
    (huS : u.val ≠ 0 ∧ ∀ m < r - 1, u.val ≠ (2 * m + 1) * r)
    (hvS : v.val ≠ 0 ∧ ∀ m < r - 1, v.val ≠ (2 * m + 1) * r) :
    ({u, v} : Set (Fin (r * (2 * r - 1)))) ∉ E(daneshpajouhHypergraph r) := by
  have hlt_val : u.val < v.val := hlt
  have hstab : ({u, v} : Set (Fin (r * (2 * r - 1)))).IsSStable r := by
    refine (Set.isSStable_pair_iff hlt.ne).mpr ?_
    set q₁ := u.val / r
    set q₂ := v.val / r
    have hq₁ : r * q₁ + u.val % r = u.val := Nat.div_add_mod u.val r
    have hq₂ : r * q₂ + v.val % r = v.val := Nat.div_add_mod v.val r
    have hq₂_lt : q₂ < 2 * r - 1 := Nat.div_lt_of_lt_mul v.2
    have hq_lt : q₁ < q₂ := by
      by_contra hge
      have := Nat.mul_le_mul_left r (by omega : q₂ ≤ q₁)
      omega
    have hmul_sub : r * (q₂ - q₁) = r * q₂ - r * q₁ := Nat.mul_sub r q₂ q₁
    have hdiff : v.val - u.val = r * (q₂ - q₁) := by omega
    have hlo : r ≤ r * (q₂ - q₁) := Nat.le_mul_of_pos_right r (by omega)
    have hhi : r * (q₂ - q₁) + r ≤ r * (2 * r - 1) := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left r (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.sub_le q₂ q₁) hq₂_lt))
    rw [abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  rintro hmem
  rcases mem_daneshpajouhHypergraph_edgeSet_iff.mp hmem with hnon | hstep | hwrap
  · exact (mem_nonStableTwoHypergraph_edgeSet_iff.mp hnon).2 hstab
  · obtain ⟨i, hi, hEq⟩ := mem_strideStepPairs_iff.mp hstep
    have h0_mem : (⟨i * r, mul_lt_stride_bound (by omega) (by omega)⟩ :
        Fin (r * (2 * r - 1))) ∈ ({u, v} : Set (Fin (r * (2 * r - 1)))) := by
      rw [hEq]; exact Set.mem_insert _ _
    have h1_mem : (⟨(i + 1) * r, mul_lt_stride_bound (by omega) (by omega)⟩ :
        Fin (r * (2 * r - 1))) ∈ ({u, v} : Set (Fin (r * (2 * r - 1)))) := by
      rw [hEq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    by_cases hodd : i % 2 = 1
    · have hm : i / 2 < r - 1 := by omega
      have him : i = 2 * (i / 2) + 1 := by omega
      rcases h0_mem with hEq_u | hEq_v
      · exact huS.2 (i / 2) hm (by rw [← him]; exact (congrArg Fin.val hEq_u).symm)
      · exact hvS.2 (i / 2) hm
          (by rw [← him]; exact (congrArg Fin.val (Set.mem_singleton_iff.mp hEq_v)).symm)
    · have hm : i / 2 < r - 1 := by omega
      have him : i + 1 = 2 * (i / 2) + 1 := by omega
      rcases h1_mem with hEq_u | hEq_v
      · exact huS.2 (i / 2) hm (by rw [← him]; exact (congrArg Fin.val hEq_u).symm)
      · exact hvS.2 (i / 2) hm
          (by rw [← him]; exact (congrArg Fin.val (Set.mem_singleton_iff.mp hEq_v)).symm)
  · obtain ⟨_, hEq⟩ := mem_strideWrapPair_iff.mp hwrap
    have h0_mem : (⟨0, Nat.mul_pos (by omega) (by omega)⟩ :
        Fin (r * (2 * r - 1))) ∈ ({u, v} : Set (Fin (r * (2 * r - 1)))) := by
      rw [hEq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases h0_mem with hEq_u | hEq_v
    · exact huS.1 (congrArg Fin.val hEq_u).symm
    · exact hvS.1 (congrArg Fin.val (Set.mem_singleton_iff.mp hEq_v)).symm

/-- For `2 ≤ r`, `(daneshpajouhHypergraph r).colorabilityDefect r = r`. -/
theorem colorabilityDefect_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    (daneshpajouhHypergraph r).colorabilityDefect r = r := by
  refine le_antisymm ?_ (le_colorabilityDefect_daneshpajouhHypergraph hr)
  let S₀ : Set (Fin (r * (2 * r - 1))) :=
    {x | x.val = 0 ∨ ∃ m < r - 1, x.val = (2 * m + 1) * r}
  let ψ : Fin r → Fin (r * (2 * r - 1)) := fun k ↦
    if hk : k.val = 0 then ⟨0, Nat.mul_pos (by omega) (by omega)⟩
    else ⟨(2 * (k.val - 1) + 1) * r, mul_lt_stride_bound (by omega) (by omega)⟩
  have hψ_inj : Function.Injective ψ := fun k₁ k₂ hEq ↦ by
    have hval := congrArg Fin.val hEq
    by_cases h₁ : k₁.val = 0 <;> by_cases h₂ : k₂.val = 0
    · exact Fin.ext (h₁.trans h₂.symm)
    · simp only [ψ, h₁, ↓reduceDIte, h₂] at hval
      have hpos := Nat.mul_pos (by omega : 0 < 2 * (k₂.val - 1) + 1) (by omega : 0 < r)
      omega
    · simp only [ψ, h₁, ↓reduceDIte, h₂] at hval
      have hpos := Nat.mul_pos (by omega : 0 < 2 * (k₁.val - 1) + 1) (by omega : 0 < r)
      omega
    · simp only [ψ, h₁, ↓reduceDIte, h₂] at hval
      have hmul := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hval
      exact Fin.ext (by omega)
  have hrange : Set.range ψ = S₀ := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, S₀]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k.val = 0
      · left; simp [ψ, hk]
      · right; refine ⟨k.val - 1, by have := k.2; omega, ?_⟩
        simp [ψ, hk]
    · rintro (h0 | ⟨m, hm, hxm⟩)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [ψ, ↓reduceDIte]
        exact Fin.ext h0.symm
      · refine ⟨⟨m + 1, by omega⟩, ?_⟩
        simp only [ψ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
  have hS₀_ncard : S₀.ncard = r := by
    rw [← hrange, Set.ncard_range_of_injective hψ_inj, Nat.card_fin]
  refine (colorabilityDefect_le_ncard_of_colorable (H := daneshpajouhHypergraph r)
    (Set.subset_univ S₀) ?_).trans_eq hS₀_ncard
  let H' := (daneshpajouhHypergraph r).deleteVertices S₀
  refine ⟨fun u ↦ ⟨u.1.val % r, Nat.mod_lt _ (by omega)⟩, fun e he ↦ ?_⟩
  obtain ⟨heF, hedisj⟩ := mem_deleteVertices_edgeSet_iff.mp he
  obtain ⟨u, v, huv, rfl⟩ :=
    Set.ncard_eq_two.mp ((isUniform_daneshpajouhHypergraph hr).ncard_eq heF)
  have hu_mem : u ∈ ({u, v} : Set (Fin (r * (2 * r - 1)))) := Set.mem_insert u {v}
  have hv_mem : v ∈ ({u, v} : Set (Fin (r * (2 * r - 1)))) :=
    Set.mem_insert_of_mem u (Set.mem_singleton v)
  let u' : V(H') := ⟨u, H'.mem_vertexSet_of_mem_edgeSet he hu_mem⟩
  let v' : V(H') := ⟨v, H'.mem_vertexSet_of_mem_edgeSet he hv_mem⟩
  refine ⟨u', hu_mem, v', hv_mem, fun hEq ↦ ?_⟩
  have hmod : u.val % r = v.val % r := congrArg Fin.val hEq
  have huS : u.val ≠ 0 ∧ ∀ m < r - 1, u.val ≠ (2 * m + 1) * r :=
    ⟨fun h ↦ hedisj.le_bot ⟨hu_mem, Or.inl h⟩,
      fun m hm h ↦ hedisj.le_bot ⟨hu_mem, Or.inr ⟨m, hm, h⟩⟩⟩
  have hvS : v.val ≠ 0 ∧ ∀ m < r - 1, v.val ≠ (2 * m + 1) * r :=
    ⟨fun h ↦ hedisj.le_bot ⟨hv_mem, Or.inl h⟩,
      fun m hm h ↦ hedisj.le_bot ⟨hv_mem, Or.inr ⟨m, hm, h⟩⟩⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact not_mem_daneshpajouhHypergraph_of_lt_of_mod_eq hr hlt hmod huS hvS heF
  · rw [Set.pair_comm] at heF
    exact not_mem_daneshpajouhHypergraph_of_lt_of_mod_eq hr hgt hmod.symm hvS huS heF

end WrapBlockAndDefect

/-! ### 2. Second Main Proposition and Disproof of Nonempty-`r`-Stable Conjecture -/

section Refutation

/-- **Second Main Proposition**: for `2 ≤ r`, `daneshpajouhHypergraph r` satisfies
`r ≤ (daneshpajouhHypergraph r).colorabilityDefect r` and
`(((daneshpajouhHypergraph r).sStableSub r).kneserHypergraph r).chromaticNumber = 1`. -/
theorem colorabilityDefect_ge_and_chromaticNumber_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    r ≤ (daneshpajouhHypergraph r).colorabilityDefect r ∧
      (((daneshpajouhHypergraph r).sStableSub r).kneserHypergraph r).chromaticNumber = 1 :=
  ⟨le_colorabilityDefect_daneshpajouhHypergraph hr,
    chromaticNumber_kneserHypergraph_sStableSub_daneshpajouhHypergraph hr⟩

/-- For every `2 ≤ r`, `daneshpajouhHypergraph r` violates `FrickStableKneserBound r`. -/
theorem not_frickStableKneserBound_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    ¬ FrickStableKneserBound r (daneshpajouhHypergraph r) := by
  rw [frickStableKneserBound_iff_forall_colorable hr]
  intro hbound
  have hcol1 : (((daneshpajouhHypergraph r).sStableSub r).kneserHypergraph r).Colorable 1 := by
    rw [← chromaticNumber_le_iff_colorable,
      chromaticNumber_kneserHypergraph_sStableSub_daneshpajouhHypergraph hr]
    rfl
  have hle := (le_colorabilityDefect_daneshpajouhHypergraph hr).trans (hbound 1 hcol1)
  omega

/-- **Disproof of the nonempty-`r`-stable Frick conjecture**
(`¬ FrickNonemptyStableKneserConjecture`), witnessed at `r = 3` (`n = 15`). -/
theorem not_frickNonemptyStableKneserConjecture : ¬ FrickNonemptyStableKneserConjecture := by
  intro hconj
  exact not_frickStableKneserBound_daneshpajouhHypergraph (r := 3) (by decide)
    (hconj (3 * (2 * 3 - 1)) 3 (by decide) (daneshpajouhHypergraph 3) rfl
      (hasNonemptyEdges_daneshpajouhHypergraph (by decide))
      (nonempty_sStableSub_daneshpajouhHypergraph (by decide)))

end Refutation

/-! ### 3. Almost-`r`-Stable Comparison and Concrete `r = 3` (`n = 15`) Check -/

section AlmostStableAndConcreteCheck

/-- For `2 ≤ r`, the `r`-uniform Kneser hypergraph on
`(daneshpajouhHypergraph r).almostSStableSub r` has extended chromatic number `2`. -/
theorem chromaticNumber_kneserHypergraph_almostSStableSub_daneshpajouhHypergraph {r : ℕ}
    (hr : 2 ≤ r) :
    (((daneshpajouhHypergraph r).almostSStableSub r).kneserHypergraph r).chromaticNumber = 2 := by
  have hle2 :
      (((daneshpajouhHypergraph r).almostSStableSub r).kneserHypergraph r).chromaticNumber ≤
        ((2 : ℕ) : ℕ∞) := by
    have hstep := chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one (r := r) (s := r)
      (daneshpajouhHypergraph r) (by omega) le_rfl
    rwa [chromaticNumber_kneserHypergraph_sStableSub_daneshpajouhHypergraph hr] at hstep
  have hsplit : r * (2 * r - 1) = (2 * r - 2) * r + r := by
    have : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    rw [mul_comm, this, Nat.add_one_mul (2 * r - 2) r]
  have h2r : 2 * r ≤ r * (2 * r - 1) := by
    rw [mul_comm 2 r]
    exact Nat.mul_le_mul_left r (by omega)
  let P₀ : Set (Fin (r * (2 * r - 1))) :=
    {⟨0, Nat.mul_pos (by omega) (by omega)⟩, ⟨r * (2 * r - 1) - 1, by omega⟩}
  let Q : Fin (r - 1) → Set (Fin (r * (2 * r - 1))) := fun m ↦
    {⟨(2 * m.val + 1) * r, mul_lt_stride_bound (by omega) (by omega)⟩,
      ⟨(2 * m.val + 2) * r, mul_lt_stride_bound (by omega) (by omega)⟩}
  let f : Fin r → Set (Fin (r * (2 * r - 1))) := fun k ↦
    if hk : k.val = 0 then P₀ else Q ⟨k.val - 1, by omega⟩
  have hP₀_mem : P₀ ∈ E((daneshpajouhHypergraph r).almostSStableSub r) := by
    have hne : (⟨0, Nat.mul_pos (by omega) (by omega)⟩ : Fin (r * (2 * r - 1))) ≠
        ⟨r * (2 * r - 1) - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have hdiff : |(0 : ℤ) - ((r * (2 * r - 1) - 1 : ℕ) : ℤ)| =
        ((r * (2 * r - 1) - 1 : ℕ) : ℤ) := by
      rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mem_almostSStableSub_edgeSet_iff.mpr ⟨?_, ?_⟩
    · refine mem_daneshpajouhHypergraph_edgeSet_iff.mpr (Or.inl
        ((pair_mem_nonStableTwoHypergraph_edgeSet_iff hne).mpr (Or.inr ?_)))
      change ((r * (2 * r - 1) : ℕ) : ℤ) - (r : ℤ) <
        |(0 : ℤ) - ((r * (2 * r - 1) - 1 : ℕ) : ℤ)|
      rw [hdiff]; omega
    · refine (Set.isAlmostSStable_pair_iff hne).mpr ?_
      change (r : ℤ) ≤ |(0 : ℤ) - ((r * (2 * r - 1) - 1 : ℕ) : ℤ)|
      rw [hdiff]; omega
  have hQ_mem : ∀ m : Fin (r - 1),
      Q m ∈ E((daneshpajouhHypergraph r).almostSStableSub r) := fun m ↦ by
    have hstep : Q m ∈ strideStepPairs r :=
      mem_strideStepPairs_iff.mpr ⟨2 * m.val + 1, by have := m.2; omega, rfl⟩
    exact mem_almostSStableSub_edgeSet_iff.mpr
      ⟨mem_daneshpajouhHypergraph_edgeSet_iff.mpr (Or.inr (Or.inl hstep)),
        (isSStable_of_mem_strideStepPairs hr hstep).isAlmostSStable⟩
  have hf_mem : ∀ k : Fin r, f k ∈ E((daneshpajouhHypergraph r).almostSStableSub r) := fun k ↦ by
    by_cases hk : k.val = 0
    · simp only [f, hk, ↓reduceDIte]; exact hP₀_mem
    · simp only [f, hk, ↓reduceDIte]; exact hQ_mem _
  have hdisj_PQ : ∀ m : Fin (r - 1), Disjoint P₀ (Q m) := fun m ↦ by
    refine Set.disjoint_left.mpr fun x hxP hxQ ↦ ?_
    have hm_le : (2 * m.val + 2) * r ≤ (2 * r - 2) * r :=
      Nat.mul_le_mul_right r (by have := m.2; omega)
    have hm_lt : (2 * m.val + 1) * r < (2 * m.val + 2) * r :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hm_pos : 0 < (2 * m.val + 1) * r := Nat.mul_pos (by omega) (by omega)
    rcases hxP with hPx | hPx <;> rcases hxQ with hQx | hQx
    · have h1 := congrArg Fin.val hPx; have h2 := congrArg Fin.val hQx; dsimp at h1 h2; omega
    · have h1 := congrArg Fin.val hPx
      have h2 := congrArg Fin.val (Set.mem_singleton_iff.mp hQx); dsimp at h1 h2; omega
    · have h1 := congrArg Fin.val (Set.mem_singleton_iff.mp hPx)
      have h2 := congrArg Fin.val hQx; dsimp at h1 h2; omega
    · have h1 := congrArg Fin.val (Set.mem_singleton_iff.mp hPx)
      have h2 := congrArg Fin.val (Set.mem_singleton_iff.mp hQx); dsimp at h1 h2; omega
  have hdisj_QQ : ∀ {m₁ m₂ : Fin (r - 1)}, m₁ < m₂ → Disjoint (Q m₁) (Q m₂) := by
    intro m₁ m₂ hm
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hlt_mul : (2 * m₁.val + 2) * r < (2 * m₂.val + 1) * r :=
      Nat.mul_lt_mul_of_pos_right (by have : m₁.val < m₂.val := hm; omega) (by omega)
    have h1 : (2 * m₁.val + 1) * r < (2 * m₁.val + 2) * r :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2 : (2 * m₂.val + 1) * r < (2 * m₂.val + 2) * r :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rcases hx₁ with ha | ha <;> rcases hx₂ with hb | hb
    · have e1 := congrArg Fin.val ha; have e2 := congrArg Fin.val hb; dsimp at e1 e2; omega
    · have e1 := congrArg Fin.val ha
      have e2 := congrArg Fin.val (Set.mem_singleton_iff.mp hb); dsimp at e1 e2; omega
    · have e1 := congrArg Fin.val (Set.mem_singleton_iff.mp ha)
      have e2 := congrArg Fin.val hb; dsimp at e1 e2; omega
    · have e1 := congrArg Fin.val (Set.mem_singleton_iff.mp ha)
      have e2 := congrArg Fin.val (Set.mem_singleton_iff.mp hb); dsimp at e1 e2; omega
  have hf_disj : ∀ {k₁ k₂ : Fin r}, k₁ ≠ k₂ → Disjoint (f k₁) (f k₂) := by
    intro k₁ k₂ hne
    by_cases h₁ : k₁.val = 0 <;> by_cases h₂ : k₂.val = 0
    · exact (hne (Fin.ext (h₁.trans h₂.symm))).elim
    · simp only [f, h₁, ↓reduceDIte, h₂]; exact hdisj_PQ _
    · simp only [f, h₁, ↓reduceDIte, h₂]; exact (hdisj_PQ _).symm
    · simp only [f, h₁, ↓reduceDIte, h₂]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hdisj_QQ (Fin.mk_lt_mk.mpr (by omega))
      · exact (hdisj_QQ (Fin.mk_lt_mk.mpr (by omega))).symm
  have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦ by
    by_contra hne
    have hd := hf_disj hne
    rw [hEq] at hd
    by_cases h₂ : k₂.val = 0
    · have hx : (⟨0, Nat.mul_pos (by omega) (by omega)⟩ : Fin (r * (2 * r - 1))) ∈ f k₂ := by
        simp only [f, h₂, ↓reduceDIte]; exact Set.mem_insert _ _
      exact hd.le_bot ⟨hx, hx⟩
    · have hx : (⟨(2 * (k₂.val - 1) + 1) * r, mul_lt_stride_bound (by omega) (by omega)⟩ :
          Fin (r * (2 * r - 1))) ∈ f k₂ := by
        simp only [f, h₂, ↓reduceDIte]; exact Set.mem_insert _ _
      exact hd.le_bot ⟨hx, hx⟩
  have hedge : Set.range f ∈
      E(((daneshpajouhHypergraph r).almostSStableSub r).kneserHypergraph r) := by
    refine mem_kneserHypergraph_edgeSet_iff.mpr ⟨?_, Set.toFinite _, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact hf_mem k
    · rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      exact hf_disj fun h ↦ hne (congrArg f h)
  have hnot1 :
      ¬ (((daneshpajouhHypergraph r).almostSStableSub r).kneserHypergraph r).Colorable 1 :=
    fun h1 ↦ (colorable_one_iff.mp h1 ▸ hedge).elim
  refine le_antisymm hle2 ?_
  rw [le_chromaticNumber_iff_colorable]
  intro m hm
  rcases m with _ | _ | m
  · have hbot := colorable_zero_iff.mp hm
    have hE0 : E(((daneshpajouhHypergraph r).almostSStableSub r).kneserHypergraph r) = ∅ := by
      simp [hbot]
    exact False.elim (by rw [hE0] at hedge; exact hedge)
  · exact False.elim (hnot1 hm)
  · exact_mod_cast Nat.le_add_left 2 m

/-- For `3 ≤ r`, `daneshpajouhHypergraph r` satisfies `DaneshpajouhAlmostStableBound r`. -/
theorem daneshpajouhAlmostStableBound_daneshpajouhHypergraph {r : ℕ} (hr : 3 ≤ r) :
    DaneshpajouhAlmostStableBound r (daneshpajouhHypergraph r) := by
  rw [daneshpajouhAlmostStableBound_iff_colorabilityDefect_le (by omega),
    colorabilityDefect_daneshpajouhHypergraph (by omega)]
  have hnum : (((daneshpajouhHypergraph r).almostSStableSub r).kneserHypergraph r).chromaticNum =
      2 := by
    rw [chromaticNum_def,
      chromaticNumber_kneserHypergraph_almostSStableSub_daneshpajouhHypergraph (by omega)]
    rfl
  rw [hnum]
  omega

/-- For `2 ≤ r`, `daneshpajouhHypergraph r` attains exact equality `1` in the closing-remark
slack bound `⌈cd_r / (r - 1)⌉ - χ(KG^r(G_{r-stab})) = 1`. -/
theorem ceil_colorabilityDefect_sub_chromaticNum_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    ⌈((daneshpajouhHypergraph r).colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉ -
      ((((daneshpajouhHypergraph r).sStableSub r).kneserHypergraph r).chromaticNum : ℤ) = 1 := by
  rw [colorabilityDefect_daneshpajouhHypergraph hr]
  have hchr :
      (((daneshpajouhHypergraph r).sStableSub r).kneserHypergraph r).chromaticNum = 1 := by
    rw [chromaticNum_def, chromaticNumber_kneserHypergraph_sStableSub_daneshpajouhHypergraph hr]
    rfl
  rw [hchr]
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show 0 < (r : ℤ) - 1 by omega)
  have hceil : ⌈(r : ℚ) / ((r : ℚ) - 1)⌉ = 2 := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hr_pos]; norm_num
    · rw [div_le_iff₀ hr_pos]
      have : (2 : ℚ) ≤ (r : ℚ) := Nat.ofNat_le_cast.mpr hr
      norm_num; linarith
  rw [hceil]
  norm_num

/-- Concrete `r = 3` (`n = 15`) counterexample: `daneshpajouhHypergraph 3` has `V = Set.univ`,
nonempty hyperedges, nonempty `3`-stable subhypergraph, `3`-colorability defect `3`, `3`-stable
Kneser chromatic number `1`, violates `FrickStableKneserBound 3`, and satisfies
`DaneshpajouhAlmostStableBound 3`. -/
theorem daneshpajouhHypergraph_three_counterexample :
    (3 : ℕ) ≤ 3 ∧
      V(daneshpajouhHypergraph 3) = Set.univ ∧
      (daneshpajouhHypergraph 3).HasNonemptyEdges ∧
      E((daneshpajouhHypergraph 3).sStableSub 3).Nonempty ∧
      (daneshpajouhHypergraph 3).colorabilityDefect 3 = 3 ∧
      (((daneshpajouhHypergraph 3).sStableSub 3).kneserHypergraph 3).chromaticNumber = 1 ∧
      ¬ FrickStableKneserBound 3 (daneshpajouhHypergraph 3) ∧
      DaneshpajouhAlmostStableBound 3 (daneshpajouhHypergraph 3) :=
  ⟨le_rfl, rfl, hasNonemptyEdges_daneshpajouhHypergraph (by decide),
    nonempty_sStableSub_daneshpajouhHypergraph (by decide),
    colorabilityDefect_daneshpajouhHypergraph (by decide),
    chromaticNumber_kneserHypergraph_sStableSub_daneshpajouhHypergraph (by decide),
    not_frickStableKneserBound_daneshpajouhHypergraph (by decide),
    daneshpajouhAlmostStableBound_daneshpajouhHypergraph (by decide)⟩

end AlmostStableAndConcreteCheck

end Papers.arxiv_2203_03019
