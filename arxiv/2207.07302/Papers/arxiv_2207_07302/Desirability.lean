module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Vito Fragnelli, Stefano
   Moretti, "Lexicographic Ranking based on Minimal Winning Coalitions", arXiv:2207.07302 (v2),
   https://arxiv.org/abs/2207.07302. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07302.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Desirable Monotonicity and the LRM Solution

This module formalizes the desirability analysis of Section 3 of Michele
Aleandri, Vito Fragnelli, and Stefano Moretti, *Lexicographic Ranking based on Minimal Winning
Coalitions* (`arXiv:2207.07302v2`), building on `Papers.arxiv_2207_07302.Defs` and
`GameTheory.Coalition.SimpleGame` (while Example 3 `\label{ex:LRM1}` is formalized in the sibling
module `Papers.arxiv_2207_07302.Section2Examples`):

- **Desirable Monotonicity (DM)** (Property 1 `\label{PD}`): `SatisfiesDesirableMonotonicity`,
  `satisfiesDesirableMonotonicity_def`, `satisfiesDesirableMonotonicity_iff`.
- **Proposition 1 and Remark 1**: proof that
  $R_{\boldsymbol{l}}$ satisfies Desirable Monotonicity
  (`satisfiesDesirableMonotonicity_lrmSolution`), coincides with Isbell's desirability relation
  whenever desirability is total (`lrmSolution_iff_desirable_of_total`), and is monotonic with
  respect to weights on weighted majority games (`SimpleGame.desirable_of_isWeightedMajorityGame`,
  `SimpleGame.total_desirable_of_isWeightedMajorityGame`,
  `SimpleGame.lrmSolution_of_isWeightedMajorityGame`,
  `SimpleGame.lrmSolution_iff_desirable_of_isWeightedMajority`).
- **Example 4**: weighted majority game with weights $(4, 2, 1, 1, 1)$ and
  quota $q = 6$ showing that PGI and DPI violate Desirable Monotonicity while LRM coincides with
  $\succeq^v$ (`example4Game`, `not_satisfiesDesirableMonotonicity_publicGoodIndex`,
  `not_satisfiesDesirableMonotonicity_deeganPackelIndex`, `lrm_eq_desirable_example4Game`).

## Formalization Notes

None in Section 3.
-/

namespace Papers.arxiv_2207_07302

open Finset

public section

/-! ### 1. Desirable Monotonicity (Property 1 `\label{PD}`) -/

/-- Property 1 (`\label{PD}`, Desirable Monotonicity (DM),
`main.tex`, lines 352–361): a ranking solution $R$ satisfies
Desirable Monotonicity if $i \sim^v j \implies i \, I^v \, j$ and
$i \succ^v j \implies i \, P^v \, j$ for every simple game $v \in \mathcal{SG}^N$ and all
$i, j \in N$. -/
def SatisfiesDesirableMonotonicity {N : Type*} [Fintype N] [DecidableEq N]
    (R : RankingSolution N) : Prop :=
  ∀ (v : SimpleGame N) (i j : N),
    (v.EquallyDesirable i j → (R v).Indiff i j) ∧
    (v.StrictlyDesirable i j → (R v).Strict i j)

/-- Definitional expansion of `SatisfiesDesirableMonotonicity`. -/
theorem satisfiesDesirableMonotonicity_def {N : Type*} [Fintype N] [DecidableEq N]
    (R : RankingSolution N) :
    SatisfiesDesirableMonotonicity R =
      (∀ (v : SimpleGame N) (i j : N),
        (v.EquallyDesirable i j → (R v).Indiff i j) ∧
        (v.StrictlyDesirable i j → (R v).Strict i j)) := by
  rfl

/-- Logical characterization of `SatisfiesDesirableMonotonicity`. -/
@[simp, grind =]
theorem satisfiesDesirableMonotonicity_iff {N : Type*} [Fintype N] [DecidableEq N]
    {R : RankingSolution N} :
    SatisfiesDesirableMonotonicity R ↔
      ∀ (v : SimpleGame N) (i j : N),
        (v.EquallyDesirable i j → (R v).Indiff i j) ∧
        (v.StrictlyDesirable i j → (R v).Strict i j) := by
  rw [satisfiesDesirableMonotonicity_def]

/-! ### 2. Proposition 1 and Remark 1 -/

section Proposition1

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Decomposition of `v.sizeCount i k` into coalitions of size `k` in `v.minWinningCoalitions`
containing both `i` and `j` plus coalitions containing `i` and not `j`. -/
theorem SimpleGame.sizeCount_eq_both_add_only (v : SimpleGame N) (i j : N) (k : ℕ) :
    v.sizeCount i k =
      (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = k).card +
      (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∉ W ∧ W.card = k).card := by
  rw [SimpleGame.sizeCount_eq_card_filter]
  have hsplit :
      (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ W.card = k) =
        (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = k) ∪
        (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∉ W ∧ W.card = k) := by
    ext W
    simp only [mem_union, mem_filter]
    by_cases hj : j ∈ W <;> simp [hj]
  have hdisj : Disjoint
      (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = k)
      (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∉ W ∧ W.card = k) := by
    rw [disjoint_filter]
    intro W _ h1 h2
    exact h2.2.1 h1.2.1
  rw [hsplit, card_union_of_disjoint hdisj]

/-- For `i ≠ j`, bijection between `{W ∈ v.minWinningCoalitions : i ∈ W ∧ j ∉ W ∧ W.card = k}` and
`{S : Finset N : i ∉ S ∧ j ∉ S ∧ S.card + 1 = k ∧ S ∪ {i} ∈ v.minWinningCoalitions}`. -/
theorem SimpleGame.card_minWinningCoalitions_only_eq (v : SimpleGame N) {i j : N} (hij : i ≠ j)
    (k : ℕ) :
    (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∉ W ∧ W.card = k).card =
      (Finset.univ.filter fun S : Finset N ↦
        i ∉ S ∧ j ∉ S ∧ S.card + 1 = k ∧ S ∪ {i} ∈ v.minWinningCoalitions).card := by
  refine card_bij (fun W _ ↦ W \ {i}) ?_ ?_ ?_
  · intro W hW
    simp only [mem_filter, mem_univ, true_and] at hW ⊢
    rcases hW with ⟨hWm, hiW, hjW, hcard⟩
    have hi_sdiff : i ∉ W \ {i} := by simp
    have hj_sdiff : j ∉ W \ {i} := fun h ↦ hjW (mem_sdiff.mp h).1
    have hunion : (W \ {i}) ∪ {i} = W := sdiff_union_of_subset (singleton_subset_iff.mpr hiW)
    have hcard_sdiff : (W \ {i}).card + 1 = k := by
      have hc := card_union_of_disjoint (disjoint_singleton_right.mpr hi_sdiff)
      rw [hunion, card_singleton] at hc
      omega
    exact ⟨hi_sdiff, hj_sdiff, hcard_sdiff, hunion.symm ▸ hWm⟩
  · intro W₁ hW₁ W₂ hW₂ hEq
    simp only [mem_filter] at hW₁ hW₂
    have h1 : (W₁ \ {i}) ∪ {i} = W₁ := sdiff_union_of_subset (singleton_subset_iff.mpr hW₁.2.1)
    have h2 : (W₂ \ {i}) ∪ {i} = W₂ := sdiff_union_of_subset (singleton_subset_iff.mpr hW₂.2.1)
    rw [← h1, ← h2, hEq]
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    rcases hS with ⟨hiS, hjS, hcard, hSi⟩
    refine ⟨S ∪ {i}, ?_, ?_⟩
    · simp only [mem_filter]
      have hcard_Si : (S ∪ {i}).card = k := by
        rw [card_union_of_disjoint (disjoint_singleton_right.mpr hiS), card_singleton]
        exact hcard
      refine ⟨hSi, mem_union_right S (mem_singleton_self i), ?_, hcard_Si⟩
      rw [mem_union, mem_singleton, not_or]
      exact ⟨hjS, hij.symm⟩
    · ext x
      simp only [mem_sdiff, mem_union, mem_singleton]
      exact ⟨fun ⟨hx, hxi⟩ ↦ hx.resolve_right hxi,
        fun hx ↦ ⟨Or.inl hx, fun hxi ↦ hiS (hxi ▸ hx)⟩⟩

/-- Key descent lemma for desirability on minimal winning coalitions: if $i \succeq^v j$,
$S \subseteq N \setminus \{i, j\}$, $S \cup \{j\} \in \mathcal{W}^v_{\min}$, and
$S \cup \{i\} \notin \mathcal{W}^v_{\min}$, then there exists a strict subset $T \subset S$
($|T| < |S|$) with $T \cup \{i\} \in \mathcal{W}^v_{\min}$ and
$T \cup \{j\} \notin \mathcal{W}^v_{\min}$. -/
theorem SimpleGame.exists_ssubset_minWinning_of_desirable {v : SimpleGame N} {i j : N}
    (hdes : v.Desirable i j) {S : Finset N} (hiS : i ∉ S) (hjS : j ∉ S)
    (hSj : S ∪ {j} ∈ v.minWinningCoalitions) (hSi : S ∪ {i} ∉ v.minWinningCoalitions) :
    ∃ T : Finset N, T ⊂ S ∧ i ∉ T ∧ j ∉ T ∧
      T ∪ {i} ∈ v.minWinningCoalitions ∧ T ∪ {j} ∉ v.minWinningCoalitions := by
  have hSi_win : S ∪ {i} ∈ v.winning :=
    (GameTheory.Coalition.SimpleGame.desirable_iff v i j).mp hdes S hiS hjS
      (v.winning_of_mem_minWinningCoalitions hSj)
  obtain ⟨W, hW, hWSi⟩ := v.mem_winning_iff_exists_mem_minWinningCoalitions.mp hSi_win
  have hW_ne : W ≠ S ∪ {i} := fun hEq ↦ hSi (hEq ▸ hW)
  have hiW : i ∈ W := by
    by_contra hiW
    have hWS : W ⊆ S := fun x hx ↦ by
      rcases mem_union.mp (hWSi hx) with hxS | hxi
      · exact hxS
      · exact False.elim (hiW (mem_singleton.mp hxi ▸ hx))
    have hWSj : W ⊂ S ∪ {j} := ssubset_of_subset_of_ne
      (hWS.trans subset_union_left)
      (fun hEq ↦ hjS (hWS (hEq ▸ mem_union_right S (mem_singleton_self j))))
    exact (GameTheory.Coalition.SimpleGame.mem_minWinningCoalitions.mp hSj).2 W hWSj
      (v.winning_of_mem_minWinningCoalitions hW)
  let T : Finset N := W \ {i}
  have hiT : i ∉ T := by simp [T]
  have hTS : T ⊆ S := fun x hx ↦ by
    rcases mem_union.mp (hWSi (mem_sdiff.mp hx).1) with hxS | hxi
    · exact hxS
    · exact False.elim ((mem_sdiff.mp hx).2 hxi)
  have hjT : j ∉ T := fun h ↦ hjS (hTS h)
  have hTi : T ∪ {i} = W := sdiff_union_of_subset (singleton_subset_iff.mpr hiW)
  have hTS_ssub : T ⊂ S := by
    refine ssubset_of_subset_of_ne hTS fun hEq ↦ hW_ne ?_
    rw [← hTi, hEq]
  have hTj_not : T ∪ {j} ∉ v.minWinningCoalitions := by
    intro hTj
    have hTj_ssub : T ∪ {j} ⊂ S ∪ {j} := by
      rw [ssubset_iff_subset_not_subset]
      refine ⟨union_subset_union_left hTS, fun hsub ↦ hTS_ssub.not_subset fun x hx ↦ ?_⟩
      rcases mem_union.mp (hsub (mem_union_left _ hx)) with hxT | hxj
      · exact hxT
      · exact False.elim (hjS (mem_singleton.mp hxj ▸ hx))
    exact (GameTheory.Coalition.SimpleGame.mem_minWinningCoalitions.mp hSj).2 (T ∪ {j}) hTj_ssub
      (v.winning_of_mem_minWinningCoalitions hTj)
  exact ⟨T, hTS_ssub, hiT, hjT, hTi.symm ▸ hW, hTj_not⟩

/-- Proposition 1 (`\label{prop:pd}`, `main.tex`, lines 387–414):
The LRM solution $R_{\boldsymbol{l}}$ fulfils the Desirable Monotonicity property (Property 1
`\label{PD}`). -/
theorem satisfiesDesirableMonotonicity_lrmSolution :
    SatisfiesDesirableMonotonicity (lrmSolution (N := N)) := by
  intro v i j
  refine ⟨fun hEq ↦ ?_, fun hStrict ↦ ?_⟩
  · rw [← lrmSymm_def, lrmSymm_iff, v.theta_eq_iff_forall_sizeCount]
    intro k
    by_cases hij : i = j
    · subst hij; rfl
    · rw [v.sizeCount_eq_both_add_only i j k, v.sizeCount_eq_both_add_only j i k,
        v.card_minWinningCoalitions_only_eq hij k,
        v.card_minWinningCoalitions_only_eq (Ne.symm hij) k]
      have hboth :
          (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = k) =
          (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = k) := by
        ext W; simp [and_left_comm]
      have honly :
          (Finset.univ.filter fun S : Finset N ↦
            i ∉ S ∧ j ∉ S ∧ S.card + 1 = k ∧ S ∪ {i} ∈ v.minWinningCoalitions) =
          (Finset.univ.filter fun S : Finset N ↦
            j ∉ S ∧ i ∉ S ∧ S.card + 1 = k ∧ S ∪ {j} ∈ v.minWinningCoalitions) := by
        ext S
        simp only [mem_filter, mem_univ, true_and]
        have hS := (v.equallyDesirable_iff_minWinningCoalitions i j).mp hEq S
        tauto
      rw [hboth, honly]
  · rw [← lrmAsymm_def, lrmAsymm_iff, lexGt_iff]
    have hdes : v.Desirable i j :=
      ((v.strictlyDesirable_iff_desirable_and_not_desirable i j).mp hStrict).1
    have hnot_ji : ¬ v.Desirable j i :=
      ((v.strictlyDesirable_iff_desirable_and_not_desirable i j).mp hStrict).2
    have hij : i ≠ j := fun h ↦ hnot_ji (h ▸ v.desirable_refl i)
    have hnot_eq : ¬ v.EquallyDesirable i j := fun h ↦
      hnot_ji ((v.equallyDesirable_iff i j).mp h).2
    let 𝒯 : Finset (Finset N) :=
      Finset.univ.filter fun T : Finset N ↦
        i ∉ T ∧ j ∉ T ∧ T ∪ {i} ∈ v.minWinningCoalitions ∧ T ∪ {j} ∉ v.minWinningCoalitions
    have h𝒯_ne : 𝒯.Nonempty := by
      rw [v.equallyDesirable_iff_minWinningCoalitions i j] at hnot_eq
      push Not at hnot_eq
      obtain ⟨S, hiS, hjS, hS⟩ := hnot_eq
      rcases hS with ⟨hSi, hSj⟩ | ⟨hSi, hSj⟩
      · exact ⟨S, mem_filter.mpr ⟨mem_univ S, hiS, hjS, hSi, hSj⟩⟩
      · obtain ⟨T, _, hiT, hjT, hTi, hTj⟩ :=
          v.exists_ssubset_minWinning_of_desirable hdes hiS hjS hSj hSi
        exact ⟨T, mem_filter.mpr ⟨mem_univ T, hiT, hjT, hTi, hTj⟩⟩
    let k₀ : ℕ := (𝒯.image Finset.card).min' (h𝒯_ne.image Finset.card)
    have hk₀_mem : k₀ ∈ 𝒯.image Finset.card := min'_mem _ _
    obtain ⟨T₀, hT₀, hT₀_card⟩ := mem_image.mp hk₀_mem
    have hT₀_prop := (mem_filter.mp hT₀).2
    have hk₀_lt : k₀ < Fintype.card N := by
      have hcard_T₀i : (T₀ ∪ {i}).card ≤ Fintype.card N := (T₀ ∪ {i}).card_le_univ
      rw [card_union_of_disjoint (disjoint_singleton_right.mpr hT₀_prop.1),
        card_singleton, hT₀_card] at hcard_T₀i
      omega
    have hmin_k₀ : ∀ T ∈ 𝒯, k₀ ≤ T.card := fun T hT ↦
      min'_le (𝒯.image Finset.card) T.card (mem_image_of_mem Finset.card hT)
    have hno_j_only : ∀ S : Finset N, i ∉ S → j ∉ S → S.card ≤ k₀ →
        S ∪ {j} ∈ v.minWinningCoalitions → S ∪ {i} ∈ v.minWinningCoalitions := by
      intro S hiS hjS hScard hSj
      by_contra hSi
      obtain ⟨T, hTS, hiT, hjT, hTi, hTj⟩ :=
        v.exists_ssubset_minWinning_of_desirable hdes hiS hjS hSj hSi
      have hT_mem : T ∈ 𝒯 := mem_filter.mpr ⟨mem_univ T, hiT, hjT, hTi, hTj⟩
      have hle := hmin_k₀ T hT_mem
      have hlt := card_lt_card hTS
      omega
    refine ⟨⟨k₀, hk₀_lt⟩, fun t ht ↦ ?_, ?_⟩
    · have ht_lt : t.val < k₀ := ht
      rw [SimpleGame.theta_apply, SimpleGame.theta_apply,
        v.sizeCount_eq_both_add_only i j (t.val + 1),
        v.sizeCount_eq_both_add_only j i (t.val + 1),
        v.card_minWinningCoalitions_only_eq hij (t.val + 1),
        v.card_minWinningCoalitions_only_eq (Ne.symm hij) (t.val + 1)]
      have hboth :
          (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = t.val + 1) =
          (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = t.val + 1) := by
        ext W; simp [and_left_comm]
      have honly :
          (Finset.univ.filter fun S : Finset N ↦
            i ∉ S ∧ j ∉ S ∧ S.card + 1 = t.val + 1 ∧ S ∪ {i} ∈ v.minWinningCoalitions) =
          (Finset.univ.filter fun S : Finset N ↦
            j ∉ S ∧ i ∉ S ∧ S.card + 1 = t.val + 1 ∧ S ∪ {j} ∈ v.minWinningCoalitions) := by
        ext S
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨hiS, hjS, hSc, hSi⟩ ↦ ⟨hjS, hiS, hSc, ?_⟩,
          fun ⟨hjS, hiS, hSc, hSj⟩ ↦ ⟨hiS, hjS, hSc, hno_j_only S hiS hjS (by omega) hSj⟩⟩
        by_contra hSj
        have hS_mem : S ∈ 𝒯 := mem_filter.mpr ⟨mem_univ S, hiS, hjS, hSi, hSj⟩
        have hle := hmin_k₀ S hS_mem
        omega
      rw [hboth, honly]
    · change v.theta j ⟨k₀, hk₀_lt⟩ < v.theta i ⟨k₀, hk₀_lt⟩
      rw [SimpleGame.theta_apply, SimpleGame.theta_apply,
        v.sizeCount_eq_both_add_only i j (k₀ + 1),
        v.sizeCount_eq_both_add_only j i (k₀ + 1),
        v.card_minWinningCoalitions_only_eq hij (k₀ + 1),
        v.card_minWinningCoalitions_only_eq (Ne.symm hij) (k₀ + 1)]
      have hboth :
          (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = k₀ + 1) =
          (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = k₀ + 1) := by
        ext W; simp [and_left_comm]
      rw [hboth, Nat.add_lt_add_iff_left]
      refine card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨fun S hS ↦ ?_, fun hsub ↦ ?_⟩)
      · simp only [mem_filter, mem_univ, true_and] at hS ⊢
        rcases hS with ⟨hjS, hiS, hSc, hSj⟩
        exact ⟨hiS, hjS, hSc, hno_j_only S hiS hjS (by omega) hSj⟩
      · have hT₀_in : T₀ ∈ Finset.univ.filter (fun S : Finset N ↦
            i ∉ S ∧ j ∉ S ∧ S.card + 1 = k₀ + 1 ∧ S ∪ {i} ∈ v.minWinningCoalitions) := by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨hT₀_prop.1, hT₀_prop.2.1, by omega, hT₀_prop.2.2.1⟩
        have hT₀_out := (mem_filter.mp (hsub hT₀_in)).2.2.2.2
        exact hT₀_prop.2.2.2 hT₀_out

/-- Whenever the desirability relation $\succeq^v$ of a simple game $(N, v)$ is total, the total
preorder provided by the LRM solution $R_{\boldsymbol{l}}^v$ coincides with $\succeq^v$
(`main.tex`, lines 385–386). -/
theorem lrmSolution_iff_desirable_of_total {v : SimpleGame N}
    (htot : ∀ i j, v.Desirable i j ∨ v.Desirable j i) (i j : N) :
    lrmSolution v i j ↔ v.Desirable i j := by
  have hDM := satisfiesDesirableMonotonicity_lrmSolution v
  by_cases hji : v.Desirable j i
  · by_cases hij : v.Desirable i j
    · have hI := (hDM i j).1 ((v.equallyDesirable_iff i j).mpr ⟨hij, hji⟩)
      rw [GameTheory.WeakOrderPref.indiff_iff] at hI
      exact ⟨fun _ ↦ hij, fun _ ↦ hI.1⟩
    · have hP :=
        (hDM j i).2 ((v.strictlyDesirable_iff_desirable_and_not_desirable j i).mpr ⟨hji, hij⟩)
      rw [GameTheory.WeakOrderPref.strict_iff] at hP
      exact ⟨fun h ↦ False.elim (hP.2 h), fun h ↦ False.elim (hij h)⟩
  · have hij : v.Desirable i j := (htot i j).resolve_right hji
    have hP :=
      (hDM i j).2 ((v.strictlyDesirable_iff_desirable_and_not_desirable i j).mpr ⟨hij, hji⟩)
    rw [GameTheory.WeakOrderPref.strict_iff] at hP
    exact ⟨fun _ ↦ hij, fun _ ↦ hP.1⟩

/-- Remark 1 (`\label{Remark:mono}`, `main.tex`, lines 416–420):
in any weighted majority game $(N, v)$ with weights $w$ and quota $q$,
$w_i \ge w_j \implies i \succeq^v j$. -/
theorem SimpleGame.desirable_of_isWeightedMajorityGame {v : SimpleGame N} {w : N → ℝ} {q : ℝ}
    (hwm : v.IsWeightedMajorityGame w q) {i j : N} (hw : w j ≤ w i) :
    v.Desirable i j := by
  rw [GameTheory.Coalition.SimpleGame.desirable_iff]
  intro S hiS hjS hSj
  rw [(SimpleGame.isWeightedMajorityGame_iff.mp hwm).2.2] at hSj ⊢
  rw [sum_union (disjoint_singleton_right.mpr hjS), sum_singleton] at hSj
  rw [sum_union (disjoint_singleton_right.mpr hiS), sum_singleton]
  linarith

/-- Remark 1 (`\label{Remark:mono}`, `main.tex`, lines 416–420):
on any weighted majority game $(N, v)$, the desirability relation $\succeq^v$ is a total
preorder. -/
theorem SimpleGame.total_desirable_of_isWeightedMajorityGame {v : SimpleGame N} {w : N → ℝ}
    {q : ℝ} (hwm : v.IsWeightedMajorityGame w q) (i j : N) :
    v.Desirable i j ∨ v.Desirable j i := by
  rcases le_total (w j) (w i) with h | h
  · exact Or.inl (v.desirable_of_isWeightedMajorityGame hwm h)
  · exact Or.inr (v.desirable_of_isWeightedMajorityGame hwm h)

/-- Remark 1 (`\label{Remark:mono}`, `main.tex`, lines 420–422):
on any weighted majority game $(N, v)$ with weights $w$ and quota $q$, the LRM solution is
monotonic with respect to weights: $w_i \ge w_j \implies i \, R_{\boldsymbol{l}}^v \, j$. -/
theorem SimpleGame.lrmSolution_of_isWeightedMajorityGame {v : SimpleGame N} {w : N → ℝ} {q : ℝ}
    (hwm : v.IsWeightedMajorityGame w q) {i j : N} (hw : w j ≤ w i) :
    lrmSolution v i j := by
  rw [lrmSolution_iff_desirable_of_total (v.total_desirable_of_isWeightedMajorityGame hwm)]
  exact v.desirable_of_isWeightedMajorityGame hwm hw

/-- On any weighted majority game $(N, v)$, the LRM solution $R_{\boldsymbol{l}}^v$ coincides with
the desirability relation $\succeq^v$ (`main.tex`,
lines 385, 416–423). -/
theorem SimpleGame.lrmSolution_iff_desirable_of_isWeightedMajority {v : SimpleGame N}
    (hwm : v.IsWeightedMajority) (i j : N) :
    lrmSolution v i j ↔ v.Desirable i j := by
  obtain ⟨w, q, h⟩ := SimpleGame.isWeightedMajority_iff.mp hwm
  exact lrmSolution_iff_desirable_of_total (v.total_desirable_of_isWeightedMajorityGame h) i j

end Proposition1

/-! ### 3. Example 4 -/

section Example4

/-- The minimal winning coalitions of Example 4 (`\label{ex:nomon}`,
`main.tex`, lines 366–370) on $N = \{1, 2, 3, 4, 5\}$ (indexed by
`Fin 5` as `0..4`):
$\mathcal{W}^v_{\min} = \{\{1, 2\}, \{1, 3, 4\}, \{1, 3, 5\}, \{1, 4, 5\}\}$. -/
@[expose]
def example4MinCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}}

/-- Definitional expansion of `example4MinCoalitions`. -/
theorem example4MinCoalitions_def :
    example4MinCoalitions = {{0, 1}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}} := rfl

/-- `example4MinCoalitions` is nonempty. -/
theorem example4MinCoalitions_nonempty : example4MinCoalitions.Nonempty := by decide

/-- The empty coalition is not in `example4MinCoalitions`. -/
theorem empty_notMem_example4MinCoalitions : ∅ ∉ example4MinCoalitions := by decide

/-- `example4MinCoalitions` is an inclusion antichain. -/
theorem isAntichain_example4MinCoalitions :
    IsAntichain (· ⊆ ·) (example4MinCoalitions : Set (Finset (Fin 5))) := by
  change ∀ A ∈ example4MinCoalitions, ∀ B ∈ example4MinCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The simple game $(N, v)$ of Example 4 (`\label{ex:nomon}`,
`main.tex`, lines 366–370). -/
def example4Game : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example4MinCoalitions
    example4MinCoalitions_nonempty empty_notMem_example4MinCoalitions

/-- Definitional expansion of `example4Game`. -/
theorem example4Game_def :
    example4Game = GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example4MinCoalitions
      example4MinCoalitions_nonempty empty_notMem_example4MinCoalitions := by
  rfl

/-- Winning coalition membership in `example4Game`. -/
@[simp]
theorem mem_example4Game_winning_iff {S : Finset (Fin 5)} :
    S ∈ example4Game.winning ↔ ∃ W ∈ example4MinCoalitions, W ⊆ S := by
  rw [example4Game_def, GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- The minimal winning coalitions of `example4Game` are `example4MinCoalitions`. -/
@[simp]
theorem minWinningCoalitions_example4Game :
    example4Game.minWinningCoalitions = example4MinCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example4MinCoalitions_nonempty empty_notMem_example4MinCoalitions
    isAntichain_example4MinCoalitions

/-- `example4Game` is a weighted majority game with weight vector $(4, 2, 1, 1, 1)$ and quota
$q = 6$ (`\label{ex:nomon}`, `main.tex`, lines 366–370). -/
theorem isWeightedMajorityGame_example4Game :
    example4Game.IsWeightedMajorityGame ![(4 : ℝ), 2, 1, 1, 1] 6 := by
  have hw : ∀ i : Fin 5, (0 : ℝ) ≤ (![(4 : ℝ), 2, 1, 1, 1] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hnat : ∀ S : Finset (Fin 5),
      (6 : ℝ) ≤ (∑ i ∈ S, (![(4 : ℝ), 2, 1, 1, 1] : Fin 5 → ℝ) i) ↔
        6 ≤ ∑ i ∈ S, (![(4 : ℕ), 2, 1, 1, 1] : Fin 5 → ℕ) i := by
    intro S
    have hcast : (∑ i ∈ S, (![(4 : ℝ), 2, 1, 1, 1] : Fin 5 → ℝ) i) =
        ((∑ i ∈ S, (![(4 : ℕ), 2, 1, 1, 1] : Fin 5 → ℕ) i : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> norm_num
    rw [hcast]
    exact Nat.ofNat_le_cast
  rw [SimpleGame.isWeightedMajorityGame_iff]
  refine ⟨hw, by norm_num, fun S ↦ ?_⟩
  rw [hnat, mem_example4Game_winning_iff]
  revert S
  decide

/-- In Example 4 (`\label{ex:nomon}`, `main.tex`, line 371),
$1 \succ^v 2 \succ^v 3 \sim^v 4 \sim^v 5$. -/
theorem desirability_example4Game :
    example4Game.StrictlyDesirable 0 1 ∧
    example4Game.StrictlyDesirable 1 2 ∧
    example4Game.EquallyDesirable 2 3 ∧
    example4Game.EquallyDesirable 3 4 := by
  have hwm := isWeightedMajorityGame_example4Game
  have hd : ∀ i j : Fin 5, (![(4 : ℝ), 2, 1, 1, 1] : Fin 5 → ℝ) j ≤
      (![(4 : ℝ), 2, 1, 1, 1] : Fin 5 → ℝ) i → example4Game.Desirable i j :=
    fun i j h ↦ example4Game.desirable_of_isWeightedMajorityGame hwm h
  rw [GameTheory.Coalition.SimpleGame.strictlyDesirable_iff,
    GameTheory.Coalition.SimpleGame.strictlyDesirable_iff,
    GameTheory.Coalition.SimpleGame.equallyDesirable_iff,
    GameTheory.Coalition.SimpleGame.equallyDesirable_iff]
  refine ⟨⟨hd 0 1 (by norm_num), ⟨{2, 3}, by decide, by decide, ?_, ?_⟩⟩,
    ⟨hd 1 2 (by norm_num), ⟨{0}, by decide, by decide, ?_, ?_⟩⟩,
    ⟨hd 2 3 (by norm_num), hd 3 2 (by norm_num)⟩,
    ⟨hd 3 4 (by norm_num), hd 4 3 (by norm_num)⟩⟩ <;>
  · simp only [mem_example4Game_winning_iff]
    decide

/-- In Example 4 (`\label{ex:nomon}`, `main.tex`, line 371),
$h_v(2) = 1/11 < 2/11 = h_v(3)$ and $\delta_v(2) = 1/8 < 1/6 = \delta_v(3)$, even though
$2 \succ^v 3$. -/
theorem pgi_dpi_example4Game_player2_lt_player3 :
    example4Game.publicGoodIndex 1 = 1 / 11 ∧
    example4Game.publicGoodIndex 2 = 2 / 11 ∧
    example4Game.deeganPackelIndex 1 = 1 / 8 ∧
    example4Game.deeganPackelIndex 2 = 1 / 6 ∧
    example4Game.publicGoodIndex 1 < example4Game.publicGoodIndex 2 ∧
    example4Game.deeganPackelIndex 1 < example4Game.deeganPackelIndex 2 := by
  have hcard : ∀ i : Fin 5,
      (example4Game.minWinningCoalitionsOf i).card =
        (example4MinCoalitions.filter fun W ↦ i ∈ W).card := fun i ↦ by
    rw [GameTheory.Coalition.SimpleGame.minWinningCoalitionsOf_def,
      minWinningCoalitions_example4Game]
  have h0 : (example4Game.minWinningCoalitionsOf (0 : Fin 5)).card = 4 := by rw [hcard 0]; decide
  have h1 : (example4Game.minWinningCoalitionsOf (1 : Fin 5)).card = 1 := by rw [hcard 1]; decide
  have h2 : (example4Game.minWinningCoalitionsOf (2 : Fin 5)).card = 2 := by rw [hcard 2]; decide
  have h3 : (example4Game.minWinningCoalitionsOf (3 : Fin 5)).card = 2 := by rw [hcard 3]; decide
  have h4 : (example4Game.minWinningCoalitionsOf (4 : Fin 5)).card = 2 := by rw [hcard 4]; decide
  have hsum : ∑ j : Fin 5, ((example4Game.minWinningCoalitionsOf j).card : ℝ) = 11 := by
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
    norm_num
  have hpgi1 : example4Game.publicGoodIndex 1 = 1 / 11 := by
    rw [GameTheory.Coalition.SimpleGame.publicGoodIndex_def, hsum, h1]; norm_num
  have hpgi2 : example4Game.publicGoodIndex 2 = 2 / 11 := by
    rw [GameTheory.Coalition.SimpleGame.publicGoodIndex_def, hsum, h2]; norm_num
  have hmwc : example4MinCoalitions.card = 4 := by decide
  have hdpi1 : example4Game.deeganPackelIndex 1 = 1 / 8 := by
    rw [GameTheory.Coalition.SimpleGame.deeganPackelIndex_def,
      GameTheory.Coalition.SimpleGame.minWinningCoalitionsOf_def,
      minWinningCoalitions_example4Game, hmwc]
    have hf1 : example4MinCoalitions.filter (fun W ↦ (1 : Fin 5) ∈ W) = {{0, 1}} := by decide
    have c01 : ({(0 : Fin 5), 1} : Finset (Fin 5)).card = 2 := by decide
    rw [hf1, sum_singleton, c01]
    norm_num
  have hdpi2 : example4Game.deeganPackelIndex 2 = 1 / 6 := by
    rw [GameTheory.Coalition.SimpleGame.deeganPackelIndex_def,
      GameTheory.Coalition.SimpleGame.minWinningCoalitionsOf_def,
      minWinningCoalitions_example4Game, hmwc]
    have hf2 : example4MinCoalitions.filter (fun W ↦ (2 : Fin 5) ∈ W) =
        {{0, 2, 3}, {0, 2, 4}} := by decide
    have c023 : ({(0 : Fin 5), 2, 3} : Finset (Fin 5)).card = 3 := by decide
    have c024 : ({(0 : Fin 5), 2, 4} : Finset (Fin 5)).card = 3 := by decide
    rw [hf2, sum_insert (by decide : ({(0 : Fin 5), 2, 3} : Finset (Fin 5)) ∉
        ({{0, 2, 4}} : Finset (Finset (Fin 5)))),
      sum_singleton, c023, c024]
    norm_num
  refine ⟨hpgi1, hpgi2, hdpi1, hdpi2, ?_, ?_⟩ <;> linarith

/-- The ranking solution underpinned by the Public Good Index does not satisfy Desirable
Monotonicity (`\label{ex:nomon}`, `main.tex`, lines 364–372). -/
theorem not_satisfiesDesirableMonotonicity_publicGoodIndex :
    ¬ SatisfiesDesirableMonotonicity
      (rankingOfPowerIndex (N := Fin 5) GameTheory.Coalition.SimpleGame.publicGoodIndex) := by
  intro hDM
  have hP := (hDM example4Game 1 2).2 desirability_example4Game.2.1
  rw [GameTheory.WeakOrderPref.strict_iff, rankingOfPowerIndex_apply,
    rankingOfPowerIndex_apply] at hP
  linarith [pgi_dpi_example4Game_player2_lt_player3.2.2.2.2.1, hP.1]

/-- The ranking solution underpinned by the Deegan–Packel Index does not satisfy Desirable
Monotonicity (`\label{ex:nomon}`, `main.tex`, lines 364–372). -/
theorem not_satisfiesDesirableMonotonicity_deeganPackelIndex :
    ¬ SatisfiesDesirableMonotonicity
      (rankingOfPowerIndex (N := Fin 5) GameTheory.Coalition.SimpleGame.deeganPackelIndex) := by
  intro hDM
  have hP := (hDM example4Game 1 2).2 desirability_example4Game.2.1
  rw [GameTheory.WeakOrderPref.strict_iff, rankingOfPowerIndex_apply,
    rankingOfPowerIndex_apply] at hP
  linarith [pgi_dpi_example4Game_player2_lt_player3.2.2.2.2.2, hP.1]

/-- In Example 4 (`\label{ex:nomon}`, `main.tex`, lines 373–379),
$\theta_v(1) = (0, 1, 3, 0, 0)$, $\theta_v(2) = (0, 1, 0, 0, 0)$, and
$\theta_v(3) = \theta_v(4) = \theta_v(5) = (0, 0, 2, 0, 0)$. -/
theorem theta_example4Game (m : Fin 5) :
    example4Game.sizeCount 0 (m.val + 1) = (![0, 1, 3, 0, 0] : Fin 5 → ℕ) m ∧
    example4Game.sizeCount 1 (m.val + 1) = (![0, 1, 0, 0, 0] : Fin 5 → ℕ) m ∧
    example4Game.sizeCount 2 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m ∧
    example4Game.sizeCount 3 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m ∧
    example4Game.sizeCount 4 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m := by
  simp only [SimpleGame.sizeCount_eq_card_filter, minWinningCoalitions_example4Game]
  revert m
  decide

/-- In Example 4 (`\label{ex:nomon}`, `main.tex`, lines 379–380),
$1 \, P_{\boldsymbol{l}}^v \, 2 \, P_{\boldsymbol{l}}^v \, 3 \, I_{\boldsymbol{l}}^v \, 4 \,
I_{\boldsymbol{l}}^v \, 5$, and $R_{\boldsymbol{l}}^v$ coincides with $\succeq^v$. -/
theorem lrm_eq_desirable_example4Game :
    lrmAsymm example4Game 0 1 ∧
    lrmAsymm example4Game 1 2 ∧
    lrmSymm example4Game 2 3 ∧
    lrmSymm example4Game 3 4 ∧
    ∀ i j : Fin 5, lrmSolution example4Game i j ↔ example4Game.Desirable i j := by
  have hDM := satisfiesDesirableMonotonicity_lrmSolution example4Game
  rcases desirability_example4Game with ⟨h01, h12, h23, h34⟩
  rw [lrmAsymm_def, lrmAsymm_def, lrmSymm_def, lrmSymm_def]
  refine ⟨(hDM 0 1).2 h01, (hDM 1 2).2 h12, (hDM 2 3).1 h23, (hDM 3 4).1 h34, ?_⟩
  exact example4Game.lrmSolution_iff_desirable_of_isWeightedMajority
    (SimpleGame.isWeightedMajority_iff.mpr ⟨_, _, isWeightedMajorityGame_example4Game⟩)

end Example4

end

end Papers.arxiv_2207_07302
