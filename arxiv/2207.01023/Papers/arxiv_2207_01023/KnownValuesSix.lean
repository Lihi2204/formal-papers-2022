module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01023.KnownValuesSixBipart

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Known Exact Values for $K_6 \square K_q$ in `arXiv:2207.01023`

Exact formulas for $\mathrm{achr}(K_6 \square K_q)$ when $q \ge 41$ is odd and when $q \ge 42$
is even from Mirko Horňák, *"On the achromatic number of the Cartesian product of two complete
graphs"* (`arXiv:2207.01023`), proved on canonical `SimpleGraph` and `Finset` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.theorem_known_part5`: for `41 ≤ q` with `Odd q`,
  `achrCompleteProd 6 q = 2 * q + 3`.
- `Papers.arxiv_2207_01023.theorem_known_part6`: for `42 ≤ q` with `Even q`,
  `achrCompleteProd 6 q = 2 * q + 4`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1 (`\label{known}`, `main.tex:61-67`), Part 5: `theorem_known_part5`.
- Theorem 1 (`\label{known}`, `main.tex:61-67`), Part 6: `theorem_known_part6`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 6. Matching Case and Even-$q$ Parity -/

private def matchingS11 : Finset (Finset (Fin 6)) := {{0, 1}, {2, 3}, {4, 5}, {0, 2, 4},
  {1, 3, 5}, {0, 3, 5}, {1, 2, 4}, {1, 2, 5}, {0, 3, 4}, {1, 3, 4}, {0, 2, 5}}

private lemma matchingS11_classify : ∀ S : Finset (Fin 6), S ∉ matchingS11 →
    S.card ≤ 1 ∨ 4 ≤ S.card ∨ (S.card = 2 ∧ S ≠ {0, 1} ∧ S ≠ {2, 3} ∧ S ≠ {4, 5}) ∨
    (S.card = 3 ∧ (Disjoint {0, 1} S ∨ Disjoint {2, 3} S ∨ Disjoint {4, 5} S)) := by decide

private lemma matching_arith_half {q t₀ u₀ t₁ u₁ t₂ u₂ t₃ u₃ : ℕ} (hq : 41 ≤ q)
    (htot : 12 + t₀ + u₀ + t₁ + u₁ + t₂ + u₂ + t₃ + u₃ = 2 * q + 4)
    (hr0 : 4 + t₀ + t₁ + u₂ + u₃ = q) (hr2 : 4 + t₀ + u₁ + t₂ + u₃ = q)
    (hr4 : 4 + t₀ + u₁ + u₂ + t₃ = q)
    (hb0 : 0 < t₀ → 0 < u₀ → t₀ ≤ 9 ∧ u₀ ≤ 9) (hb1 : 0 < t₁ → 0 < u₁ → t₁ ≤ 9 ∧ u₁ ≤ 9)
    (hb2 : 0 < t₂ → 0 < u₂ → t₂ ≤ 9 ∧ u₂ ≤ 9) (hb3 : 0 < t₃ → 0 < u₃ → t₃ ≤ 9 ∧ u₃ ≤ 9)
    (hle : u₀ ≤ t₀) : Even q := by
  by_cases hall0 : u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0
  · obtain ⟨_, _, _, _⟩ := hall0; exact ⟨2 + t₀, by omega⟩
  exfalso
  have hle8 : t₀ - u₀ ≤ 8 := if h0 : 0 < u₀ then by have := hb0 (by omega) h0; omega
    else if h1 : 0 < u₁ then by have := hb1 (by omega) h1; omega
    else if h2 : 0 < u₂ then by have := hb2 (by omega) h2; omega
    else by have := hb3 (by omega) (by omega : 0 < u₃); omega
  have hp (tk uk : ℕ) (hdk : (tk : ℤ) - uk = t₀ - u₀)
      (hbk : 0 < tk → 0 < uk → tk ≤ 9 ∧ uk ≤ 9) : tk + uk ≤ 18 :=
    if huk : uk = 0 then by omega else by have := hbk (by omega) (by omega); omega
  have := hp t₀ u₀ rfl hb0; have := hp t₁ u₁ (by omega) hb1
  have := hp t₂ u₂ (by omega) hb2; have := hp t₃ u₃ (by omega) hb3
  have hsome0 : u₀ = 0 ∨ u₁ = 0 ∨ u₂ = 0 ∨ u₃ = 0 := by
    by_contra hpos; push Not at hpos; have := hb0 (by omega) (by omega)
    have := hb1 (by omega) (by omega); have := hb2 (by omega) (by omega)
    have := hb3 (by omega) (by omega); omega
  rcases hsome0 with h | h | h | h <;> omega

private lemma matching_even_arith {q t₀ u₀ t₁ u₁ t₂ u₂ t₃ u₃ : ℕ} (hq : 41 ≤ q)
    (htot : 12 + t₀ + u₀ + t₁ + u₁ + t₂ + u₂ + t₃ + u₃ = 2 * q + 4)
    (hr0 : 4 + t₀ + t₁ + u₂ + u₃ = q) (hr1 : 4 + u₀ + u₁ + t₂ + t₃ = q)
    (hr2 : 4 + t₀ + u₁ + t₂ + u₃ = q) (hr3 : 4 + u₀ + t₁ + u₂ + t₃ = q)
    (hr4 : 4 + t₀ + u₁ + u₂ + t₃ = q) (hr5 : 4 + u₀ + t₁ + t₂ + u₃ = q)
    (hb0 : 0 < t₀ → 0 < u₀ → t₀ ≤ 9 ∧ u₀ ≤ 9) (hb1 : 0 < t₁ → 0 < u₁ → t₁ ≤ 9 ∧ u₁ ≤ 9)
    (hb2 : 0 < t₂ → 0 < u₂ → t₂ ≤ 9 ∧ u₂ ≤ 9) (hb3 : 0 < t₃ → 0 < u₃ → t₃ ≤ 9 ∧ u₃ ≤ 9) :
    Even q :=
  if h : u₀ ≤ t₀ then matching_arith_half hq htot hr0 hr2 hr4 hb0 hb1 hb2 hb3 h
  else matching_arith_half hq (by rw [← htot]; ring) hr1 hr3 hr5
    (fun hu ht ↦ (hb0 ht hu).symm) (fun hu ht ↦ (hb1 ht hu).symm)
    (fun hu ht ↦ (hb2 ht hu).symm) (fun hu ht ↦ (hb3 ht hu).symm) (le_of_not_ge h)

private lemma matching_case_even_q {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (hdisj : ∀ e₁ ∈ activePairs M, ∀ e₂ ∈ activePairs M, e₁ ≠ e₂ → Disjoint e₁ e₂) :
    a ≤ 2 * q + 4 ∧ (a = 2 * q + 4 → Even q) := by
  have h3a := three_mul_card_le_six_mul_add_activePairs (by omega) (by omega) hM
  have hc_le3 : (activePairs M).card ≤ 3 := by
    have hsum2 : ∑ e ∈ activePairs M, e.card = 2 * (activePairs M).card := by
      rw [Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2.1,
        Finset.sum_const, smul_eq_mul]; ring
    have hsub := Finset.card_le_univ ((activePairs M).biUnion fun e ↦ e)
    rw [Fintype.card_fin, Finset.card_biUnion (fun e₁ he₁ e₂ he₂ ↦ hdisj e₁ he₁ e₂ he₂),
      hsum2] at hsub; omega
  rcases (by omega : (activePairs M).card = 0 ∨ (activePairs M).card = 1 ∨
      (activePairs M).card = 2 ∨ (activePairs M).card = 3) with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at h3a; omega
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have := supportCount_pair_le_eight (by omega) ha_lb hM (he ▸ Finset.mem_singleton_self e)
    rw [he, Finset.sum_singleton] at h3a; omega
  · obtain ⟨e₁, e₂, hne, he⟩ := Finset.card_eq_two.mp h2
    have he1 : e₁ ∈ activePairs M := (by simp [he])
    have he2 : e₂ ∈ activePairs M := (by simp [he])
    have := supportCount_pair_le_four_of_disjoint (by omega) hM (Finset.mem_filter.mp he1).2.1
      he2 (hdisj _ he1 _ he2 hne)
    have := supportCount_pair_le_four_of_disjoint (by omega) hM (Finset.mem_filter.mp he2).2.1
      he1 (hdisj _ he2 _ he1 hne.symm); rw [he, Finset.sum_pair hne] at h3a; omega
  · obtain ⟨e₀, e₁, e₂, h01, h02, h12, he⟩ := Finset.card_eq_three.mp h3
    have he0 : e₀ ∈ activePairs M := (by simp [he])
    have he1 : e₁ ∈ activePairs M := (by simp [he])
    have he2 : e₂ ∈ activePairs M := (by simp [he])
    obtain ⟨a₀, b₀, hab0, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he0).2.1
    obtain ⟨a₁, b₁, hab1, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he1).2.1
    obtain ⟨a₂, b₂, hab2, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he2).2.1
    have hd01 := hdisj _ he0 _ he1 h01; have hd02 := hdisj _ he0 _ he2 h02
    have hd12 := hdisj _ he1 _ he2 h12
    obtain ⟨σ, hσ⟩ := extendNodupPerm_exists [a₀, b₀, a₁, b₁, a₂, b₂] (list_nodup_of_toFinset_card
      (by have hs : ([a₀, b₀, a₁, b₁, a₂, b₂] : List (Fin 6)).toFinset =
              {a₀, b₀} ∪ ({a₁, b₁} ∪ {a₂, b₂}) := by ext x; simp; tauto
          rw [hs, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
            Finset.card_union_of_disjoint hd12, Finset.card_pair hab0, Finset.card_pair hab1,
            Finset.card_pair hab2]; simp))
    let M' := permMat σ M
    have hM' : M' ∈ MatClass 6 q Finset.univ := permMat_mem_matClass σ hM
    have hσ' : ∀ k : Fin 6, σ k = [a₀, b₀, a₁, b₁, a₂, b₂][k.1] := fun k ↦ hσ k.1 (by simp)
    have he0' := permMat_activePair σ (hσ' 0) (hσ' 1) he0
    have he1' := permMat_activePair σ (hσ' 2) (hσ' 3) he1
    have he2' := permMat_activePair σ (hσ' 4) (hσ' 5) he2
    have hE' : activePairs M' = {{0, 1}, {2, 3}, {4, 5}} := by
      have hi (i j x y : Fin 6) (hx : σ i = x) (hy : σ j = y) :
          ({i, j} : Finset (Fin 6)).image σ = {x, y} := by
        rw [Finset.image_insert, Finset.image_singleton, hx, hy]
      ext S; rw [mem_activePairs_permMat_iff, he]; simp only [Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hi 0 1 a₀ b₀ (hσ' 0) (hσ' 1), ← hi 2 3 a₁ b₁ (hσ' 2) (hσ' 3),
        ← hi 4 5 a₂ b₂ (hσ' 4) (hσ' 5)]; simp only [(Finset.image_injective σ.injective).eq_iff]
    have h4 (e f : Finset (Fin 6)) (hc : e.card = 2) (hf : f ∈ activePairs M')
        (hd : Disjoint e f) := supportCount_pair_le_four_of_disjoint (by omega) hM' hc hf hd
    have hx01_le : supportCount M' {0, 1} ≤ 4 := h4 {0, 1} {2, 3} (by decide) he1' (by decide)
    have hx23_le : supportCount M' {2, 3} ≤ 4 := h4 {2, 3} {0, 1} (by decide) he0' (by decide)
    have hx45_le : supportCount M' {4, 5} ≤ 4 := h4 {4, 5} {0, 1} (by decide) he0' (by decide)
    have h3a' := three_mul_card_le_six_mul_add_activePairs (by omega) (by omega) hM'
    change 3 * a ≤ 6 * q + ∑ e ∈ activePairs M', supportCount M' e at h3a'
    rw [hE', Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      at h3a'
    refine ⟨by omega, fun ha_eq ↦ ?_⟩
    obtain ⟨hx01, hx23, hx45⟩ : supportCount M' {0, 1} = 4 ∧
        supportCount M' {2, 3} = 4 ∧ supportCount M' {4, 5} = 4 := by omega
    have hempty := supportCount_empty (p := 6) (q := q) (by omega) (by omega) hM'
    have hsing (i) := supportCount_singleton_eq_zero (p := 6) (q := q) (by omega) (by omega)
      (by omega) hM' i
    have hx_ge4_zero (S : Finset (Fin 6)) (hS4 : 4 ≤ S.card) : supportCount M' S = 0 := by
      by_contra hne; have hpos : 0 < supportCount M' S := Nat.pos_of_ne_zero hne
      have hlt : 3 * supportCount M' S <
          S.card * supportCount M' S + if S ∈ activePairs M' then supportCount M' S else 0 := by
        have hns : S ∉ activePairs M' := fun hm ↦ by have := (Finset.mem_filter.mp hm).2.1; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hns h))]; nlinarith
      have hsum_lt := Finset.sum_lt_sum (fun T _ ↦ three_mul_supportCount_le (by omega) (by omega)
        hM' T) ⟨S, Finset.mem_univ S, hlt⟩
      rw [← Finset.mul_sum, sum_supportCount_eq, Finset.sum_add_distrib,
        sum_rowSupport_card_eq_mul hM', ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hE', Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at hsum_lt; omega
    have hx_disj3_zero (e f₁ f₂ : Finset (Fin 6)) (he : e ∈ activePairs M')
        (hsep : f₁.card = 2 ∧ f₂.card = 2 ∧ f₁ ⊆ Finset.univ \ e ∧ f₂ ⊆ Finset.univ \ e ∧
          f₁ ≠ f₂) (h14 : supportCount M' f₁ = 4) (h24 : supportCount M' f₂ = 4)
        (T : Finset (Fin 6)) (hT3 : T.card = 3) (hdisjT : Disjoint e T) :
        supportCount M' T = 0 := by
      rcases hsep with ⟨_, _, h1s, h2s, hf12⟩
      have hcomp8 := compCount_le_eight (by omega) hM' he
      have hsum3 := Finset.sum_le_sum_of_subset (f := supportCount M') (Finset.insert_subset
        (Finset.mem_powerset.mpr fun _ hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          Finset.disjoint_right.mp hdisjT hx⟩) (Finset.insert_subset (Finset.mem_powerset.mpr h1s)
            (Finset.singleton_subset_iff.mpr (Finset.mem_powerset.mpr h2s))))
      rw [Finset.sum_insert (by simp [show T ≠ f₁ from fun h ↦ by rw [h] at hT3; omega,
          show T ≠ f₂ from fun h ↦ by rw [h] at hT3; omega]),
        Finset.sum_insert (by simp [hf12]), Finset.sum_singleton] at hsum3
      change _ ≤ compCount M' e at hsum3; rw [h14, h24] at hsum3; omega
    have hzero_out (S : Finset (Fin 6)) (hS : S ∉ matchingS11) : supportCount M' S = 0 := by
      rcases matchingS11_classify S hS with h1 | h4 | ⟨h2, _⟩ | ⟨h3, hd⟩
      · if h0 : S.card = 0 then rw [Finset.card_eq_zero.mp h0, hempty]
        else obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1); exact hsing i
      · exact hx_ge4_zero S h4
      · by_contra hne; have hm : S ∈ activePairs M' := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h2, Nat.pos_of_ne_zero hne⟩; rw [hE'] at hm; simp_all
      · rcases hd with hd | hd | hd
        · exact hx_disj3_zero {0, 1} {2, 3} {4, 5} he0' (by decide) hx23 hx45 S h3 hd
        · exact hx_disj3_zero {2, 3} {0, 1} {4, 5} he1' (by decide) hx01 hx45 S h3 hd
        · exact hx_disj3_zero {4, 5} {0, 1} {2, 3} he2' (by decide) hx01 hx23 S h3 hd
    have htot : ∑ S ∈ matchingS11, supportCount M' S = 2 * q + 4 := by
      rw [← (Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ hzero_out S hS).symm,
        sum_supportCount_eq, ha_eq]
    have hrow (i : Fin 6) (L : Finset (Finset (Fin 6)))
        (hL : matchingS11.filter (fun S : Finset (Fin 6) ↦ i ∈ S) = L) :
        ∑ S ∈ L, supportCount M' S = q := by
      rw [← hL, ← (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
        fun S hS hn ↦ hzero_out S fun hm ↦ hn (Finset.mem_filter.mpr ⟨hm,
          (Finset.mem_filter.mp hS).2⟩)).symm, sum_supportCount_mem_eq hM' i]
    have hr0 := hrow 0 {{0, 1}, {0, 2, 4}, {0, 3, 5}, {0, 3, 4}, {0, 2, 5}} (by decide)
    have hr1 := hrow 1 {{0, 1}, {1, 3, 5}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}} (by decide)
    have hr2 := hrow 2 {{2, 3}, {0, 2, 4}, {1, 2, 4}, {1, 2, 5}, {0, 2, 5}} (by decide)
    have hr3 := hrow 3 {{2, 3}, {1, 3, 5}, {0, 3, 5}, {0, 3, 4}, {1, 3, 4}} (by decide)
    have hr4 := hrow 4 {{4, 5}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}} (by decide)
    have hr5 := hrow 5 {{4, 5}, {1, 3, 5}, {0, 3, 5}, {1, 2, 5}, {0, 2, 5}} (by decide)
    simp only [matchingS11] at htot; repeat (rw [Finset.sum_insert (by decide)] at htot)
    repeat (rw [Finset.sum_insert (by decide)] at hr0 hr1 hr2 hr3 hr4 hr5)
    rw [Finset.sum_singleton] at htot hr0 hr1 hr2 hr3 hr4 hr5
    rw [hx01, hx23, hx45] at htot; rw [hx01] at hr0 hr1; rw [hx23] at hr2 hr3
    rw [hx45] at hr4 hr5
    have hb (T U : Finset (Fin 6)) (hT : T.card = 3) (hU : U = Finset.univ \ T)
        (_ : 0 < supportCount M' T) (hUp : 0 < supportCount M' U) :
        supportCount M' T ≤ 9 ∧ supportCount M' U ≤ 9 :=
      ⟨supportCount_triple_le_nine_of_compl_pos (by omega) hM' hT (hU ▸ hUp),
       supportCount_triple_le_nine_of_compl_pos (by omega) hM' (T := U) (by
         rw [hU, fin6_univ_sdiff_card, hT]) (by rwa [show Finset.univ \ U = T by ext x; simp [hU]])⟩
    refine matching_even_arith hq ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (hb {0, 2, 4} {1, 3, 5} (by decide) (by decide)) (hb {0, 3, 5} {1, 2, 4} (by decide)
      (by decide)) (hb {1, 2, 5} {0, 3, 4} (by decide) (by decide)) (hb {1, 3, 4} {0, 2, 5}
      (by decide) (by decide)) <;> omega

/-! ### 7. $K_{3,3}$ Non-Matching Orbits and Main Exact Formulas -/

private def perm3Fun : Fin 6 → Fin 3 → Fin 3
  | 0, x => x
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1 | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0 | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 1
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 0

private noncomputable def perm3 (k : Fin 6) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (perm3Fun k) (Finite.injective_iff_bijective.mp (by fin_cases k <;> decide))

private noncomputable def combinePerm (p q : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (fun i : Fin 6 ↦ if h : i.1 < 3 then ⟨(p ⟨i.1, h⟩).1, by omega⟩
    else ⟨(q ⟨i.1 - 3, by omega⟩).1 + 3, by omega⟩) (Finite.injective_iff_bijective.mp fun
    | i₁, i₂, h => by
      by_cases h1 : i₁.1 < 3 <;> by_cases h2 : i₂.1 < 3 <;>
        simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at h
      · exact Fin.ext (Fin.mk.inj (p.injective (Fin.ext h)))
      · have := (p ⟨i₁.1, h1⟩).2; omega
      · have := (p ⟨i₂.1, h2⟩).2; omega
      · have hq := congrArg Fin.val (q.injective (Fin.ext (show
          (q ⟨i₁.1 - 3, by omega⟩).1 = (q ⟨i₂.1 - 3, by omega⟩).1 by omega)))
        change i₁.1 - 3 = i₂.1 - 3 at hq; exact Fin.ext (by omega))

private def bipEdge (a b : Fin 3) : Finset (Fin 6) := {⟨a.1, by omega⟩, ⟨b.1 + 3, by omega⟩}

private lemma image_combinePerm_bipEdge (p q : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    (bipEdge a b).image (combinePerm p q) = bipEdge (p a) (q b) := by
  have hl : combinePerm p q ⟨a.1, by omega⟩ = ⟨(p a).1, by omega⟩ := by simp [combinePerm, a.2]
  have hr : combinePerm p q ⟨b.1 + 3, by omega⟩ = ⟨(q b).1 + 3, by omega⟩ := by
    simp [combinePerm, show ¬ (b.1 + 3 < 3) by omega]
  rw [bipEdge, Finset.image_insert, Finset.image_singleton, hl, hr, bipEdge]

private lemma image_combinePerm_012 (p q : Equiv.Perm (Fin 3)) :
    ({0, 1, 2} : Finset (Fin 6)).image (combinePerm p q) = {0, 1, 2} := by
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
    (by rw [Finset.card_image_of_injective _ (combinePerm p q).injective])
  rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
  have hlt : i.1 < 3 := (by fin_cases i <;> simp_all)
  have h1 : (combinePerm p q i).1 < 3 := by
    simp only [combinePerm, Equiv.ofBijective_apply, hlt, ↓reduceDIte]; exact (p ⟨i.1, hlt⟩).2
  generalize combinePerm p q i = x at h1 ⊢; fin_cases x <;> simp_all

private def hasBit9 (m : ℕ) (a b : Fin 3) : Bool := (m / (2 ^ (3 * a.1 + b.1))) % 2 == 1

private def sum9 (f : Fin 3 → Fin 3 → Bool) : ℕ :=
  (if f 0 0 then 1 else 0) + (if f 0 1 then 2 else 0) + (if f 0 2 then 4 else 0) +
  (if f 1 0 then 8 else 0) + (if f 1 1 then 16 else 0) + (if f 1 2 then 32 else 0) +
  (if f 2 0 then 64 else 0) + (if f 2 1 then 128 else 0) + (if f 2 2 then 256 else 0)

private def maskOfBip (E : Finset (Finset (Fin 6))) : ℕ :=
  sum9 fun a b ↦ decide (bipEdge a b ∈ E)

private def listMask9 (L : List (Fin 3 × Fin 3)) : ℕ := sum9 fun a b ↦ decide ((a, b) ∈ L)

private def pullbackMask9 (p q : Fin 6) (m : ℕ) : ℕ :=
  sum9 fun a b ↦ hasBit9 m (perm3Fun p a) (perm3Fun q b)

private lemma sum9_lt (f : Fin 3 → Fin 3 → Bool) : sum9 f < 512 := by
  have h := ite_zero_le; have := h (f 0 0 = true) 1; have := h (f 0 1 = true) 2
  have := h (f 0 2 = true) 4; have := h (f 1 0 = true) 8; have := h (f 1 1 = true) 16
  have := h (f 1 2 = true) 32; have := h (f 2 0 = true) 64; have := h (f 2 1 = true) 128
  have := h (f 2 2 = true) 256; dsimp [sum9]; omega

private lemma bit_sum_nine (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool) :
    let s := (if b₀ then 1 else 0) + (if b₁ then 2 else 0) + (if b₂ then 4 else 0) +
      (if b₃ then 8 else 0) + (if b₄ then 16 else 0) + (if b₅ then 32 else 0) +
      (if b₆ then 64 else 0) + (if b₇ then 128 else 0) + (if b₈ then 256 else 0)
    (s % 2 == 1) = b₀ ∧ ((s / 2) % 2 == 1) = b₁ ∧ ((s / 4) % 2 == 1) = b₂ ∧
    ((s / 8) % 2 == 1) = b₃ ∧ ((s / 16) % 2 == 1) = b₄ ∧ ((s / 32) % 2 == 1) = b₅ ∧
    ((s / 64) % 2 == 1) = b₆ ∧ ((s / 128) % 2 == 1) = b₇ ∧ ((s / 256) % 2 == 1) = b₈ := by
  revert b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈; decide

private lemma hasBit9_sum9 (f : Fin 3 → Fin 3 → Bool) (a b : Fin 3) :
    hasBit9 (sum9 f) a b = f a b := by
  rcases bit_sum_nine (f 0 0) (f 0 1) (f 0 2) (f 1 0) (f 1 1) (f 1 2)
    (f 2 0) (f 2 1) (f 2 2) with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  fin_cases a <;> fin_cases b <;> dsimp [hasBit9, sum9] <;> (try simp only [Nat.div_one]) <;>
    assumption

private lemma sum9_congr {f g : Fin 3 → Fin 3 → Bool} (h : ∀ a b, f a b = g a b) :
    sum9 f = sum9 g := by simp only [sum9, h]

private structure OrbitSpec where
  den : ℕ
  w : List ℕ
  cw : List (List (Fin 6) × ℕ)
  x4 : List (List (Fin 6) × ℕ)
  x6 : List (List (Fin 6) × ℕ)
  x9 : List (List (Fin 6) × ℕ)

private inductive OrbitCase where
  | direct (edges : List (Fin 3 × Fin 3)) (s : OrbitSpec)
  | split (edges : List (Fin 3 × Fin 3)) (T Tc : List (Fin 6)) (s1 s2 : OrbitSpec)

private def OrbitCase.edges : OrbitCase → List (Fin 3 × Fin 3)
  | .direct es _ | .split es _ _ _ _ => es

private def orbitTable : Fin 13 → OrbitCase
  | 0 => .direct [(0, 0), (0, 1)] ⟨5, [3, 1, 1, 2, 2, 1], [([0, 4], 1), ([0, 3], 1)], [], [], []⟩
  | 1 => .direct [(0, 0), (1, 0)] ⟨5, [2, 2, 1, 3, 1, 1], [([1, 3], 1), ([0, 3], 1)], [], [], []⟩
  | 2 => .split [(0, 0), (0, 1), (1, 0)] [0, 1, 5] [2, 3, 4] ⟨6, [3, 1, 1, 3, 2, 1],
      [([1, 3], 1), ([0, 4], 1), ([0, 3], 2)], [([1, 3], 1)], [], [([0, 1, 2], 1), ([0, 1, 5], 1)]⟩
      ⟨4, [2, 1, 0, 2, 1, 1], [([1, 3], 1), ([0, 4], 1), ([0, 3], 1)], [], [([1, 2, 4], 1)],
        [([0, 1, 2], 1), ([2, 3, 4], 1)]⟩
  | 3 => .split [(0, 1), (0, 2), (1, 0)] [0, 2, 3] [1, 4, 5] ⟨3, [1, 1, 0, 1, 1, 1],
      [([1, 3], 1), ([0, 4], 1), ([0, 5], 1)], [], [], [([0, 1, 2], 1), ([0, 2, 3], 1)]⟩
      ⟨6, [3, 1, 1, 2, 2, 2], [([1, 3], 1), ([0, 4], 1), ([0, 5], 2)], [], [([1, 2, 5], 1)],
        [([0, 1, 2], 1), ([1, 4, 5], 1)]⟩
  | 4 => .split [(0, 0), (0, 1), (1, 0), (1, 1)] [0, 1, 5] [2, 3, 4] ⟨5, [2, 1, 1, 2, 2, 1],
      [([1, 4], 1), ([0, 4], 1), ([0, 3], 1)], [([1, 4], 1), ([1, 3], 1), ([0, 4], 1)], [],
      [([0, 1, 2], 1), ([0, 1, 5], 1)]⟩ ⟨5, [2, 2, 0, 2, 2, 1],
      [([1, 4], 1), ([1, 3], 1), ([0, 4], 1), ([0, 3], 1)], [], [],
      [([0, 1, 2], 1), ([2, 3, 4], 1)]⟩
  | 5 => .direct [(0, 0), (0, 2), (1, 0), (1, 1)] ⟨3, [1, 1, 0, 1, 1, 1],
      [([1, 4], 1), ([0, 5], 1), ([0, 3], 1)], [], [([0, 2, 4], 1)], [([0, 1, 2], 1)]⟩
  | 6 => .split [(0, 1), (1, 0), (2, 0)] [0, 3, 5] [1, 2, 4] ⟨6, [1, 2, 2, 3, 2, 1],
      [([1, 3], 2), ([2, 3], 1), ([0, 4], 1)], [], [([0, 1, 5], 1)],
      [([0, 1, 2], 1), ([0, 3, 5], 1)]⟩
      ⟨4, [1, 1, 1, 2, 1, 1], [([1, 3], 1), ([2, 3], 1), ([0, 4], 1)], [], [],
        [([0, 1, 2], 1), ([1, 2, 4], 1)]⟩
  | 7 => .direct [(0, 1), (0, 2), (1, 0), (2, 0)] ⟨4, [1, 1, 1, 2, 1, 1],
      [([1, 3], 1), ([2, 3], 1), ([0, 5], 1)], [], [([1, 2, 5], 1)], [([0, 1, 2], 1)]⟩
  | 8 => .direct [(0, 0), (0, 1), (1, 1), (2, 0)] ⟨5, [2, 1, 1, 2, 2, 1],
      [([1, 4], 1), ([2, 3], 1), ([0, 4], 1), ([0, 3], 1)], [], [], [([0, 1, 2], 1)]⟩
  | 9 => .split [(0, 0), (0, 2), (1, 1), (2, 0)] [0, 2, 4] [1, 3, 5] ⟨4, [1, 1, 1, 2, 1, 1],
      [([1, 4], 1), ([2, 3], 1), ([0, 3], 1)], [], [], [([0, 1, 2], 1), ([0, 2, 4], 1)]⟩
      ⟨4, [2, 0, 1, 2, 1, 1], [([0, 5], 1), ([2, 3], 1), ([0, 3], 1)], [], [([1, 2, 5], 1)],
        [([0, 1, 2], 1), ([1, 3, 5], 1)]⟩
  | 10 => .direct [(0, 1), (0, 2), (1, 0), (1, 1), (2, 0)] ⟨3, [1, 1, 0, 1, 1, 1],
      [([1, 4], 1), ([0, 5], 1), ([1, 3], 1)], [], [([1, 2, 5], 1)], [([0, 1, 2], 1)]⟩
  | 11 => .split [(0, 1), (0, 2), (1, 1), (1, 2), (2, 0)] [0, 1, 3] [2, 4, 5]
      ⟨4, [1, 1, 1, 1, 1, 2], [([2, 3], 1), ([0, 5], 1), ([1, 5], 1)], [], [],
        [([0, 1, 2], 1), ([0, 1, 3], 1)]⟩
      ⟨5, [2, 2, 0, 1, 2, 2], [([1, 4], 1), ([0, 4], 1), ([0, 5], 1), ([1, 5], 1)], [], [],
        [([0, 1, 2], 1), ([2, 4, 5], 1)]⟩
  | 12 => .direct [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] ⟨9, [2, 2, 2, 3, 3, 3],
      [([2, 3], 1), ([0, 4], 2), ([0, 5], 1), ([2, 4], 1), ([1, 5], 1), ([1, 3], 2)],
      [], [([0, 1, 3], 1), ([0, 1, 4], 1), ([0, 2, 3], 1), ([1, 2, 4], 1)], [([0, 1, 2], 3)]⟩

private def p2OfEdges (edges : List (Fin 3 × Fin 3)) (m : ℕ) : Bool :=
  edges.any fun (a, b) ↦ m == listMask6 [⟨a.1, by omega⟩, ⟨b.1 + 3, by omega⟩]

private def checkOrbitSpec (edges : List (Fin 3 × Fin 3)) (allowedX9 : List (List (Fin 6)))
    (s : OrbitSpec) : Bool :=
  let edgeMasks := edges.map fun (a, b) ↦ listMask6 [⟨a.1, by omega⟩, ⟨b.1 + 3, by omega⟩]
  checkSpec6 (p2OfEdges edges) s.den (wOfList s.w) s.cw s.x4 s.x6 s.x9 &&
  (s.cw.all fun p ↦ edgeMasks.contains (listMask6 p.1)) &&
  (s.x4.all fun p ↦ edgeMasks.contains (listMask6 p.1) &&
    edgeMasks.any fun em ↦ disjMask6 (listMask6 p.1) em) &&
  (s.x6.all fun p ↦ (cardMask6 (listMask6 p.1) == 3) &&
    edgeMasks.any fun em ↦ disjMask6 (listMask6 p.1) em) &&
  (s.x9.all fun p ↦ allowedX9.any fun t ↦ listMask6 p.1 == listMask6 t) &&
  (s.w.length == 6 && s.w.sum ≤ 2 * s.den) &&
  (s.w.sum * 41 + 8 * (s.cw.map Prod.snd).sum + 4 * (s.x4.map Prod.snd).sum +
    6 * (s.x6.map Prod.snd).sum + 9 * (s.x9.map Prod.snd).sum < s.den * (2 * 41 + 4))

private def checkOrbitCase : OrbitCase → Bool
  | .direct es s => checkOrbitSpec es [[0, 1, 2]] s
  | .split es T Tc s1 s2 => (cardMask6 (listMask6 T) == 3) && (cardMask6 (listMask6 Tc) == 3) &&
    disjMask6 (listMask6 T) (listMask6 Tc) &&
    checkOrbitSpec es [[0, 1, 2], T] s1 && checkOrbitSpec es [[0, 1, 2], Tc] s2

private lemma orbitTable_ok :
    (List.finRange 13).all (fun k ↦ checkOrbitCase (orbitTable k)) = true := by decide

private def maskNoDeg3A (m : ℕ) : Bool :=
  (List.finRange 3).all fun a ↦ !(hasBit9 m a 0 && hasBit9 m a 1 && hasBit9 m a 2)

private def maskNoDeg3B (m : ℕ) : Bool :=
  (List.finRange 3).all fun b ↦ !(hasBit9 m 0 b && hasBit9 m 1 b && hasBit9 m 2 b)

private def maskHasCross (m : ℕ) : Bool :=
  (List.finRange 3).any (fun a ↦ (hasBit9 m a 0 && hasBit9 m a 1) ||
    (hasBit9 m a 0 && hasBit9 m a 2) || (hasBit9 m a 1 && hasBit9 m a 2)) ||
  (List.finRange 3).any (fun b ↦ (hasBit9 m 0 b && hasBit9 m 1 b) ||
    (hasBit9 m 0 b && hasBit9 m 2 b) || (hasBit9 m 1 b && hasBit9 m 2 b))

private def canonOrbMasks : List ℕ :=
  (List.finRange 13).map fun k ↦ listMask9 (orbitTable k).edges

private lemma perm3_apply (k : Fin 6) (x : Fin 3) : perm3 k x = perm3Fun k x := rfl

private lemma bip9_norm_check :
    (List.range 32).all (fun hi ↦ (List.range 16).all (fun lo ↦
      let m := 16 * hi + lo
      !(maskNoDeg3A m && maskNoDeg3B m && maskHasCross m) ||
      (List.finRange 6).any fun p ↦ (List.finRange 6).any fun q ↦
        canonOrbMasks.contains (pullbackMask9 p q m))) = true := by decide

private lemma toFinset_eq_bipEdge_of_listMask6 {L : List (Fin 6)} {a b : Fin 3}
    (h : listMask6 [⟨a.1, by omega⟩, ⟨b.1 + 3, by omega⟩] = listMask6 L) :
    L.toFinset = bipEdge a b := (setMask6_eq_iff _ _).mp (by
  rw [← listMask6_eq_setMask6, ← h, listMask6_eq_setMask6]; simp [bipEdge, List.toFinset_cons])

private lemma spec_contra_of_orbitSpec {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (edges : List (Fin 3 × Fin 3)) (allowedX9 : List (List (Fin 6))) (s : OrbitSpec)
    (hE : activePairs M = (edges.map fun (a, b) ↦ bipEdge a b).toFinset)
    (hx9_bound : ∀ t ∈ allowedX9, supportCount M t.toFinset ≤ 9)
    (hok : checkOrbitSpec edges allowedX9 s = true) : False := by
  simp only [checkOrbitSpec, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, List.mem_map, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hcw_spec, hcw_m⟩, hx4_m⟩, hx6_m⟩, hx9_m⟩, hwl, _⟩, hq41⟩
  have hmemE {a b : Fin 3} (hab : (a, b) ∈ edges) : bipEdge a b ∈ activePairs M :=
    hE ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b), hab, rfl⟩)
  have hdisj_b {L : List (Fin 6)} {c d : Fin 3}
      (h : disjMask6 (listMask6 L) (listMask6 [⟨c.1, by omega⟩, ⟨d.1 + 3, by omega⟩]) = true) :
      Disjoint L.toFinset (bipEdge c d) := decide_eq_true_eq.mp (by
    rw [← disjMask6_setMask6, ← listMask6_eq_setMask6]
    simpa [listMask6_eq_setMask6, bipEdge, List.toFinset_cons] using h)
  refine weighted_bound_6_contra hq ha_lb hM (p2OfEdges edges) s.den (wOfList s.w) s.cw s.x4
    s.x6 s.x9 (fun S hS2 hpos ↦ by
      have hm : S ∈ activePairs M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS2, hpos⟩
      rw [hE, List.mem_toFinset, List.mem_map] at hm; obtain ⟨⟨a, b⟩, hab, rfl⟩ := hm
      exact List.any_eq_true.mpr ⟨(a, b), hab, beq_iff_eq.mpr (by
        rw [listMask6_eq_setMask6]; simp [bipEdge, List.toFinset_cons])⟩)
    (fun p hp ↦ let ⟨_, hab, heq⟩ := hcw_m p hp
      compCount_le_eight (by omega) hM (toFinset_eq_bipEdge_of_listMask6 heq ▸ hmemE hab))
    (fun p hp ↦ by
      obtain ⟨⟨_, _, heq⟩, ⟨_, ⟨_, hcd, rfl⟩, hdisj⟩⟩ := hx4_m p hp
      exact supportCount_pair_le_four_of_disjoint (by omega) hM (by
        rw [toFinset_eq_bipEdge_of_listMask6 heq]
        exact Finset.card_pair (Fin.ne_of_val_ne (by simp; omega))) (hmemE hcd) (hdisj_b hdisj))
    (fun p hp ↦ by
      obtain ⟨hc3, _, ⟨_, hcd, rfl⟩, hdisj⟩ := hx6_m p hp
      exact supportCount_triple_le_six_of_disjoint (by omega) hM
        (by rw [← cardMask6_setMask6, ← listMask6_eq_setMask6]; exact hc3)
        (hmemE hcd) (hdisj_b hdisj).symm)
    (fun p hp ↦ by
      obtain ⟨t, ht, heq⟩ := hx9_m p hp; rw [(setMask6_eq_iff p.1.toFinset t.toFinset).mp (by
        rw [← listMask6_eq_setMask6, ← listMask6_eq_setMask6]; exact heq)]; exact hx9_bound t ht)
    hcw_spec (by rw [sum_wOfList s.w hwl]; nlinarith)

private lemma fin3_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

private lemma maskNoDeg3A_of (E : Finset (Finset (Fin 6)))
    (h : ∀ a : Fin 3, ∃ b : Fin 3, bipEdge a b ∉ E) : maskNoDeg3A (maskOfBip E) = true :=
  List.all_eq_true.mpr fun a _ ↦ by
    obtain ⟨b, hb⟩ := h a
    have hf : hasBit9 (maskOfBip E) a b = false := (by rw [maskOfBip, hasBit9_sum9]; simp [hb])
    rcases fin3_eq_cases b with rfl | rfl | rfl <;> simp [hf]

private lemma maskNoDeg3B_of (E : Finset (Finset (Fin 6)))
    (h : ∀ b : Fin 3, ∃ a : Fin 3, bipEdge a b ∉ E) : maskNoDeg3B (maskOfBip E) = true :=
  List.all_eq_true.mpr fun b _ ↦ by
    obtain ⟨a, ha⟩ := h b
    have hf : hasBit9 (maskOfBip E) a b = false := (by rw [maskOfBip, hasBit9_sum9]; simp [ha])
    rcases fin3_eq_cases a with rfl | rfl | rfl <;> simp [hf]

private lemma maskHasCross_of (E : Finset (Finset (Fin 6))) {a₁ a₂ b₁ b₂ : Fin 3}
    (h1 : bipEdge a₁ b₁ ∈ E) (h2 : bipEdge a₂ b₂ ∈ E) (hne : bipEdge a₁ b₁ ≠ bipEdge a₂ b₂)
    (h12 : a₁ = a₂ ∨ b₁ = b₂) : maskHasCross (maskOfBip E) = true := by
  have hb1 : hasBit9 (maskOfBip E) a₁ b₁ = true := (by rw [maskOfBip, hasBit9_sum9]; simp [h1])
  have hb2 : hasBit9 (maskOfBip E) a₂ b₂ = true := (by rw [maskOfBip, hasBit9_sum9]; simp [h2])
  simp only [maskHasCross, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  rcases h12 with rfl | rfl
  · refine .inl ⟨a₁, ?_⟩; have hbb : b₁ ≠ b₂ := fun h ↦ hne (by rw [h])
    rcases fin3_eq_cases b₁ with rfl | rfl | rfl <;> rcases fin3_eq_cases b₂ with rfl | rfl | rfl
      <;> first | exact (hbb rfl).elim | simp [hb1, hb2]
  · refine .inr ⟨b₁, ?_⟩; have haa : a₁ ≠ a₂ := fun h ↦ hne (by rw [h])
    rcases fin3_eq_cases a₁ with rfl | rfl | rfl <;> rcases fin3_eq_cases a₂ with rfl | rfl | rfl
      <;> first | exact (haa rfl).elim | simp [hb1, hb2]

private lemma bip_deg3_spec_contra {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (hcr : ∀ e ∈ activePairs M, (e ∩ ({0, 1, 2} : Finset (Fin 6))).card = 1)
    (h9 : supportCount M {0, 1, 2} ≤ 9) (den : ℕ) (w : Fin 6 → ℕ)
    (cw : List (List (Fin 6) × ℕ)) (hmem : ∀ p ∈ cw, p.1.toFinset ∈ activePairs M)
    (hchk : checkSpec6 p2Hit012 den w cw [] [] [([0, 1, 2], 1)] = true)
    (halt : (∑ i : Fin 6, w i) * q + 8 * (cw.map Prod.snd).sum + 9 < den * (2 * q + 4)) : False :=
  weighted_bound_6_contra hq ha_lb hM p2Hit012 den w cw [] [] [([0, 1, 2], 1)]
    (p2Hit_of_inter hcr p2Hit012 p2Hit012_val) (cw_mem_comp8 (by omega) hM cw hmem)
    (by simp) (by simp) (fun p hp ↦ by
      rcases List.mem_singleton.mp hp with rfl; simpa [List.toFinset_cons] using h9)
    hchk (by simpa using halt)

private lemma permMat_inter_012 {q a : ℕ} {M : Fin 6 → Fin q → Fin a} (σ : Equiv.Perm (Fin 6))
    {A : Finset (Fin 6)} (him : ({0, 1, 2} : Finset (Fin 6)).image σ = A)
    (hcr : ∀ e ∈ activePairs M, (e ∩ A).card = 1) :
    ∀ e ∈ activePairs (permMat σ M), (e ∩ ({0, 1, 2} : Finset (Fin 6))).card = 1 := fun e he ↦ by
  rw [mem_activePairs_permMat_iff] at he
  have hc := Finset.card_image_of_injective (e ∩ {0, 1, 2}) σ.injective
  rw [Finset.image_inter _ _ σ.injective, him] at hc; rw [← hc]; exact hcr _ he

private lemma bip_shape_of_inter {E : Finset (Finset (Fin 6))} (hE2 : ∀ e ∈ E, e.card = 2)
    (hEc : ∀ e ∈ E, (e ∩ {0, 1, 2}).card = 1) {e : Finset (Fin 6)} (he : e ∈ E) :
    ∃ a b : Fin 3, e = bipEdge a b := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hEc e he)
  have hxm := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxm.1, hE2 e he])
  have hym := Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)
  have hy_not : y ∉ ({0, 1, 2} : Finset (Fin 6)) := fun hm ↦
    hym.1 (Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨hym.2, hm⟩))
  have hx3 : x.1 < 3 := (by have := hxm.2; fin_cases x <;> simp_all)
  have hy3 : 3 ≤ y.1 := by by_contra hlt; exact hy_not (by fin_cases y <;> simp at hlt ⊢)
  refine ⟨⟨x.1, hx3⟩, ⟨y.1 - 3, by omega⟩, ?_⟩
  rw [show e = {x, y} by rw [← Finset.insert_erase hxm.1, hy], bipEdge]
  have hy_eq : (⟨y.1 - 3 + 3, by omega⟩ : Fin 6) = y := Fin.ext (Nat.sub_add_cancel hy3)
  rw [hy_eq]

private lemma k33_non_matching_contra {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (A : Finset (Fin 6)) (hA3 : A.card = 3) (hcross : ∀ e ∈ activePairs M, (e ∩ A).card = 1)
    (hnot_disj : ¬ ∀ e₁ ∈ activePairs M, ∀ e₂ ∈ activePairs M, e₁ ≠ e₂ → Disjoint e₁ e₂) :
    False := by
  obtain ⟨A', hA'3, hA'c, _⟩ : ∃ A' : Finset (Fin 6), A'.card = 3 ∧
      (∀ e ∈ activePairs M, (e ∩ A').card = 1) ∧ supportCount M A' ≤ 9 := by
    rcases supportCount_triple_le_nine_or_compl (by omega) hM hA3 with h | h
    · exact ⟨A, hA3, hcross, h⟩
    · refine ⟨Finset.univ \ A, by rw [fin6_univ_sdiff_card, hA3], fun e he ↦ ?_, h⟩
      have hcu := Finset.card_sdiff_add_card_inter e A; rw [show e \ A = e ∩ (Finset.univ \ A)
        by ext x; simp, (Finset.mem_filter.mp he).2.1, hcross e he] at hcu; omega
  let B' := Finset.univ \ A'; have hB'3 : B'.card = 3 := (by rw [fin6_univ_sdiff_card, hA'3])
  obtain ⟨σ, hσ⟩ := extendNodupPerm_exists (A'.toList ++ B'.toList) (List.nodup_append.mpr
    ⟨Finset.nodup_toList A', Finset.nodup_toList B', fun _ hx _ hy hxy ↦ by
      subst hxy; simp only [Finset.mem_toList] at hx hy; exact (Finset.mem_sdiff.mp hy).2 hx⟩)
  let M₁ := permMat σ M; have hM₁ := permMat_mem_matClass σ hM
  have him012 : ({0, 1, 2} : Finset (Fin 6)).image σ = A' := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
      (by rw [Finset.card_image_of_injective _ σ.injective, hA'3]; decide)
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    have hi3 : i.1 < 3 := (by fin_cases i <;> simp_all)
    rw [hσ i.1 (by simp [hA'3, hB'3]),
      List.getElem_append_left (by simp only [Finset.length_toList, hA'3]; exact hi3)]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have hM₁_9 : supportCount M₁ {0, 1, 2} ≤ 9 := (by rwa [supportCount_permMat, him012])
  have hM₁_cr := permMat_inter_012 σ him012 hA'c
  have hM₁_nd : ¬ ∀ e₁ ∈ activePairs M₁, ∀ e₂ ∈ activePairs M₁, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro hd; apply hnot_disj; intro e₁ he₁ e₂ he₂ hne
    have hm (e) (he : e ∈ activePairs M) : e.image σ.symm ∈ activePairs M₁ := by
      rw [mem_activePairs_permMat_iff, Finset.image_image]; simpa using he
    simpa [Finset.image_image] using (Finset.disjoint_image σ.injective).mpr
      (hd _ (hm _ he₁) _ (hm _ he₂) (fun h ↦ hne (Finset.image_injective σ.symm.injective h)))
  have hcombine (p q0 : Equiv.Perm (Fin 3)) : supportCount (permMat (combinePerm p q0) M₁)
      {0, 1, 2} ≤ 9 ∧ ∀ e ∈ activePairs (permMat (combinePerm p q0) M₁),
        (e ∩ ({0, 1, 2} : Finset (Fin 6))).card = 1 :=
    ⟨by rwa [supportCount_permMat, image_combinePerm_012],
     permMat_inter_012 (combinePerm p q0) (image_combinePerm_012 p q0) hM₁_cr⟩
  by_cases hdegA : ∃ a₀ : Fin 3, ∀ b₀ : Fin 3, bipEdge a₀ b₀ ∈ activePairs M₁
  · obtain ⟨a₀, ha₀⟩ := hdegA; let τ := combinePerm (Equiv.swap 0 a₀) 1
    obtain ⟨h9, hcr⟩ := hcombine (Equiv.swap 0 a₀) 1
    have h0 (b₀ : Fin 3) : {0, ⟨b₀.1 + 3, by omega⟩} ∈ activePairs (permMat τ M₁) := by
      change bipEdge 0 b₀ ∈ activePairs (permMat τ M₁)
      rw [mem_activePairs_permMat_iff, image_combinePerm_bipEdge]; simpa using ha₀ b₀
    exact bip_deg3_spec_contra hq ha_lb (permMat_mem_matClass τ hM₁) hcr h9 3
      (wOfList [2, 0, 0, 1, 1, 1]) [([0, 3], 1), ([0, 4], 1), ([0, 5], 1)]
      (activePair_cons (h0 0) <| activePair_cons (h0 1) <| activePair_cons (h0 2) (by simp))
      bip_small_checks.1 (by rw [sum_wOfList _ rfl]; simp; omega)
  by_cases hdegB : ∃ b₀ : Fin 3, ∀ a₀ : Fin 3, bipEdge a₀ b₀ ∈ activePairs M₁
  · obtain ⟨b₀, hb₀⟩ := hdegB; let τ := combinePerm 1 (Equiv.swap 0 b₀)
    obtain ⟨h9, hcr⟩ := hcombine 1 (Equiv.swap 0 b₀)
    have h0 (a₀ : Fin 3) : {⟨a₀.1, by omega⟩, 3} ∈ activePairs (permMat τ M₁) := by
      change bipEdge a₀ 0 ∈ activePairs (permMat τ M₁)
      rw [mem_activePairs_permMat_iff, image_combinePerm_bipEdge]; simpa using hb₀ a₀
    exact bip_deg3_spec_contra hq ha_lb (permMat_mem_matClass τ hM₁) hcr h9 7
      (wOfList [2, 2, 2, 5, 1, 1]) [([0, 3], 2), ([1, 3], 2), ([2, 3], 2)]
      (activePair_cons (h0 0) <| activePair_cons (h0 1) <| activePair_cons (h0 2) (by simp))
      bip_small_checks.2 (by rw [sum_wOfList _ rfl]; simp; omega)
  push Not at hdegA hdegB; let m := maskOfBip (activePairs M₁)
  have hnoA := maskNoDeg3A_of (activePairs M₁) hdegA; have hm_lt : m < 512 := sum9_lt _
  have hnoB := maskNoDeg3B_of (activePairs M₁) hdegB
  let hc2 (N : Fin 6 → Fin q → Fin a) : ∀ e ∈ activePairs N, e.card = 2 :=
    fun _ he ↦ (Finset.mem_filter.mp he).2.1
  have hcross_m : maskHasCross m = true := by
    push Not at hM₁_nd; obtain ⟨e₁, he₁, e₂, he₂, hne, hndj⟩ := hM₁_nd
    obtain ⟨a₁, b₁, rfl⟩ := bip_shape_of_inter (hc2 M₁) hM₁_cr he₁
    obtain ⟨a₂, b₂, rfl⟩ := bip_shape_of_inter (hc2 M₁) hM₁_cr he₂
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hndj
    refine maskHasCross_of (activePairs M₁) he₁ he₂ hne ?_
    simp only [bipEdge, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> first
      | exact .inl (Fin.ext (Fin.mk.inj h)) | exact .inr (Fin.ext (by have := Fin.mk.inj h; omega))
  have hnorm := List.all_eq_true.mp (List.all_eq_true.mp bip9_norm_check (m / 16)
    (List.mem_range.mpr (by omega))) (m % 16) (List.mem_range.mpr (by omega))
  dsimp only at hnorm; rw [show 16 * (m / 16) + m % 16 = m by omega, hnoA, hnoB, hcross_m]
    at hnorm; simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_finRange, canonOrbMasks, List.contains_iff_mem, List.mem_map, true_and] at hnorm
  obtain ⟨p, q0, k, hk⟩ := hnorm; let τ := combinePerm (perm3 p) (perm3 q0)
  let M₂ := permMat τ M₁; have hM₂ := permMat_mem_matClass τ hM₁
  obtain ⟨hM₂_9, hM₂_cr⟩ := hcombine (perm3 p) (perm3 q0)
  have hM₂_mask : maskOfBip (activePairs M₂) = pullbackMask9 p q0 m := sum9_congr fun a b ↦ by
    rw [decide_eq_decide.mpr ((mem_activePairs_permMat_iff _ _ _).trans
      (by rw [image_combinePerm_bipEdge, perm3_apply, perm3_apply]))]
    exact (hasBit9_sum9 (fun x y ↦ decide (bipEdge x y ∈ activePairs M₁)) _ _).symm
  have hE₂ : activePairs M₂ =
      ((orbitTable k).edges.map fun (a, b) ↦ bipEdge a b).toFinset := by
    ext e; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := bip_shape_of_inter (hc2 M₂) hM₂_cr he
      have hb : hasBit9 (maskOfBip (activePairs M₂)) a b = true :=
        (by rw [maskOfBip, hasBit9_sum9]; exact decide_eq_true he)
      rw [hM₂_mask, ← hk, listMask9, hasBit9_sum9, decide_eq_true_eq] at hb
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b), hb, rfl⟩)
    · rw [List.mem_toFinset, List.mem_map] at he; obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
      have hb : hasBit9 (listMask9 (orbitTable k).edges) a b = true :=
        (by rw [listMask9, hasBit9_sum9, decide_eq_true_eq]; exact hab)
      rwa [hk, ← hM₂_mask, maskOfBip, hasBit9_sum9, decide_eq_true_eq] at hb
  have h9p (L : List (Fin 6)) (h0 : supportCount M₂ L.toFinset ≤ 9) :
      ∀ t ∈ [[0, 1, 2], L], supportCount M₂ t.toFinset ≤ 9 := fun t ht ↦ by
    rcases List.mem_cons.mp ht with rfl | ht; · simpa [List.toFinset_cons] using hM₂_9
    · rcases List.mem_singleton.mp ht with rfl; exact h0
  have hcase_ok := List.all_eq_true.mp orbitTable_ok k (List.mem_finRange k)
  cases hc : orbitTable k with
  | direct es s =>
    rw [hc] at hcase_ok hE₂; exact spec_contra_of_orbitSpec hq ha_lb hM₂ es [[0, 1, 2]] s hE₂
      (fun t ht ↦ by rw [List.mem_singleton.mp ht]; simpa [List.toFinset_cons] using hM₂_9)
      hcase_ok
  | split es T Tc s1 s2 =>
    rw [hc] at hcase_ok hE₂
    simp only [checkOrbitCase, Bool.and_eq_true, beq_iff_eq] at hcase_ok
    rcases hcase_ok with ⟨⟨⟨⟨hT3, hTc3⟩, hdisj⟩, hs1⟩, hs2⟩
    have hc3 (L : List (Fin 6)) (h : cardMask6 (listMask6 L) = 3) : L.toFinset.card = 3 := by
      rwa [← cardMask6_setMask6, ← listMask6_eq_setMask6]
    have hT3' := hc3 T hT3; have hTc3' := hc3 Tc hTc3
    have hdisj' : Disjoint T.toFinset Tc.toFinset := decide_eq_true_eq.mp (by
      rw [← disjMask6_setMask6, ← listMask6_eq_setMask6, ← listMask6_eq_setMask6]; exact hdisj)
    have hTc_eq : Tc.toFinset = Finset.univ \ T.toFinset := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj' hx⟩)
      (by rw [fin6_univ_sdiff_card, hT3', hTc3'])
    rcases supportCount_triple_le_nine_or_compl (by omega) hM₂ hT3' with h9 | h9
    · exact spec_contra_of_orbitSpec hq ha_lb hM₂ es [[0, 1, 2], T] s1 hE₂ (h9p T h9) hs1
    · exact spec_contra_of_orbitSpec hq ha_lb hM₂ es [[0, 1, 2], Tc] s2 hE₂
        (h9p Tc (hTc_eq ▸ h9)) hs2

private theorem upper_non_matching_or_even_6 {q a : ℕ} (hq : 41 ≤ q)
    (ha_lb : 2 * q + 4 ≤ a) (M : Fin 6 → Fin q → Fin a)
    (hM : M ∈ MatClass 6 q Finset.univ) : a ≤ 2 * q + 4 ∧ (a = 2 * q + 4 → Even q) := by
  obtain ⟨A, hAle, hcross⟩ := exists_bipartition_of_no_k3_no_c5 (activePairs M)
    (fun _ he ↦ (Finset.mem_filter.mp he).2.1)
    (fun ⟨_, _, _, huv, hvw, huw, h1, h2, h3⟩ ↦
      no_triangle_in_activePairs hq ha_lb hM huv hvw huw h1 h2 h3)
    (fun ⟨_, _, _, _, _, hc, h01, h12, h23, h34, h40⟩ ↦
      no_c5_in_activePairs hq ha_lb hM hc h01 h12 h23 h34 h40)
  obtain ⟨A', hA'3, hcross'⟩ := exists_three_vs_three_of_bipart hq ha_lb hM A hAle hcross
  by_cases hdisj : ∀ e₁ ∈ activePairs M, ∀ e₂ ∈ activePairs M, e₁ ≠ e₂ → Disjoint e₁ e₂
  · exact matching_case_even_q hq ha_lb hM hdisj
  · exact False.elim (k33_non_matching_contra hq ha_lb hM A' hA'3 hcross' hdisj)

/-! ### 8. Main Exact Formulas for $p = 6$ -/

/-- For `41 ≤ q` with `Odd q`, `achrCompleteProd 6 q = 2 * q + 3`. -/
theorem theorem_known_part5 {q : ℕ} (hq : 41 ≤ q) (hodd : Odd q) :
    achrCompleteProd 6 q = 2 * q + 3 := by
  have hlb := theorem_known_part5_lower hq hodd; by_contra hne
  have ha_lb : 2 * q + 4 ≤ achrCompleteProd 6 q := (by omega)
  obtain ⟨M, hM⟩ := exists_matClass_of_achrCompleteProd (p := 6) (q := q) (by omega) (by omega)
  have hup := upper_non_matching_or_even_6 hq ha_lb M hM
  exact (Nat.not_even_iff_odd.mpr hodd) (hup.2 (by have := hup.1; omega))

/-- For `42 ≤ q` with `Even q`, `achrCompleteProd 6 q = 2 * q + 4`. -/
theorem theorem_known_part6 {q : ℕ} (hq : 42 ≤ q) (heven : Even q) :
    achrCompleteProd 6 q = 2 * q + 4 := by
  have hlb := theorem_known_part6_lower hq heven
  obtain ⟨M, hM⟩ := exists_matClass_of_achrCompleteProd (p := 6) (q := q) (by omega) (by omega)
  obtain ⟨_, _⟩ := upper_non_matching_or_even_6 (by omega) hlb M hM; omega

end Papers.arxiv_2207_01023
