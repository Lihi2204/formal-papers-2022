module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08936.CompleteBipartiteInterval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extreme-Pair Complete Bipartite POPs and Two-Term Rational OGFs

Enumeration recurrence, shared two-term unreduced and reduced rational ordinary generating
functions, and `k = 2, 3` reduced-formula counterexamples for the extreme-pair complete
bipartite partially ordered pattern `A = {1, k}` from Section 1 of Sergey
Kitaev and Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by bipartite
graphs* (`arXiv:2204.08936`, `main.tex`, lines 194–201),
formalized under standard Lean axioms.

## Main declarations

- `extremeCompleteBipartite`, `extremeCompleteBipartite_def`, `size_extremeCompleteBipartite`,
  `lt_extremeCompleteBipartite_iff`, `extremeCompleteBipartite_two_not_lt`: extreme-pair
  complete bipartite POP `completeBipartite k _ {0, k - 1}` for `k ≥ 2`.
- `avoidCount_extremeCompleteBipartite`: two-term recurrence for `A = {1, k}` valid for all
  `k ≥ 2`.
- `avoidOgf_of_two_term_recurrence_unreduced`, `avoidOgf_of_two_term_recurrence`: shared
  unreduced (`k ≥ 2`) and reduced (`k ≥ 4`) rational OGF solvers for two-term recurrences.
- `avoidOgf_extremeCompleteBipartite_unreduced`, `avoidOgf_extremeCompleteBipartite`,
  `avoidOgf_extremeCompleteBipartite_two`,
  `avoidOgf_extremeCompleteBipartite_two_ne_paper_reduced`,
  `avoidOgf_extremeCompleteBipartite_three`,
  `coeff_one_avoidOgf_extremeCompleteBipartite_three_ne_paper_reduced`: exact OGFs for
  `extremeCompleteBipartite` and counterexamples at `k = 2, 3` for the reduced numerator sum.

## Source correspondence (`main.tex`, `arXiv:2204.08936`)

- Theorem 1.2 (, lines 194–201): `extremeCompleteBipartite`,
  `avoidCount_extremeCompleteBipartite`, `avoidOgf_extremeCompleteBipartite_unreduced`,
  `avoidOgf_extremeCompleteBipartite`.

## Formalization Notes

In Theorem 1.2 (`main.tex`, lines 194–201, `arXiv:2204.08936`),
the recurrence holds for all `k ≥ 2`, while the reduced OGF numerator `A(x) - B(x) + C(x)` with
upper limits `k - 3`, `k - 4`, `k - 5` requires `k ≥ 4`: at `k = 2` it gives `0 ≠ 1 + x`
(`avoidOgf_extremeCompleteBipartite_two_ne_paper_reduced`), and at `k = 3` it gives `(1 - 2x)⁻¹`
(`x¹` coeff `2`) rather than `(1 - x)(1 - 2x)⁻¹` (`x¹` coeff `1`,
`coeff_one_avoidOgf_extremeCompleteBipartite_three_ne_paper_reduced`).
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section ExtremeCompleteBipartiteAndOgf

/-- Complete bipartite POP `p = ({1, k} / B)` of length `k ≥ 2` whose upper part consists of the
first and last positions (`0` and `k - 1` in `Fin k`; at `k = 2` this is two incomparable
elements). -/
def extremeCompleteBipartite (k : ℕ) (hk : 2 ≤ k) : PosetPattern :=
  completeBipartite k (by omega) {⟨0, by omega⟩, ⟨k - 1, by omega⟩}

/-- Explicit definition of `extremeCompleteBipartite`. -/
theorem extremeCompleteBipartite_def (k : ℕ) (hk : 2 ≤ k) :
    extremeCompleteBipartite k hk =
      completeBipartite k (by omega) {⟨0, by omega⟩, ⟨k - 1, by omega⟩} := by
  rfl

/-- `extremeCompleteBipartite k hk` has length `k`. -/
@[simp, grind =] theorem size_extremeCompleteBipartite (k : ℕ) (hk : 2 ≤ k) :
    (extremeCompleteBipartite k hk).size = k := by
  exact size_completeBipartite k (by omega) _

/-- Strict order characterization of `extremeCompleteBipartite k hk`. -/
@[simp, grind =] theorem lt_extremeCompleteBipartite_iff (k : ℕ) (hk : 2 ≤ k)
    (a b : Fin (extremeCompleteBipartite k hk).size) :
    (extremeCompleteBipartite k hk).lt a b ↔
      a.cast (size_extremeCompleteBipartite k hk) ∉
          ({⟨0, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)) ∧
        b.cast (size_extremeCompleteBipartite k hk) ∈
          ({⟨0, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)) := by
  exact lt_completeBipartite_iff k (by omega) _ a b

/-- At `k = 2`, `extremeCompleteBipartite 2 le_rfl` consists of two incomparable elements. -/
theorem extremeCompleteBipartite_two_not_lt
    (a b : Fin (extremeCompleteBipartite 2 le_rfl).size) :
    ¬ (extremeCompleteBipartite 2 le_rfl).lt a b := by
  rw [lt_extremeCompleteBipartite_iff]
  rintro ⟨ha, _⟩
  obtain ⟨a2, rfl⟩ : ∃ a2 : Fin 2, a = a2.cast (size_extremeCompleteBipartite 2 le_rfl).symm :=
    ⟨a.cast (size_extremeCompleteBipartite 2 le_rfl), by simp⟩
  simp only [Fin.cast_cast, Fin.cast_eq_self] at ha
  fin_cases a2 <;> simp at ha

private lemma card_avoidFinset_filter_pos_lt {m r : ℕ} (p : PosetPattern) (pos : Fin (m + 1))
    (hr : r ≤ m + 1)
    (hback : ∀ ω : Equiv.Perm (Fin (m + 1)),
      (ω pos).val < r → (ω.deletePos pos).AvoidsPosetPattern p → ω.AvoidsPosetPattern p) :
    ((p.avoidFinset (m + 1)).filter fun ω : Equiv.Perm (Fin (m + 1)) ↦ (ω pos).val < r).card =
      r * p.avoidCount m := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun v : Fin (m + 1) ↦ v.val < r
  have hS_card : S.card = r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [S]
    · have hS_eq : S = Finset.univ.filter fun v : Fin (m + 1) ↦ 0 ≤ v.val ∧ v.val ≤ r - 1 := by
        ext v; simp [S]; omega
      rw [hS_eq, card_filter_Icc_fin (by omega) (by omega)]; omega
  have hbij : ((p.avoidFinset (m + 1)).filter
        fun ω : Equiv.Perm (Fin (m + 1)) ↦ (ω pos).val < r).card =
      (p.avoidFinset m ×ˢ S).card := by
    refine Finset.card_bij (fun ω _ ↦ (ω.deletePos pos, ω pos))
      (fun ω hω ↦ by
        simp only [Finset.mem_filter, mem_avoidFinset] at hω
        simp only [Finset.mem_product, mem_avoidFinset, S, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hω.1.deletePos pos, hω.2⟩)
      (fun ω₁ _ ω₂ _ heq ↦ (Equiv.Perm.deletePosEquiv m pos).injective
        (by simpa only [Equiv.Perm.deletePosEquiv_apply] using heq))
      (fun ⟨π, v⟩ hpv ↦ ?_)
    simp only [Finset.mem_product, mem_avoidFinset, S, Finset.mem_filter, Finset.mem_univ,
      true_and] at hpv
    refine ⟨Equiv.Perm.insertPosVal pos v π, ?_, by simp⟩
    simp only [Finset.mem_filter, mem_avoidFinset, Equiv.Perm.insertPosVal_self]
    exact ⟨hback _ (by simpa using hpv.2) (by simpa using hpv.1), hpv.2⟩
  rw [hbij, Finset.card_product, hS_card, ← avoidCount_def, mul_comm]

private lemma extreme_back_zero {k m : ℕ} (hk : 3 ≤ k) {r : ℕ} (hr : r ≤ k - 2)
    (ω : Equiv.Perm (Fin (m + 1))) (hω : (ω 0).val < r)
    (hdel : (ω.deletePos 0).AvoidsPosetPattern (extremeCompleteBipartite k (by omega))) :
    ω.AvoidsPosetPattern (extremeCompleteBipartite k (by omega)) := by
  let A : Finset (Fin k) := {⟨0, by omega⟩, ⟨k - 1, by omega⟩}
  have hA_card : A.card = 2 := Finset.card_pair (by simp [Fin.ext_iff]; omega)
  have hpeq := isPEquivalentVal_completeBipartite_zero (k := k) (by omega) A (by simp [A]) ω
    (by omega)
  rw [isPEquivalentVal_iff, Equiv.Perm.deleteVal_def, Equiv.symm_apply_apply] at hpeq
  exact hpeq.mpr hdel

private lemma extreme_back_last {k m : ℕ} (hk : 3 ≤ k) {r : ℕ} (hr : r ≤ k - 2)
    (ω : Equiv.Perm (Fin (m + 1))) (hω : (ω (Fin.last m)).val < r)
    (hdel : (ω.deletePos (Fin.last m)).AvoidsPosetPattern
      (extremeCompleteBipartite k (by omega))) :
    ω.AvoidsPosetPattern (extremeCompleteBipartite k (by omega)) := by
  let A : Finset (Fin k) := {⟨0, by omega⟩, ⟨k - 1, by omega⟩}
  have hA_card : A.card = 2 := Finset.card_pair (by simp [Fin.ext_iff]; omega)
  rw [extremeCompleteBipartite_def] at hdel ⊢
  rw [Equiv.Perm.avoidsPosetPattern_iff] at hdel ⊢
  intro hcon; apply hdel
  rcases (Equiv.Perm.containsPosetPattern_completeBipartite_iff (by omega) A ω).mp hcon with
    ⟨e, he⟩
  refine contains_completeBipartite_deletePos_of_ne (by omega) A he fun x hxlast ↦ ?_
  have hx_eq : x = ⟨k - 1, by omega⟩ := by
    by_contra hne
    have hne_val : x.val ≠ k - 1 := fun h ↦ hne (Fin.ext h)
    have hel : (e x).val < (e ⟨k - 1, by omega⟩).val :=
      e.lt_iff_lt.mpr (Fin.lt_def.mpr (by have := x.isLt; dsimp; omega))
    have h2 := (e ⟨k - 1, by omega⟩).isLt
    rw [hxlast] at hel; change m < _ at hel; omega
  have hsub : ∀ b ∈ Finset.univ \ A, ω (e b) ∈ Finset.Iio (ω (Fin.last m)) := fun b hb ↦ by
    rw [Finset.mem_Iio, ← hxlast]
    exact he x (hx_eq ▸ by simp [A]) b (Finset.mem_sdiff.mp hb).2
  have hinj : Function.Injective (fun b : Fin k ↦ ω (e b)) := ω.injective.comp e.injective
  have hcard := Finset.card_le_card_of_injOn _ hsub hinj.injOn
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
    hA_card, Fin.card_Iio] at hcard
  omega

/-- Recurrence for `extremeCompleteBipartite k hk` (`A = {1, k}`) for all `k ≥ 2`. -/
theorem avoidCount_extremeCompleteBipartite {k : ℕ} (hk : 2 ≤ k) :
    let p := extremeCompleteBipartite k hk
    (∀ n < k, p.avoidCount n = n.factorial) ∧
      ∀ n ≥ k,
        (p.avoidCount n : ℤ) =
          2 * ((k : ℤ) - 2) * p.avoidCount (n - 1) -
            ((k : ℤ) - 2) * ((k : ℤ) - 3) * p.avoidCount (n - 2) := by
  intro p
  refine ⟨fun n hn ↦ p.avoidCount_of_lt (by simpa [p] using hn), fun n hnk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hzero : p.avoidCount n = 0 := by
      rw [avoidCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ω hω
      rw [mem_avoidFinset, Equiv.Perm.avoidsPosetPattern_iff,
        Equiv.Perm.containsPosetPattern_iff] at hω
      let e2 : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun x ↦ ⟨x.val, by omega⟩) fun _ _ hab ↦ hab
      exact hω ⟨(Fin.castOrderIso (size_extremeCompleteBipartite 2 le_rfl)).toOrderEmbedding.trans
        e2, (isEmbedding_def _ _ _).mpr fun a b hab ↦
          absurd hab (extremeCompleteBipartite_two_not_lt a b)⟩
    rw [hzero]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    let U := p.avoidFinset (m + 2)
    let F0 := U.filter fun ω : Equiv.Perm (Fin (m + 2)) ↦ (ω 0).val < k - 2
    let F1 := U.filter fun ω : Equiv.Perm (Fin (m + 2)) ↦ (ω (Fin.last (m + 1))).val < k - 2
    have hunion : F0 ∪ F1 = U := by
      ext ω; simp only [Finset.mem_union, F0, F1, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hω ↦ ?_⟩
      by_contra! hboth
      have hb0 : k - 2 ≤ (ω 0).val := hboth.1 hω
      have hbl : k - 2 ≤ (ω (Fin.last (m + 1))).val := hboth.2 hω
      let S : Finset (Fin (m + 2)) := Finset.univ.filter fun v : Fin (m + 2) ↦ v.val < k - 2
      have hS_card : S.card = k - 2 := by
        have hS_eq : S = Finset.univ.filter fun v : Fin (m + 2) ↦
            0 ≤ v.val ∧ v.val ≤ k - 3 := by ext v; simp [S]; omega
        rw [hS_eq, card_filter_Icc_fin (by omega) (by omega)]; omega
      let M : Finset (Fin (m + 2)) := S.map ω.symm.toEmbedding
      have hM_card : M.card = k - 2 := by rw [Finset.card_map, hS_card]
      let s : Fin (k - 2) ↪o Fin (m + 2) := M.orderEmbOfFin hM_card
      have hs_mid : ∀ idx : Fin (k - 2), 0 < (s idx).val ∧ (s idx).val < m + 1 := fun idx ↦ by
        rcases Finset.mem_map.mp (M.orderEmbOfFin_mem hM_card idx) with ⟨v, hvS, hvs⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
        change ω.symm v = s idx at hvs
        have hne0 : (s idx).val ≠ 0 := fun hz ↦ by
          have hv0 : v = ω 0 := by
            rw [← Equiv.apply_symm_apply ω v, hvs, (Fin.ext hz : s idx = 0)]
          rw [hv0] at hvS; omega
        have hnel : (s idx).val ≠ m + 1 := fun hl ↦ by
          have hvl : v = ω (Fin.last (m + 1)) := by
            rw [← Equiv.apply_symm_apply ω v, hvs, (Fin.ext hl : s idx = Fin.last (m + 1))]
          rw [hvl] at hvS; omega
        have hisLt := (s idx).isLt; omega
      let f : Fin k → Fin (m + 2) := fun x ↦
        if x.val = 0 then 0 else if hx : x.val = k - 1 then Fin.last (m + 1)
        else s ⟨x.val - 1, by omega⟩
      have hf_mono : StrictMono f := fun x y hxy ↦ by
        have hxy_val : x.val < y.val := hxy
        change (f x).val < (f y).val; dsimp only [f]
        split_ifs <;> try omega
        · change 0 < m + 1; omega
        · exact (hs_mid _).1
        · exact (hs_mid _).2
        · exact s.lt_iff_lt.mpr (by change x.val - 1 < y.val - 1; omega)
      let e : Fin k ↪o Fin (m + 2) := OrderEmbedding.ofStrictMono f hf_mono
      have hcon : ω.ContainsPosetPattern p := by
        dsimp only [p]
        rw [extremeCompleteBipartite_def, Equiv.Perm.containsPosetPattern_completeBipartite_iff]
        refine ⟨e, fun a ha b hb ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb; push Not at hb
        have hb0' : b.val ≠ 0 := fun h ↦ hb.1 (Fin.ext h)
        have hbl' : b.val ≠ k - 1 := fun h ↦ hb.2 (Fin.ext h)
        have heb : e b = s ⟨b.val - 1, by omega⟩ := by
          change f b = _; dsimp only [f]; split_ifs <;> first | rfl | omega
        have hωb : (ω (e b)).val < k - 2 := by
          rw [heb]
          rcases Finset.mem_map.mp (M.orderEmbOfFin_mem hM_card ⟨b.val - 1, by omega⟩) with
            ⟨v, hvS, hvs⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
          change ω.symm v = s _ at hvs; rwa [← hvs, Equiv.apply_symm_apply]
        have hωa : k - 2 ≤ (ω (e a)).val := by
          rcases ha with rfl | rfl
          · exact hb0
          · have hel : e ⟨k - 1, by omega⟩ = Fin.last (m + 1) := by
              change f _ = _; dsimp [f]; split_ifs <;> first | rfl | omega
            rw [hel]; exact hbl
        exact Fin.lt_def.mpr (by omega)
      exact (Equiv.Perm.avoidsPosetPattern_iff ω p).mp (mem_avoidFinset.mp hω) hcon
    have hF0 : F0.card = (k - 2) * p.avoidCount (m + 1) :=
      card_avoidFinset_filter_pos_lt p 0 (by omega) (extreme_back_zero hk3 le_rfl)
    have hF1 : F1.card = (k - 2) * p.avoidCount (m + 1) :=
      card_avoidFinset_filter_pos_lt p (Fin.last (m + 1)) (by omega)
        (extreme_back_last hk3 le_rfl)
    have hinter : (F0 ∩ F1).card = (k - 2) * ((k - 3) * p.avoidCount m) := by
      let T : Finset (Equiv.Perm (Fin (m + 1))) :=
        (p.avoidFinset (m + 1)).filter fun π ↦ (π (Fin.last m)).val < k - 3
      let V0 : Finset (Fin (m + 2)) := Finset.univ.filter fun v : Fin (m + 2) ↦ v.val < k - 2
      have hT_card : T.card = (k - 3) * p.avoidCount m :=
        card_avoidFinset_filter_pos_lt p (Fin.last m) (by omega)
          (extreme_back_last hk3 (by omega))
      have hV0_card : V0.card = k - 2 := by
        have h_eq : V0 = Finset.univ.filter fun v : Fin (m + 2) ↦
            0 ≤ v.val ∧ v.val ≤ k - 3 := by ext v; simp [V0]; omega
        rw [h_eq, card_filter_Icc_fin (by omega) (by omega)]; omega
      have hsucc : ∀ (v₀ : Fin (m + 2)), v₀.val < k - 2 →
          ∀ u : Fin (m + 1), (v₀.succAbove u).val < k - 2 ↔ u.val < k - 3 := fun v₀ hv₀ u ↦ by
        by_cases huv : u.castSucc < v₀
        · rw [Fin.succAbove_of_castSucc_lt _ _ huv]
          have : u.val < v₀.val := huv; change u.val < k - 2 ↔ u.val < k - 3; omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp huv)]
          have : v₀.val ≤ u.val := not_lt.mp huv; change u.val + 1 < k - 2 ↔ u.val < k - 3; omega
      have hbij : (F0 ∩ F1).card = (T ×ˢ V0).card := by
        refine Finset.card_bij (fun ω _ ↦ (ω.deletePos 0, ω 0))
          (fun ω hω ↦ by
            simp only [Finset.mem_inter, F0, F1, Finset.mem_filter, U, mem_avoidFinset] at hω
            simp only [Finset.mem_product, T, V0, Finset.mem_filter, mem_avoidFinset,
              Finset.mem_univ, true_and]
            refine ⟨⟨hω.1.1.deletePos 0, ?_⟩, hω.1.2⟩
            rw [← hsucc (ω 0) hω.1.2, ω.succAbove_deletePos 0 (Fin.last m)]; exact hω.2.2)
          (fun ω₁ _ ω₂ _ heq ↦ (Equiv.Perm.deletePosEquiv (m + 1) 0).injective
            (by simpa only [Equiv.Perm.deletePosEquiv_apply] using heq))
          (fun ⟨π, v₀⟩ hpv ↦ ?_)
        simp only [Finset.mem_product, T, V0, Finset.mem_filter, mem_avoidFinset,
          Finset.mem_univ, true_and] at hpv
        let ω := Equiv.Perm.insertPosVal 0 v₀ π
        refine ⟨ω, ?_, by simp [ω]⟩
        have havoid : ω.AvoidsPosetPattern p :=
          extreme_back_zero hk3 le_rfl ω (by simpa [ω] using hpv.2) (by simpa [ω] using hpv.1.1)
        simp only [Finset.mem_inter, F0, F1, Finset.mem_filter, U, mem_avoidFinset, ω,
          Equiv.Perm.insertPosVal_self]
        refine ⟨⟨havoid, hpv.2⟩, havoid, ?_⟩
        have hlast_eq : Fin.last (m + 1) = (0 : Fin (m + 2)).succAbove (Fin.last m) := rfl
        rw [hlast_eq, Equiv.Perm.insertPosVal_succAbove 0 v₀ π (Fin.last m), hsucc v₀ hpv.2]
        exact hpv.1.2
      rw [hbij, Finset.card_product, hT_card, hV0_card, mul_comm]
    have hcard_ie := Finset.card_union_add_card_inter F0 F1
    rw [hunion, ← avoidCount_def, hF0, hF1, hinter] at hcard_ie
    have hcast : (p.avoidCount (m + 2) : ℤ) +
        ((k - 2 : ℕ) : ℤ) * (((k - 3 : ℕ) : ℤ) * (p.avoidCount m : ℤ)) =
        ((k - 2 : ℕ) : ℤ) * (p.avoidCount (m + 1) : ℤ) +
          ((k - 2 : ℕ) : ℤ) * (p.avoidCount (m + 1) : ℤ) := by exact_mod_cast hcard_ie
    have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    have hk3' : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
    rw [hk2, hk3'] at hcast
    change (p.avoidCount (m + 2) : ℤ) =
      2 * ((k : ℤ) - 2) * (p.avoidCount (m + 1) : ℤ) -
        ((k : ℤ) - 2) * ((k : ℤ) - 3) * (p.avoidCount m : ℤ)
    linarith

/-- Shared unreduced rational ordinary generating function for any POP `p` of size `k ≥ 2`
satisfying `a(n) = n!` for `n < k` and `a(n) = 2(k - 2) a(n - 1) - (k - 2)(k - 3) a(n - 2)` for
`n ≥ k`. -/
theorem avoidOgf_of_two_term_recurrence_unreduced {p : PosetPattern} {k : ℕ} (hk : 2 ≤ k)
    (hinit : ∀ n < k, p.avoidCount n = n.factorial)
    (hrec : ∀ n ≥ k,
      (p.avoidCount n : ℤ) =
        2 * ((k : ℤ) - 2) * p.avoidCount (n - 1) -
          ((k : ℤ) - 2) * ((k : ℤ) - 3) * p.avoidCount (n - 2)) :
    let c1 : ℚ := 2 * ((k : ℚ) - 2)
    let c2 : ℚ := ((k : ℚ) - 2) * ((k : ℚ) - 3)
    let A0 : PowerSeries ℚ :=
      ∑ i ∈ Finset.range k, PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i
    let B0 : PowerSeries ℚ :=
      PowerSeries.C c1 *
        ∑ i ∈ Finset.range (k - 1), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1)
    let C0 : PowerSeries ℚ :=
      PowerSeries.C c2 *
        ∑ i ∈ Finset.range (k - 2), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2)
    p.avoidOgf =
      (A0 - B0 + C0) *
        (1 - PowerSeries.C c1 * PowerSeries.X + PowerSeries.C c2 * PowerSeries.X ^ 2)⁻¹ := by
  intro c1 c2 A0 B0 C0
  let Q : PowerSeries ℚ :=
    1 - PowerSeries.C c1 * PowerSeries.X + PowerSeries.C c2 * PowerSeries.X ^ 2
  have hinv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q (by simp [Q])
  have hmul : Q * p.avoidOgf = A0 - B0 + C0 := by
    ext n
    have hexp : Q * p.avoidOgf =
        p.avoidOgf - PowerSeries.C c1 * (PowerSeries.X ^ 1 * p.avoidOgf) +
          PowerSeries.C c2 * (PowerSeries.X ^ 2 * p.avoidOgf) := by
      dsimp [Q]; rw [pow_one]; ring
    rw [hexp, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', map_add, map_sub]
    have hA : PowerSeries.coeff n A0 = if n < k then (n.factorial : ℚ) else 0 := by
      simpa only [Nat.add_zero, Nat.zero_le, true_and, Nat.sub_zero] using
        coeff_sum_range_C_mul_X_pow k (fun i ↦ (i.factorial : ℚ)) 0 n
    have hB : PowerSeries.coeff n B0 =
        c1 * if 1 ≤ n ∧ n < k - 1 + 1 then ((n - 1).factorial : ℚ) else 0 := by
      rw [PowerSeries.coeff_C_mul,
        coeff_sum_range_C_mul_X_pow (k - 1) (fun i ↦ (i.factorial : ℚ)) 1 n]
    have hC : PowerSeries.coeff n C0 =
        c2 * if 2 ≤ n ∧ n < k - 2 + 2 then ((n - 2).factorial : ℚ) else 0 := by
      rw [PowerSeries.coeff_C_mul,
        coeff_sum_range_C_mul_X_pow (k - 2) (fun i ↦ (i.factorial : ℚ)) 2 n]
    rw [hA, hB, hC, p.coeff_avoidOgf]
    by_cases hlt : n < k
    · rw [hinit n hlt]
      by_cases h1 : 1 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, p.coeff_avoidOgf, hinit (n - 1) (by omega)]
        by_cases h2 : 2 ≤ n
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, p.coeff_avoidOgf, hinit (n - 2) (by omega)]
          split_ifs <;> try omega
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]; split_ifs <;> try omega
          ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        have hn2 : ¬ (2 ≤ n) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn2]; split_ifs <;> try omega
        ring
    · have hge : k ≤ n := not_lt.mp hlt
      have h1 : 1 ≤ n := by omega
      have h2 : 2 ≤ n := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        p.coeff_avoidOgf, p.coeff_avoidOgf]
      split_ifs <;> try omega
      have hq : ((p.avoidCount n : ℤ) : ℚ) =
          ((2 * ((k : ℤ) - 2) * (p.avoidCount (n - 1) : ℤ) -
            ((k : ℤ) - 2) * ((k : ℤ) - 3) * (p.avoidCount (n - 2) : ℤ) : ℤ) : ℚ) :=
        congrArg Int.cast (hrec n hge)
      push_cast at hq; dsimp [c1, c2]; linarith
  calc
    p.avoidOgf = p.avoidOgf * (Q * Q⁻¹) := by rw [hinv, mul_one]
    _ = Q * p.avoidOgf * Q⁻¹ := by ring
    _ = (A0 - B0 + C0) * Q⁻¹ := by rw [hmul]

/-- Shared reduced rational ordinary generating function for any POP `p` of size `k ≥ 4`
satisfying the two-term recurrence: the `X ^ (k - 1)` and `X ^ (k - 2)` numerator terms cancel
identically, leaving summation upper bounds `k - 3`, `k - 4`, and `k - 5`. -/
theorem avoidOgf_of_two_term_recurrence {p : PosetPattern} {k : ℕ} (hk : 4 ≤ k)
    (hinit : ∀ n < k, p.avoidCount n = n.factorial)
    (hrec : ∀ n ≥ k,
      (p.avoidCount n : ℤ) =
        2 * ((k : ℤ) - 2) * p.avoidCount (n - 1) -
          ((k : ℤ) - 2) * ((k : ℤ) - 3) * p.avoidCount (n - 2)) :
    let c1 : ℚ := 2 * ((k : ℚ) - 2)
    let c2 : ℚ := ((k : ℚ) - 2) * ((k : ℚ) - 3)
    let A : PowerSeries ℚ :=
      ∑ i ∈ Finset.range (k - 2), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i
    let B : PowerSeries ℚ :=
      PowerSeries.C c1 *
        ∑ i ∈ Finset.range (k - 3), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1)
    let C : PowerSeries ℚ :=
      PowerSeries.C c2 *
        ∑ i ∈ Finset.range (k - 4), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2)
    p.avoidOgf =
      (A - B + C) *
        (1 - PowerSeries.C c1 * PowerSeries.X + PowerSeries.C c2 * PowerSeries.X ^ 2)⁻¹ := by
  intro c1 c2 A B C
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 4 := ⟨k - 4, by omega⟩
  have hunred := avoidOgf_of_two_term_recurrence_unreduced (p := p) (k := m + 4) (by omega)
    hinit hrec
  dsimp only at hunred; rw [hunred]; congr 1
  have hA : (∑ i ∈ Finset.range (m + 4),
        PowerSeries.C (i.factorial : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ i) =
      A + PowerSeries.C ((m + 2).factorial : ℚ) * PowerSeries.X ^ (m + 2) +
        PowerSeries.C ((m + 3).factorial : ℚ) * PowerSeries.X ^ (m + 3) := by
    change (∑ i ∈ Finset.range (m + 2 + 1 + 1), _) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; rfl
  have hB : (∑ i ∈ Finset.range (m + 4 - 1),
        PowerSeries.C (i.factorial : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (i + 1)) =
      (∑ i ∈ Finset.range (m + 1),
        PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1)) +
        PowerSeries.C ((m + 1).factorial : ℚ) * PowerSeries.X ^ (m + 2) +
        PowerSeries.C ((m + 2).factorial : ℚ) * PowerSeries.X ^ (m + 3) := by
    change (∑ i ∈ Finset.range (m + 1 + 1 + 1), _) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hC : (∑ i ∈ Finset.range (m + 4 - 2),
        PowerSeries.C (i.factorial : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (i + 2)) =
      (∑ i ∈ Finset.range m,
        PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2)) +
        PowerSeries.C (m.factorial : ℚ) * PowerSeries.X ^ (m + 2) +
        PowerSeries.C ((m + 1).factorial : ℚ) * PowerSeries.X ^ (m + 3) := by
    change (∑ i ∈ Finset.range (m + 1 + 1), _) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hf1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    simp [Nat.factorial_succ]
  have hf2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    push_cast [Nat.factorial_succ (m + 1)]; ring
  have hf3 : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * ((m + 2).factorial : ℚ) := by
    push_cast [Nat.factorial_succ (m + 2)]; ring
  have hc1_eq : c1 = 2 * ((m : ℚ) + 2) := by dsimp [c1]; push_cast; ring
  have hc2_eq : c2 = ((m : ℚ) + 2) * ((m : ℚ) + 1) := by dsimp [c2]; push_cast; ring
  have hdeg2 : ((m + 2).factorial : ℚ) - c1 * ((m + 1).factorial : ℚ) +
      c2 * (m.factorial : ℚ) = 0 := by rw [hf2, hf1, hc1_eq, hc2_eq]; ring
  have hdeg3 : ((m + 3).factorial : ℚ) - c1 * ((m + 2).factorial : ℚ) +
      c2 * ((m + 1).factorial : ℚ) = 0 := by rw [hf3, hf2, hc1_eq, hc2_eq]; ring
  have hB_def : B = PowerSeries.C c1 *
      ∑ i ∈ Finset.range (m + 1), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1) := rfl
  have hC_def : C = PowerSeries.C c2 *
      ∑ i ∈ Finset.range m, PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2) := rfl
  rw [hA, hB, hC]
  change A + PowerSeries.C ((m + 2).factorial : ℚ) * PowerSeries.X ^ (m + 2) +
      PowerSeries.C ((m + 3).factorial : ℚ) * PowerSeries.X ^ (m + 3) -
      PowerSeries.C c1 *
        ((∑ i ∈ Finset.range (m + 1), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1)) +
          PowerSeries.C ((m + 1).factorial : ℚ) * PowerSeries.X ^ (m + 2) +
          PowerSeries.C ((m + 2).factorial : ℚ) * PowerSeries.X ^ (m + 3)) +
      PowerSeries.C c2 *
        ((∑ i ∈ Finset.range m, PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2)) +
          PowerSeries.C (m.factorial : ℚ) * PowerSeries.X ^ (m + 2) +
          PowerSeries.C ((m + 1).factorial : ℚ) * PowerSeries.X ^ (m + 3)) =
    A - B + C
  ext n
  simp only [hB_def, hC_def, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> linarith

/-- Unreduced ordinary generating function for `extremeCompleteBipartite k hk`, valid for every
`k ≥ 2` (including `k = 2` and `k = 3`). -/
theorem avoidOgf_extremeCompleteBipartite_unreduced {k : ℕ} (hk : 2 ≤ k) :
    let c1 : ℚ := 2 * ((k : ℚ) - 2)
    let c2 : ℚ := ((k : ℚ) - 2) * ((k : ℚ) - 3)
    let A0 : PowerSeries ℚ :=
      ∑ i ∈ Finset.range k, PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i
    let B0 : PowerSeries ℚ :=
      PowerSeries.C c1 *
        ∑ i ∈ Finset.range (k - 1), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1)
    let C0 : PowerSeries ℚ :=
      PowerSeries.C c2 *
        ∑ i ∈ Finset.range (k - 2), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2)
    (extremeCompleteBipartite k hk).avoidOgf =
      (A0 - B0 + C0) *
        (1 - PowerSeries.C c1 * PowerSeries.X + PowerSeries.C c2 * PowerSeries.X ^ 2)⁻¹ :=
  let h := avoidCount_extremeCompleteBipartite hk
  avoidOgf_of_two_term_recurrence_unreduced hk h.1 h.2

/-- Reduced ordinary generating function `A(X) - B(X) + C(X)` over `1 - 2(k - 2)X +
(k - 2)(k - 3)X^2` for `extremeCompleteBipartite k hk` for all `k ≥ 4`. -/
theorem avoidOgf_extremeCompleteBipartite {k : ℕ} (hk : 4 ≤ k) :
    let c1 : ℚ := 2 * ((k : ℚ) - 2)
    let c2 : ℚ := ((k : ℚ) - 2) * ((k : ℚ) - 3)
    let A : PowerSeries ℚ :=
      ∑ i ∈ Finset.range (k - 2), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i
    let B : PowerSeries ℚ :=
      PowerSeries.C c1 *
        ∑ i ∈ Finset.range (k - 3), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1)
    let C : PowerSeries ℚ :=
      PowerSeries.C c2 *
        ∑ i ∈ Finset.range (k - 4), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2)
    (extremeCompleteBipartite k (by omega)).avoidOgf =
      (A - B + C) *
        (1 - PowerSeries.C c1 * PowerSeries.X + PowerSeries.C c2 * PowerSeries.X ^ 2)⁻¹ :=
  let h := avoidCount_extremeCompleteBipartite (k := k) (by omega)
  avoidOgf_of_two_term_recurrence hk h.1 h.2

/-- Exact generating function `1 + X` of `extremeCompleteBipartite 2 le_rfl`. -/
theorem avoidOgf_extremeCompleteBipartite_two :
    (extremeCompleteBipartite 2 le_rfl).avoidOgf = 1 + PowerSeries.X := by
  have hunred := avoidOgf_extremeCompleteBipartite_unreduced (k := 2) le_rfl
  dsimp only at hunred; rw [hunred]
  have hr2 : Finset.range 2 = {0, 1} := by decide
  have hr1 : Finset.range (2 - 1) = {0} := by decide
  have hr0 : Finset.range (2 - 2) = ∅ := by decide
  rw [hr2, hr1, hr0]; norm_num

/-- Genuine-carrier counterexample at `k = 2`: the reduced sum formula with upper limits `k - 3`,
`k - 4`, `k - 5` evaluates to `0`, whereas `(extremeCompleteBipartite 2 le_rfl).avoidOgf = 1 + X`.
-/
theorem avoidOgf_extremeCompleteBipartite_two_ne_paper_reduced :
    (extremeCompleteBipartite 2 le_rfl).avoidOgf ≠
      ((∑ i ∈ Finset.range (2 - 2), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i) -
          PowerSeries.C (2 * ((2 : ℚ) - 2)) *
            (∑ i ∈ Finset.range (2 - 3),
              PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1)) +
          PowerSeries.C (((2 : ℚ) - 2) * ((2 : ℚ) - 3)) *
            (∑ i ∈ Finset.range (2 - 4),
              PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2))) *
        (1 - PowerSeries.C (2 * ((2 : ℚ) - 2)) * PowerSeries.X +
          PowerSeries.C (((2 : ℚ) - 2) * ((2 : ℚ) - 3)) * PowerSeries.X ^ 2)⁻¹ := by
  intro heq
  have h0 := congrArg PowerSeries.constantCoeff heq
  rw [constantCoeff_avoidOgf] at h0; norm_num at h0

/-- Exact generating function `(1 - X)(1 - 2X)⁻¹` of `extremeCompleteBipartite 3 (by decide)`. -/
theorem avoidOgf_extremeCompleteBipartite_three :
    (extremeCompleteBipartite 3 (by decide)).avoidOgf =
      (1 - PowerSeries.X) * (1 - PowerSeries.C 2 * PowerSeries.X)⁻¹ := by
  have hunred := avoidOgf_extremeCompleteBipartite_unreduced (k := 3) (by decide)
  dsimp only at hunred; push_cast at hunred; rw [hunred]
  have hr3 : Finset.range 3 = {0, 1, 2} := by decide
  have hr2 : Finset.range 2 = {0, 1} := by decide
  have hr1 : Finset.range 1 = {0} := by decide
  have hden : (1 - PowerSeries.C (2 * ((3 : ℚ) - 2)) * PowerSeries.X +
      PowerSeries.C (((3 : ℚ) - 2) * ((3 : ℚ) - 3)) * PowerSeries.X ^ 2 : PowerSeries ℚ) =
      1 - PowerSeries.C 2 * PowerSeries.X := by norm_num
  rw [hden]; congr 1
  rw [hr3, hr2, hr1]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
  norm_num; simp only [map_ofNat]; ring

/-- Genuine-carrier counterexample at `k = 3`: the reduced sum formula with upper limits `k - 3`,
`k - 4`, `k - 5` evaluates to `(1 - 2X)⁻¹` (whose `X¹` coefficient is `2`), whereas
`(extremeCompleteBipartite 3 (by decide)).avoidOgf` has `X¹` coefficient `1`. -/
theorem coeff_one_avoidOgf_extremeCompleteBipartite_three_ne_paper_reduced :
    let rhs : PowerSeries ℚ :=
      ((∑ i ∈ Finset.range (3 - 2), PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i) -
          PowerSeries.C (2 * ((3 : ℚ) - 2)) *
            (∑ i ∈ Finset.range (3 - 3),
              PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 1)) +
          PowerSeries.C (((3 : ℚ) - 2) * ((3 : ℚ) - 3)) *
            (∑ i ∈ Finset.range (3 - 4),
              PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ (i + 2))) *
        (1 - PowerSeries.C (2 * ((3 : ℚ) - 2)) * PowerSeries.X +
          PowerSeries.C (((3 : ℚ) - 2) * ((3 : ℚ) - 3)) * PowerSeries.X ^ 2)⁻¹
    PowerSeries.coeff 1 (extremeCompleteBipartite 3 (by decide)).avoidOgf = 1 ∧
      PowerSeries.coeff 1 rhs = 2 ∧
      (extremeCompleteBipartite 3 (by decide)).avoidOgf ≠ rhs := by
  intro rhs
  have hc1 : PowerSeries.coeff 1 (extremeCompleteBipartite 3 (by decide)).avoidOgf = 1 := by
    rw [coeff_avoidOgf,
      (avoidCount_extremeCompleteBipartite (k := 3) (by decide)).1 1 (by decide)]
    norm_num
  have hrhs_eq : rhs = (1 - PowerSeries.C 2 * PowerSeries.X)⁻¹ := by dsimp [rhs]; norm_num
  have hc_rhs : PowerSeries.coeff 1 rhs = 2 := by
    rw [hrhs_eq]
    let Q : PowerSeries ℚ := 1 - PowerSeries.C 2 * PowerSeries.X
    have hinv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q (by simp [Q])
    have h1 : PowerSeries.coeff 1 (Q * Q⁻¹) = 0 := by rw [hinv]; simp
    have hexp : Q * Q⁻¹ = Q⁻¹ - PowerSeries.C 2 * (PowerSeries.X ^ 1 * Q⁻¹) := by
      dsimp [Q]; rw [pow_one]; ring
    rw [hexp, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h1
    simp [Q] at h1; change PowerSeries.coeff 1 Q⁻¹ = 2; linarith
  exact ⟨hc1, hc_rhs, fun heq ↦ by have h := congrArg (PowerSeries.coeff 1) heq; linarith⟩

end ExtremeCompleteBipartiteAndOgf

end Papers.arxiv_2204_08936
