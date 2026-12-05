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

public import Papers.arxiv_2204_08936.CompleteBipartiteExtreme

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gap-One Complete Bipartite POPs and Length-4/5 Classifications

Avoidance recurrence and ordinary generating function for gap-one pair complete bipartite
partially ordered patterns `A = {i, i + 2}`, together with the complete length-`4` and length-`5`
`|A| = 2` classifications from Section 2 of Sergey Kitaev
and Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by bipartite
graphs* (`arXiv:2204.08936`, `main.tex`, lines 259–275),
formalized under standard Lean axioms.

## Main declarations

- `avoidCount_completeBipartite_pair_gap_one`, `avoidOgf_completeBipartite_pair_gap_one`:
  two-term recurrence and reduced OGF for gap-one pair POPs `A = {i, i + 2}` (`k ≥ 3`,
  respectively `k ≥ 4`).
- `avoidCount_completeBipartite_four_card_two`,
  `isWilfEquivalent_completeBipartite_four_card_two`,
  `avoidOgf_completeBipartite_four_card_two`,
  `avoidCount_completeBipartite_four_card_two_initial`: complete classification, Wilf-equivalence,
  rational OGF `(1 - 3X)(1 - 4X + 2X^2)⁻¹`, and initial values (OEIS A006012) for length `4`
  with `|A| = 2`.
- `avoidCount_completeBipartite_five_card_two_generic`,
  `isWilfEquivalent_completeBipartite_five_card_two_generic`,
  `avoidOgf_completeBipartite_five_card_two_generic`,
  `avoidCount_completeBipartite_five_card_two_generic_initial`,
  `isWilfEquivalent_completeBipartite_five_exceptional`: generic `|A| = 2` classification,
  rational OGF `(1 - 5X + 2X^2)(1 - 6X + 6X^2)⁻¹` (OEIS A094433), and complement
  Wilf-equivalence of the exceptional pair `{ {1, 4}, {2, 5} }` at length `5`.
- `witness_completeBipartite_section_joint`: intended-domain joint witness across lengths `3`,
  `4`, and `5`.

## Source correspondence (`main.tex`, `arXiv:2204.08936`)

- Theorem 2.3 (, lines 259–271): `avoidCount_completeBipartite_pair_gap_one`,
  `avoidOgf_completeBipartite_pair_gap_one`.
- Length-4 and length-5 `|A| = 2` corollaries (lines 273–275):
  `avoidCount_completeBipartite_four_card_two`,
  `isWilfEquivalent_completeBipartite_four_card_two`,
  `avoidOgf_completeBipartite_four_card_two`,
  `avoidCount_completeBipartite_four_card_two_initial`,
  `avoidCount_completeBipartite_five_card_two_generic`,
  `isWilfEquivalent_completeBipartite_five_card_two_generic`,
  `avoidOgf_completeBipartite_five_card_two_generic`,
  `avoidCount_completeBipartite_five_card_two_generic_initial`,
  `isWilfEquivalent_completeBipartite_five_exceptional`, `witness_completeBipartite_section_joint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section GapOnePairAndSmallLengths

private lemma gap_one_back_adj {k i m : ℕ} (hi : i + 2 < k) (ω : Equiv.Perm (Fin (m + 2)))
    (hadj : (ω.symm (Fin.last (m + 1))).val + 1 = (ω.symm ⟨m, by omega⟩).val ∨
      (ω.symm ⟨m, by omega⟩).val + 1 = (ω.symm (Fin.last (m + 1))).val)
    (hdel : (ω.deleteVal (Fin.last (m + 1))).AvoidsPosetPattern
      (completeBipartite k (by omega) {⟨i, by omega⟩, ⟨i + 2, by omega⟩})) :
    ω.AvoidsPosetPattern (completeBipartite k (by omega) {⟨i, by omega⟩, ⟨i + 2, by omega⟩}) := by
  let hk0 : 0 < k := by omega
  let A : Finset (Fin k) := {⟨i, by omega⟩, ⟨i + 2, by omega⟩}
  let v_max : Fin (m + 2) := Fin.last (m + 1)
  let v_sub : Fin (m + 2) := ⟨m, by omega⟩
  rw [Equiv.Perm.deleteVal_def] at hdel
  rw [Equiv.Perm.avoidsPosetPattern_iff] at hdel ⊢
  intro hcon; apply hdel
  rcases (Equiv.Perm.containsPosetPattern_completeBipartite_iff hk0 A ω).mp hcon with ⟨e, he⟩
  by_cases hex : ∃ x₀ : Fin k, e x₀ = ω.symm v_max
  · rcases hex with ⟨x₀, hx₀⟩
    have ha0_mem : (⟨i, by omega⟩ : Fin k) ∈ A := by simp [A]
    have ha2_mem : (⟨i + 2, by omega⟩ : Fin k) ∈ A := by simp [A]
    have hx₀A : x₀ ∈ A := by
      by_contra hx₀nA
      have hlt := he ⟨i, by omega⟩ ha0_mem x₀ hx₀nA
      rw [hx₀, Equiv.apply_symm_apply] at hlt
      have := (ω (e ⟨i, by omega⟩)).isLt; change m + 1 < _ at hlt; omega
    have hsmall : ∀ b : Fin k, b ∉ A → (ω (e b)).val < m := fun b hb ↦ by
      have h0 : (ω (e b)).val < (ω (e ⟨i, by omega⟩)).val := he _ ha0_mem b hb
      have h2 : (ω (e b)).val < (ω (e ⟨i + 2, by omega⟩)).val := he _ ha2_mem b hb
      have hne_idx : (⟨i, by omega⟩ : Fin k) ≠ ⟨i + 2, by omega⟩ := by simp [Fin.ext_iff]
      have hne_val : (ω (e ⟨i, by omega⟩)).val ≠ (ω (e ⟨i + 2, by omega⟩)).val := fun h ↦
        hne_idx (e.injective (ω.injective (Fin.ext h)))
      have hl0 := (ω (e ⟨i, by omega⟩)).isLt; have hl2 := (ω (e ⟨i + 2, by omega⟩)).isLt
      omega
    have hne_st : (ω.symm v_max).val ≠ (ω.symm v_sub).val := by
      dsimp only [v_max, v_sub]; omega
    have hmiss_t : ∀ y : Fin k, e y ≠ ω.symm v_sub := fun y hy ↦ by
      by_cases hyA : y ∈ A
      · by_cases hyx : y = x₀
        · rw [hyx, hx₀] at hy; exact hne_st (congrArg Fin.val hy)
        · simp only [A, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx₀A hyA
          have hgap : x₀.val + 2 ≤ y.val ∨ y.val + 2 ≤ x₀.val := by
            have : y.val ≠ x₀.val := fun h ↦ hyx (Fin.ext h); omega
          rcases hgap with hg1 | hg2
          · have hlt : (ω.symm v_max).val + 2 ≤ (ω.symm v_sub).val := by
              have h1 : (e x₀).val < (e ⟨x₀.val + 1, by omega⟩).val :=
                e.lt_iff_lt.mpr (Nat.lt_succ_self x₀.val)
              have h2 : (e ⟨x₀.val + 1, by omega⟩).val < (e y).val :=
                e.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
              rw [hx₀] at h1; rw [hy] at h2; omega
            dsimp only [v_max, v_sub] at hlt; omega
          · have hlt : (ω.symm v_sub).val + 2 ≤ (ω.symm v_max).val := by
              have h1 : (e y).val < (e ⟨y.val + 1, by omega⟩).val :=
                e.lt_iff_lt.mpr (Nat.lt_succ_self y.val)
              have h2 : (e ⟨y.val + 1, by omega⟩).val < (e x₀).val :=
                e.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
              rw [hy] at h1; rw [hx₀] at h2; omega
            dsimp only [v_max, v_sub] at hlt; omega
      · have hs := hsmall y hyA; rw [hy, Equiv.apply_symm_apply] at hs
        change m < m at hs; omega
    let f' : Fin k → Fin (m + 2) := fun x ↦ if x = x₀ then ω.symm v_sub else e x
    have hf'_mono : StrictMono f' := fun x y hxy ↦ by
      change (f' x).val < (f' y).val; dsimp only [f']
      by_cases hx : x = x₀ <;> by_cases hy : y = x₀
      · subst hx hy; exact absurd hxy (lt_irrefl _)
      · have h1 : (e x₀).val < (e y).val := e.lt_iff_lt.mpr (hx ▸ hxy)
        have h2 : (e y).val ≠ (ω.symm v_sub).val := fun h ↦ hmiss_t y (Fin.ext h)
        rw [hx₀] at h1; dsimp only [v_max, v_sub] at h1 h2 ⊢
        simp only [hx, ↓reduceIte, hy]; omega
      · have h1 : (e x).val < (e x₀).val := e.lt_iff_lt.mpr (hy ▸ hxy)
        have h2 : (e x).val ≠ (ω.symm v_sub).val := fun h ↦ hmiss_t x (Fin.ext h)
        rw [hx₀] at h1; dsimp only [v_max, v_sub] at h1 h2 ⊢
        simp only [hx, ↓reduceIte, hy]; omega
      · simp only [hx, ↓reduceIte, hy]; exact e.lt_iff_lt.mpr hxy
    let e' : Fin k ↪o Fin (m + 2) := OrderEmbedding.ofStrictMono f' hf'_mono
    refine contains_completeBipartite_deletePos_of_ne hk0 A (e := e') (fun a ha b hb ↦ ?_)
      (fun x ↦ ?_)
    · have hbx : b ≠ x₀ := fun h ↦ hb (h ▸ hx₀A)
      have heb : e' b = e b := by change f' b = e b; simp [f', hbx]
      rw [heb]
      by_cases hax : a = x₀
      · have hea : e' a = ω.symm v_sub := by change f' a = _; simp [f', hax]
        rw [hea, Equiv.apply_symm_apply]; exact Fin.lt_def.mpr (hsmall b hb)
      · have hea : e' a = e a := by change f' a = e a; simp [f', hax]
        rw [hea]; exact he a ha b hb
    · by_cases hxx : x = x₀
      · have hex' : e' x = ω.symm v_sub := by change f' x = _; simp [f', hxx]
        rw [hex']; exact fun h ↦ hne_st (congrArg Fin.val h.symm)
      · have hex' : e' x = e x := by change f' x = e x; simp [f', hxx]
        rw [hex', ← hx₀]; exact fun h ↦ hxx (e.injective h)
  · push Not at hex
    exact contains_completeBipartite_deletePos_of_ne hk0 A he hex

/-- Recurrence for complete bipartite POPs `p = (A / B)` of length `k ≥ 3` with gap-one pair
`A = {i, i + 2}` (`i + 2 < k`). -/
theorem avoidCount_completeBipartite_pair_gap_one {k i : ℕ} (hk : 3 ≤ k) (hi : i + 2 < k) :
    let hk0 : 0 < k := by omega
    let p := completeBipartite k hk0 {⟨i, by omega⟩, ⟨i + 2, by omega⟩}
    (∀ n < k, p.avoidCount n = n.factorial) ∧
      ∀ n ≥ k,
        (p.avoidCount n : ℤ) =
          2 * ((k : ℤ) - 2) * p.avoidCount (n - 1) -
            ((k : ℤ) - 2) * ((k : ℤ) - 3) * p.avoidCount (n - 2) := by
  intro hk0 p
  let A : Finset (Fin k) := {⟨i, by omega⟩, ⟨i + 2, by omega⟩}
  have hA_card : A.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
  refine ⟨fun n hn ↦ p.avoidCount_of_lt (by simpa [p] using hn), fun n hnk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  let v_max : Fin (m + 2) := Fin.last (m + 1)
  let v_sub : Fin (m + 2) := ⟨m, by omega⟩
  have hv_max : v_max.val = m + 1 := rfl
  have hv_sub : v_sub.val = m := rfl
  let L : Finset (Fin (m + 2)) := {v_sub, v_max}
  have hL_mem : ∀ v : Fin (m + 2), v ∈ L ↔ m ≤ v.val := fun v ↦ by
    simp only [L, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hv_max, hv_sub]
    have := v.isLt; omega
  have hL_card : L.card = 2 := Finset.card_pair (by simp [v_sub, v_max, Fin.ext_iff])
  let C : Finset (Fin (m + 2)) := Finset.univ.filter fun pos : Fin (m + 2) ↦
    pos.val < i ∨ (m + 2) - k + i + 3 ≤ pos.val
  have hC_card : C.card = k - 3 := by
    let M : Finset (Fin (m + 2)) := Finset.univ.filter fun pos : Fin (m + 2) ↦
      i ≤ pos.val ∧ pos.val ≤ (m + 2) - k + i + 2
    have hCM : C = Mᶜ := by
      ext pos; simp only [C, M, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hM_card : M.card = (m + 2) - k + 3 := by
      dsimp [M]; rw [card_filter_Icc_fin (by omega) (by omega)]; omega
    rw [hCM, Finset.card_compl, Fintype.card_fin, hM_card]; omega
  have hback_V : ∀ V : Finset (Fin (m + 2)), V ⊆ L →
      ∀ ω : Equiv.Perm (Fin (m + 2)), (∀ v ∈ V, ω.symm v ∈ C) →
        (ω.eraseValues V).AvoidsPosetPattern p → ω.AvoidsPosetPattern p := by
    intro V hVL ω hVC herase
    rw [Equiv.Perm.avoidsPosetPattern_iff] at herase ⊢
    intro hcon; apply herase
    rcases (Equiv.Perm.containsPosetPattern_completeBipartite_iff hk0 A ω).mp hcon with ⟨e, he⟩
    refine contains_completeBipartite_eraseValues_of_notMem hk0 A he fun x hxV ↦ ?_
    by_cases hxA : x ∈ A
    · simp only [A, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxA
      have hge := fin_orderEmb_val_ge e x; have hle := fin_orderEmb_val_le e x
      have heC : e x ∈ C := by have h := hVC (ω (e x)) hxV; rwa [Equiv.symm_apply_apply] at h
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at heC; omega
    · have hsub : ∀ y ∈ insert x A, ω (e y) ∈ L := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact hVL hxV
        · have hv : (ω (e x)).val < (ω (e y)).val := he y hyA x hxA
          have hxL : m ≤ (ω (e x)).val := (hL_mem _).mp (hVL hxV)
          exact (hL_mem _).mpr (by omega)
      have hinj : Function.Injective (fun y : Fin k ↦ ω (e y)) := ω.injective.comp e.injective
      have hcard := Finset.card_le_card_of_injOn _ hsub hinj.injOn
      rw [Finset.card_insert_of_notMem hxA, hA_card, hL_card] at hcard; omega
  let U := p.avoidFinset (m + 2)
  let U_in := U.filter fun ω ↦ ω.symm v_max ∈ C ∨ ω.symm v_sub ∈ C
  let U_out := U.filter fun ω ↦ ¬ (ω.symm v_max ∈ C ∨ ω.symm v_sub ∈ C)
  have hsplit : U_in.card + U_out.card = p.avoidCount (m + 2) := by
    rw [avoidCount_def]
    exact Finset.card_filter_add_card_filter_not _
  let F_max := U.filter fun ω ↦ ω.symm v_max ∈ C
  let F_sub := U.filter fun ω ↦ ω.symm v_sub ∈ C
  have hU_in_eq : U_in = F_max ∪ F_sub := by ext ω; simp [U_in, F_max, F_sub, and_or_left]
  have hF_max : F_max.card = (k - 3) * p.avoidCount (m + 1) := by
    have hc := card_avoidFinset_filter_mem p {v_max} C
      (hback_V {v_max} (Finset.singleton_subset_iff.mpr (by simp [L])))
    rw [Finset.card_singleton, hC_card, Nat.descFactorial_one] at hc
    exact Eq.trans (congrArg Finset.card (by ext ω; simp [F_max, U])) hc
  have hF_sub : F_sub.card = (k - 3) * p.avoidCount (m + 1) := by
    have hc := card_avoidFinset_filter_mem p {v_sub} C
      (hback_V {v_sub} (Finset.singleton_subset_iff.mpr (by simp [L])))
    rw [Finset.card_singleton, hC_card, Nat.descFactorial_one] at hc
    exact Eq.trans (congrArg Finset.card (by ext ω; simp [F_sub, U])) hc
  have hF_inter : (F_max ∩ F_sub).card = (k - 3).descFactorial 2 * p.avoidCount m := by
    have hc := card_avoidFinset_filter_mem p L C (hback_V L le_rfl)
    rw [hL_card, hC_card] at hc
    refine Eq.trans (congrArg Finset.card ?_) hc
    ext ω; simp [F_max, F_sub, U, L, and_comm, and_left_comm, and_assoc]
  have hadj_out : ∀ ω ∈ U_out,
      (ω.symm v_max).val + 1 = (ω.symm v_sub).val ∨
        (ω.symm v_sub).val + 1 = (ω.symm v_max).val := by
    intro ω hω; by_contra hnadj
    simp only [U_out, U, Finset.mem_filter, mem_avoidFinset, not_or, C, Finset.mem_univ,
      true_and] at hω
    let s := ω.symm v_max; let t := ω.symm v_sub
    have hst_ne : s.val ≠ t.val := fun h ↦ by
      have hv : v_max = v_sub := ω.symm.injective (Fin.ext h)
      have := congrArg Fin.val hv; dsimp [v_max, v_sub] at this; omega
    let u₁ : Fin (m + 2) := if s.val < t.val then s else t
    let u₂ : Fin (m + 2) := if s.val < t.val then t else s
    have hu_bounds : i ≤ u₁.val ∧ u₁.val + 2 ≤ u₂.val ∧ u₂.val ≤ (m + 2) - k + i + 2 := by
      dsimp only [u₁, u₂]; split_ifs <;> omega
    rcases hu_bounds with ⟨hu1_ge, hu_gap, hu2_le⟩
    let f : Fin k → Fin (m + 2) := fun x ↦
      if x.val < i then ⟨x.val, by omega⟩
      else if x.val = i then u₁
      else if x.val = i + 1 then ⟨u₁.val + 1, by omega⟩
      else if x.val = i + 2 then u₂
      else ⟨(m + 2) - k + x.val, by omega⟩
    have hf_mono : StrictMono f := fun x y hxy ↦ by
      have hxy_val : x.val < y.val := hxy
      change (f x).val < (f y).val; dsimp only [f]
      split_ifs <;> ((try dsimp); omega)
    let e : Fin k ↪o Fin (m + 2) := OrderEmbedding.ofStrictMono f hf_mono
    have he_i : e ⟨i, by omega⟩ = u₁ := by
      change f _ = _; dsimp [f]; split_ifs <;> first | rfl | omega
    have he_i2 : e ⟨i + 2, by omega⟩ = u₂ := by
      change f _ = _; dsimp [f]; split_ifs <;> first | rfl | omega
    have hcon : ω.ContainsPosetPattern p := by
      rw [Equiv.Perm.containsPosetPattern_completeBipartite_iff]
      refine ⟨e, fun a ha b hb ↦ ?_⟩
      have hu_mem : ∀ z : Fin (m + 2), z = u₁ ∨ z = u₂ ↔ z = s ∨ z = t := fun z ↦ by
        dsimp only [u₁, u₂]; split_ifs <;> tauto
      have hωa : m ≤ (ω (e a)).val := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        have hea : e a = s ∨ e a = t := (hu_mem (e a)).mp (by
          rcases ha with rfl | rfl
          · exact Or.inl he_i
          · exact Or.inr he_i2)
        rcases hea with h | h <;> rw [h] <;> simp [s, t, v_max, v_sub]
      have hωb : (ω (e b)).val < m := by
        have hnot_u : ¬ (e b = u₁ ∨ e b = u₂) := by
          rintro (h1 | h2)
          · rw [← he_i] at h1; exact hb (by simp [e.injective h1])
          · rw [← he_i2] at h2; exact hb (by simp [e.injective h2])
        have hnot_st : ¬ (e b = s ∨ e b = t) := mt (hu_mem (e b)).mpr hnot_u
        push Not at hnot_st
        have hne_max : (ω (e b)).val ≠ m + 1 := fun h ↦
          hnot_st.1 (ω.symm_apply_eq.mpr (Fin.ext h.symm)).symm
        have hne_sub : (ω (e b)).val ≠ m := fun h ↦
          hnot_st.2 (ω.symm_apply_eq.mpr (Fin.ext h.symm)).symm
        have := (ω (e b)).isLt; omega
      exact Fin.lt_def.mpr (by omega)
    exact (Equiv.Perm.avoidsPosetPattern_iff ω p).mp hω.1 hcon
  let v'_max : Fin (m + 1) := Fin.last m
  let C' : Finset (Fin (m + 1)) := Finset.univ.filter fun pos : Fin (m + 1) ↦
    pos.val < i ∨ (m + 2) - k + i + 2 ≤ pos.val
  have hC'_card : C'.card = k - 3 := by
    let M' : Finset (Fin (m + 1)) := Finset.univ.filter fun pos : Fin (m + 1) ↦
      i ≤ pos.val ∧ pos.val ≤ (m + 2) - k + i + 1
    have hCM' : C' = M'ᶜ := by
      ext pos; simp only [C', M', Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hM'_card : M'.card = (m + 2) - k + 2 := by
      dsimp [M']; rw [card_filter_Icc_fin (by omega) (by omega)]; omega
    rw [hCM', Finset.card_compl, Fintype.card_fin, hM'_card]; omega
  let F' := (p.avoidFinset (m + 1)).filter fun π' ↦ π'.symm v'_max ∈ C'
  let T' := (p.avoidFinset (m + 1)).filter fun π' ↦ ¬ (π'.symm v'_max ∈ C')
  have hFT' : F'.card + T'.card = p.avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact Finset.card_filter_add_card_filter_not _
  have hF'_card : F'.card = (k - 3) * p.avoidCount m := by
    have hback' : ∀ π' : Equiv.Perm (Fin (m + 1)), (∀ v ∈ ({v'_max} : Finset _), π'.symm v ∈ C') →
        (π'.eraseValues {v'_max}).AvoidsPosetPattern p → π'.AvoidsPosetPattern p := by
      intro π' hVC' herase
      rw [Equiv.Perm.avoidsPosetPattern_iff] at herase ⊢
      intro hcon; apply herase
      rcases (Equiv.Perm.containsPosetPattern_completeBipartite_iff hk0 A π').mp hcon with ⟨e, he⟩
      have hk_le : k ≤ m + 1 := Fintype.card_fin k ▸ Fintype.card_fin (m + 1) ▸
        Fintype.card_le_of_injective e e.injective
      refine contains_completeBipartite_eraseValues_of_notMem hk0 A he fun x hxV ↦ ?_
      rw [Finset.mem_singleton] at hxV
      have hxA : x ∈ A := by
        by_contra hxnA
        have hlt := he ⟨i, by omega⟩ (by simp [A]) x hxnA
        rw [hxV] at hlt; have := (π' (e ⟨i, by omega⟩)).isLt; change m < _ at hlt; omega
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxA
      have hge := fin_orderEmb_val_ge e x; have hle := fin_orderEmb_val_le e x
      have heC' : e x ∈ C' := by
        have h := hVC' v'_max (Finset.mem_singleton_self _)
        rwa [← hxV, Equiv.symm_apply_apply] at h
      simp only [C', Finset.mem_filter, Finset.mem_univ, true_and] at heC'; omega
    have hc := card_avoidFinset_filter_mem p {v'_max} C' hback'
    rw [Finset.card_singleton, hC'_card, Nat.descFactorial_one] at hc
    exact Eq.trans (congrArg Finset.card (by ext π'; simp [F'])) hc
  have hv_sub_eq : v_max.succAbove v'_max = v_sub := by
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Fin.lt_def.mpr (Nat.lt_succ_self m)
  have hU_out_card : U_out.card = 2 * T'.card := by
    have hbij : U_out.card = (T' ×ˢ (Finset.univ : Finset (Fin 2))).card := by
      refine Finset.card_bij
        (fun ω _ ↦
          let π' := ω.deleteVal v_max
          (π', if ω.symm v_max = (π'.symm v'_max).castSucc then 0 else 1))
        (fun ω hω ↦ ?_)
        (fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_)
        (fun ⟨π', b⟩ hpb ↦ ?_)
      · have hadj := hadj_out ω hω
        simp only [U_out, U, Finset.mem_filter, mem_avoidFinset, not_or, C, Finset.mem_univ,
          true_and] at hω
        simp only [Finset.mem_product, T', Finset.mem_filter, mem_avoidFinset, C',
          Finset.mem_univ, true_and, and_true]
        refine ⟨hω.1.deleteVal v_max, ?_⟩
        have hrel := ω.symm_succAbove_deleteVal_symm v_max v'_max
        rw [hv_sub_eq] at hrel
        let r := (ω.deleteVal v_max).symm v'_max
        change (ω.symm v_max).succAbove r = ω.symm v_sub at hrel
        by_cases hrs : r.castSucc < ω.symm v_max
        · rw [Fin.succAbove_of_castSucc_lt _ _ hrs] at hrel
          have h1 : r.val < (ω.symm v_max).val := hrs
          have h2 : r.val = (ω.symm v_sub).val := congrArg Fin.val hrel
          omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hrs)] at hrel
          have h1 : (ω.symm v_max).val ≤ r.val := not_lt.mp hrs
          have h2 : r.val + 1 = (ω.symm v_sub).val := congrArg Fin.val hrel
          omega
      · have h_or : ∀ ω ∈ U_out,
            ω.symm v_max = ((ω.deleteVal v_max).symm v'_max).castSucc ∨
              ω.symm v_max = ((ω.deleteVal v_max).symm v'_max).succ := fun ω hω ↦ by
          have hadj := hadj_out ω hω
          have hrel := ω.symm_succAbove_deleteVal_symm v_max v'_max
          rw [hv_sub_eq] at hrel
          let r := (ω.deleteVal v_max).symm v'_max
          change (ω.symm v_max).succAbove r = ω.symm v_sub at hrel
          by_cases hrs : r.castSucc < ω.symm v_max
          · rw [Fin.succAbove_of_castSucc_lt _ _ hrs] at hrel
            have h1 : r.val < (ω.symm v_max).val := hrs
            have h2 : r.val = (ω.symm v_sub).val := congrArg Fin.val hrel
            exact Or.inr (Fin.ext (by dsimp; omega))
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hrs)] at hrel
            have h1 : (ω.symm v_max).val ≤ r.val := not_lt.mp hrs
            have h2 : r.val + 1 = (ω.symm v_sub).val := congrArg Fin.val hrel
            exact Or.inl (Fin.ext (by dsimp; omega))
        have hp_eq : ω₁.deleteVal v_max = ω₂.deleteVal v_max := congrArg Prod.fst heq
        have hb_eq : (if ω₁.symm v_max = ((ω₁.deleteVal v_max).symm v'_max).castSucc
            then (0 : Fin 2) else 1) =
            (if ω₂.symm v_max = ((ω₂.deleteVal v_max).symm v'_max).castSucc
            then (0 : Fin 2) else 1) := congrArg Prod.snd heq
        have hs_eq : ω₁.symm v_max = ω₂.symm v_max := by
          rcases h_or ω₁ hω₁ with h1 | h1 <;> rcases h_or ω₂ hω₂ with h2 | h2
          · rw [h1, h2, hp_eq]
          · have hne : ((ω₂.deleteVal v_max).symm v'_max).succ ≠
                ((ω₂.deleteVal v_max).symm v'_max).castSucc := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
              ite_eq_right_iff.mpr fun h ↦ absurd (h2 ▸ h) hne] at hb_eq
            exact absurd hb_eq (by decide)
          · have hne : ((ω₁.deleteVal v_max).symm v'_max).succ ≠
                ((ω₁.deleteVal v_max).symm v'_max).castSucc := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (h1 ▸ h) hne,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hb_eq
            exact absurd hb_eq (by decide)
          · rw [h1, h2, hp_eq]
        exact (Equiv.Perm.deleteValEquiv (m + 1) v_max).injective
          (by simp only [Equiv.Perm.deleteValEquiv_apply, hp_eq, hs_eq])
      · simp only [Finset.mem_product, T', Finset.mem_filter, mem_avoidFinset, C',
          Finset.mem_univ, true_and, and_true] at hpb
        let r := π'.symm v'_max
        let pos : Fin (m + 2) := if b = 0 then r.castSucc else r.succ
        let ω := Equiv.Perm.insertPosVal pos v_max π'
        have hdel_eq : ω.deleteVal v_max = π' := Equiv.Perm.deleteVal_insertPosVal pos v_max π'
        have hs_eq : ω.symm v_max = pos := Equiv.Perm.insertPosVal_symm_self pos v_max π'
        have ht_eq : ω.symm v_sub = pos.succAbove r := by
          rw [← hv_sub_eq]
          exact Equiv.Perm.insertPosVal_symm_succAbove pos v_max π' v'_max
        have hst_vals : (b = 0 ∧ (ω.symm v_max).val = r.val ∧ (ω.symm v_sub).val = r.val + 1) ∨
            (b = 1 ∧ (ω.symm v_max).val = r.val + 1 ∧ (ω.symm v_sub).val = r.val) := by
          fin_cases b
          · left
            refine ⟨rfl, by simp [hs_eq, pos], ?_⟩
            rw [ht_eq]; dsimp [pos]
            rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
          · right
            refine ⟨rfl, by simp [hs_eq, pos], ?_⟩
            rw [ht_eq]; dsimp [pos]
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]; rfl
        have hadj_ω : (ω.symm v_max).val + 1 = (ω.symm v_sub).val ∨
            (ω.symm v_sub).val + 1 = (ω.symm v_max).val := by
          rcases hst_vals with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
        have havoid_ω : ω.AvoidsPosetPattern p :=
          gap_one_back_adj hi ω hadj_ω (hdel_eq.symm ▸ hpb.1)
        refine ⟨ω, ?_, ?_⟩
        · simp only [U_out, U, Finset.mem_filter, mem_avoidFinset, not_or, C, Finset.mem_univ,
            true_and]
          refine ⟨havoid_ω, ?_⟩
          have hr_not : ¬ (r.val < i ∨ (m + 2) - k + i + 2 ≤ r.val) := hpb.2
          rcases hst_vals with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
        · refine Prod.ext hdel_eq ?_
          dsimp only
          rw [hdel_eq, hs_eq]
          fin_cases b
          · simp [pos, r]
          · simp [pos, r, Fin.ext_iff]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hie_in := Finset.card_union_add_card_inter F_max F_sub
  rw [← hU_in_eq, hF_max, hF_sub, hF_inter] at hie_in
  have hcast_split : (p.avoidCount (m + 2) : ℤ) = (U_in.card : ℤ) + (U_out.card : ℤ) := by
    exact_mod_cast hsplit.symm
  have hcast_in : (U_in.card : ℤ) + (((k - 3).descFactorial 2 : ℕ) : ℤ) * (p.avoidCount m : ℤ) =
      ((k - 3 : ℕ) : ℤ) * (p.avoidCount (m + 1) : ℤ) +
        ((k - 3 : ℕ) : ℤ) * (p.avoidCount (m + 1) : ℤ) := by exact_mod_cast hie_in
  rw [descFactorial_two_int] at hcast_in
  have hcast_out : (U_out.card : ℤ) = 2 * (T'.card : ℤ) := by exact_mod_cast hU_out_card
  have hcast_FT : (((k - 3 : ℕ) : ℤ) * (p.avoidCount m : ℤ)) + (T'.card : ℤ) =
      (p.avoidCount (m + 1) : ℤ) := by
    rw [hF'_card] at hFT'; exact_mod_cast hFT'
  have hk3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
  rw [hk3] at hcast_in hcast_FT
  change (p.avoidCount (m + 2) : ℤ) =
    2 * ((k : ℤ) - 2) * (p.avoidCount (m + 1) : ℤ) -
      ((k : ℤ) - 2) * ((k : ℤ) - 3) * (p.avoidCount m : ℤ)
  linarith

/-- Reduced ordinary generating function for gap-one pair complete bipartite POPs `A = {i, i + 2}`
of length `k ≥ 4`. -/
theorem avoidOgf_completeBipartite_pair_gap_one {k i : ℕ} (hk : 4 ≤ k) (hi : i + 2 < k) :
    let c1 : ℚ := 2 * ((k : ℚ) - 2)
    let c2 : ℚ := ((k : ℚ) - 2) * ((k : ℚ) - 3)
    let A : PowerSeries ℚ :=
      ∑ j ∈ Finset.range (k - 2), PowerSeries.C (j.factorial : ℚ) * PowerSeries.X ^ j
    let B : PowerSeries ℚ :=
      PowerSeries.C c1 *
        ∑ j ∈ Finset.range (k - 3), PowerSeries.C (j.factorial : ℚ) * PowerSeries.X ^ (j + 1)
    let C : PowerSeries ℚ :=
      PowerSeries.C c2 *
        ∑ j ∈ Finset.range (k - 4), PowerSeries.C (j.factorial : ℚ) * PowerSeries.X ^ (j + 2)
    (completeBipartite k (by omega) {⟨i, by omega⟩, ⟨i + 2, by omega⟩}).avoidOgf =
      (A - B + C) *
        (1 - PowerSeries.C c1 * PowerSeries.X + PowerSeries.C c2 * PowerSeries.X ^ 2)⁻¹ :=
  let h := avoidCount_completeBipartite_pair_gap_one (k := k) (i := i) (by omega) hi
  avoidOgf_of_two_term_recurrence hk h.1 h.2

private lemma exists_lt_pair_of_card_eq_two {k : ℕ} {A : Finset (Fin k)} (hA : A.card = 2) :
    ∃ x y : Fin k, x < y ∧ A = {x, y} := by
  rcases Finset.card_eq_two.mp hA with ⟨u, v, huv, rfl⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨u, v, hlt, rfl⟩
  · exact ⟨v, u, hgt, Finset.pair_comm u v⟩

private lemma isWilfEquivalent_of_two_term_recurrence {p q : PosetPattern} {k : ℕ} (hk : 2 ≤ k)
    {c1 c2 : ℤ}
    (hp0 : ∀ n < k, p.avoidCount n = n.factorial)
    (hp1 : ∀ n ≥ k, (p.avoidCount n : ℤ) = c1 * p.avoidCount (n - 1) - c2 * p.avoidCount (n - 2))
    (hq0 : ∀ n < k, q.avoidCount n = n.factorial)
    (hq1 : ∀ n ≥ k,
      (q.avoidCount n : ℤ) = c1 * q.avoidCount (n - 1) - c2 * q.avoidCount (n - 2)) :
    p.IsWilfEquivalent q := by
  rw [isWilfEquivalent_def]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < k
    · rw [hp0 n hlt, hq0 n hlt]
    · have hge : k ≤ n := not_lt.mp hlt
      have heq1 : p.avoidCount (n - 1) = q.avoidCount (n - 1) := ih (n - 1) (by omega)
      have heq2 : p.avoidCount (n - 2) = q.avoidCount (n - 2) := ih (n - 2) (by omega)
      have hz : (p.avoidCount n : ℤ) = (q.avoidCount n : ℤ) := by
        rw [hp1 n hge, hq1 n hge, heq1, heq2]
      exact Int.ofNat.inj hz

/-- Avoidance recurrence `a(n) = 4 a(n - 1) - 2 a(n - 2)` (`n ≥ 4`) for every complete bipartite
POP of length `4` with `|A| = 2`. -/
theorem avoidCount_completeBipartite_four_card_two {A : Finset (Fin 4)} (hA : A.card = 2) :
    let p := completeBipartite 4 (by decide) A
    (∀ n < 4, p.avoidCount n = n.factorial) ∧
      ∀ n ≥ 4, (p.avoidCount n : ℤ) = 4 * p.avoidCount (n - 1) - 2 * p.avoidCount (n - 2) := by
  rcases exists_lt_pair_of_card_eq_two hA with ⟨x, y, hxy, rfl⟩
  have hrec2 : ∀ p : PosetPattern,
      ((∀ n < 4, p.avoidCount n = n.factorial) ∧
        ∀ n ≥ 4,
          (p.avoidCount n : ℤ) =
            2 * ((4 : ℤ) - 2) * p.avoidCount (n - 1) -
              ((4 : ℤ) - 2) * ((4 : ℤ) - 3) * p.avoidCount (n - 2)) →
      (∀ n < 4, p.avoidCount n = n.factorial) ∧
        ∀ n ≥ 4, (p.avoidCount n : ℤ) = 4 * p.avoidCount (n - 1) - 2 * p.avoidCount (n - 2) :=
    fun _ h ↦ ⟨h.1, fun n hn ↦ by have hr := h.2 n hn; linarith⟩
  fin_cases x <;> fin_cases y <;> try (exact absurd hxy (by decide))
  · exact hrec2 _
      (avoidCount_completeBipartite_pair_adj (k := 4) (i := 0) (by decide) (by decide))
  · exact hrec2 _
      (avoidCount_completeBipartite_pair_gap_one (k := 4) (i := 0) (by decide) (by decide))
  · have hext := avoidCount_extremeCompleteBipartite (k := 4) (by decide)
    rw [extremeCompleteBipartite_def] at hext
    exact hrec2 _ hext
  · exact hrec2 _
      (avoidCount_completeBipartite_pair_adj (k := 4) (i := 1) (by decide) (by decide))
  · exact hrec2 _
      (avoidCount_completeBipartite_pair_gap_one (k := 4) (i := 1) (by decide) (by decide))
  · exact hrec2 _
      (avoidCount_completeBipartite_pair_adj (k := 4) (i := 2) (by decide) (by decide))

/-- All complete bipartite POPs of length `4` with `|A| = 2` are mutually Wilf-equivalent. -/
theorem isWilfEquivalent_completeBipartite_four_card_two {A₁ A₂ : Finset (Fin 4)}
    (hA₁ : A₁.card = 2) (hA₂ : A₂.card = 2) :
    (completeBipartite 4 (by decide) A₁).IsWilfEquivalent (completeBipartite 4 (by decide) A₂) :=
  let h1 := avoidCount_completeBipartite_four_card_two hA₁
  let h2 := avoidCount_completeBipartite_four_card_two hA₂
  isWilfEquivalent_of_two_term_recurrence (k := 4) (by decide) h1.1 h1.2 h2.1 h2.2

/-- Ordinary generating function `(1 - 3X)(1 - 4X + 2X^2)⁻¹` (OEIS A006012) for every complete
bipartite POP of length `4` with `|A| = 2`. -/
theorem avoidOgf_completeBipartite_four_card_two {A : Finset (Fin 4)} (hA : A.card = 2) :
    (completeBipartite 4 (by decide) A).avoidOgf =
      (1 - PowerSeries.C 3 * PowerSeries.X) *
        (1 - PowerSeries.C 4 * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2)⁻¹ := by
  have h := avoidCount_completeBipartite_four_card_two hA
  have hogf := avoidOgf_of_two_term_recurrence (p := completeBipartite 4 (by decide) A) (k := 4)
    le_rfl h.1 fun n hn ↦ by have hr := h.2 n hn; push_cast; linarith
  dsimp only at hogf; push_cast at hogf; rw [hogf]
  have hr2 : Finset.range (4 - 2) = {0, 1} := by decide
  have hr1 : Finset.range (4 - 3) = {0} := by decide
  have hr0 : Finset.range (4 - 4) = ∅ := by decide
  have hden : (1 - PowerSeries.C (2 * ((4 : ℚ) - 2)) * PowerSeries.X +
      PowerSeries.C (((4 : ℚ) - 2) * ((4 : ℚ) - 3)) * PowerSeries.X ^ 2 : PowerSeries ℚ) =
      1 - PowerSeries.C 4 * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 := by norm_num
  rw [hden]; congr 1; rw [hr2, hr1, hr0]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
    Finset.sum_empty]
  norm_num; simp only [map_ofNat]; ring

/-- Initial avoidance counts `a(0), ..., a(9)` (`1, 1, 2, 6, 20, 68, 232, 792, 2704, 9232`, OEIS
A006012) for every complete bipartite POP of length `4` with `|A| = 2`. -/
theorem avoidCount_completeBipartite_four_card_two_initial {A : Finset (Fin 4)}
    (hA : A.card = 2) :
    let p := completeBipartite 4 (by decide) A
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map p.avoidCount =
      [1, 1, 2, 6, 20, 68, 232, 792, 2704, 9232] := by
  intro p
  have h := avoidCount_completeBipartite_four_card_two hA
  have a0 : p.avoidCount 0 = 1 := h.1 0 (by decide)
  have a1 : p.avoidCount 1 = 1 := h.1 1 (by decide)
  have a2 : p.avoidCount 2 = 2 := h.1 2 (by decide)
  have a3 : p.avoidCount 3 = 6 := h.1 3 (by decide)
  have a4 : p.avoidCount 4 = 20 := by
    have hr := h.2 4 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a5 : p.avoidCount 5 = 68 := by
    have hr := h.2 5 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a6 : p.avoidCount 6 = 232 := by
    have hr := h.2 6 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a7 : p.avoidCount 7 = 792 := by
    have hr := h.2 7 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a8 : p.avoidCount 8 = 2704 := by
    have hr := h.2 8 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a9 : p.avoidCount 9 = 9232 := by
    have hr := h.2 9 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]

/-- Avoidance recurrence `a(n) = 6 a(n - 1) - 6 a(n - 2)` (`n ≥ 5`) for every generic complete
bipartite POP of length `5` with `|A| = 2` (`A ≠ {0, 3}` and `A ≠ {1, 4}`). -/
theorem avoidCount_completeBipartite_five_card_two_generic {A : Finset (Fin 5)} (hA : A.card = 2)
    (h03 : A ≠ {0, 3}) (h14 : A ≠ {1, 4}) :
    let p := completeBipartite 5 (by decide) A
    (∀ n < 5, p.avoidCount n = n.factorial) ∧
      ∀ n ≥ 5, (p.avoidCount n : ℤ) = 6 * p.avoidCount (n - 1) - 6 * p.avoidCount (n - 2) := by
  rcases exists_lt_pair_of_card_eq_two hA with ⟨x, y, hxy, rfl⟩
  have hrec5 : ∀ p : PosetPattern,
      ((∀ n < 5, p.avoidCount n = n.factorial) ∧
        ∀ n ≥ 5,
          (p.avoidCount n : ℤ) =
            2 * ((5 : ℤ) - 2) * p.avoidCount (n - 1) -
              ((5 : ℤ) - 2) * ((5 : ℤ) - 3) * p.avoidCount (n - 2)) →
      (∀ n < 5, p.avoidCount n = n.factorial) ∧
        ∀ n ≥ 5, (p.avoidCount n : ℤ) = 6 * p.avoidCount (n - 1) - 6 * p.avoidCount (n - 2) :=
    fun _ h ↦ ⟨h.1, fun n hn ↦ by have hr := h.2 n hn; linarith⟩
  fin_cases x <;> fin_cases y <;> try (exact absurd hxy (by decide))
  · exact hrec5 _
      (avoidCount_completeBipartite_pair_adj (k := 5) (i := 0) (by decide) (by decide))
  · exact hrec5 _
      (avoidCount_completeBipartite_pair_gap_one (k := 5) (i := 0) (by decide) (by decide))
  · exact absurd rfl h03
  · have hext := avoidCount_extremeCompleteBipartite (k := 5) (by decide)
    rw [extremeCompleteBipartite_def] at hext
    exact hrec5 _ hext
  · exact hrec5 _
      (avoidCount_completeBipartite_pair_adj (k := 5) (i := 1) (by decide) (by decide))
  · exact hrec5 _
      (avoidCount_completeBipartite_pair_gap_one (k := 5) (i := 1) (by decide) (by decide))
  · exact absurd rfl h14
  · exact hrec5 _
      (avoidCount_completeBipartite_pair_adj (k := 5) (i := 2) (by decide) (by decide))
  · exact hrec5 _
      (avoidCount_completeBipartite_pair_gap_one (k := 5) (i := 2) (by decide) (by decide))
  · exact hrec5 _
      (avoidCount_completeBipartite_pair_adj (k := 5) (i := 3) (by decide) (by decide))

/-- All complete bipartite POPs of length `5` with `|A| = 2` outside `{ {0, 3}, {1, 4} }` are
mutually Wilf-equivalent. -/
theorem isWilfEquivalent_completeBipartite_five_card_two_generic {A₁ A₂ : Finset (Fin 5)}
    (hA₁ : A₁.card = 2) (h₁03 : A₁ ≠ {0, 3}) (h₁14 : A₁ ≠ {1, 4})
    (hA₂ : A₂.card = 2) (h₂03 : A₂ ≠ {0, 3}) (h₂14 : A₂ ≠ {1, 4}) :
    (completeBipartite 5 (by decide) A₁).IsWilfEquivalent (completeBipartite 5 (by decide) A₂) :=
  let h1 := avoidCount_completeBipartite_five_card_two_generic hA₁ h₁03 h₁14
  let h2 := avoidCount_completeBipartite_five_card_two_generic hA₂ h₂03 h₂14
  isWilfEquivalent_of_two_term_recurrence (k := 5) (by decide) h1.1 h1.2 h2.1 h2.2

/-- Ordinary generating function `(1 - 5X + 2X^2)(1 - 6X + 6X^2)⁻¹` (OEIS A094433) for every
generic complete bipartite POP of length `5` with `|A| = 2`. -/
theorem avoidOgf_completeBipartite_five_card_two_generic {A : Finset (Fin 5)} (hA : A.card = 2)
    (h03 : A ≠ {0, 3}) (h14 : A ≠ {1, 4}) :
    (completeBipartite 5 (by decide) A).avoidOgf =
      (1 - PowerSeries.C 5 * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2) *
        (1 - PowerSeries.C 6 * PowerSeries.X + PowerSeries.C 6 * PowerSeries.X ^ 2)⁻¹ := by
  have h := avoidCount_completeBipartite_five_card_two_generic hA h03 h14
  have hogf := avoidOgf_of_two_term_recurrence (p := completeBipartite 5 (by decide) A) (k := 5)
    (by decide) h.1 fun n hn ↦ by have hr := h.2 n hn; push_cast; linarith
  dsimp only at hogf; push_cast at hogf; rw [hogf]
  have hr3 : Finset.range (5 - 2) = {0, 1, 2} := by decide
  have hr2 : Finset.range (5 - 3) = {0, 1} := by decide
  have hr1 : Finset.range (5 - 4) = {0} := by decide
  have hden : (1 - PowerSeries.C (2 * ((5 : ℚ) - 2)) * PowerSeries.X +
      PowerSeries.C (((5 : ℚ) - 2) * ((5 : ℚ) - 3)) * PowerSeries.X ^ 2 : PowerSeries ℚ) =
      1 - PowerSeries.C 6 * PowerSeries.X + PowerSeries.C 6 * PowerSeries.X ^ 2 := by norm_num
  rw [hden]; congr 1; rw [hr3, hr2, hr1]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
  norm_num; simp only [map_ofNat]; ring

/-- Initial avoidance counts `a(0), ..., a(9)` (`1, 1, 2, 6, 24, 108, 504, 2376, 11232, 53136`,
OEIS A094433) for every generic complete bipartite POP of length `5` with `|A| = 2`. -/
theorem avoidCount_completeBipartite_five_card_two_generic_initial {A : Finset (Fin 5)}
    (hA : A.card = 2) (h03 : A ≠ {0, 3}) (h14 : A ≠ {1, 4}) :
    let p := completeBipartite 5 (by decide) A
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map p.avoidCount =
      [1, 1, 2, 6, 24, 108, 504, 2376, 11232, 53136] := by
  intro p
  have h := avoidCount_completeBipartite_five_card_two_generic hA h03 h14
  have a0 : p.avoidCount 0 = 1 := h.1 0 (by decide)
  have a1 : p.avoidCount 1 = 1 := h.1 1 (by decide)
  have a2 : p.avoidCount 2 = 2 := h.1 2 (by decide)
  have a3 : p.avoidCount 3 = 6 := h.1 3 (by decide)
  have a4 : p.avoidCount 4 = 24 := h.1 4 (by decide)
  have a5 : p.avoidCount 5 = 108 := by
    have hr := h.2 5 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a6 : p.avoidCount 6 = 504 := by
    have hr := h.2 6 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a7 : p.avoidCount 7 = 2376 := by
    have hr := h.2 7 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a8 : p.avoidCount 8 = 11232 := by
    have hr := h.2 8 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  have a9 : p.avoidCount 9 = 53136 := by
    have hr := h.2 9 (by decide); dsimp only [p] at *; simp only [Nat.reduceSub] at hr; omega
  simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]

/-- The two exceptional length-`5` complete bipartite POPs with `A = {0, 3}` and `A = {1, 4}`
(`{1, 4}` and `{2, 5}` in `1`-indexed notation) are Wilf-equivalent via label-complementation. -/
theorem isWilfEquivalent_completeBipartite_five_exceptional :
    (completeBipartite 5 (by decide) {0, 3}).IsWilfEquivalent
      (completeBipartite 5 (by decide) {1, 4}) := by
  have hmap : ({0, 3} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {1, 4} := by decide
  rw [← hmap, ← completeBipartite_complement 5 (by decide) {0, 3}]
  exact (completeBipartite 5 (by decide) {0, 3}).isWilfEquivalent_complement

/-- Non-degenerate intended-domain joint witness instantiating the complete bipartite POP results
on concrete patterns of lengths `3`, `4`, and `5`. -/
theorem witness_completeBipartite_section_joint :
    occurrenceCount introExamplePop perm41253 = 4 ∧
      (completeBipartite 4 (by decide) {1}).avoidCount 5 = 54 ∧
      (extremeCompleteBipartite 4 (by decide)).avoidCount 5 = 68 ∧
      (completeBipartite 4 (by decide) {0, 2}).avoidCount 5 = 68 ∧
      (completeBipartite 5 (by decide) {1, 3}).avoidCount 6 = 504 ∧
      (completeBipartite 5 (by decide) {0, 3}).IsWilfEquivalent
        (completeBipartite 5 (by decide) {1, 4}) := by
  have hsing := avoidCount_completeBipartite_singleton (k := 4) (by decide) 1 5
  norm_num [Nat.factorial] at hsing
  have hext4 := avoidCount_completeBipartite_four_card_two (A := {0, 3}) (by decide)
  have hgap4 := avoidCount_completeBipartite_four_card_two (A := {0, 2}) (by decide)
  have hgen5 := avoidCount_completeBipartite_five_card_two_generic (A := {1, 3})
    (by decide) (by decide) (by decide)
  refine ⟨occurrenceCount_introExamplePop_perm41253, hsing, ?_, ?_, ?_,
    isWilfEquivalent_completeBipartite_five_exceptional⟩
  · rw [extremeCompleteBipartite_def]
    have h2 := hext4.1 2 (by decide)
    have h3 := hext4.1 3 (by decide)
    have h4 := hext4.2 4 (by decide)
    have h5 := hext4.2 5 (by decide)
    simp only [Nat.reduceSub, Nat.factorial] at h2 h3 h4 h5
    change (completeBipartite 4 (by decide) {0, 3}).avoidCount 5 = 68
    omega
  · have h2 := hgap4.1 2 (by decide)
    have h3 := hgap4.1 3 (by decide)
    have h4 := hgap4.2 4 (by decide)
    have h5 := hgap4.2 5 (by decide)
    simp only [Nat.reduceSub, Nat.factorial] at h2 h3 h4 h5
    omega
  · have h3 := hgen5.1 3 (by decide)
    have h4 := hgen5.1 4 (by decide)
    have h5 := hgen5.2 5 (by decide)
    have h6 := hgen5.2 6 (by decide)
    simp only [Nat.reduceSub, Nat.factorial] at h3 h4 h5 h6
    omega

end GapOnePairAndSmallLengths

end Papers.arxiv_2204_08936
