module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02879.Injection
public import Papers.arxiv_2204_02879.Word01Stats

/-!
# Examples and Errata Counterexamples for $\mathcal{D}_{n,d}$, $\mathcal{M}_{n,d}$, and $\xi$

This module formalizes all concrete examples from Section 3.2 of Lin--Xiong--Yan
(`arXiv:2204.02879`) together with compiling counterexamples for the unguarded complement
claim (`p:inject`, `main.tex:702`) and Section 4 Remark 1 (`main.tex:823, 828`) under standard
Lean axioms:

- `card_D_four_two`, `card_M_four_two`: $|\mathcal{D}_{4,2}| = |\mathcal{M}_{4,2}| = 11$
  (`main.tex:691-695`).
- `xi_nineteen_five_examples`: Case 1 and Case 2 examples of $\xi$ in $\mathcal{M}_{19,5} \to
  \mathcal{D}_{19,5}$ (`main.tex:722`).
- `card_D_six_two`, `card_M_six_two`, `card_D_sub_card_M_six_two`, `sdiff_image_xi_six_two`:
  Example 3.5 (`main.tex:733-734`), showing $|\mathcal{D}_{6,2}| - |\mathcal{M}_{6,2}| = 4$ and
  listing the four uncovered labeled partitions.
- `erratum_p_inject_disproof`: counterexample at `(n, d) = (7, 3)` (`main.tex:702`).
- `swappedSeqDifSum`, `erratum_remark4_1_disproof`: counterexamples for Section 4 Remark 1
  (`main.tex:823, 828`).

## Source correspondence

Corresponds to Section 3.2 (`main.tex:689-735`) and Section 4 Remark 1 (`main.tex:821-833`) of
`arXiv:2204.02879`.

## Formalization Notes

- Equation `p:inject` (`main.tex:702`): fails for `d ≥ 3` (first counterexample at `(n, d) = (7, 3)`
  with `((6, 4), 2)`, where $|\mathcal{D}_{7,3}| = 180$, $|\mathcal{M}_{7,3}| = 170$, while the
  claimed complement has cardinality `9`).
- Section 4 Remark 1 (`main.tex:823, 828`): the closed formula requires `d + 1 ≤ n` (fails at
  `(n, d) = (2, 3)` and `(1, 1)`), and line `828` swaps `0` and `1` (gives `1 ≠ 3` at `n = 3`,
  `d = 1`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

/-! ### Fast 01-word enumeration helpers for concrete `H n` sums -/

private def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

private theorem allBoolLists_length (k : ℕ) :
    ∀ f ∈ allBoolLists k, f.length = k := by
  induction k with
  | zero => simp [allBoolLists]
  | succ k ih =>
    intro f hf
    simp only [allBoolLists, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ <;> simp [ih g hg]

private theorem mem_allBoolLists_of_length (k : ℕ) :
    ∀ f : List Bool, f.length = k → f ∈ allBoolLists k := by
  induction k with
  | zero =>
    intro f hf
    cases f <;> simp_all [allBoolLists]
  | succ k ih =>
    intro f hf
    rcases f with _ | ⟨b, t⟩
    · simp at hf
    · simp only [List.length_cons] at hf
      have ht := ih t (by omega)
      cases b <;> simp [allBoolLists, ht]

private theorem nodup_allBoolLists (k : ℕ) : (allBoolLists k).Nodup := by
  induction k with
  | zero => simp [allBoolLists]
  | succ k ih =>
    rw [allBoolLists, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ih.map (fun _ _ h ↦ List.cons.inj h |>.2)
    · exact ih.map (fun _ _ h ↦ List.cons.inj h |>.2)
    · intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      simp at hab

private def allLambdaWords (n : ℕ) : List (List Bool) :=
  (allBoolLists (n - 1)).map fun f ↦ false :: f ++ [true]

private theorem sum_lambdaSeq_eq_sum_allLambdaWords {n : ℕ} (hn : 1 ≤ n)
    (F : List Bool → ℕ) :
    ∑ w : LambdaSeq n, F w.1 = ((allLambdaWords n).map F).sum := by
  rw [Fintype.sum_equiv (lambdaSeqEquivFun n hn) (fun w : LambdaSeq n ↦ F w.1)
    (fun fn ↦ F (false :: List.ofFn fn ++ [true])) fun w ↦ by
      conv_lhs =>
        rw [← Equiv.symm_apply_apply (lambdaSeqEquivFun n hn) w, lambdaSeqEquivFun_symm_apply_val]]
  have hfin : (allBoolLists (n - 1)).toFinset =
      Finset.univ.image (List.ofFn : (Fin (n - 1) → Bool) → List Bool) := by
    ext l
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hl
      have hlen := allBoolLists_length (n - 1) l hl
      refine ⟨fun i ↦ l[i.val]'(by omega), ?_⟩
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp [List.getElem_ofFn]
    · rintro ⟨fn, rfl⟩
      exact mem_allBoolLists_of_length (n - 1) _ (by simp)
  rw [allLambdaWords, List.map_map, ← List.sum_toFinset _ (nodup_allBoolLists (n - 1)), hfin,
    Finset.sum_image (fun f _ g _ h ↦ List.ofFn_injective h)]
  rfl

private theorem sum_H_eq_sum_allLambdaWords {n : ℕ} (hn : 1 ≤ n)
    (f : SizedPartition → ℕ) (g : List ℕ → ℕ)
    (hfg : ∀ lam ∈ H n, f lam = g (partsList lam.2)) :
    ∑ lam ∈ H n, f lam = ((allLambdaWords n).map fun w ↦ g (wordToParts w)).sum := by
  rw [← Finset.sum_coe_sort (H n)]
  have h1 : ∑ lam : { lam : SizedPartition // lam ∈ H n }, f lam.1 =
      ∑ lam : { lam : SizedPartition // lam ∈ H n }, g (partsList lam.1.2) :=
    Finset.sum_congr rfl fun lam _ ↦ hfg lam.1 lam.2
  rw [h1, Fintype.sum_equiv (equivLambdaSeq n) _ (fun w ↦ g (wordToParts w.1))]
  · exact sum_lambdaSeq_eq_sum_allLambdaWords hn (fun w ↦ g (wordToParts w))
  · intro lam
    have hparts : partsList ((equivLambdaSeq n).symm (equivLambdaSeq n lam)).1.2 =
        partsList lam.1.2 := by rw [Equiv.symm_apply_apply]
    rw [equivLambdaSeq_symm_apply_partsList] at hparts
    rw [hparts]

private def evalWordToInc (c : ℕ) : List Bool → List ℕ
  | [] => []
  | false :: w => evalWordToInc (c + 1) w
  | true :: w => c :: evalWordToInc c w

private theorem evalWordToInc_eq (c : ℕ) (w : List Bool) :
    evalWordToInc c w = wordToInc c w := by
  induction w generalizing c with
  | nil => simp [evalWordToInc]
  | cons b t ih => cases b <;> simp [evalWordToInc, ih]

private def evalWordToParts (w : List Bool) : List ℕ :=
  (evalWordToInc 0 w).reverse

private theorem evalWordToParts_eq (w : List Bool) :
    evalWordToParts w = wordToParts w := by
  rw [evalWordToParts, wordToParts_def, evalWordToInc_eq]

private def evalModCompl (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => (if a % (d + 1) = 1 % (d + 1) then 0 else 1) + evalModCompl d t

private theorem evalModCompl_eq (d : ℕ) (L : List ℕ) :
    evalModCompl d L = (L.filter fun a ↦ !decide (a ≡ 1 [MOD d + 1])).length := by
  induction L with
  | nil => simp [evalModCompl]
  | cons a t ih =>
    rw [evalModCompl, ih, List.filter_cons]
    by_cases h : a % (d + 1) = 1 % (d + 1)
    · have hm : a ≡ 1 [MOD d + 1] := h
      simp [h, hm]
    · have hm : ¬ (a ≡ 1 [MOD d + 1]) := h
      simp [h, hm, Nat.add_comm]

private theorem modComplCount_eq_evalModCompl (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    modComplCount d p = evalModCompl d (partsList p) := by
  rw [evalModCompl_eq, modComplCount_eq_filter, ← coe_partsList p, Multiset.filter_coe,
    Multiset.coe_card]
  congr 1

private theorem card_M_eq_eval {n d : ℕ} (hn : 1 ≤ n) :
    (M n d).card = ((allLambdaWords n).map fun w ↦ evalModCompl d (evalWordToParts w)).sum := by
  rw [card_M_eq_sum_modComplCount]
  simpa [evalWordToParts_eq] using
    sum_H_eq_sum_allLambdaWords hn (fun lam ↦ modComplCount d lam.2) (evalModCompl d)
      (fun lam _ ↦ modComplCount_eq_evalModCompl d lam.2)

/-! ### Cardinalities $|\mathcal{D}_{4,2}| = |\mathcal{M}_{4,2}| = 11$ and $\xi$ examples -/

theorem card_D_four_two : (D 4 2).card = 11 := by
  rw [card_D_eq_sum_difCount, sum_difCount_H_of_gt (by omega) (by omega)]
  norm_num

theorem card_M_four_two : (M 4 2).card = 11 := by
  rw [card_M_eq_eval (by omega)]
  decide

/-- Case 1 and Case 2 examples of $\xi$ from `main.tex:722` on $\mathcal{M}_{19,5} \to
\mathcal{D}_{19,5}$:
`((14,13,11,10,5,2), 3) ↦ ((14,13,11,10,5,2), 4)` and
`((14,13,11,5,5,2), 3) ↦ ((13,12,10,7,5,5,2), 4)`. -/
theorem xi_nineteen_five_examples :
    let lam1 := ofPosSortedList [14, 13, 11, 10, 5, 2] (by decide)
    let lam2 := ofPosSortedList [14, 13, 11, 5, 5, 2] (by decide)
    let lam2' := ofPosSortedList [13, 12, 10, 7, 5, 5, 2] (by decide)
    (lam1, 3) ∈ M 19 5 ∧ (lam2, 3) ∈ M 19 5 ∧
      xi 5 (lam1, 3) = (lam1, 4) ∧ xi 5 (lam2, 3) = (lam2', 4) ∧
      (lam1, 4) ∈ D 19 5 ∧ (lam2', 4) ∈ D 19 5 := by
  intro lam1 lam2 lam2'
  have hL1 : partsList lam1.2 = [14, 13, 11, 10, 5, 2] :=
    partsList_ofPosSortedList _ (by decide) (by decide)
  have hL2 : partsList lam2.2 = [14, 13, 11, 5, 5, 2] :=
    partsList_ofPosSortedList _ (by decide) (by decide)
  have hL2' : partsList lam2'.2 = [13, 12, 10, 7, 5, 5, 2] :=
    partsList_ofPosSortedList _ (by decide) (by decide)
  have hH1 : lam1 ∈ H 19 := by
    rw [mem_H_iff (by omega), perimeter_def, ← headD_partsList lam1.2, ← length_partsList lam1.2,
      hL1]
    decide
  have hH2 : lam2 ∈ H 19 := by
    rw [mem_H_iff (by omega), perimeter_def, ← headD_partsList lam2.2, ← length_partsList lam2.2,
      hL2]
    decide
  have hc1 : lam1.2.parts.card = 6 := by rw [← length_partsList lam1.2, hL1]; rfl
  have hc2 : lam2.2.parts.card = 6 := by rw [← length_partsList lam2.2, hL2]; rfl
  have hp1_3 : partAt lam1.2 3 = 11 := by simp [hL1]
  have hp1_4 : partAt lam1.2 4 = 10 := by simp [hL1]
  have hp2_3 : partAt lam2.2 3 = 11 := by simp [hL2]
  have hp2_4 : partAt lam2.2 4 = 5 := by simp [hL2]
  have hM1 : (lam1, 3) ∈ M 19 5 :=
    mem_M_iff.mpr ⟨hH1, by omega, show 3 ≤ lam1.2.parts.card from by omega,
      by rw [hp1_3]; decide⟩
  have hM2 : (lam2, 3) ∈ M 19 5 :=
    mem_M_iff.mpr ⟨hH2, by omega, show 3 ≤ lam2.2.parts.card from by omega,
      by rw [hp2_3]; decide⟩
  have hxi1 : xi 5 (lam1, 3) = (lam1, 4) := by
    rw [xi_def]
    dsimp only
    rw [hp1_3, hp1_4, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
  have hxi2 : xi 5 (lam2, 3) = (lam2', 4) := by
    rw [xi_def]
    dsimp only
    rw [hp2_3, hp2_4, ite_eq_right_iff.mpr (by decide), hL2]
    have hL' : ((List.take 3 [14, 13, 11, 5, 5, 2]).map (· - 1) ++
        [(([14, 13, 11, 5, 5, 2].getD 2 0 - 2) / 6) * 6 + 1] ++
        [14, 13, 11, 5, 5, 2].drop 3) = [13, 12, 10, 7, 5, 5, 2] := by decide
    have hpos : ∀ c ∈ [13, 12, 10, 7, 5, 5, 2], 0 < c := by decide
    rw [show (3 : ℕ) - 1 = 2 from rfl, show (5 : ℕ) + 1 = 6 from rfl, hL', dite_eq_left hpos,
      Prod.ext_iff]
    refine ⟨?_, rfl⟩
    obtain ⟨hm, hheq⟩ := partsList_eq_iff_eq.mp
      ((partsList_ofPosSortedList [13, 12, 10, 7, 5, 5, 2] hpos (by decide)).trans hL2'.symm)
    exact Sigma.ext hm hheq
  exact ⟨hM1, hM2, hxi1, hxi2, hxi1 ▸ xi_mapsTo (by omega) hM1, hxi2 ▸ xi_mapsTo (by omega) hM2⟩

/-! ### Example 3.5 (`main.tex:733-734`) -/

theorem card_D_six_two : (D 6 2).card = 68 := by
  rw [card_D_eq_sum_difCount, sum_difCount_H_of_gt (by omega) (by omega)]
  norm_num

theorem card_M_six_two : (M 6 2).card = 64 := by
  rw [card_M_eq_eval (by omega)]
  decide

theorem card_D_sub_card_M_six_two : (D 6 2).card - (M 6 2).card = 4 := by
  rw [card_D_six_two, card_M_six_two]

private theorem list_eq_of_six_two {m : ℕ} {p : Nat.Partition m} {i : ℕ}
    (hmem : (⟨m, p⟩, i) ∈ D 6 2)
    (hmod1 : partAt p (i - 1) ≡ 1 [MOD 3]) (hmod2 : ¬ (partAt p i ≡ 1 [MOD 3])) :
    (partsList p = [4, 3, 1] ∧ i = 2) ∨ (partsList p = [4, 3, 2] ∧ i = 2) ∨
      (partsList p = [4, 4, 3] ∧ i = 3) ∨ (partsList p = [4, 3, 3] ∧ i = 2) := by
  rcases mem_D_iff.mp hmem with ⟨hp, hi2, hic, hdif⟩
  dsimp only at hp hi2 hic hdif
  have hper := (mem_H_iff (by omega)).mp hp
  dsimp only at hper
  rw [perimeter_def] at hper
  have hpos_m : 0 < m := (mem_H_iff_pos.mp hp).1
  have hlen : (partsList p).length = p.parts.card := length_partsList p
  have hu_le : partAt p (i - 1) ≤ p.largestPart := by
    rw [← partAt_one p]
    exact partAt_antitone p le_rfl (by omega)
  have hv1 : 1 ≤ partAt p i := one_le_partAt p (by omega) hic
  have hvu : partAt p i ≤ partAt p (i - 1) := partAt_antitone p (by omega) (by omega)
  have hne : partAt p i ≠ partAt p (i - 1) := fun h ↦ hmod2 (h ▸ hmod1)
  have hsub1 : partAt p (i - 1) - partAt p i = 1 := by omega
  have hu_mod : partAt p (i - 1) % 3 = 1 := by simpa [Nat.ModEq] using hmod1
  have hv_mod : partAt p i % 3 ≠ 1 := by simpa [Nat.ModEq] using hmod2
  have hcard_ge2 : 2 ≤ p.parts.card := by omega
  have hlarg_le5 : p.largestPart ≤ 5 := by omega
  have hu_eq4 : partAt p (i - 1) = 4 := by omega
  have hv_eq3 : partAt p i = 3 := by omega
  have hlarg_eq4 : p.largestPart = 4 := by
    by_cases hi2' : i = 2
    · subst hi2'; rw [← partAt_one p, hu_eq4]
    · omega
  have hcard_eq3 : p.parts.card = 3 := by omega
  have hlen3 : (partsList p).length = 3 := by omega
  have hhd : (partsList p)[0]'(by omega) = 4 := by
    rw [getElem_zero_partsList, hlarg_eq4]
  rcases hL : partsList p with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | t⟩⟩⟩
  · simp [hL] at hlen3
  · simp [hL] at hlen3
  · simp [hL] at hlen3
  · have ha0 : a0 = 4 := by simpa [hL] using hhd
    subst ha0
    have hsort := sortedGE_partsList p
    rw [hL, List.sortedGE_iff_pairwise, List.pairwise_cons, List.pairwise_cons] at hsort
    have ha1_le : a1 ≤ 4 := hsort.1 a1 (by simp)
    have ha2_le : a2 ≤ a1 := hsort.2.1 a2 (by simp)
    have ha2_pos : 1 ≤ a2 := pos_of_mem_partsList (by rw [hL]; simp)
    have hi_cases : i = 2 ∨ i = 3 := by omega
    rcases hi_cases with rfl | rfl
    · have ha1 : a1 = 3 := by simpa [partAt_succ, hL] using hv_eq3
      subst ha1
      rcases show a2 = 1 ∨ a2 = 2 ∨ a2 = 3 from by omega with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have ha1 : a1 = 4 := by simpa [partAt_succ, hL] using hu_eq4
      have ha2 : a2 = 3 := by simpa [partAt_succ, hL] using hv_eq3
      subst ha1; subst ha2
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · simp [hL] at hlen3

theorem sdiff_image_xi_six_two :
    D 6 2 \ (M 6 2).image (xi 2) =
      {(ofPosSortedList [4, 3, 1] (by decide), 2),
       (ofPosSortedList [4, 3, 2] (by decide), 2),
       (ofPosSortedList [4, 4, 3] (by decide), 3),
       (ofPosSortedList [4, 3, 3] (by decide), 2)} := by
  rw [sdiff_image_xi_eq_of_le_two (Or.inr rfl)]
  ext ⟨lam, i⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  have hcheck : ∀ (L : List ℕ) (hpos : ∀ c ∈ L, 0 < c), L.SortedGE → ∀ (i₀ : ℕ),
      L.length = 3 → L.headD 0 = 4 → 2 ≤ i₀ → i₀ ≤ 3 →
      L.getD (i₀ - 2) 0 - L.getD (i₀ - 1) 0 < 2 →
      L.getD (i₀ - 2) 0 ≡ 1 [MOD 3] →
      ¬ (L.getD (i₀ - 1) 0 ≡ 1 [MOD 3]) →
      (ofPosSortedList L hpos, i₀) ∈ D 6 2 ∧
        partAt (ofPosSortedList L hpos).2 (i₀ - 1) ≡ 1 [MOD 3] ∧
        ¬ (partAt (ofPosSortedList L hpos).2 i₀ ≡ 1 [MOD 3]) := by
    intro L hpos hsort i₀ hlen hhd hi0_2 hi0_3 hdif hm1 hm2
    set p := ofPosSortedList L hpos
    have hpL : partsList p.2 = L := partsList_ofPosSortedList L hpos hsort
    have hcard : p.2.parts.card = 3 := by rw [← length_partsList p.2, hpL, hlen]
    have hlarg : p.2.largestPart = 4 := by rw [← headD_partsList p.2, hpL, hhd]
    have hp_mem : p ∈ H 6 := by
      rw [mem_H_iff (by omega), perimeter_def, hlarg, hcard]
    have hp1 : partAt p.2 (i₀ - 1) = L.getD (i₀ - 2) 0 := by
      rw [partAt_eq_getD p.2 (by omega), hpL, show i₀ - 1 - 1 = i₀ - 2 from by omega]
    have hp2 : partAt p.2 i₀ = L.getD (i₀ - 1) 0 := by
      rw [partAt_eq_getD p.2 (by omega), hpL]
    rw [mem_D_iff]
    dsimp only
    rw [hp1, hp2]
    exact ⟨⟨hp_mem, hi0_2, by rw [hcard]; exact hi0_3, hdif⟩, hm1, hm2⟩
  constructor
  · rintro ⟨hD, hm1, hm2⟩
    rcases list_eq_of_six_two hD hm1 hm2 with ⟨hL, hi⟩ | ⟨hL, hi⟩ | ⟨hL, hi⟩ | ⟨hL, hi⟩
    · have h1 := hL.trans (partsList_ofPosSortedList [4, 3, 1] (by decide) (by decide)).symm
      obtain ⟨hm, hheq⟩ := partsList_eq_iff_eq.mp h1
      exact Or.inl ⟨Sigma.ext hm hheq, hi⟩
    · have h1 := hL.trans (partsList_ofPosSortedList [4, 3, 2] (by decide) (by decide)).symm
      obtain ⟨hm, hheq⟩ := partsList_eq_iff_eq.mp h1
      exact Or.inr (Or.inl ⟨Sigma.ext hm hheq, hi⟩)
    · have h1 := hL.trans (partsList_ofPosSortedList [4, 4, 3] (by decide) (by decide)).symm
      obtain ⟨hm, hheq⟩ := partsList_eq_iff_eq.mp h1
      exact Or.inr (Or.inr (Or.inl ⟨Sigma.ext hm hheq, hi⟩))
    · have h1 := hL.trans (partsList_ofPosSortedList [4, 3, 3] (by decide) (by decide)).symm
      obtain ⟨hm, hheq⟩ := partsList_eq_iff_eq.mp h1
      exact Or.inr (Or.inr (Or.inr ⟨Sigma.ext hm hheq, hi⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hcheck [4, 3, 1] _ (by decide) 2 rfl rfl (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact hcheck [4, 3, 2] _ (by decide) 2 rfl rfl (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact hcheck [4, 4, 3] _ (by decide) 3 rfl rfl (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact hcheck [4, 3, 3] _ (by decide) 2 rfl rfl (by omega) (by omega)
        (by decide) (by decide) (by decide)

/-! ### Compiling `README.md#formalization-notes` counterexamples -/

private def evalListPartAt (L : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else L.getD (i - 1) 0

private theorem evalListPartAt_eq {m : ℕ} (p : Nat.Partition m) (i : ℕ) :
    evalListPartAt (partsList p) i = partAt p i := by
  rw [evalListPartAt, partAt_def]

private def evalClaimedComplCount (d : ℕ) (L : List ℕ) : ℕ :=
  ((List.range (L.length + 1)).filter fun i ↦
    decide (2 ≤ i ∧ i ≤ L.length ∧ evalListPartAt L (i - 1) - evalListPartAt L i < d ∧
      evalListPartAt L (i - 1) ≡ 1 [MOD d + 1] ∧
      ¬ (evalListPartAt L i ≡ 1 [MOD d + 1]))).length

private theorem card_claimedCompl_eq_eval {n d : ℕ} (hn : 1 ≤ n) :
    ((D n d).filter fun x ↦
        partAt x.1.2 (x.2 - 1) ≡ 1 [MOD d + 1] ∧ ¬ (partAt x.1.2 x.2 ≡ 1 [MOD d + 1])).card =
      ((allLambdaWords n).map fun w ↦ evalClaimedComplCount d (evalWordToParts w)).sum := by
  have hflt : (D n d).filter (fun x ↦
      partAt x.1.2 (x.2 - 1) ≡ 1 [MOD d + 1] ∧ ¬ (partAt x.1.2 x.2 ≡ 1 [MOD d + 1])) =
      (H n).biUnion fun lam ↦
        ((Finset.Icc 2 lam.2.parts.card).filter fun i ↦
          partAt lam.2 (i - 1) - partAt lam.2 i < d ∧
            partAt lam.2 (i - 1) ≡ 1 [MOD d + 1] ∧
            ¬ (partAt lam.2 i ≡ 1 [MOD d + 1])).image (lam, ·) := by
    ext ⟨lam, i⟩
    simp only [Finset.mem_filter, mem_D_iff, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hlam, hi2, hic, hdif⟩, hm1, hm2⟩
      exact ⟨lam, hlam, i, ⟨⟨hi2, hic⟩, hdif, hm1, hm2⟩, rfl, rfl⟩
    · rintro ⟨lam', hlam', j, ⟨⟨hj2, hjc⟩, hdif, hm1, hm2⟩, rfl, rfl⟩
      exact ⟨⟨hlam', hj2, hjc, hdif⟩, hm1, hm2⟩
  have hdisj : Set.PairwiseDisjoint (H n : Set SizedPartition) fun lam ↦
      ((Finset.Icc 2 lam.2.parts.card).filter fun i ↦
        partAt lam.2 (i - 1) - partAt lam.2 i < d ∧
          partAt lam.2 (i - 1) ≡ 1 [MOD d + 1] ∧
          ¬ (partAt lam.2 i ≡ 1 [MOD d + 1])).image (lam, ·) := by
    intro lam₁ _ lam₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, h⟩
    exact hne (Prod.ext_iff.mp h).1.symm
  rw [hflt, Finset.card_biUnion hdisj]
  have hsum : (∑ lam ∈ H n,
        (((Finset.Icc 2 lam.2.parts.card).filter fun i ↦
          partAt lam.2 (i - 1) - partAt lam.2 i < d ∧
            partAt lam.2 (i - 1) ≡ 1 [MOD d + 1] ∧
            ¬ (partAt lam.2 i ≡ 1 [MOD d + 1])).image (lam, ·)).card) =
      ∑ lam ∈ H n, evalClaimedComplCount d (partsList lam.2) := by
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2]
    rw [evalClaimedComplCount, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
      List.mem_range, decide_eq_true_eq, length_partsList, evalListPartAt_eq, Nat.lt_succ_iff]
    tauto
  rw [hsum]
  simpa [evalWordToParts_eq] using
    sum_H_eq_sum_allLambdaWords hn _ (evalClaimedComplCount d) (fun _ _ ↦ rfl)

theorem card_D_seven_three : (D 7 3).card = 180 := by
  rw [card_D_eq_sum_difCount, sum_difCount_H_of_gt (by omega) (by omega)]
  norm_num

theorem card_M_seven_three : (M 7 3).card = 170 := by
  rw [card_M_eq_eval (by omega)]
  decide

theorem card_claimed_compl_seven_three :
    ((D 7 3).filter fun x ↦
      partAt x.1.2 (x.2 - 1) ≡ 1 [MOD 4] ∧ ¬ (partAt x.1.2 x.2 ≡ 1 [MOD 4])).card = 9 := by
  rw [card_claimedCompl_eq_eval (by omega)]
  decide

/-- **Erratum 1 (`p:inject`, `main.tex:702`) disproof**: at `(n, d) = (7, 3)`,
`|\mathcal{D}_{7,3}| = 180`, `|\mathcal{M}_{7,3}| = 170`, the complement has size `10`, while the
paper's claimed RHS has size `9` (missing `((6, 4), 2)`), so no injection can realize the claimed
complement. -/
theorem erratum_p_inject_disproof :
    (D 7 3).card = 180 ∧ (M 7 3).card = 170 ∧
      ((D 7 3).filter fun x ↦
        partAt x.1.2 (x.2 - 1) ≡ 1 [MOD 4] ∧ ¬ (partAt x.1.2 x.2 ≡ 1 [MOD 4])).card = 9 ∧
      (D 7 3 \ (M 7 3).image (xi 3)).card = 10 ∧
      (ofPosSortedList [6, 4] (by decide), 2) ∈ D 7 3 \ (M 7 3).image (xi 3) ∧
      ¬ (partAt (ofPosSortedList [6, 4] (by decide)).2 (2 - 1) ≡ 1 [MOD 4]) ∧
      ¬ ∃ f : { x // x ∈ M 7 3 } → { y // y ∈ D 7 3 },
        Function.Injective f ∧
        D 7 3 \ (Finset.univ.image fun x ↦ (f x).1) =
          (D 7 3).filter fun x ↦
            partAt x.1.2 (x.2 - 1) ≡ 1 [MOD 4] ∧ ¬ (partAt x.1.2 x.2 ≡ 1 [MOD 4]) := by
  have hD := card_D_seven_three
  have hM := card_M_seven_three
  have hC := card_claimed_compl_seven_three
  have hS : (D 7 3 \ (M 7 3).image (xi 3)).card = 10 := by
    rw [← card_sdiff_image_xi (n := 7) (d := 3) (by omega), hD, hM]
  set lam64 := ofPosSortedList [6, 4] (by decide)
  have hL64 : partsList lam64.2 = [6, 4] :=
    partsList_ofPosSortedList [6, 4] (by decide) (by decide)
  have hcard64 : lam64.2.parts.card = 2 := by
    rw [← length_partsList lam64.2, hL64]; rfl
  have hlarg64 : lam64.2.largestPart = 6 := by
    rw [← headD_partsList lam64.2, hL64]; rfl
  have hH64 : lam64 ∈ H 7 := by
    rw [mem_H_iff (by omega), perimeter_def, hlarg64, hcard64]
  have hp1 : partAt lam64.2 (2 - 1) = 6 := by
    simp [hL64]
  have hp2 : partAt lam64.2 2 = 4 := by
    simp [hL64]
  have hmiss : (lam64, 2) ∈ D 7 3 \ (M 7 3).image (xi 3) := by
    rw [sdiff_image_xi_eq (by omega), Finset.mem_filter, mem_D_iff]
    refine ⟨⟨hH64, le_rfl, show 2 ≤ lam64.2.parts.card from by omega, by rw [hp1, hp2]; omega⟩,
      ?_, 1, (by rw [hp1]; omega), ?_, ?_⟩
    · rw [hp2]; decide
    · rw [hp2]; omega
    · rw [hp1]; omega
  have hnot_mod : ¬ (partAt lam64.2 (2 - 1) ≡ 1 [MOD 4]) := by
    rw [hp1]; decide
  have hno_inj : ¬ ∃ f : { x // x ∈ M 7 3 } → { y // y ∈ D 7 3 },
      Function.Injective f ∧
      D 7 3 \ (Finset.univ.image fun x ↦ (f x).1) =
        (D 7 3).filter fun x ↦
          partAt x.1.2 (x.2 - 1) ≡ 1 [MOD 4] ∧ ¬ (partAt x.1.2 x.2 ≡ 1 [MOD 4]) := by
    rintro ⟨f, hinj, heq⟩
    have hsub : (Finset.univ.image fun x ↦ (f x).1) ⊆ D 7 3 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact (f x).2
    have himg_card : (Finset.univ.image fun x ↦ (f x).1).card = 170 := by
      rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ hinj (Subtype.ext h)),
        Finset.card_univ, Fintype.card_coe, hM]
    have hdiff := congrArg Finset.card heq
    rw [Finset.card_sdiff_of_subset hsub, hD, himg_card, hC] at hdiff
    omega
  exact ⟨hD, hM, hC, hS, hmiss, hnot_mod, hno_inj⟩

/-- Swapped-bit double sum literally written in `main.tex:828` (with `w_i = w_{i+j} = 0` and
`w_{i+1} = \dots = w_{i+j-1} = 1`). -/
def swappedSeqDifSum (n d : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 d, ∑ w : LambdaSeq n,
    #{i ∈ Finset.Icc 1 (n - j) |
      w.1[i]? = some false ∧ w.1[i + j]? = some false ∧
        ∀ t < j, 1 ≤ t → w.1[i + t]? = some true}

/-- Definitional unfolding of `swappedSeqDifSum`. -/
theorem swappedSeqDifSum_def (n d : ℕ) :
    swappedSeqDifSum n d =
      ∑ j ∈ Finset.Icc 1 d, ∑ w : LambdaSeq n,
        #{i ∈ Finset.Icc 1 (n - j) |
          w.1[i]? = some false ∧ w.1[i + j]? = some false ∧
            ∀ t < j, 1 ≤ t → w.1[i + t]? = some true} := by rfl

/-- **Erratum 2 (Section 4 Remark 1, `main.tex:823, 828`) disproof**:
the unguarded closed formula `(n - 1) * 2^(n - 2) - (n - d - 1) * 2^(n - d - 2)` fails for
`1 ≤ n ≤ d` (at `(2, 3)` giving `5 / 4 ≠ 1`, and at `(1, 1)` giving `1 / 4 ≠ 0`), and the
swapped-bit display at `main.tex:828` gives `1 ≠ 3` at `(n, d) = (3, 1)`. -/
theorem erratum_remark4_1_disproof :
    ∑ lam ∈ H 2, difCount 3 lam.2 = 1 ∧
      ((2 : ℚ) - 1) * (2 : ℚ) ^ ((2 : ℤ) - 2) -
        ((2 : ℚ) - 3 - 1) * (2 : ℚ) ^ ((2 : ℤ) - 3 - 2) = 5 / 4 ∧
      ((∑ lam ∈ H 2, difCount 3 lam.2 : ℕ) : ℚ) ≠
        ((2 : ℚ) - 1) * (2 : ℚ) ^ ((2 : ℤ) - 2) -
          ((2 : ℚ) - 3 - 1) * (2 : ℚ) ^ ((2 : ℤ) - 3 - 2) ∧
      ∑ lam ∈ H 1, difCount 1 lam.2 = 0 ∧
      ((1 : ℚ) - 1) * (2 : ℚ) ^ ((1 : ℤ) - 2) -
        ((1 : ℚ) - 1 - 1) * (2 : ℚ) ^ ((1 : ℤ) - 1 - 2) = 1 / 4 ∧
      ((∑ lam ∈ H 1, difCount 1 lam.2 : ℕ) : ℚ) ≠
        ((1 : ℚ) - 1) * (2 : ℚ) ^ ((1 : ℤ) - 2) -
          ((1 : ℚ) - 1 - 1) * (2 : ℚ) ^ ((1 : ℤ) - 1 - 2) ∧
      swappedSeqDifSum 3 1 = 1 ∧
      ∑ lam ∈ H 3, difCount 1 lam.2 = 3 ∧
      swappedSeqDifSum 3 1 ≠ ∑ lam ∈ H 3, difCount 1 lam.2 := by
  have h23 : ∑ lam ∈ H 2, difCount 3 lam.2 = 1 := by
    rw [sum_difCount_H_of_le (by omega) (by omega)]
    norm_num
  have h11 : ∑ lam ∈ H 1, difCount 1 lam.2 = 0 := by
    rw [sum_difCount_H_of_le (by omega) (by omega)]
    norm_num
  have hq23 : ((2 : ℚ) - 1) * (2 : ℚ) ^ ((2 : ℤ) - 2) -
      ((2 : ℚ) - 3 - 1) * (2 : ℚ) ^ ((2 : ℤ) - 3 - 2) = 5 / 4 := by norm_num
  have hq11 : ((1 : ℚ) - 1) * (2 : ℚ) ^ ((1 : ℤ) - 2) -
      ((1 : ℚ) - 1 - 1) * (2 : ℚ) ^ ((1 : ℤ) - 1 - 2) = 1 / 4 := by norm_num
  have h31 : ∑ lam ∈ H 3, difCount 1 lam.2 = 3 := by
    rw [sum_difCount_H_of_gt (by omega) (by omega)]
    norm_num
  have hswap : swappedSeqDifSum 3 1 = 1 := by
    let F : List Bool → ℕ := fun w ↦
      #{i ∈ Finset.Icc 1 (3 - 1) |
        w[i]? = some false ∧ w[i + 1]? = some false ∧ ∀ t < 1, 1 ≤ t → w[i + t]? = some true}
    rw [swappedSeqDifSum_def, Finset.Icc_self, Finset.sum_singleton]
    change ∑ w : LambdaSeq 3, F w.1 = 1
    rw [sum_lambdaSeq_eq_sum_allLambdaWords (n := 3) (by omega) F]
    decide
  refine ⟨h23, hq23, ?_, h11, hq11, ?_, hswap, h31, by omega⟩
  · rw [h23, hq23]; norm_num
  · rw [h11, hq11]; norm_num

end Papers.arxiv_2204_02879
