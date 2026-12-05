module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Brian M. Kamau, J. Carlos
   Martínez Mori, Roger Tian, "On the Outcome Map of MVP Parking Functions: Permutations
   Avoiding 321 and 3412, and Motzkin Paths", arXiv:2207.13041,
   https://arxiv.org/abs/2207.13041, DOI: https://doi.org/10.54550/ECA2023V3S2R11. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2207_13041.MotzkinForward

/-!
# Rightmost-Upward-Diagonal Bracketing and Laminar Enclosures on Motzkin Paths

This module formalizes the iterative rightmost-upward-diagonal bracketing procedure on Motzkin
paths and the laminar enclosure structure from Section 4 of `arXiv:2207.13041`, establishing the
bijection between upward and downward diagonals, laminar containment and disjointness of
enclosures, the maximal-enclosure partition, and the laminar level of an enclosure under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2207_13041.bracketStepList`, `Papers.arxiv_2207_13041.bracketPairs`,
  `Papers.arxiv_2207_13041.IsBracketPair`,
  `Papers.arxiv_2207_13041.sum_Ioo_steps_eq_zero_of_isBracketPair`,
  `Papers.arxiv_2207_13041.sum_Ico_steps_le_zero_of_isBracketPair`: rightmost-upward-diagonal
  bracketing and interior displacement bounds.
- `Papers.arxiv_2207_13041.existsUnique_down_of_steps_eq_one`,
  `Papers.arxiv_2207_13041.existsUnique_up_of_steps_eq_neg_one`,
  `Papers.arxiv_2207_13041.bracketEquiv`: bijection between upward and downward diagonals.
- `Papers.arxiv_2207_13041.isBracketPair_trichotomy`, `Papers.arxiv_2207_13041.enclosure`,
  `Papers.arxiv_2207_13041.enclosure_ssubset_or_disjoint`,
  `Papers.arxiv_2207_13041.enclosure_subset_or_disjoint`,
  `Papers.arxiv_2207_13041.IsMaximalEnclosure`, `Papers.arxiv_2207_13041.maximalEnclosures`,
  `Papers.arxiv_2207_13041.maximal_enclosure_partition`: laminarity and maximal-enclosure
  partition.
- `Papers.arxiv_2207_13041.laminarLevel`, `Papers.arxiv_2207_13041.IsNestedEnclosureChain`,
  `Papers.arxiv_2207_13041.length_le_laminarLevel_of_isNestedEnclosureChain`,
  `Papers.arxiv_2207_13041.exists_isNestedEnclosureChain_length_eq_laminarLevel`: laminar level
  and its maximum-length strictly nested chain characterization.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - Bracketing procedure (lines 1057–1065): `bracketStepList`, `bracketPairs`, `IsBracketPair`.
  - `\label{bracketing works}` (lines 1181–1186): `bracketEquiv`.
  - `\label{pairs contained}` (lines 1188–1213): `isBracketPair_trichotomy`, `enclosure`.
  - `\label{max enclosure decomp}` (lines 1215–1221): `maximal_enclosure_partition`.
  - Laminar level (lines 1223–1228): `laminarLevel`, `IsNestedEnclosureChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_13041

open Equiv Finset

/-! ### Iterative rightmost-upward-diagonal bracketing -/

/-- Iterative rightmost-upward-diagonal bracketing on integer step vectors `s : Fin n → ℤ`:
selects the rightmost index `u` with `s u = 1`, pairs it with the nearest index `d > u` satisfying
`s d = -1`, clears both entries to `0`, and recurses until no `+1` entries remain. -/
def bracketStepList {n : ℕ} (s : Fin n → ℤ) : List (Fin n × Fin n) :=
  if hu : (Finset.univ.filter fun u : Fin n ↦ s u = 1).Nonempty then
    let u := (Finset.univ.filter fun u : Fin n ↦ s u = 1).max' hu
    if hd : (Finset.univ.filter fun d : Fin n ↦ u < d ∧ s d = -1).Nonempty then
      let d := (Finset.univ.filter fun d : Fin n ↦ u < d ∧ s d = -1).min' hd
      (u, d) :: bracketStepList (Function.update (Function.update s u 0) d 0)
    else []
  else []
termination_by (Finset.univ.filter fun u : Fin n ↦ s u = 1).card
decreasing_by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · have hx1 : Function.update (Function.update s u 0) d 0 x = 1 := (Finset.mem_filter.mp hx).2
    have hxd : x ≠ d := by rintro rfl; simp at hx1
    have hxu : x ≠ u := by
      rintro rfl; rw [Function.update_of_ne hxd, Function.update_self] at hx1; omega
    rw [Function.update_of_ne hxd, Function.update_of_ne hxu] at hx1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
  · have hu' := (Finset.mem_filter.mp (hsub (Finset.max'_mem _ hu))).2
    have hud : u ≠ d := ne_of_lt (Finset.mem_filter.mp (Finset.min'_mem _ hd)).2.1
    rw [Function.update_of_ne hud, Function.update_self] at hu'; omega

/-- Unfolding equation for `bracketStepList`. -/
theorem bracketStepList_def {n : ℕ} (s : Fin n → ℤ) :
    bracketStepList s =
      if hu : (Finset.univ.filter fun u : Fin n ↦ s u = 1).Nonempty then
        let u := (Finset.univ.filter fun u : Fin n ↦ s u = 1).max' hu
        if hd : (Finset.univ.filter fun d : Fin n ↦ u < d ∧ s d = -1).Nonempty then
          let d := (Finset.univ.filter fun d : Fin n ↦ u < d ∧ s d = -1).min' hd
          (u, d) :: bracketStepList (Function.update (Function.update s u 0) d 0)
        else []
      else [] := by rw [bracketStepList]

/-- Ordered list of paired `(u, d)` diagonal step indices produced by `bracketStepList` on `P`. -/
def bracketPairs {n : ℕ} (P : MotzkinPath n) : List (Fin n × Fin n) := bracketStepList P.1.steps

/-- Unfolding formula for `bracketPairs`. -/
theorem bracketPairs_def {n : ℕ} (P : MotzkinPath n) :
    bracketPairs P = bracketStepList P.1.steps := by rfl

/-- Predicate asserting that upward diagonal `u` is paired with downward diagonal `d` in `P`. -/
def IsBracketPair {n : ℕ} (P : MotzkinPath n) (u d : Fin n) : Prop := (u, d) ∈ bracketPairs P

/-- Unfolding formula for `IsBracketPair`. -/
theorem isBracketPair_def {n : ℕ} (P : MotzkinPath n) (u d : Fin n) :
    IsBracketPair P u d = ((u, d) ∈ bracketPairs P) := by rfl

@[simp] theorem mem_bracketPairs_iff {n : ℕ} {P : MotzkinPath n} {u d : Fin n} :
    (u, d) ∈ bracketPairs P ↔ IsBracketPair P u d := by rfl

/-- Decidability of `IsBracketPair`. -/
instance instDecidableIsBracketPair {n : ℕ} (P : MotzkinPath n) (u d : Fin n) :
    Decidable (IsBracketPair P u d) := by rw [isBracketPair_def]; infer_instance

private def IsSuffixBalanced {n : ℕ} (s : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, -1 ≤ s i ∧ s i ≤ 1) ∧ (∑ i : Fin n, s i = 0) ∧
    ∀ k : Fin n, ∑ j ∈ Finset.Ici k, s j ≤ 0

private theorem isSuffixBalanced_motzkin {n : ℕ} (P : MotzkinPath n) :
    IsSuffixBalanced P.1.steps := by
  refine ⟨fun i ↦ ⟨P.1.step_ge i, P.2 i⟩, P.1.final_zero, fun k ↦ ?_⟩
  have hpre := P.1.prefix_nonneg k.1 k.isLt.le
  have hset : (Finset.univ.filter fun i : Fin n ↦ k ≤ i) = Finset.Ici k := by ext i; simp
  have hsplit : (∑ i : Fin n, if (i : ℕ) < k.1 then P.1.steps i else 0) +
      ∑ j ∈ Finset.Ici k, P.1.steps j = ∑ i : Fin n, P.1.steps i := by
    rw [← hset, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : (i : ℕ) < k.1
    · simp [h, not_le.mpr (Fin.lt_def.mpr h)]
    · simp [h, Fin.le_def.mpr (Nat.not_lt.mp h)]
  have htot := P.1.final_zero; omega

private theorem sum_update_pair {n : ℕ} {s : Fin n → ℤ} {u d : Fin n} (hud : u < d)
    (hu : s u = 1) (hd : s d = -1) (S : Finset (Fin n)) :
    ∑ j ∈ S, Function.update (Function.update s u 0) d 0 j =
      ∑ j ∈ S, s j - (if u ∈ S then 1 else 0) + (if d ∈ S then 1 else 0) := by
  have hpt : ∀ j : Fin n, Function.update (Function.update s u 0) d 0 j - s j =
      (if j = u then (-1 : ℤ) else 0) + (if j = d then 1 else 0) := fun j ↦ by
    by_cases hjd : j = d
    · subst hjd; simp [ne_of_gt hud, hd]
    · by_cases hju : j = u
      · subst hju; simp [hjd, hu]
      · simp [hjd, hju]
  have hsum : ∑ j ∈ S, (Function.update (Function.update s u 0) d 0 j - s j) =
      -(if u ∈ S then (1 : ℤ) else 0) + (if d ∈ S then 1 else 0) := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hpt j), Finset.sum_add_distrib]
    by_cases huS : u ∈ S <;> by_cases hdS : d ∈ S <;> simp [huS, hdS]
  rw [Finset.sum_sub_distrib] at hsum; omega

private theorem isSuffixBalanced_step {n : ℕ} {s : Fin n → ℤ} (hs : IsSuffixBalanced s)
    {u : Fin n} (hu : (Finset.univ.filter fun x : Fin n ↦ s x = 1).Nonempty)
    (hu_def : (Finset.univ.filter fun x : Fin n ↦ s x = 1).max' hu = u) :
    ∃ hd : (Finset.univ.filter fun d : Fin n ↦ u < d ∧ s d = -1).Nonempty,
      ∀ d : Fin n, (Finset.univ.filter fun x : Fin n ↦ u < x ∧ s x = -1).min' hd = d →
        u < d ∧ s u = 1 ∧ s d = -1 ∧ (∀ j : Fin n, u < j → j < d → s j = 0) ∧
          IsSuffixBalanced (Function.update (Function.update s u 0) d 0) := by
  rcases hs with ⟨hbnd, htot, hsuf⟩
  have hu_mem : u ∈ Finset.univ.filter fun x : Fin n ↦ s x = 1 := by
    rw [← hu_def]; exact Finset.max'_mem _ hu
  have hu_eq : s u = 1 := (Finset.mem_filter.mp hu_mem).2
  have hgt_le : ∀ j : Fin n, u < j → s j ≤ 0 := fun j huj ↦ by
    have hne1 : s j ≠ 1 := fun h1 ↦ by
      have hle : j ≤ u := by
        rw [← hu_def]; exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
      exact not_le_of_gt huj hle
    have := hbnd j; omega
  have hd : (Finset.univ.filter fun d : Fin n ↦ u < d ∧ s d = -1).Nonempty := by
    by_contra hno
    have hall0 : ∀ j ∈ Finset.Ici u, s j = if j = u then 1 else 0 := fun j hj ↦ by
      rcases eq_or_lt_of_le (Finset.mem_Ici.mp hj) with rfl | huj
      · simp [hu_eq]
      · simp only [ne_of_gt huj, ↓reduceIte]
        have := hgt_le j huj; have := hbnd j
        have : s j ≠ -1 := fun hn1 ↦ hno ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, huj, hn1⟩⟩
        omega
    have hsum1 : ∑ j ∈ Finset.Ici u, s j = 1 := by rw [Finset.sum_congr rfl hall0]; simp
    have := hsuf u; omega
  refine ⟨hd, fun d hd_def ↦ ?_⟩
  have hd_in_filt : d ∈ Finset.univ.filter fun x : Fin n ↦ u < x ∧ s x = -1 := by
    rw [← hd_def]; exact Finset.min'_mem _ hd
  obtain ⟨hud, hd_eq⟩ := (Finset.mem_filter.mp hd_in_filt).2
  have hmid : ∀ j : Fin n, u < j → j < d → s j = 0 := fun j huj hjd ↦ by
    have := hgt_le j huj; have := hbnd j
    have : s j ≠ -1 := fun hn1 ↦ by
      have hle : d ≤ j := by
        rw [← hd_def]
        exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, huj, hn1⟩)
      exact not_le_of_gt hjd hle
    omega
  refine ⟨hud, hu_eq, hd_eq, hmid, fun i ↦ ?_, ?_, fun k ↦ ?_⟩
  · rcases eq_or_ne i d with rfl | hid
    · simp
    · rcases eq_or_ne i u with rfl | hiu
      · simp [hid]
      · simp [hid, hiu, hbnd i]
  · rw [sum_update_pair hud hu_eq hd_eq Finset.univ, htot]; simp
  · rw [sum_update_pair hud hu_eq hd_eq (Finset.Ici k)]; simp only [Finset.mem_Ici]
    rcases le_or_gt k u with hku | huk
    · have hkd : k ≤ d := hku.trans hud.le
      have := hsuf k; simp only [hku, hkd, ↓reduceIte]; omega
    · rcases le_or_gt k d with hkd | hdk
      · simp only [not_le.mpr huk, hkd, ↓reduceIte]
        have hsplit : ∑ j ∈ Finset.Ici k, s j =
            ∑ j ∈ Finset.Ico k d, s j + ∑ j ∈ Finset.Ici d, s j := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
            not_lt_of_ge (Finset.mem_Ici.mp h2) (Finset.mem_Ico.mp h1).2)]
          congr 1; ext j; simp only [Finset.mem_Ici, Finset.mem_union, Finset.mem_Ico]
          exact ⟨fun h ↦ lt_or_ge j d |>.imp_left (⟨h, ·⟩), fun h ↦ h.elim And.left hkd.trans⟩
        have h0 : ∑ j ∈ Finset.Ico k d, s j = 0 := Finset.sum_eq_zero fun j hj ↦
          hmid j (huk.trans_le (Finset.mem_Ico.mp hj).1) (Finset.mem_Ico.mp hj).2
        have hd_ins : Finset.Ici d = insert d (Finset.Ioi d) := by ext j; simp [le_iff_eq_or_lt]
        have hsd : ∑ j ∈ Finset.Ici d, s j ≤ -1 := by
          rw [hd_ins, Finset.sum_insert (by simp), hd_eq]
          by_cases hd1 : d.1 + 1 < n
          · have hioi : Finset.Ioi d = Finset.Ici ⟨d.1 + 1, hd1⟩ := by
              ext j; simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def]; omega
            have := hsuf ⟨d.1 + 1, hd1⟩; rw [hioi]; omega
          · have hemp : Finset.Ioi d = ∅ := by
              ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.lt_def]
              have := j.isLt; omega
            rw [hemp, Finset.sum_empty]; omega
        omega
      · simp only [not_le.mpr (hud.trans hdk), not_le.mpr hdk, ↓reduceIte]
        have := hsuf k; omega

private def BracketStepSpec {n : ℕ} (s : Fin n → ℤ) : Prop :=
  ((bracketStepList s).map Prod.fst).Nodup ∧ ((bracketStepList s).map Prod.snd).Nodup ∧
    (∀ u : Fin n, u ∈ (bracketStepList s).map Prod.fst ↔ s u = 1) ∧
    (∀ d : Fin n, d ∈ (bracketStepList s).map Prod.snd ↔ s d = -1) ∧
    (∀ p ∈ bracketStepList s, p.1 < p.2 ∧ s p.1 = 1 ∧ s p.2 = -1 ∧
      ∑ j ∈ Finset.Icc p.1 p.2, s j = 0 ∧
      ∀ j₀ : Fin n, p.1 < j₀ → ∑ j ∈ Finset.Ico j₀ p.2, s j ≤ 0) ∧
    ((bracketStepList s).Pairwise fun p q ↦
      (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) ∨ q.2 < p.1 ∨ p.2 < q.1)

private theorem bracketStepList_spec {n : ℕ} :
    ∀ m : ℕ, ∀ {s : Fin n → ℤ}, (Finset.univ.filter fun u : Fin n ↦ s u = 1).card = m →
      IsSuffixBalanced s → BracketStepSpec s
  | 0, s, hcard, hs => by
    have hnot : ¬ (Finset.univ.filter fun u : Fin n ↦ s u = 1).Nonempty := fun h ↦ by
      have := Finset.card_pos.mpr h; omega
    have hL : bracketStepList s = [] := by rw [bracketStepList_def]; simp [hnot]
    have hall0 : ∀ i : Fin n, s i = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ -s i := fun i _ ↦ by
        have := hs.1 i
        have : s i ≠ 1 := fun h1 ↦ hnot ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩; omega
      have hsum0 : ∑ i ∈ (Finset.univ : Finset (Fin n)), (-s i) = 0 := by
        rw [Finset.sum_neg_distrib, hs.2.1, neg_zero]
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i); omega
    simp [BracketStepSpec, hL, hall0]
  | m + 1, s, hcard, hs => by
    have hu : (Finset.univ.filter fun u : Fin n ↦ s u = 1).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu_def⟩ : ∃ u : Fin n, (Finset.univ.filter fun x ↦ s x = 1).max' hu = u := ⟨_, rfl⟩
    obtain ⟨hd, hstep⟩ := isSuffixBalanced_step hs hu hu_def
    obtain ⟨d, hd_def⟩ : ∃ d : Fin n,
        (Finset.univ.filter fun x ↦ u < x ∧ s x = -1).min' hd = d := ⟨_, rfl⟩
    obtain ⟨hud, hu_eq, hd_eq, hmid, hs'⟩ := hstep d hd_def
    obtain ⟨s', hs'_def⟩ : ∃ s' : Fin n → ℤ, Function.update (Function.update s u 0) d 0 = s' :=
      ⟨_, rfl⟩
    rw [hs'_def] at hs'
    have hL : bracketStepList s = (u, d) :: bracketStepList s' := by
      rw [bracketStepList_def]; simp only [hu, ↓reduceDIte, hu_def, hd, hd_def, hs'_def]
    have hs'_one : ∀ x : Fin n, s' x = 1 ↔ x ≠ u ∧ s x = 1 := fun x ↦ by
      rw [← hs'_def]; rcases eq_or_ne x d with rfl | hxd
      · simp [ne_of_gt hud, hd_eq]
      · rcases eq_or_ne x u with rfl | hxu <;> [simp [hxd]; simp [hxd, hxu]]
    have hs'_neg : ∀ y : Fin n, s' y = -1 ↔ y ≠ d ∧ s y = -1 := fun y ↦ by
      rw [← hs'_def]; rcases eq_or_ne y d with rfl | hyd
      · simp
      · rcases eq_or_ne y u with rfl | hyu <;> [simp [hyd, hu_eq]; simp [hyd, hyu]]
    have hfilt_u : (Finset.univ.filter fun x : Fin n ↦ s' x = 1) =
        (Finset.univ.filter fun x : Fin n ↦ s x = 1).erase u := by ext x; simp [hs'_one]
    have hu_mem : u ∈ Finset.univ.filter fun x : Fin n ↦ s x = 1 := by
      rw [← hu_def]; exact Finset.max'_mem _ hu
    have hcard' : (Finset.univ.filter fun x : Fin n ↦ s' x = 1).card = m := by
      rw [hfilt_u, Finset.card_erase_of_mem hu_mem, hcard]; rfl
    obtain ⟨hnod_u, hnod_d, hmem_u, hmem_d, hpair, hpw⟩ := bracketStepList_spec m hcard' hs'
    have hrel : ∀ q ∈ bracketStepList s', q.2 < u ∨ (q.1 < u ∧ d < q.2) := fun q hq ↦ by
      obtain ⟨_, hq1, hq2, _, _⟩ := hpair q hq
      have hq1_s := (hs'_one q.1).mp hq1; have hq2_s := (hs'_neg q.2).mp hq2
      have hq1_le : q.1 ≤ u := by
        rw [← hu_def]
        exact Finset.le_max' _ q.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1_s.2⟩)
      rcases lt_or_ge q.2 u with hlt | hge
      · exact Or.inl hlt
      · refine Or.inr ⟨lt_of_le_of_ne hq1_le hq1_s.1, ?_⟩
        have hq2_gt_u : u < q.2 := lt_of_le_of_ne hge fun e ↦ by rw [← e, hu_eq] at hq2_s; omega
        by_contra hnot_gt
        have h0 := hmid q.2 hq2_gt_u (lt_of_le_of_ne (not_lt.mp hnot_gt) hq2_s.1); omega
    dsimp only [BracketStepSpec]; rw [hL]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hin ↦ ((hs'_one u).mp ((hmem_u u).mp hin)).1 rfl, hnod_u⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hin ↦ ((hs'_neg d).mp ((hmem_d d).mp hin)).1 rfl, hnod_d⟩
    · intro x; rw [List.map_cons, List.mem_cons, hmem_u, hs'_one]
      rcases eq_or_ne x u with rfl | hxu <;> [simp [hu_eq]; simp [hxu]]
    · intro y; rw [List.map_cons, List.mem_cons, hmem_d, hs'_neg]
      rcases eq_or_ne y d with rfl | hyd <;> [simp [hd_eq]; simp [hyd]]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only
        refine ⟨hud, hu_eq, hd_eq, ?_, fun j₀ hj₀ ↦ (Finset.sum_eq_zero fun j hj ↦
          hmid j (hj₀.trans_le (Finset.mem_Ico.mp hj).1) (Finset.mem_Ico.mp hj).2).le⟩
        have h0 : ∑ j ∈ Finset.Icc u d, s' j = 0 := Finset.sum_eq_zero fun j hj ↦ by
          rw [← hs'_def]; obtain ⟨huj, hjd⟩ := Finset.mem_Icc.mp hj
          rcases eq_or_lt_of_le hjd with rfl | hjd'
          · simp
          · rcases eq_or_lt_of_le huj with rfl | huj'
            · simp [ne_of_lt hud]
            · simp [ne_of_lt hjd', ne_of_gt huj', hmid j huj' hjd']
        have hupd := sum_update_pair hud hu_eq hd_eq (Finset.Icc u d)
        have hu_in : u ∈ Finset.Icc u d := Finset.mem_Icc.mpr ⟨le_rfl, hud.le⟩
        have hd_in : d ∈ Finset.Icc u d := Finset.mem_Icc.mpr ⟨hud.le, le_rfl⟩
        rw [hs'_def, h0] at hupd; simp only [hu_in, hd_in, ↓reduceIte] at hupd; omega
      · obtain ⟨hp_lt, hp1, hp2, hsum', hsuf'⟩ := hpair p hp'
        refine ⟨hp_lt, ((hs'_one p.1).mp hp1).2, ((hs'_neg p.2).mp hp2).2, ?_, ?_⟩
        · have hupd := sum_update_pair hud hu_eq hd_eq (Finset.Icc p.1 p.2)
          rw [hs'_def, hsum'] at hupd
          rcases hrel p hp' with hlt_u | ⟨hpu, hdp⟩
          · have hu_nin : u ∉ Finset.Icc p.1 p.2 := fun h ↦
              not_lt_of_ge (Finset.mem_Icc.mp h).2 hlt_u
            have hd_nin : d ∉ Finset.Icc p.1 p.2 := fun h ↦
              not_lt_of_ge (Finset.mem_Icc.mp h).2 (hlt_u.trans hud)
            simp only [hu_nin, hd_nin, ↓reduceIte] at hupd; omega
          · have hu_in : u ∈ Finset.Icc p.1 p.2 := Finset.mem_Icc.mpr ⟨hpu.le, hud.le.trans hdp.le⟩
            have hd_in : d ∈ Finset.Icc p.1 p.2 := Finset.mem_Icc.mpr ⟨hpu.le.trans hud.le, hdp.le⟩
            simp only [hu_in, hd_in, ↓reduceIte] at hupd; omega
        · intro j₀ hj₀
          have hle' := hsuf' j₀ hj₀
          have hupd := sum_update_pair hud hu_eq hd_eq (Finset.Ico j₀ p.2)
          rw [hs'_def] at hupd
          rcases hrel p hp' with hlt_u | ⟨_, hdp⟩
          · have hu_nin : u ∉ Finset.Ico j₀ p.2 := fun h ↦
              not_lt_of_ge (Finset.mem_Ico.mp h).2.le hlt_u
            have hd_nin : d ∉ Finset.Ico j₀ p.2 := fun h ↦
              not_lt_of_ge (Finset.mem_Ico.mp h).2.le (hlt_u.trans hud)
            simp only [hu_nin, hd_nin, ↓reduceIte] at hupd; omega
          · by_cases hu_in : u ∈ Finset.Ico j₀ p.2
            · have hd_in : d ∈ Finset.Ico j₀ p.2 :=
                Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hu_in).1.trans hud.le, hdp⟩
              simp only [hu_in, hd_in, ↓reduceIte] at hupd; omega
            · by_cases hd_in : d ∈ Finset.Ico j₀ p.2 <;>
                simp only [hu_in, hd_in, ↓reduceIte] at hupd <;> omega
    · rw [List.pairwise_cons]
      exact ⟨fun q hq ↦ (hrel q hq).elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inl), hpw⟩

private theorem bracketPairs_spec {n : ℕ} (P : MotzkinPath n) : BracketStepSpec P.1.steps :=
  bracketStepList_spec _ rfl (isSuffixBalanced_motzkin P)

/-- Every bracketed pair `(u, d)` of `P` has `u < d`, `P.1.steps u = 1`, `P.1.steps d = -1`, and
zero net step displacement across `Finset.Icc u d`. -/
theorem isBracketPair_props {n : ℕ} {P : MotzkinPath n} {u d : Fin n}
    (h : IsBracketPair P u d) :
    u < d ∧ P.1.steps u = 1 ∧ P.1.steps d = -1 ∧ ∑ j ∈ Finset.Icc u d, P.1.steps j = 0 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := (bracketPairs_spec P).2.2.2.2.1 (u, d) h; exact ⟨h1, h2, h3, h4⟩

/-- For any bracketed pair `(u, d)`, the upward diagonal lies left of `d` (`u < d`). -/
theorem isBracketPair_lt {n : ℕ} {P : MotzkinPath n} {u d : Fin n} (h : IsBracketPair P u d) :
    u < d := (isBracketPair_props h).1

/-- Inside any bracketed pair `(u, d)`, every interior suffix `Finset.Ico j₀ d` with `u < j₀` has
nonpositive net step displacement. -/
theorem sum_Ico_steps_le_zero_of_isBracketPair {n : ℕ} {P : MotzkinPath n} {u d j₀ : Fin n}
    (h : IsBracketPair P u d) (hj₀ : u < j₀) :
    ∑ j ∈ Finset.Ico j₀ d, P.1.steps j ≤ 0 :=
  ((bracketPairs_spec P).2.2.2.2.1 (u, d) h).2.2.2.2 j₀ hj₀

/-- For any bracketed pair `(u, d)`, the net displacement over `Finset.Ioo u d` is zero. -/
theorem sum_Ioo_steps_eq_zero_of_isBracketPair {n : ℕ} {P : MotzkinPath n} {u d : Fin n}
    (h : IsBracketPair P u d) : ∑ j ∈ Finset.Ioo u d, P.1.steps j = 0 := by
  obtain ⟨hud, hu1, hd1, hsum⟩ := isBracketPair_props h
  have hsub : insert u (insert d (Finset.Ioo u d)) = Finset.Icc u d := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_Icc, Fin.lt_def, Fin.le_def,
      Fin.ext_iff]; have := Fin.lt_def.mp hud; omega
  rw [← hsub, Finset.sum_insert (by simp [ne_of_lt hud]), Finset.sum_insert (by simp),
    hu1, hd1] at hsum; omega

/-! ### Bijection between upward and downward diagonals -/

private theorem eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α} (hn : (l.map f).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hf : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hn.1 (hf ▸ List.mem_map_of_mem hb')).elim
    · exact (hn.1 (hf.symm ▸ List.mem_map_of_mem ha')).elim
    · exact ih hn.2 ha' hb'

/-- Each upward diagonal `u` (`P.1.steps u = 1`) is paired with a unique downward diagonal `d`. -/
theorem existsUnique_down_of_steps_eq_one {n : ℕ} (P : MotzkinPath n) {u : Fin n}
    (hu : P.1.steps u = 1) : ∃! d : Fin n, IsBracketPair P u d := by
  obtain ⟨hnod_u, _, hmem_u, _, _, _⟩ := bracketPairs_spec P
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hmem_u u).mpr hu)
  exact ⟨p.2, hp, fun d hd ↦ congrArg Prod.snd (eq_of_nodup_map hnod_u hd hp rfl)⟩

/-- Each downward diagonal `d` (`P.1.steps d = -1`) is paired with a unique upward diagonal `u`. -/
theorem existsUnique_up_of_steps_eq_neg_one {n : ℕ} (P : MotzkinPath n) {d : Fin n}
    (hd : P.1.steps d = -1) : ∃! u : Fin n, IsBracketPair P u d := by
  obtain ⟨_, hnod_d, _, hmem_d, _, _⟩ := bracketPairs_spec P
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hmem_d d).mpr hd)
  exact ⟨p.1, hp, fun u hu ↦ congrArg Prod.fst (eq_of_nodup_map hnod_d hu hp rfl)⟩

/-- For any upward diagonal `u`, the set of downward diagonals paired with `u` is nonempty. -/
theorem filter_down_isBracketPair_nonempty {n : ℕ} (P : MotzkinPath n)
    (u : {u : Fin n // P.1.steps u = 1}) :
    (Finset.univ.filter fun d : Fin n ↦ IsBracketPair P u.1 d).Nonempty := by
  obtain ⟨d, hd, _⟩ := existsUnique_down_of_steps_eq_one P u.2
  exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩

/-- For any downward diagonal `d`, the set of upward diagonals paired with `d` is nonempty. -/
theorem filter_up_isBracketPair_nonempty {n : ℕ} (P : MotzkinPath n)
    (d : {d : Fin n // P.1.steps d = -1}) :
    (Finset.univ.filter fun u : Fin n ↦ IsBracketPair P u d.1).Nonempty := by
  obtain ⟨u, hu, _⟩ := existsUnique_up_of_steps_eq_neg_one P d.2
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

private def bracketDown {n : ℕ} (P : MotzkinPath n) (u : {u : Fin n // P.1.steps u = 1}) :
    {d : Fin n // P.1.steps d = -1} :=
  ⟨(Finset.univ.filter fun d : Fin n ↦ IsBracketPair P u.1 d).min'
      (filter_down_isBracketPair_nonempty P u), (isBracketPair_props (Finset.mem_filter.mp
      (Finset.min'_mem _ (filter_down_isBracketPair_nonempty P u))).2).2.2.1⟩

private def bracketUp {n : ℕ} (P : MotzkinPath n) (d : {d : Fin n // P.1.steps d = -1}) :
    {u : Fin n // P.1.steps u = 1} :=
  ⟨(Finset.univ.filter fun u : Fin n ↦ IsBracketPair P u d.1).min'
      (filter_up_isBracketPair_nonempty P d), (isBracketPair_props (Finset.mem_filter.mp
      (Finset.min'_mem _ (filter_up_isBracketPair_nonempty P d))).2).2.1⟩

/-- One-to-one correspondence between upward diagonals `{u // P.1.steps u = 1}` and downward
diagonals `{d // P.1.steps d = -1}` of `P` induced by the bracketing procedure. -/
def bracketEquiv {n : ℕ} (P : MotzkinPath n) :
    {u : Fin n // P.1.steps u = 1} ≃ {d : Fin n // P.1.steps d = -1} where
  toFun := bracketDown P
  invFun := bracketUp P
  left_inv u := Subtype.ext <| (existsUnique_up_of_steps_eq_neg_one P (bracketDown P u).2).unique
    (Finset.mem_filter.mp
      (Finset.min'_mem _ (filter_up_isBracketPair_nonempty P (bracketDown P u)))).2
    (Finset.mem_filter.mp (Finset.min'_mem _ (filter_down_isBracketPair_nonempty P u))).2
  right_inv d := Subtype.ext <| (existsUnique_down_of_steps_eq_one P (bracketUp P d).2).unique
    (Finset.mem_filter.mp
      (Finset.min'_mem _ (filter_down_isBracketPair_nonempty P (bracketUp P d)))).2
    (Finset.mem_filter.mp (Finset.min'_mem _ (filter_up_isBracketPair_nonempty P d))).2

/-- Unfolding formula for the forward action of `bracketEquiv`. -/
theorem bracketEquiv_def {n : ℕ} (P : MotzkinPath n) (u : {u : Fin n // P.1.steps u = 1}) :
    (bracketEquiv P u).1 = (Finset.univ.filter fun d : Fin n ↦ IsBracketPair P u.1 d).min'
      (filter_down_isBracketPair_nonempty P u) := by rfl

@[simp] theorem isBracketPair_bracketEquiv {n : ℕ} (P : MotzkinPath n)
    (u : {u : Fin n // P.1.steps u = 1}) : IsBracketPair P u.1 (bracketEquiv P u).1 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (filter_down_isBracketPair_nonempty P u))).2

@[simp] theorem isBracketPair_bracketEquiv_symm {n : ℕ} (P : MotzkinPath n)
    (d : {d : Fin n // P.1.steps d = -1}) : IsBracketPair P ((bracketEquiv P).symm d).1 d.1 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (filter_up_isBracketPair_nonempty P d))).2

/-- `bracketEquiv P u` has underlying index `d` if and only if `IsBracketPair P u.1 d`. -/
theorem bracketEquiv_apply_eq_iff {n : ℕ} {P : MotzkinPath n}
    {u : {u : Fin n // P.1.steps u = 1}} {d : Fin n} :
    (bracketEquiv P u).1 = d ↔ IsBracketPair P u.1 d :=
  ⟨fun h ↦ h ▸ isBracketPair_bracketEquiv P u, fun h ↦
    (existsUnique_down_of_steps_eq_one P u.2).unique (isBracketPair_bracketEquiv P u) h⟩

/-- `(bracketEquiv P).symm d` has underlying index `u` if and only if `IsBracketPair P u d.1`. -/
theorem bracketEquiv_symm_apply_eq_iff {n : ℕ} {P : MotzkinPath n}
    {d : {d : Fin n // P.1.steps d = -1}} {u : Fin n} :
    ((bracketEquiv P).symm d).1 = u ↔ IsBracketPair P u d.1 :=
  ⟨fun h ↦ h ▸ isBracketPair_bracketEquiv_symm P d, fun h ↦
    (existsUnique_up_of_steps_eq_neg_one P d.2).unique (isBracketPair_bracketEquiv_symm P d) h⟩

/-! ### Laminarity of enclosures and maximal-enclosure partition -/

private theorem pairwise_rel_of_mem_of_ne {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {x y}, R x y → R y x) {l : List α} (hpw : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction hpw with
  | nil => cases ha
  | @cons x xs hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact hx b hb'
    · exact hsym (hx a ha')
    · exact ih ha' hb'

/-- Laminar trichotomy of bracketed diagonal pairs: for any two distinct bracketed pairs `(u, d)`
and `(u', d')` of `P`, either `(u', d')` is strictly nested inside `(u, d)`, `(u, d)` is strictly
nested inside `(u', d')`, both `u', d'` lie left of `u`, or both `u', d'` lie right of `d`. -/
theorem isBracketPair_trichotomy {n : ℕ} {P : MotzkinPath n} {u d u' d' : Fin n}
    (h : IsBracketPair P u d) (h' : IsBracketPair P u' d') (hne : (u', d') ≠ (u, d)) :
    (u < u' ∧ d' < d) ∨ (u' < u ∧ d < d') ∨ d' < u ∨ d < u' := by
  refine pairwise_rel_of_mem_of_ne ?_ (bracketPairs_spec P).2.2.2.2.2 h h' hne.symm
  rintro p q (⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

/-- The enclosure $\mathrm{enc}(u, d)$ of `(u, d)`, consisting of all spots in `Finset.Icc u d`. -/
def enclosure {n : ℕ} (u d : Fin n) : Finset (Fin n) := Finset.Icc u d

/-- Unfolding formula for `enclosure`. -/
theorem enclosure_def {n : ℕ} (u d : Fin n) : enclosure u d = Finset.Icc u d := by rfl

@[simp] theorem mem_enclosure_iff {n : ℕ} {u d j : Fin n} :
    j ∈ enclosure u d ↔ u ≤ j ∧ j ≤ d := by exact Finset.mem_Icc

/-- Distinct bracketed enclosures are either strictly nested or disjoint. -/
theorem enclosure_ssubset_or_disjoint {n : ℕ} {P : MotzkinPath n} {u d u' d' : Fin n}
    (h : IsBracketPair P u d) (h' : IsBracketPair P u' d') (hne : (u', d') ≠ (u, d)) :
    enclosure u' d' ⊂ enclosure u d ∨ enclosure u d ⊂ enclosure u' d' ∨
      Disjoint (enclosure u d) (enclosure u' d') := by
  have hud := isBracketPair_lt h; have hud' := isBracketPair_lt h'
  rcases isBracketPair_trichotomy h h' hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4
  · exact Or.inl ⟨fun j hj ↦ mem_enclosure_iff.mpr
      ⟨h1.le.trans (mem_enclosure_iff.mp hj).1, (mem_enclosure_iff.mp hj).2.trans h2.le⟩,
      fun hsub ↦ not_le_of_gt h1
        (mem_enclosure_iff.mp (hsub (mem_enclosure_iff.mpr ⟨le_rfl, hud.le⟩))).1⟩
  · exact Or.inr (Or.inl ⟨fun j hj ↦ mem_enclosure_iff.mpr
      ⟨h1.le.trans (mem_enclosure_iff.mp hj).1, (mem_enclosure_iff.mp hj).2.trans h2.le⟩,
      fun hsub ↦ not_le_of_gt h1
        (mem_enclosure_iff.mp (hsub (mem_enclosure_iff.mpr ⟨le_rfl, hud'.le⟩))).1⟩)
  · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun j hj hj' ↦
      not_lt_of_ge ((mem_enclosure_iff.mp hj).1.trans (mem_enclosure_iff.mp hj').2) h3))
  · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun j hj hj' ↦
      not_lt_of_ge ((mem_enclosure_iff.mp hj').1.trans (mem_enclosure_iff.mp hj).2) h4))

/-- Laminarity of bracketed enclosures: any two bracketed enclosures are nested or disjoint. -/
theorem enclosure_subset_or_disjoint {n : ℕ} {P : MotzkinPath n} {u d u' d' : Fin n}
    (h : IsBracketPair P u d) (h' : IsBracketPair P u' d') :
    enclosure u' d' ⊆ enclosure u d ∨ enclosure u d ⊆ enclosure u' d' ∨
      Disjoint (enclosure u d) (enclosure u' d') := by
  by_cases hne : (u', d') = (u, d)
  · cases hne; exact Or.inl Subset.rfl
  · exact (enclosure_ssubset_or_disjoint h h' hne).imp (·.subset) fun h2 ↦ h2.imp_left (·.subset)

/-- Every spot strictly inside a bracketed pair `(u, d)` either belongs to a strictly nested inner
enclosure or is a horizontal step. -/
theorem mem_inner_enclosure_or_steps_eq_zero {n : ℕ} {P : MotzkinPath n} {u d j : Fin n}
    (h : IsBracketPair P u d) (hj : j ∈ Finset.Ioo u d) :
    (∃ u' d' : Fin n, IsBracketPair P u' d' ∧ u < u' ∧ d' < d ∧ j ∈ enclosure u' d') ∨
      P.1.steps j = 0 := by
  obtain ⟨huj, hjd⟩ := Finset.mem_Ioo.mp hj; have hge := P.1.step_ge j; have hle := P.2 j
  rcases eq_or_lt_of_le hge with hneg | hgt_neg
  · obtain ⟨u', hu', _⟩ := existsUnique_up_of_steps_eq_neg_one P hneg.symm
    have hlt' := isBracketPair_lt hu'
    rcases isBracketPair_trichotomy h hu' (fun e ↦ ne_of_lt hjd (congrArg Prod.snd e)) with
      ⟨h1, _⟩ | ⟨_, h2⟩ | h3 | h4
    · exact Or.inl ⟨u', j, hu', h1, hjd, mem_enclosure_iff.mpr ⟨hlt'.le, le_rfl⟩⟩
    · exact absurd hjd (not_lt_of_ge h2.le)
    · exact absurd huj (not_lt_of_ge h3.le)
    · exact absurd (hlt'.trans hjd) (not_lt_of_ge h4.le)
  · rcases eq_or_lt_of_le hle with hpos | hlt_one
    · obtain ⟨d', hd', _⟩ := existsUnique_down_of_steps_eq_one P hpos
      have hlt' := isBracketPair_lt hd'
      rcases isBracketPair_trichotomy h hd' (fun e ↦ ne_of_gt huj (congrArg Prod.fst e)) with
        ⟨_, h2⟩ | ⟨h1, _⟩ | h3 | h4
      · exact Or.inl ⟨j, d', hd', huj, h2, mem_enclosure_iff.mpr ⟨le_rfl, hlt'.le⟩⟩
      · exact absurd huj (not_lt_of_ge h1.le)
      · exact absurd (huj.trans hlt') (not_lt_of_ge h3.le)
      · exact absurd hjd (not_lt_of_ge h4.le)
    · exact Or.inr (by omega)

/-- Predicate asserting that `(u, d)` is a maximal enclosure of `P`. -/
def IsMaximalEnclosure {n : ℕ} (P : MotzkinPath n) (u d : Fin n) : Prop :=
  IsBracketPair P u d ∧ ¬ ∃ u' d' : Fin n, IsBracketPair P u' d' ∧ u' < u ∧ d < d'

/-- Unfolding formula for `IsMaximalEnclosure`. -/
theorem isMaximalEnclosure_def {n : ℕ} (P : MotzkinPath n) (u d : Fin n) :
    IsMaximalEnclosure P u d =
      (IsBracketPair P u d ∧ ¬ ∃ u' d' : Fin n, IsBracketPair P u' d' ∧ u' < u ∧ d < d') := by rfl

@[simp] theorem isMaximalEnclosure_iff {n : ℕ} {P : MotzkinPath n} {u d : Fin n} :
    IsMaximalEnclosure P u d ↔
      IsBracketPair P u d ∧ ¬ ∃ u' d' : Fin n, IsBracketPair P u' d' ∧ u' < u ∧ d < d' := by rfl

/-- Decidability of `IsMaximalEnclosure`. -/
instance instDecidableIsMaximalEnclosure {n : ℕ} (P : MotzkinPath n) (u d : Fin n) :
    Decidable (IsMaximalEnclosure P u d) := by rw [isMaximalEnclosure_def]; infer_instance

/-- Finite set of all maximal enclosures `(u, d)` of a Motzkin path `P`. -/
def maximalEnclosures {n : ℕ} (P : MotzkinPath n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ IsMaximalEnclosure P p.1 p.2

/-- Unfolding formula for `maximalEnclosures`. -/
theorem maximalEnclosures_def {n : ℕ} (P : MotzkinPath n) :
    maximalEnclosures P =
      Finset.univ.filter fun p : Fin n × Fin n ↦ IsMaximalEnclosure P p.1 p.2 := by rfl

@[simp] theorem mem_maximalEnclosures_iff {n : ℕ} {P : MotzkinPath n} {p : Fin n × Fin n} :
    p ∈ maximalEnclosures P ↔ IsMaximalEnclosure P p.1 p.2 := by simp [maximalEnclosures_def]

/-- Every bracketed pair `(u, d)` is contained in some maximal enclosure of `P`. -/
theorem exists_mem_maximalEnclosures_subset {n : ℕ} {P : MotzkinPath n} {u d : Fin n}
    (h : IsBracketPair P u d) : ∃ p ∈ maximalEnclosures P, enclosure u d ⊆ enclosure p.1 p.2 := by
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ IsBracketPair P p.1 p.2 ∧ p.1 ≤ u ∧ d ≤ p.2
  have hne : S.Nonempty := ⟨(u, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, le_rfl, le_rfl⟩⟩
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image S (fun p ↦ p.2.1 - p.1.1) hne
  obtain ⟨hp_pair, hpu, hdp⟩ := (Finset.mem_filter.mp hpS).2
  refine ⟨p, mem_maximalEnclosures_iff.mpr ⟨hp_pair, ?_⟩, fun j hj ↦ mem_enclosure_iff.mpr
    ⟨hpu.trans (mem_enclosure_iff.mp hj).1, (mem_enclosure_iff.mp hj).2.trans hdp⟩⟩
  rintro ⟨u', d', hpair', hu', hd'⟩
  have hle : d'.1 - u'.1 ≤ p.2.1 - p.1.1 := hpmax (u', d')
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair', hu'.le.trans hpu, hdp.trans hd'.le⟩)
  have := Fin.lt_def.mp (isBracketPair_lt hp_pair)
  have := Fin.lt_def.mp hu'; have := Fin.lt_def.mp hd'; omega

/-- Every spot outside all maximal enclosures of `P` is a horizontal step (`P.1.steps j = 0`). -/
theorem steps_eq_zero_of_notMem_maximalEnclosures {n : ℕ} {P : MotzkinPath n} {j : Fin n}
    (hj : ∀ p ∈ maximalEnclosures P, j ∉ enclosure p.1 p.2) : P.1.steps j = 0 := by
  have hge := P.1.step_ge j; have hle := P.2 j
  rcases eq_or_lt_of_le hge with hneg | hgt_neg
  · obtain ⟨u, hu, _⟩ := existsUnique_up_of_steps_eq_neg_one P hneg.symm
    obtain ⟨p, hp, hsub⟩ := exists_mem_maximalEnclosures_subset hu
    exact (hj p hp (hsub (mem_enclosure_iff.mpr ⟨(isBracketPair_lt hu).le, le_rfl⟩))).elim
  · rcases eq_or_lt_of_le hle with hpos | hlt_one
    · obtain ⟨d, hd, _⟩ := existsUnique_down_of_steps_eq_one P hpos
      obtain ⟨p, hp, hsub⟩ := exists_mem_maximalEnclosures_subset hd
      exact (hj p hp (hsub (mem_enclosure_iff.mpr ⟨le_rfl, (isBracketPair_lt hd).le⟩))).elim
    · omega

/-- Decomposition of `P` into pairwise disjoint maximal enclosures and exterior horizontal steps. -/
theorem maximal_enclosure_partition {n : ℕ} (P : MotzkinPath n) :
    let H := Finset.univ.filter fun j : Fin n ↦
      P.1.steps j = 0 ∧ ∀ p ∈ maximalEnclosures P, j ∉ enclosure p.1 p.2
    (maximalEnclosures P : Set (Fin n × Fin n)).PairwiseDisjoint (fun p ↦ enclosure p.1 p.2) ∧
      Disjoint ((maximalEnclosures P).biUnion fun p ↦ enclosure p.1 p.2) H ∧
      ((maximalEnclosures P).biUnion fun p ↦ enclosure p.1 p.2) ∪ H = Finset.univ := by
  intro H; refine ⟨fun p hp q hq hpq ↦ ?_, Finset.disjoint_left.mpr fun j hj hjH ↦ ?_, ?_⟩
  · obtain ⟨hp_pair, hp_max⟩ := mem_maximalEnclosures_iff.mp hp
    obtain ⟨hq_pair, hq_max⟩ := mem_maximalEnclosures_iff.mp hq
    rcases isBracketPair_trichotomy hp_pair hq_pair hpq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4
    · exact (hq_max ⟨p.1, p.2, hp_pair, h1, h2⟩).elim
    · exact (hp_max ⟨q.1, q.2, hq_pair, h1, h2⟩).elim
    · exact Finset.disjoint_left.mpr fun j hjp hjq ↦
        not_lt_of_ge ((mem_enclosure_iff.mp hjp).1.trans (mem_enclosure_iff.mp hjq).2) h3
    · exact Finset.disjoint_left.mpr fun j hjp hjq ↦
        not_lt_of_ge ((mem_enclosure_iff.mp hjq).1.trans (mem_enclosure_iff.mp hjp).2) h4
  · obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp hj; exact (Finset.mem_filter.mp hjH).2.2 p hp hjp
  · ext j; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hex : ∃ p ∈ maximalEnclosures P, j ∈ enclosure p.1 p.2
    · exact Or.inl hex
    · push Not at hex
      exact Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, steps_eq_zero_of_notMem_maximalEnclosures hex, hex⟩)

/-! ### Laminar level of an enclosure -/

private def laminarLevelAux {n : ℕ} (P : MotzkinPath n) : ℕ → Fin n → Fin n → ℕ
  | 0, _, _ => 0
  | fuel + 1, u, d => if IsBracketPair P u d then
      1 + ((Finset.univ.filter fun p : Fin n × Fin n ↦
        IsBracketPair P p.1 p.2 ∧ u < p.1 ∧ p.2 < d).sup fun p ↦ laminarLevelAux P fuel p.1 p.2)
    else 0

private theorem laminarLevelAux_eq_of_ge {n : ℕ} (P : MotzkinPath n) :
    ∀ k : ℕ, ∀ {u d : Fin n}, d.1 - u.1 ≤ k → ∀ {f₁ f₂ : ℕ}, k + 1 ≤ f₁ → k + 1 ≤ f₂ →
      laminarLevelAux P f₁ u d = laminarLevelAux P f₂ u d
  | 0, u, d, hdu, f₁, f₂, hf₁, hf₂ => by
    obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le hf₁; obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le hf₂
    simp only [Nat.zero_add, Nat.add_comm 1, laminarLevelAux]
    by_cases hpair : IsBracketPair P u d
    · have := Fin.lt_def.mp (isBracketPair_lt hpair); omega
    · simp [hpair]
  | k + 1, u, d, hdu, f₁, f₂, hf₁, hf₂ => by
    obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le hf₁; obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le hf₂
    rw [show k + 1 + 1 + m₁ = (k + 1 + m₁) + 1 by omega,
        show k + 1 + 1 + m₂ = (k + 1 + m₂) + 1 by omega]
    simp only [laminarLevelAux]; split_ifs with hpair
    · congr 1; refine Finset.sup_congr rfl fun p hp ↦ ?_
      obtain ⟨hp_pair, hup, hpd⟩ := (Finset.mem_filter.mp hp).2
      have := Fin.lt_def.mp (isBracketPair_lt hp_pair)
      have := Fin.lt_def.mp hup; have := Fin.lt_def.mp hpd
      exact laminarLevelAux_eq_of_ge P k (by omega) (by omega) (by omega)
    · rfl

/-- The laminar level of `(u, d)` in `P`: `0` if `(u, d)` is not a bracketed pair, and `1` plus
the maximum laminar level among strictly nested bracketed pairs `(u', d')` inside `(u, d)`. -/
def laminarLevel {n : ℕ} (P : MotzkinPath n) (u d : Fin n) : ℕ :=
  laminarLevelAux P (d.1 - u.1 + 1) u d

/-- Unfolding formula for `laminarLevel`. -/
theorem laminarLevel_def {n : ℕ} (P : MotzkinPath n) (u d : Fin n) :
    laminarLevel P u d = if IsBracketPair P u d then
      1 + ((Finset.univ.filter fun p : Fin n × Fin n ↦
        IsBracketPair P p.1 p.2 ∧ u < p.1 ∧ p.2 < d).sup fun p ↦ laminarLevel P p.1 p.2)
    else 0 := by
  change laminarLevelAux P ((d.1 - u.1) + 1) u d = _
  simp only [laminarLevelAux]; split_ifs with hpair
  · congr 1; refine Finset.sup_congr rfl fun p hp ↦ ?_
    obtain ⟨hp_pair, hup, hpd⟩ := (Finset.mem_filter.mp hp).2
    have := Fin.lt_def.mp (isBracketPair_lt hp_pair)
    have := Fin.lt_def.mp hup; have := Fin.lt_def.mp hpd
    exact laminarLevelAux_eq_of_ge P (p.2.1 - p.1.1) le_rfl (by omega) le_rfl
  · rfl

/-- Any strictly nested bracketed pair `(u', d')` inside `(u, d)` has smaller laminar level. -/
theorem laminarLevel_lt_of_nested {n : ℕ} {P : MotzkinPath n} {u d u' d' : Fin n}
    (h : IsBracketPair P u d) (h' : IsBracketPair P u' d') (hu : u < u') (hd : d' < d) :
    laminarLevel P u' d' < laminarLevel P u d := by
  rw [laminarLevel_def P u d]; simp only [h, ↓reduceIte]
  have hle := Finset.le_sup (s := Finset.univ.filter fun p : Fin n × Fin n ↦
    IsBracketPair P p.1 p.2 ∧ u < p.1 ∧ p.2 < d) (f := fun p ↦ laminarLevel P p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (u', d'), h', hu, hd⟩)
  dsimp only at hle; omega

/-- Predicate asserting that `c` is a nonempty strictly nested chain of bracketed enclosures of `P`
starting at `(u, d)`. -/
def IsNestedEnclosureChain {n : ℕ} (P : MotzkinPath n) (u d : Fin n)
    (c : List (Fin n × Fin n)) : Prop :=
  c.head? = some (u, d) ∧ (∀ p ∈ c, IsBracketPair P p.1 p.2) ∧
    c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 < p.2

/-- Unfolding formula for `IsNestedEnclosureChain`. -/
theorem isNestedEnclosureChain_def {n : ℕ} (P : MotzkinPath n) (u d : Fin n)
    (c : List (Fin n × Fin n)) : IsNestedEnclosureChain P u d c =
      (c.head? = some (u, d) ∧ (∀ p ∈ c, IsBracketPair P p.1 p.2) ∧
        c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 < p.2) := by rfl

@[simp] theorem isNestedEnclosureChain_iff {n : ℕ} {P : MotzkinPath n} {u d : Fin n}
    {c : List (Fin n × Fin n)} : IsNestedEnclosureChain P u d c ↔
      c.head? = some (u, d) ∧ (∀ p ∈ c, IsBracketPair P p.1 p.2) ∧
        c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 < p.2 := by rfl

/-- Every strictly nested chain of bracketed enclosures starting at `(u, d)` has length at most
`laminarLevel P u d`. -/
theorem length_le_laminarLevel_of_isNestedEnclosureChain {n : ℕ} {P : MotzkinPath n} :
    ∀ {c : List (Fin n × Fin n)} {u d : Fin n},
      IsNestedEnclosureChain P u d c → c.length ≤ laminarLevel P u d
  | [], _, _, hc => by simp [IsNestedEnclosureChain] at hc
  | [p], u, d, ⟨hhead, hall, _⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have hp : IsBracketPair P u d := hall (u, d) (by simp); rw [laminarLevel_def]; simp [hp]
  | p :: q :: rest, u, d, ⟨hhead, hall, hchain⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.isChain_cons_cons] at hchain
    have hp : IsBracketPair P u d := hall (u, d) (by simp)
    have hq : IsBracketPair P q.1 q.2 := hall q (by simp)
    have hih := length_le_laminarLevel_of_isNestedEnclosureChain
      (u := q.1) (d := q.2) ⟨by simp, fun x hx ↦ hall x (List.mem_cons_of_mem _ hx), hchain.2⟩
    have hlt := laminarLevel_lt_of_nested hp hq hchain.1.1 hchain.1.2
    simp only [List.length_cons] at hih ⊢; omega

/-- For any bracketed pair `(u, d)`, there exists a strictly nested chain of bracketed enclosures
starting at `(u, d)` whose length attains `laminarLevel P u d`. -/
theorem exists_isNestedEnclosureChain_length_eq_laminarLevel {n : ℕ} {P : MotzkinPath n}
    {u d : Fin n} (h : IsBracketPair P u d) :
    ∃ c : List (Fin n × Fin n),
      IsNestedEnclosureChain P u d c ∧ c.length = laminarLevel P u d := by
  suffices haux : ∀ m : ℕ, ∀ u d : Fin n, d.1 - u.1 ≤ m → IsBracketPair P u d →
      ∃ c : List (Fin n × Fin n),
        IsNestedEnclosureChain P u d c ∧ c.length = laminarLevel P u d from
    haux (d.1 - u.1) u d le_rfl h
  intro m; induction m with
  | zero => intro u d hdu hp; have := Fin.lt_def.mp (isBracketPair_lt hp); omega
  | succ m ih =>
    intro u d hdu hp
    let S := Finset.univ.filter fun p : Fin n × Fin n ↦ IsBracketPair P p.1 p.2 ∧ u < p.1 ∧ p.2 < d
    by_cases hS : S.Nonempty
    · obtain ⟨q, hqS, hqsup⟩ := Finset.exists_mem_eq_sup S hS fun p ↦ laminarLevel P p.1 p.2
      obtain ⟨hq_pair, huq, hqd⟩ := (Finset.mem_filter.mp hqS).2
      have := Fin.lt_def.mp (isBracketPair_lt hq_pair)
      have := Fin.lt_def.mp huq; have := Fin.lt_def.mp hqd
      obtain ⟨c', hc', hlen'⟩ := ih q.1 q.2 (by omega) hq_pair
      rcases c' with _ | ⟨r, rest⟩
      · simp [IsNestedEnclosureChain] at hc'
      · obtain ⟨hr_head, hr_all, hr_chain⟩ := hc'
        simp only [List.head?_cons, Option.some.injEq] at hr_head; subst hr_head
        refine ⟨(u, d) :: q :: rest, ⟨rfl, fun x hx ↦
          (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hp) (hr_all x),
          List.isChain_cons_cons.mpr ⟨⟨huq, hqd⟩, hr_chain⟩⟩, ?_⟩
        rw [laminarLevel_def P u d]; simp only [hp, ↓reduceIte, List.length_cons] at hlen' ⊢
        change rest.length + 1 + 1 = 1 + S.sup fun p ↦ laminarLevel P p.1 p.2
        rw [hqsup, ← hlen']; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨[(u, d)], ⟨rfl, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hp, by simp⟩, ?_⟩
      rw [laminarLevel_def P u d]; simp only [hp, ↓reduceIte, List.length_singleton]
      change 1 = 1 + S.sup fun p ↦ laminarLevel P p.1 p.2
      rw [hS, Finset.sup_empty, Nat.bot_eq_zero, add_zero]

end Papers.arxiv_2207_13041
