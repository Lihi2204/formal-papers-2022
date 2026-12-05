module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v1,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00610.CycleConcat

import Mathlib.Tactic

/-!
# 3-Tone, 4-Tone, and 5-Tone Coloring of Cycles (`Section 4`)

Exact $t$-tone chromatic numbers of all cycles $C_n$ ($n \ge 3$) for $t \in \{3, 4, 5\}$, proved
under standard Lean axioms via path-subgraph lower bounds, independent-set distance-2 and
distance-3 counting bounds for the exceptional cycles $C_{10}, C_{13}$ ($t = 3$) and $C_9$
($t = 5$), and $P_{2t}$-seam concatenation of explicit finite cycle-block families.

## Main declarations

- `Papers.arxiv_2212_00610.thm4_2_three_tone_cycles`: exact value of
  `(cycleGraph n).tToneChromaticNumber 3` for all `3 ≤ n`.
- `Papers.arxiv_2212_00610.thm4_3_four_tone_cycles`: exact value of
  `(cycleGraph n).tToneChromaticNumber 4` for all `3 ≤ n`.
- `Papers.arxiv_2212_00610.thm4_4_five_tone_cycles`: exact value of
  `(cycleGraph n).tToneChromaticNumber 5` for all `3 ≤ n`.

## Source correspondence

Corresponds to `main.tex` (Section 4):
- `\label{thm: 3-tone coloring cycles}`: `Papers.arxiv_2212_00610.thm4_2_three_tone_cycles`.
- `\label{thm: 4-tone coloring cycles}`: `Papers.arxiv_2212_00610.thm4_3_four_tone_cycles`.
- `\label{thm: 5-tone coloring cycles}`: `Papers.arxiv_2212_00610.thm4_4_five_tone_cycles`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Row-Family Concatenation and Independent-Set Shift Bounds -/

private theorem cycle_upper_of_rowFamily {t k n : ℕ} (ht : 1 ≤ t) (ht2 : 2 ≤ t)
    (L : List ℕ) (rows : ℕ → List (List ℕ))
    (hL_ge : L.all (fun ℓ ↦ decide (t ≤ ℓ)) = true)
    (hlen : L.all (fun ℓ ↦ (rows ℓ).length == ℓ) = true)
    (hrows : L.all (fun ℓ ↦ (rows ℓ).all (validRow t k)) = true)
    (hcyc : L.all (fun ℓ ↦ validCycleRows t k ℓ (rows ℓ)) = true)
    (hseam : L.all (fun ℓ₁ ↦ L.all (fun ℓ₂ ↦ validPathSeamRows t (rows ℓ₁) (rows ℓ₂))) = true)
    (step : ℕ) (hstep : step ∈ L) (b : List ℕ) (hb_ne : b ≠ []) (hb_mem : ∀ x ∈ b, x ∈ L)
    (hb_le : b.sum ≤ n) (hb_mod : (n - b.sum) % step = 0) :
    (cycleGraph n).tToneChromaticNumber t ≤ k := by
  let C : Finset ℕ := L.toFinset
  have hC_ge : ∀ ℓ ∈ C, t ≤ ℓ := by
    intro ℓ hℓ
    have hmem : ℓ ∈ L := List.mem_toFinset.mp hℓ
    simpa [List.all_eq_true] using List.all_eq_true.mp hL_ge ℓ hmem
  have hℓ_len : ∀ ℓ ∈ C, (rows ℓ).length = ℓ := by
    intro ℓ hℓ
    have hmem : ℓ ∈ L := List.mem_toFinset.mp hℓ
    simpa [beq_iff_eq] using List.all_eq_true.mp hlen ℓ hmem
  have hℓ_rows : ∀ ℓ ∈ C, (rows ℓ).all (validRow t k) = true := fun ℓ hℓ ↦
    List.all_eq_true.mp hrows ℓ (List.mem_toFinset.mp hℓ)
  have hℓ_cyc : ∀ ℓ ∈ C, validCycleRows t k ℓ (rows ℓ) = true := fun ℓ hℓ ↦
    List.all_eq_true.mp hcyc ℓ (List.mem_toFinset.mp hℓ)
  have hℓ_seam : ∀ ℓ₁ ∈ C, ∀ ℓ₂ ∈ C, validPathSeamRows t (rows ℓ₁) (rows ℓ₂) = true := by
    intro ℓ₁ h₁ ℓ₂ h₂
    have h1 := List.all_eq_true.mp hseam ℓ₁ (List.mem_toFinset.mp h₁)
    exact List.all_eq_true.mp h1 ℓ₂ (List.mem_toFinset.mp h₂)
  let φ : ∀ ℓ ∈ C, Fin ℓ → Finset (Fin k) := fun ℓ hℓ i ↦
    listColorRow k ((rows ℓ)[i.val]'(by rw [hℓ_len ℓ hℓ]; exact i.isLt))
  have hφ : ∀ (ℓ : ℕ) (hℓ : ℓ ∈ C), (cycleGraph ℓ).IsTToneColoring t (φ ℓ hℓ) := fun ℓ hℓ ↦
    isTToneColoring_of_validCycleRows (ht2.trans (hC_ge ℓ hℓ)) (rows ℓ) (hℓ_cyc ℓ hℓ)
  have hseam' : ∀ (ℓ₁ : ℕ) (h₁ : ℓ₁ ∈ C) (ℓ₂ : ℕ) (h₂ : ℓ₂ ∈ C),
      (pathGraph (2 * t)).IsTToneColoring t (fun i : Fin (2 * t) ↦
        if hi : i.val < t then
          φ ℓ₁ h₁ ⟨ℓ₁ - t + i.val, by have := hC_ge ℓ₁ h₁; omega⟩
        else φ ℓ₂ h₂ ⟨i.val - t, by have := hC_ge ℓ₂ h₂; omega⟩) :=
    fun ℓ₁ h₁ ℓ₂ h₂ ↦ isTToneColoring_seam_of_validPathSeamRows ht (hC_ge ℓ₁ h₁) (hC_ge ℓ₂ h₂)
      (rows ℓ₁) (rows ℓ₂) (hℓ_len ℓ₁ h₁) (hℓ_len ℓ₂ h₂) (hℓ_rows ℓ₁ h₁) (hℓ_rows ℓ₂ h₂)
      (hℓ_seam ℓ₁ h₁ ℓ₂ h₂)
  obtain ⟨m, ls, hm, hls, hsum⟩ := exists_nat_combo_of_base (C := C)
    (List.mem_toFinset.mpr hstep) b hb_ne (fun x hx ↦ List.mem_toFinset.mpr (hb_mem x hx))
    hb_le hb_mod
  have hcol := pathSeam_cycle_concat ht C hC_ge φ hφ hseam' ls hm hls
  rw [hsum] at hcol
  exact tToneChromaticNumber_le hcol

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).Adj (x + 1) x := by
  rw [cycleGraph_adj']
  left
  rw [add_sub_cancel_left, Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_two_eq_one_add_one {n : ℕ} [NeZero n] : (2 : Fin n) = 1 + 1 :=
  Fin.ext (by simp [Fin.val_add])

private lemma fin_three_eq_two_add_one {n : ℕ} [NeZero n] : (3 : Fin n) = 2 + 1 :=
  Fin.ext (by simp [Fin.val_add])

private lemma fin_three_eq_one_add_two {n : ℕ} [NeZero n] : (3 : Fin n) = 1 + 2 :=
  Fin.ext (by simp [Fin.val_add])

private lemma card_filter_add_card_filter_not_eq {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp),
    Finset.filter_union_filter_not_eq]

private lemma indep_cycleGraph_shift2_bound {n : ℕ} [NeZero n] (hn : 3 ≤ n) {s : Finset (Fin n)}
    (hs : ∀ u ∈ s, ∀ v ∈ s, ¬ (cycleGraph n).Adj u v) :
    3 * s.card ≤ n + (s.filter fun v ↦ v + 2 ∈ s).card := by
  let s₂ := s.filter fun v ↦ v + 2 ∉ s
  let A := s
  let B := s.image (· + 1)
  let C := s₂.image (· + 2)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxB with ⟨y, hy, rfl⟩
    exact hs (y + 1) hxA y hy (cycleGraph_adj_add_one hn y)
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rcases Finset.mem_image.mp hxC with ⟨y, hy, rfl⟩
    exact (Finset.mem_filter.mp hy).2 hxA
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_image.mp hxB with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨z, hz, hzy⟩
    have hz_mem : z ∈ s := (Finset.mem_filter.mp hz).1
    have hyz : y = z + 1 := by
      have : z + 1 + 1 = y + 1 := by simpa [fin_two_eq_one_add_one, add_assoc] using hzy
      exact (add_right_cancel this).symm
    subst hyz
    exact hs (z + 1) hy z hz_mem (cycleGraph_adj_add_one hn z)
  have hcardB : B.card = s.card := Finset.card_image_of_injective s (add_left_injective 1)
  have hcardC : C.card = s₂.card := Finset.card_image_of_injective s₂ (add_left_injective 2)
  have hs₂_add : (s.filter fun v ↦ v + 2 ∈ s).card + s₂.card = s.card :=
    card_filter_add_card_filter_not_eq s (fun v ↦ v + 2 ∈ s)
  have hunion : (A ∪ B ∪ C).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B ∪ C)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB, hcardB, hcardC] at hunion
  dsimp [A] at hunion
  omega

private lemma indep_cycleGraph_shift23_bound {n : ℕ} [NeZero n] (hn : 3 ≤ n) {s : Finset (Fin n)}
    (hs : ∀ u ∈ s, ∀ v ∈ s, ¬ (cycleGraph n).Adj u v) :
    4 * s.card ≤ n + 2 * (s.filter fun v ↦ v + 2 ∈ s).card +
      (s.filter fun v ↦ v + 3 ∈ s).card := by
  let s₂ := s.filter fun v ↦ v + 2 ∉ s
  let s₃ := s.filter fun v ↦ v + 2 ∉ s ∧ v + 3 ∉ s
  let A := s
  let B := s.image (· + 1)
  let C := s₂.image (· + 2)
  let D := s₃.image (· + 3)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxB with ⟨y, hy, rfl⟩
    exact hs (y + 1) hxA y hy (cycleGraph_adj_add_one hn y)
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rcases Finset.mem_image.mp hxC with ⟨y, hy, rfl⟩
    exact (Finset.mem_filter.mp hy).2 hxA
  have hAD : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro x hxA hxD
    rcases Finset.mem_image.mp hxD with ⟨y, hy, rfl⟩
    exact (Finset.mem_filter.mp hy).2.2 hxA
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_image.mp hxB with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨z, hz, hzy⟩
    have hz_mem : z ∈ s := (Finset.mem_filter.mp hz).1
    have hyz : y = z + 1 := by
      have : z + 1 + 1 = y + 1 := by simpa [fin_two_eq_one_add_one, add_assoc] using hzy
      exact (add_right_cancel this).symm
    subst hyz
    exact hs (z + 1) hy z hz_mem (cycleGraph_adj_add_one hn z)
  have hBD : Disjoint B D := by
    rw [Finset.disjoint_left]
    intro x hxB hxD
    rcases Finset.mem_image.mp hxB with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hxD with ⟨z, hz, hzy⟩
    have hyz : y = z + 2 := by
      have : z + 2 + 1 = y + 1 := by simpa [fin_three_eq_two_add_one, add_assoc] using hzy
      exact (add_right_cancel this).symm
    subst hyz
    exact (Finset.mem_filter.mp hz).2.1 hy
  have hCD : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro x hxC hxD
    rcases Finset.mem_image.mp hxC with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hxD with ⟨z, hz, hzy⟩
    have hy_mem : y ∈ s := (Finset.mem_filter.mp hy).1
    have hz_mem : z ∈ s := (Finset.mem_filter.mp hz).1
    have hyz : y = z + 1 := by
      have : z + 1 + 2 = y + 2 := by simpa [fin_three_eq_one_add_two, add_assoc] using hzy
      exact (add_right_cancel this).symm
    subst hyz
    exact hs (z + 1) hy_mem z hz_mem (cycleGraph_adj_add_one hn z)
  have hcardB : B.card = s.card := Finset.card_image_of_injective s (add_left_injective 1)
  have hcardC : C.card = s₂.card := Finset.card_image_of_injective s₂ (add_left_injective 2)
  have hcardD : D.card = s₃.card := Finset.card_image_of_injective s₃ (add_left_injective 3)
  have hs₂_add : (s.filter fun v ↦ v + 2 ∈ s).card + s₂.card = s.card :=
    card_filter_add_card_filter_not_eq s (fun v ↦ v + 2 ∈ s)
  have hs₃_cover : s ⊆ s₃ ∪ (s.filter fun v ↦ v + 2 ∈ s) ∪ (s.filter fun v ↦ v + 3 ∈ s) := by
    intro v hv
    by_cases h2 : v + 2 ∈ s
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h2⟩))
    · by_cases h3 : v + 3 ∈ s
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h3⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h2, h3⟩))
  have hs₃_le : s.card ≤ s₃.card + (s.filter fun v ↦ v + 2 ∈ s).card +
      (s.filter fun v ↦ v + 3 ∈ s).card := by
    calc
      s.card ≤ (s₃ ∪ (s.filter fun v ↦ v + 2 ∈ s) ∪ (s.filter fun v ↦ v + 3 ∈ s)).card :=
        Finset.card_le_card hs₃_cover
      _ ≤ (s₃ ∪ (s.filter fun v ↦ v + 2 ∈ s)).card + (s.filter fun v ↦ v + 3 ∈ s).card :=
        Finset.card_union_le _ _
      _ ≤ s₃.card + (s.filter fun v ↦ v + 2 ∈ s).card + (s.filter fun v ↦ v + 3 ∈ s).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hunion : ((A ∪ B) ∪ (C ∪ D)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ ((A ∪ B) ∪ (C ∪ D))
  have hdisj_AB_CD : Disjoint (A ∪ B) (C ∪ D) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hAC, hAD⟩,
       Finset.disjoint_union_right.mpr ⟨hBC, hBD⟩⟩
  rw [Finset.card_union_of_disjoint hdisj_AB_CD, Finset.card_union_of_disjoint hAB,
    Finset.card_union_of_disjoint hCD, hcardB, hcardC, hcardD] at hunion
  dsimp [A] at hunion
  omega

private lemma cycDist_add_shift {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (v : Fin n) :
    cycDist v (v + ⟨d, by omega⟩) = d := by
  have : NeZero n := ⟨by omega⟩
  rw [cycDist_def]
  have hright : (v + ⟨d, by omega⟩ - v).val = d := by
    rw [add_sub_cancel_left]
  have hleft : (v - (v + ⟨d, by omega⟩)).val = n - d := by
    have hsub : v - (v + ⟨d, by omega⟩) = -(⟨d, by omega⟩ : Fin n) := by abel
    rw [hsub, Fin.val_neg']
    dsimp only
    exact Nat.mod_eq_of_lt (by omega)
  rw [hleft, hright]
  omega

/-! ### 2. Theorem 4.2: 3-Tone Coloring of Cycles -/

private def c3Rows : ℕ → List (List ℕ)
  | 6 =>
      [ [0, 1, 2], [3, 4, 5], [0, 6, 7], [1, 2, 3], [0, 4, 5], [3, 6, 7] ]
  | 8 =>
      [ [0, 1, 2], [3, 4, 5], [0, 6, 7], [1, 2, 3],
        [4, 5, 7], [0, 1, 6], [2, 3, 4], [5, 6, 7] ]
  | 9 =>
      [ [0, 1, 2], [3, 4, 5], [0, 6, 7], [1, 2, 3], [4, 5, 7],
        [0, 6, 3], [1, 2, 7], [0, 4, 5], [3, 6, 7] ]
  | 11 =>
      [ [0, 1, 2], [3, 4, 5], [0, 6, 7], [1, 2, 3], [4, 5, 7], [0, 1, 6],
        [5, 2, 3], [4, 6, 7], [0, 1, 5], [2, 3, 4], [5, 6, 7] ]
  | _ => []

private def c3Blocks : List ℕ := [6, 8, 9, 11]

private lemma c3_ge : c3Blocks.all (fun ℓ ↦ decide (3 ≤ ℓ)) = true := by decide +kernel
private lemma c3_len : c3Blocks.all (fun ℓ ↦ (c3Rows ℓ).length == ℓ) = true := by decide +kernel
private lemma c3_rows : c3Blocks.all (fun ℓ ↦ (c3Rows ℓ).all (validRow 3 8)) = true := by
  decide +kernel
private lemma c3_cyc : c3Blocks.all (fun ℓ ↦ validCycleRows 3 8 ℓ (c3Rows ℓ)) = true := by
  decide +kernel
private lemma c3_seam :
    c3Blocks.all (fun ℓ₁ ↦ c3Blocks.all (fun ℓ₂ ↦ validPathSeamRows 3 (c3Rows ℓ₁) (c3Rows ℓ₂))) =
      true := by
  decide +kernel

private lemma tToneChromaticNumber_cycleGraph_three_le_eight {n : ℕ} (hn : 6 ≤ n)
    (h7 : n ≠ 7) (h10 : n ≠ 10) (h13 : n ≠ 13) :
    (cycleGraph n).tToneChromaticNumber 3 ≤ 8 := by
  have hmod : n % 6 < 6 := Nat.mod_lt n (by omega)
  interval_cases hr : n % 6
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c3Blocks c3Rows c3_ge c3_len c3_rows
      c3_cyc c3_seam 6 (by decide) [6] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c3Blocks c3Rows c3_ge c3_len c3_rows
      c3_cyc c3_seam 6 (by decide) [8, 11] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c3Blocks c3Rows c3_ge c3_len c3_rows
      c3_cyc c3_seam 6 (by decide) [8] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c3Blocks c3Rows c3_ge c3_len c3_rows
      c3_cyc c3_seam 6 (by decide) [9] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c3Blocks c3Rows c3_ge c3_len c3_rows
      c3_cyc c3_seam 6 (by decide) [8, 8] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c3Blocks c3Rows c3_ge c3_len c3_rows
      c3_cyc c3_seam 6 (by decide) [11] (by decide) (by decide) (by simp; omega) (by simp; omega)

private lemma nine_le_tToneChromaticNumber_cycleGraph_three_of_mod {s : ℕ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    9 ≤ (cycleGraph (3 * s + 1)).tToneChromaticNumber 3 := by
  set n := 3 * s + 1
  have hn4 : 4 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  rw [le_tToneChromaticNumber_iff]
  rintro l hl ⟨f, hcard, hdist⟩
  have hl8 : l ≤ 8 := by omega
  have hshift2 : ∑ c : Fin l, ((colorVertices f c).filter fun v ↦
      v + 2 ∈ colorVertices f c).card ≤ n := by
    rw [sum_card_colorVertices_shift f 2]
    calc
      ∑ v : Fin n, (f v ∩ f (v + 2)).card ≤ ∑ _v : Fin n, 1 := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have h2eq : (2 : Fin n) = ⟨2, by omega⟩ :=
          Fin.ext (by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega))
        have hne : v ≠ v + 2 := by
          intro h
          have h0 : (2 : Fin n) = 0 := by simpa using congrArg (· - v) h.symm
          have hval := congrArg Fin.val h0
          rw [h2eq] at hval
          simp at hval
        have hlt := hdist hne
        have hcyc2 : cycDist v (v + 2) = 2 := by
          rw [h2eq]
          exact cycDist_add_shift (by omega) (by omega) v
        rw [cycleGraph_edist (by omega) v (v + 2), hcyc2] at hlt
        have hnat : (f v ∩ f (v + 2)).card < 2 := by exact_mod_cast hlt
        omega
      _ = n := by simp
  have hper : ∀ c : Fin l,
      2 * ((colorVertices f c).card : ℤ) - 2 * (s : ℤ) ≤
        (((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card : ℤ) := by
    intro c
    have hbd := indep_cycleGraph_shift2_bound (by omega) (colorVertices_indep ⟨hcard, hdist⟩ c)
    by_cases hle : (colorVertices f c).card ≤ s
    · omega
    · omega
  have hsum_card : (∑ c : Fin l, ((colorVertices f c).card : ℤ)) = (n * 3 : ℕ) := by
    rw [← Nat.cast_sum, sum_card_colorVertices hcard]
  have hsum_ineq :
      2 * ((n * 3 : ℕ) : ℤ) - 2 * (s : ℤ) * (l : ℤ) ≤ (n : ℤ) := by
    calc
      2 * ((n * 3 : ℕ) : ℤ) - 2 * (s : ℤ) * (l : ℤ)
          = ∑ c : Fin l, (2 * ((colorVertices f c).card : ℤ) - 2 * (s : ℤ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_card]
        simp [mul_comm]
      _ ≤ ∑ c : Fin l, (((colorVertices f c).filter fun v ↦
            v + 2 ∈ colorVertices f c).card : ℤ) :=
        Finset.sum_le_sum fun c _ ↦ hper c
      _ = ((∑ c : Fin l, ((colorVertices f c).filter fun v ↦
            v + 2 ∈ colorVertices f c).card : ℕ) : ℤ) := by rw [Nat.cast_sum]
      _ ≤ (n : ℤ) := by exact_mod_cast hshift2
  have hmul_le : 2 * (s : ℤ) * (l : ℤ) ≤ 2 * (s : ℤ) * 8 := by nlinarith
  omega

private lemma tToneChromaticNumber_cycleGraph_ten_three :
    (cycleGraph 10).tToneChromaticNumber 3 = 9 := by
  refine le_antisymm ?_ (nine_le_tToneChromaticNumber_cycleGraph_three_of_mod (s := 3)
    (by omega) (by omega))
  let rows : List (List ℕ) :=
    [ [0, 1, 2], [3, 4, 5], [0, 6, 7], [2, 5, 8], [3, 4, 7],
      [1, 6, 8], [2, 5, 7], [1, 3, 4], [0, 5, 8], [4, 6, 7] ]
  have hval : validCycleRows 3 9 10 rows = true := by decide +kernel
  exact tToneChromaticNumber_le ⟨_, isTToneColoring_of_validCycleRows (by omega) rows hval⟩

private lemma tToneChromaticNumber_cycleGraph_thirteen_three :
    (cycleGraph 13).tToneChromaticNumber 3 = 9 := by
  refine le_antisymm ?_ (nine_le_tToneChromaticNumber_cycleGraph_three_of_mod (s := 4)
    (by omega) (by omega))
  let rows : List (List ℕ) :=
    [ [0, 1, 2], [3, 4, 5], [0, 6, 7], [2, 5, 8], [3, 4, 7],
      [1, 6, 8], [2, 5, 7], [3, 4, 8], [1, 6, 7], [2, 5, 8],
      [1, 3, 4], [0, 5, 7], [4, 6, 8] ]
  have hval : validCycleRows 3 9 13 rows = true := by decide +kernel
  exact tToneChromaticNumber_le ⟨_, isTToneColoring_of_validCycleRows (by omega) rows hval⟩

/-- Exact $3$-tone chromatic number of the cycle `cycleGraph n` for all `3 ≤ n`. -/
theorem thm4_2_three_tone_cycles {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).tToneChromaticNumber 3 =
      if n = 4 ∨ n = 5 then 10
      else if n = 3 ∨ n = 7 ∨ n = 10 ∨ n = 13 then 9
      else 8 := by
  by_cases h4 : n = 4
  · subst h4
    simpa using tToneChromaticNumber_cycleGraph_four_eq (t := 3) (by omega)
  by_cases h5 : n = 5
  · subst h5
    simpa using tToneChromaticNumber_cycleGraph_five_eq (t := 3) (by omega)
  by_cases h3 : n = 3
  · subst h3
    simpa using tToneChromaticNumber_cycleGraph_three_eq 3
  by_cases h7 : n = 7
  · subst h7
    simpa using tToneChromaticNumber_cycleGraph_seven_three
  by_cases h10 : n = 10
  · subst h10
    simpa using tToneChromaticNumber_cycleGraph_ten_three
  by_cases h13 : n = 13
  · subst h13
    simpa using tToneChromaticNumber_cycleGraph_thirteen_three
  have hcond : (if n = 4 ∨ n = 5 then 10
      else if n = 3 ∨ n = 7 ∨ n = 10 ∨ n = 13 then 9
      else 8) = 8 := by simp [h4, h5, h3, h7, h10, h13]
  rw [hcond]
  refine le_antisymm (tToneChromaticNumber_cycleGraph_three_le_eight (by omega) h7 h10 h13) ?_
  have hlb := le_tToneChromaticNumber_cycleGraph_of_path (t := 3) (m := 3) hn
  have hpb : pathBound 3 3 = 8 := by rw [pathBound_def]; decide
  omega

/-! ### 3. Theorem 4.3: 4-Tone Coloring of Cycles -/

private def c4Rows : ℕ → List (List ℕ)
  | 6 =>
      [ [0, 1, 2, 3], [4, 5, 6, 7], [0, 8, 9, 10],
        [1, 2, 4, 11], [3, 5, 6, 8], [7, 9, 10, 11] ]
  | 8 =>
      [ [0, 1, 2, 3], [4, 5, 6, 7], [0, 8, 9, 10], [1, 2, 4, 11],
        [3, 6, 7, 10], [0, 2, 5, 9], [1, 4, 7, 8], [6, 9, 10, 11] ]
  | 9 =>
      [ [0, 1, 2, 3], [4, 5, 6, 7], [0, 8, 9, 10], [1, 2, 4, 11], [3, 6, 7, 10],
        [2, 5, 8, 9], [0, 3, 4, 11], [1, 6, 7, 9], [5, 8, 10, 11] ]
  | 10 =>
      [ [0, 1, 2, 3], [4, 5, 6, 7], [0, 8, 9, 10], [1, 2, 4, 11], [3, 6, 7, 10],
        [5, 8, 9, 11], [0, 2, 4, 10], [1, 3, 7, 11], [2, 5, 6, 9], [4, 8, 10, 11] ]
  | 11 =>
      [ [0, 1, 2, 3], [4, 5, 6, 7], [0, 8, 9, 10], [1, 2, 4, 11], [0, 3, 5, 6],
        [4, 7, 8, 9], [1, 2, 6, 10], [3, 5, 7, 11], [0, 2, 4, 9], [1, 5, 6, 8],
        [7, 9, 10, 11] ]
  | 13 =>
      [ [0, 1, 2, 3], [4, 5, 6, 7], [0, 8, 9, 10], [1, 2, 4, 11], [3, 6, 7, 10],
        [5, 8, 9, 11], [0, 2, 4, 10], [1, 6, 7, 11], [3, 8, 9, 10], [2, 4, 5, 11],
        [0, 1, 7, 10], [3, 5, 6, 9], [4, 8, 10, 11] ]
  | _ => []

private def c4Blocks : List ℕ := [6, 8, 9, 10, 11, 13]

private lemma c4_ge : c4Blocks.all (fun ℓ ↦ decide (4 ≤ ℓ)) = true := by decide +kernel
private lemma c4_len : c4Blocks.all (fun ℓ ↦ (c4Rows ℓ).length == ℓ) = true := by decide +kernel
private lemma c4_rows : c4Blocks.all (fun ℓ ↦ (c4Rows ℓ).all (validRow 4 12)) = true := by
  decide +kernel
private lemma c4_cyc : c4Blocks.all (fun ℓ ↦ validCycleRows 4 12 ℓ (c4Rows ℓ)) = true := by
  decide +kernel
private lemma c4_seam :
    c4Blocks.all (fun ℓ₁ ↦ c4Blocks.all (fun ℓ₂ ↦ validPathSeamRows 4 (c4Rows ℓ₁) (c4Rows ℓ₂))) =
      true := by
  decide +kernel

private lemma tToneChromaticNumber_cycleGraph_four_le_twelve {n : ℕ} (hn : 6 ≤ n) (h7 : n ≠ 7) :
    (cycleGraph n).tToneChromaticNumber 4 ≤ 12 := by
  have hmod : n % 6 < 6 := Nat.mod_lt n (by omega)
  interval_cases hr : n % 6
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c4Blocks c4Rows c4_ge c4_len c4_rows
      c4_cyc c4_seam 6 (by decide) [6] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c4Blocks c4Rows c4_ge c4_len c4_rows
      c4_cyc c4_seam 6 (by decide) [13] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c4Blocks c4Rows c4_ge c4_len c4_rows
      c4_cyc c4_seam 6 (by decide) [8] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c4Blocks c4Rows c4_ge c4_len c4_rows
      c4_cyc c4_seam 6 (by decide) [9] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c4Blocks c4Rows c4_ge c4_len c4_rows
      c4_cyc c4_seam 6 (by decide) [10] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c4Blocks c4Rows c4_ge c4_len c4_rows
      c4_cyc c4_seam 6 (by decide) [11] (by decide) (by decide) (by simp; omega) (by simp; omega)

/-- Exact $4$-tone chromatic number of the cycle `cycleGraph n` for all `3 ≤ n`. -/
theorem thm4_3_four_tone_cycles {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).tToneChromaticNumber 4 =
      if n = 5 then 15
      else if n = 4 then 14
      else if n = 7 then 13
      else 12 := by
  by_cases h5 : n = 5
  · subst h5
    simpa using tToneChromaticNumber_cycleGraph_five_eq (t := 4) (by omega)
  by_cases h4 : n = 4
  · subst h4
    simpa using tToneChromaticNumber_cycleGraph_four_eq (t := 4) (by omega)
  by_cases h7 : n = 7
  · subst h7
    simpa using tToneChromaticNumber_cycleGraph_seven_four
  by_cases h3 : n = 3
  · subst h3
    simpa using tToneChromaticNumber_cycleGraph_three_eq 4
  have hcond : (if n = 5 then 15 else if n = 4 then 14 else if n = 7 then 13 else 12) = 12 := by
    simp [h5, h4, h7]
  rw [hcond]
  refine le_antisymm (tToneChromaticNumber_cycleGraph_four_le_twelve (by omega) h7) ?_
  have hlb := le_tToneChromaticNumber_cycleGraph_of_path (t := 4) (m := 4) (n := n) (by omega)
  have hpb : pathBound 4 4 = 12 := by rw [pathBound_def]; decide
  omega

/-! ### 4. Theorem 4.4: 5-Tone Coloring of Cycles -/

private def c5Rows : ℕ → List (List ℕ)
  | 8 =>
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [3, 4, 8, 9, 13], [0, 2, 6, 7, 12], [1, 5, 9, 10, 11], [8, 12, 13, 14, 15] ]
  | 10 =>
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [3, 4, 8, 9, 13], [6, 7, 11, 12, 15], [0, 4, 5, 10, 14], [1, 2, 8, 9, 15],
        [3, 6, 7, 10, 13], [5, 11, 12, 14, 15] ]
  | 11 =>
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [6, 7, 3, 4, 10], [0, 5, 8, 9, 13], [6, 11, 12, 14, 15], [1, 2, 4, 7, 13],
        [0, 3, 6, 9, 10], [5, 1, 8, 11, 12], [7, 10, 13, 14, 15] ]
  | 12 =>
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [0, 6, 7, 3, 4], [5, 10, 11, 8, 9], [0, 1, 2, 12, 13], [5, 6, 7, 14, 15],
        [0, 10, 11, 3, 4], [5, 1, 2, 8, 9], [0, 6, 7, 12, 13], [5, 10, 11, 14, 15] ]
  | 13 =>
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [3, 4, 8, 9, 12], [0, 6, 7, 10, 14], [1, 5, 9, 11, 13], [2, 3, 6, 12, 15],
        [4, 8, 9, 10, 14], [0, 1, 7, 11, 15], [3, 4, 5, 6, 13], [2, 7, 9, 10, 12],
        [8, 11, 13, 14, 15] ]
  | 14 =>
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [3, 4, 8, 9, 12], [0, 6, 7, 10, 14], [1, 5, 9, 11, 13], [2, 3, 6, 12, 15],
        [4, 8, 9, 10, 14], [0, 1, 7, 11, 15], [2, 4, 5, 12, 13], [0, 3, 6, 9, 14],
        [1, 7, 8, 10, 13], [5, 11, 12, 14, 15] ]
  | 15 =>
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [3, 4, 8, 9, 13], [6, 7, 11, 12, 15], [0, 5, 10, 13, 14], [1, 2, 8, 9, 15],
        [3, 4, 11, 12, 14], [6, 7, 10, 13, 15], [0, 5, 8, 9, 14], [1, 2, 11, 12, 15],
        [3, 4, 7, 9, 13], [0, 6, 8, 10, 12], [5, 11, 13, 14, 15] ]
  | 17 =>
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [3, 4, 8, 9, 12], [0, 6, 7, 10, 14], [1, 5, 9, 11, 13], [2, 3, 6, 12, 15],
        [4, 8, 9, 10, 14], [0, 1, 7, 11, 15], [2, 4, 5, 12, 13], [0, 3, 6, 9, 14],
        [2, 7, 8, 10, 15], [1, 4, 11, 13, 14], [0, 2, 5, 9, 12], [3, 6, 8, 10, 13],
        [7, 11, 12, 14, 15] ]
  | _ => []

private def c5Blocks : List ℕ := [8, 10, 11, 12, 13, 14, 15, 17]

private lemma c5_ge : c5Blocks.all (fun ℓ ↦ decide (5 ≤ ℓ)) = true := by decide +kernel
private lemma c5_len : c5Blocks.all (fun ℓ ↦ (c5Rows ℓ).length == ℓ) = true := by decide +kernel
private lemma c5_rows : c5Blocks.all (fun ℓ ↦ (c5Rows ℓ).all (validRow 5 16)) = true := by
  decide +kernel
private lemma c5_cyc : c5Blocks.all (fun ℓ ↦ validCycleRows 5 16 ℓ (c5Rows ℓ)) = true := by
  decide +kernel
private lemma c5_seam :
    c5Blocks.all (fun ℓ₁ ↦ c5Blocks.all (fun ℓ₂ ↦ validPathSeamRows 5 (c5Rows ℓ₁) (c5Rows ℓ₂))) =
      true := by
  decide +kernel

private lemma tToneChromaticNumber_cycleGraph_five_le_sixteen {n : ℕ} (hn : 8 ≤ n) (h9 : n ≠ 9) :
    (cycleGraph n).tToneChromaticNumber 5 ≤ 16 := by
  have hmod : n % 8 < 8 := Nat.mod_lt n (by omega)
  interval_cases hr : n % 8
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c5Blocks c5Rows c5_ge c5_len c5_rows
      c5_cyc c5_seam 8 (by decide) [8] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c5Blocks c5Rows c5_ge c5_len c5_rows
      c5_cyc c5_seam 8 (by decide) [17] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c5Blocks c5Rows c5_ge c5_len c5_rows
      c5_cyc c5_seam 8 (by decide) [10] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c5Blocks c5Rows c5_ge c5_len c5_rows
      c5_cyc c5_seam 8 (by decide) [11] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c5Blocks c5Rows c5_ge c5_len c5_rows
      c5_cyc c5_seam 8 (by decide) [12] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c5Blocks c5Rows c5_ge c5_len c5_rows
      c5_cyc c5_seam 8 (by decide) [13] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c5Blocks c5Rows c5_ge c5_len c5_rows
      c5_cyc c5_seam 8 (by decide) [14] (by decide) (by decide) (by simp; omega) (by simp; omega)
  · exact cycle_upper_of_rowFamily (by omega) (by omega) c5Blocks c5Rows c5_ge c5_len c5_rows
      c5_cyc c5_seam 8 (by decide) [15] (by decide) (by decide) (by simp; omega) (by simp; omega)

private lemma tToneChromaticNumber_cycleGraph_nine_five :
    (cycleGraph 9).tToneChromaticNumber 5 = 17 := by
  rw [tToneChromaticNumber_eq_iff]
  constructor
  · let rows : List (List ℕ) :=
      [ [0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [0, 10, 11, 12, 13], [5, 1, 2, 14, 15],
        [3, 4, 6, 8, 11], [0, 7, 9, 10, 14], [1, 3, 5, 12, 13], [2, 6, 7, 11, 15],
        [8, 10, 12, 14, 16] ]
    have hval : validCycleRows 5 17 9 rows = true := by decide +kernel
    exact ⟨_, isTToneColoring_of_validCycleRows (by omega) rows hval⟩
  · rintro l hl ⟨f, hcard, hdist⟩
    have hshift2 : ∑ c : Fin l, ((colorVertices f c).filter fun v ↦
        v + 2 ∈ colorVertices f c).card ≤ 9 := by
      rw [sum_card_colorVertices_shift f 2]
      calc
        ∑ v : Fin 9, (f v ∩ f (v + 2)).card ≤ ∑ _v : Fin 9, 1 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hne : v ≠ v + 2 := by fin_cases v <;> decide
          have hlt := hdist hne
          rw [cycleGraph_edist (by omega) v (v + 2)] at hlt
          have h2 : cycDist v (v + 2) = 2 := by fin_cases v <;> decide
          rw [h2] at hlt
          have hnat : (f v ∩ f (v + 2)).card < 2 := by exact_mod_cast hlt
          omega
        _ = 9 := by simp
    have hshift3 : ∑ c : Fin l, ((colorVertices f c).filter fun v ↦
        v + 3 ∈ colorVertices f c).card ≤ 18 := by
      rw [sum_card_colorVertices_shift f 3]
      calc
        ∑ v : Fin 9, (f v ∩ f (v + 3)).card ≤ ∑ _v : Fin 9, 2 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hne : v ≠ v + 3 := by fin_cases v <;> decide
          have hlt := hdist hne
          rw [cycleGraph_edist (by omega) v (v + 3)] at hlt
          have h3 : cycDist v (v + 3) = 3 := by fin_cases v <;> decide
          rw [h3] at hlt
          have hnat : (f v ∩ f (v + 3)).card < 3 := by exact_mod_cast hlt
          omega
        _ = 18 := by simp
    have hper : ∀ c : Fin l, 3 * (colorVertices f c).card ≤
        6 + 2 * ((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card +
          ((colorVertices f c).filter fun v ↦ v + 3 ∈ colorVertices f c).card := by
      intro c
      have hbd := indep_cycleGraph_shift23_bound (by omega) (colorVertices_indep ⟨hcard, hdist⟩ c)
      omega
    have hsum : 3 * (9 * 5) ≤ 6 * l + 2 * 9 + 18 := by
      calc
        3 * (9 * 5) = 3 * ∑ c : Fin l, (colorVertices f c).card := by
          rw [sum_card_colorVertices hcard]
        _ = ∑ c : Fin l, 3 * (colorVertices f c).card := by rw [Finset.mul_sum]
        _ ≤ ∑ c : Fin l,
            (6 + 2 * ((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card +
              ((colorVertices f c).filter fun v ↦ v + 3 ∈ colorVertices f c).card) :=
          Finset.sum_le_sum fun c _ ↦ hper c
        _ = 6 * l + 2 * ∑ c : Fin l,
              ((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card +
            ∑ c : Fin l,
              ((colorVertices f c).filter fun v ↦ v + 3 ∈ colorVertices f c).card := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, ← Finset.mul_sum, mul_comm 6 l]
        _ ≤ 6 * l + 2 * 9 + 18 := by omega
    omega

/-- Exact $5$-tone chromatic number of the cycle `cycleGraph n` for all `3 ≤ n`. -/
theorem thm4_4_five_tone_cycles {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).tToneChromaticNumber 5 =
      if n = 5 then 20
      else if n = 4 ∨ n = 6 then 18
      else if n = 7 ∨ n = 9 then 17
      else if n = 3 then 15
      else 16 := by
  by_cases h5 : n = 5
  · subst h5
    simpa using tToneChromaticNumber_cycleGraph_five_eq (t := 5) (by omega)
  by_cases h4 : n = 4
  · subst h4
    simpa using tToneChromaticNumber_cycleGraph_four_eq (t := 5) (by omega)
  by_cases h6 : n = 6
  · subst h6
    simpa using tToneChromaticNumber_cycleGraph_six_five
  by_cases h7 : n = 7
  · subst h7
    simpa using tToneChromaticNumber_cycleGraph_seven_five
  by_cases h9 : n = 9
  · subst h9
    simpa using tToneChromaticNumber_cycleGraph_nine_five
  by_cases h3 : n = 3
  · subst h3
    simpa using tToneChromaticNumber_cycleGraph_three_eq 5
  have hcond : (if n = 5 then 20
      else if n = 4 ∨ n = 6 then 18
      else if n = 7 ∨ n = 9 then 17
      else if n = 3 then 15
      else 16) = 16 := by simp [h5, h4, h6, h7, h9, h3]
  rw [hcond]
  refine le_antisymm (tToneChromaticNumber_cycleGraph_five_le_sixteen (by omega) h9) ?_
  have hlb := le_tToneChromaticNumber_cycleGraph_of_path (t := 5) (m := 4) (n := n) (by omega)
  have hpb : pathBound 5 4 = 16 := by rw [pathBound_def]; decide
  omega

end Papers.arxiv_2212_00610
