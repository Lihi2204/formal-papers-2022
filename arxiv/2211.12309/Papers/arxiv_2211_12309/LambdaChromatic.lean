module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay, "Some
   invariants related to threshold and chain graphs", arXiv:2211.12309,
   https://arxiv.org/abs/2211.12309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SimpleGraph.DistanceLabeling
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2211_12309.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# $\lambda$-Chromatic Numbers of Threshold and Chain Graphs for `arxiv-2211.12309`

Formalization of Section 4 (`main.tex:456-594`) of Rameez Raja & Samir Ahmad Wagay,
*Some invariants related to threshold and chain graphs* (`arXiv:2211.12309`, 2022-11-22),
working under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Diameter-$\le 2$ extension lemma (`Lem \ref{ln}`, `main.tex:464-479`)**:
  `Papers.arxiv_2211_12309.card_holes_optimal_l21` and
  `Papers.arxiv_2211_12309.lambdaNumber_join_bot_top`.
* **Threshold $\lambda$-number (`Thm@482`, `main.tex:482-493`, Case 1 erratum + repair)**:
  `Papers.arxiv_2211_12309.lambdaThreshPaperHole`,
  `Papers.arxiv_2211_12309.lambdaThreshPaperFormula`,
  `Papers.arxiv_2211_12309.thm_482_literal_counterexample`, and
  `Papers.arxiv_2211_12309.lambdaNumber_creationThresholdGraph_blockBinaryString`.
* **Chain-graph $\lambda$-number (`Algorithm-(b)`, `main.tex:500-526`)**:
  `Papers.arxiv_2211_12309.lambdaNumber_doubleNestedGraph`.
* **Extremal bounds (`Thm \ref{25}`, `main.tex:529-531`, Case 2 disproof + sound clauses)**:
  `Papers.arxiv_2211_12309.thm_25_lower_bound`,
  `Papers.arxiv_2211_12309.thm_25_attains_min`,
  `Papers.arxiv_2211_12309.thm_25_attains_max`,
  `Papers.arxiv_2211_12309.thm_25_truncated_upper_bound`,
  `Papers.arxiv_2211_12309.thm_25_literal_upper_bound_refuted`, and
  `Papers.arxiv_2211_12309.thm_25_nonvacuity`.
* **Worked 7-block example (`Exm@565`, `main.tex:565-594`)**:
  `Papers.arxiv_2211_12309.exm_565_lambdaNumber`.

## Formalization Notes

* `Thm@482` (`main.tex:484`, Case 1): the paper's non-cumulative hole definition
  $h_i = t_i + \max(t_{i-1} - s_i, 0)$ omits surplus holes propagated from earlier blocks, giving
  `11` instead of `10` on `01^2 01 01 0^2 1`; repaired via `lambdaThreshFormula`.
* `Thm \ref{25}` (`main.tex:530`, Case 2): the literal upper bound with signed terms
  $\sum_{i=1}^{l-1}(n_{i+1} - m_{l+1-i})$ fails whenever negative steps occur (`4 > 3` on `l = 2`,
  `8 > 7` on `l = 4`); refuted by `thm_25_literal_upper_bound_refuted` and repaired via truncated
  subtraction in `thm_25_truncated_upper_bound`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_12309

open SimpleGraph

/-! ### 1. Diameter-$\le 2$ Join Extension (`Lem \ref{ln}`) -/

section JoinBotTop

/-- Every $L(2, 1)$-labeling `f : V → {0, ..., s}` of a finite graph `G` with `G.ediam ≤ 2` is
injective and leaves exactly `s + 1 - Fintype.card V` unused labels in `{0, ..., s}`. -/
theorem card_holes_optimal_l21 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdiam : G.ediam ≤ 2) {f : V → ℕ} (hf : G.IsL21Labeling f)
    {s : ℕ} (hs : ∀ v : V, f v ≤ s) :
    Function.Injective f ∧
      (Finset.Icc 0 s \ Finset.univ.image f).card = s + 1 - Fintype.card V := by
  have hinj : Function.Injective f := fun u v heq ↦ by
    by_contra hne
    exact hf.ne_of_edist_le_two hne ((G.edist_le_ediam).trans hdiam) heq
  refine ⟨hinj, ?_⟩
  have hsub : Finset.univ.image f ⊆ Finset.Icc 0 s := fun y hy ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs v⟩
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  simp

private lemma two_mul_pred_le_of_separated {S : Finset ℕ} (hS : S.Nonempty)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + 2 ≤ y) {lo hi : ℕ}
    (hlo : ∀ x ∈ S, lo ≤ x) (hhi : ∀ x ∈ S, x ≤ hi) :
    lo + 2 * (S.card - 1) ≤ hi := by
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have he_mem (i : Fin S.card) : e i ∈ S := S.orderEmbOfFin_mem rfl i
  have hbound : ∀ i : ℕ, (hiLt : i < S.card) → lo + 2 * i ≤ e ⟨i, hiLt⟩ := by
    intro i
    induction i with
    | zero => intro hi0; exact hlo _ (he_mem ⟨0, hi0⟩)
    | succ j ih =>
      intro hj1
      have hj : j < S.card := Nat.lt_of_succ_lt hj1
      have h1 := ih hj
      have hlt : e ⟨j, hj⟩ < e ⟨j + 1, hj1⟩ := e.strictMono (Fin.lt_def.mpr (by simp))
      have h2 := hsep _ (he_mem ⟨j, hj⟩) _ (he_mem ⟨j + 1, hj1⟩) hlt
      omega
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hlast := hbound (S.card - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
  have hlast_hi := hhi _ (he_mem ⟨S.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩)
  omega

private lemma lambdaNumber_join_bot_top_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdiam : G.ediam ≤ 2) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((G ⊕g (⊥ : SimpleGraph (Fin m))).completeJoin (⊤ : SimpleGraph (Fin n))).lambdaNumber ≤
      G.lambdaNumber + (m - (G.lambdaNumber + 1 - Fintype.card V)) + 2 * n := by
  classical
  set s := G.lambdaNumber
  set k := s + 1 - Fintype.card V
  obtain ⟨f, hf, hfs⟩ := hasL21Span_iff_exists.mp G.lambdaNumber_spec
  obtain ⟨hfinj, hholes_card⟩ := card_holes_optimal_l21 hdiam hf hfs
  let H : Finset ℕ := Finset.Icc 0 s \ Finset.univ.image f
  have hH_card : H.card = k := hholes_card
  let hole : Fin k ↪o ℕ := H.orderEmbOfFin hH_card
  have hhole_mem (i : Fin k) : hole i ∈ H := H.orderEmbOfFin_mem hH_card i
  have hhole_le (i : Fin k) : hole i ≤ s :=
    (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hhole_mem i)).1).2
  have hhole_not_mem (i : Fin k) (v : V) : f v ≠ hole i := fun heq ↦
    (Finset.mem_sdiff.mp (hhole_mem i)).2 (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, heq⟩)
  let g : (V ⊕ Fin m) ⊕ Fin n → ℕ
    | .inl (.inl v) => f v + 2 * n
    | .inl (.inr i) => if hi : i.1 < k then hole ⟨i.1, hi⟩ + 2 * n else s + 2 * n + (i.1 - k + 1)
    | .inr j => 2 * j.1
  have hginl_ge (x : V ⊕ Fin m) : 2 * n ≤ g (.inl x) := by
    rcases x with v | i
    · dsimp [g]; omega
    · dsimp [g]; split_ifs <;> omega
  have hginr_le (j : Fin n) : g (.inr j) ≤ 2 * n - 2 := by
    have hj := j.isLt; dsimp [g]; omega
  have hginj : Function.Injective g := by
    intro x y heq
    rcases x with (v₁ | i₁) | j₁ <;> rcases y with (v₂ | i₂) | j₂
    · exact congrArg (Sum.inl ∘ Sum.inl) (hfinj (by dsimp [g] at heq; omega))
    · dsimp [g] at heq
      split_ifs at heq with hi₂
      · exact absurd (by omega : f v₁ = hole ⟨i₂.1, hi₂⟩) (hhole_not_mem _ _)
      · have := hfs v₁; omega
    · have := hginl_ge (.inl v₁); have := hginr_le j₂; omega
    · dsimp [g] at heq
      split_ifs at heq with hi₁
      · exact absurd (by omega : f v₂ = hole ⟨i₁.1, hi₁⟩) (hhole_not_mem _ _)
      · have := hfs v₂; omega
    · dsimp [g] at heq
      by_cases hi₁ : i₁.1 < k <;> by_cases hi₂ : i₂.1 < k
      · simp only [hi₁, hi₂, ↓reduceDIte] at heq
        have hfin : (⟨i₁.1, hi₁⟩ : Fin k) = ⟨i₂.1, hi₂⟩ := hole.injective (by omega)
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (congrArg (Fin.val : Fin k → ℕ) hfin))
      · simp only [hi₁, hi₂, ↓reduceDIte] at heq
        have := hhole_le ⟨i₁.1, hi₁⟩; omega
      · simp only [hi₁, hi₂, ↓reduceDIte] at heq
        have := hhole_le ⟨i₂.1, hi₂⟩; omega
      · simp only [hi₁, hi₂, ↓reduceDIte] at heq
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
    · have := hginl_ge (.inr i₁); have := hginr_le j₂; omega
    · have := hginl_ge (.inl v₂); have := hginr_le j₁; omega
    · have := hginl_ge (.inr i₂); have := hginr_le j₁; omega
    · dsimp [g] at heq; exact congrArg Sum.inr (Fin.ext (by omega))
  refine lambdaNumber_le_of_isL21Labeling (IsL21Labeling.of_injective hginj ?_) ?_
  · intro x y hadj
    rcases x with (v₁ | i₁) | j₁ <;> rcases y with (v₂ | i₂) | j₂
    · rw [completeJoin_adj_inl, sum_adj_inl] at hadj
      have h2 := hf.adj hadj
      dsimp [g]; omega
    · rw [completeJoin_adj_inl] at hadj; exact absurd hadj (not_adj_sum_inl_inr _ _)
    · have h1 := hginl_ge (.inl v₁); have h2 := hginr_le j₂; omega
    · rw [completeJoin_adj_inl] at hadj; exact absurd hadj.symm (not_adj_sum_inl_inr _ _)
    · rw [completeJoin_adj_inl, sum_adj_inr] at hadj; exact False.elim hadj
    · have h1 := hginl_ge (.inr i₁); have h2 := hginr_le j₂; omega
    · have h1 := hginl_ge (.inl v₂); have h2 := hginr_le j₁; omega
    · have h1 := hginl_ge (.inr i₂); have h2 := hginr_le j₁; omega
    · rw [completeJoin_adj_inr, top_adj] at hadj
      have hne := Fin.val_ne_of_ne hadj
      dsimp [g]; omega
  · intro x
    rcases x with (v | i) | j
    · have := hfs v; dsimp [g]; omega
    · dsimp [g]; split_ifs with hi
      · have := hhole_le ⟨i.1, hi⟩; omega
      · have := i.isLt; omega
    · have := hginr_le j; omega

private lemma le_lambdaNumber_join_bot_top {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hdiam : G.ediam ≤ 2) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    G.lambdaNumber + (m - (G.lambdaNumber + 1 - Fintype.card V)) + 2 * n ≤
      ((G ⊕g (⊥ : SimpleGraph (Fin m))).completeJoin (⊤ : SimpleGraph (Fin n))).lambdaNumber := by
  classical
  set G' := (G ⊕g (⊥ : SimpleGraph (Fin m))).completeJoin (⊤ : SimpleGraph (Fin n))
  set s := G.lambdaNumber
  set k := s + 1 - Fintype.card V
  have hcard_le : Fintype.card V ≤ s + 1 := by
    obtain ⟨f, hf, hfs⟩ := hasL21Span_iff_exists.mp G.lambdaNumber_spec
    have hfinj := (card_holes_optimal_l21 hdiam hf hfs).1
    have := Fintype.card_le_of_injective
      (fun v ↦ (⟨f v, Nat.lt_succ_of_le (hfs v)⟩ : Fin (s + 1)))
      (fun u v huv ↦ hfinj (congrArg (Fin.val : Fin (s + 1) → ℕ) huv))
    simpa using this
  refine le_lambdaNumber_iff.mpr fun L hspan ↦ ?_
  obtain ⟨g, hg, hgL⟩ := hasL21Span_iff_exists.mp hspan
  have hginj : Function.Injective g := fun x y heq ↦ by
    by_contra hne
    have hed : G'.edist x y ≤ 2 := by
      let y₀ : Fin n := ⟨0, hn⟩
      rcases x with x' | j₁ <;> rcases y with y' | j₂
      · exact G'.edist_triangle.trans <| by
          rw [edist_eq_one_iff_adj.mpr (completeJoin_adj_inl_inr _ _ x' y₀),
            edist_eq_one_iff_adj.mpr (completeJoin_adj_inr_inl _ _ y₀ y')]
          norm_num
      · exact (edist_eq_one_iff_adj.mpr (completeJoin_adj_inl_inr _ _ x' j₂)).le.trans (by decide)
      · exact (edist_eq_one_iff_adj.mpr (completeJoin_adj_inr_inl _ _ j₁ y')).le.trans (by decide)
      · exact (edist_eq_one_iff_adj.mpr ((completeJoin_adj_inr _ _ j₁ j₂).mpr
          ((top_adj j₁ j₂).mpr fun h ↦ hne (congrArg Sum.inr h)))).le.trans (by decide)
    exact hg.ne_of_edist_le_two hne hed heq
  have hinr_sep : ∀ y₁ y₂ : Fin n, y₁ ≠ y₂ → 2 ≤ ((g (.inr y₁) : ℤ) - g (.inr y₂)).natAbs :=
    fun y₁ y₂ hne ↦ hg.adj ((completeJoin_adj_inr _ _ y₁ y₂).mpr ((top_adj y₁ y₂).mpr hne))
  have hcross_sep : ∀ (x : V ⊕ Fin m) (y : Fin n),
      2 ≤ ((g (.inl x) : ℤ) - g (.inr y)).natAbs :=
    fun x y ↦ hg.adj (completeJoin_adj_inl_inr _ _ x y)
  let below (c : ℕ) : Finset (Fin n) := Finset.univ.filter fun y ↦ g (.inr y) < c
  let above (c : ℕ) : Finset (Fin n) := Finset.univ.filter fun y ↦ c < g (.inr y)
  let mid (a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun y ↦ a < g (.inr y) ∧ g (.inr y) < b
  let φ (c : ℕ) : ℕ := c - 2 * (below c).card
  have himg_sep {S : Finset (Fin n)} :
      ∀ a ∈ S.image (fun y ↦ g (.inr y)), ∀ b ∈ S.image (fun y ↦ g (.inr y)),
        a < b → a + 2 ≤ b := by
    rintro a ha b hb hab
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hb
    have hne : y₁ ≠ y₂ := fun h ↦ by subst h; omega
    have h2 := hinr_sep y₁ y₂ hne
    omega
  have hbelow_le (x : V ⊕ Fin m) : 2 * (below (g (.inl x))).card ≤ g (.inl x) := by
    let S := (below (g (.inl x))).image (fun y ↦ g (.inr y))
    have hScard : S.card = (below (g (.inl x))).card :=
      Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ by
        rcases hginj h with ⟨⟩; rfl)
    rw [← hScard]
    rcases S.eq_empty_or_nonempty with hE | hNE
    · simp [hE]
    · have hsep := himg_sep (S := below (g (.inl x)))
      have hhi : ∀ c ∈ S, c ≤ g (.inl x) - 2 := fun c hc ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        have hlt := (Finset.mem_filter.mp hy).2
        have h2 := hcross_sep x y
        omega
      have hle := two_mul_pred_le_of_separated hNE hsep (fun _ _ ↦ Nat.zero_le _) hhi
      have hge2 : 2 ≤ g (.inl x) := by
        obtain ⟨c, hc⟩ := hNE
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        have hlt := (Finset.mem_filter.mp hy).2
        have h2 := hcross_sep x y
        omega
      omega
  have habove_le (x : V ⊕ Fin m) : g (.inl x) + 2 * (above (g (.inl x))).card ≤ L := by
    let S := (above (g (.inl x))).image (fun y ↦ g (.inr y))
    have hScard : S.card = (above (g (.inl x))).card :=
      Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ by
        rcases hginj h with ⟨⟩; rfl)
    rw [← hScard]
    rcases S.eq_empty_or_nonempty with hE | hNE
    · simp [hE, hgL (.inl x)]
    · have hsep := himg_sep (S := above (g (.inl x)))
      have hlo : ∀ c ∈ S, g (.inl x) + 2 ≤ c := fun c hc ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        have hlt := (Finset.mem_filter.mp hy).2
        have h2 := hcross_sep x y
        omega
      have hhi : ∀ c ∈ S, c ≤ L := fun c hc ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
        exact hgL (.inr y)
      have hle := two_mul_pred_le_of_separated hNE hsep hlo hhi
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr hNE
      omega
  have hpart (x : V ⊕ Fin m) :
      (below (g (.inl x))).card + (above (g (.inl x))).card = n := by
    have hdisj : Disjoint (below (g (.inl x))) (above (g (.inl x))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have huniv : below (g (.inl x)) ∪ above (g (.inl x)) = Finset.univ := by
      ext y
      simp only [below, above, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hne : g (.inl x) ≠ g (.inr y) := fun h ↦ absurd (hginj h) (by simp)
      omega
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
  have htwo_n_le : 2 * n ≤ L := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 := hbelow_le (.inl v₀)
    have h2 := habove_le (.inl v₀)
    have h3 := hpart (.inl v₀)
    omega
  have hphi_le (x : V ⊕ Fin m) : φ (g (.inl x)) ≤ L - 2 * n := by
    have h1 := hbelow_le x
    have h2 := habove_le x
    have h3 := hpart x
    dsimp only [φ]
    omega
  have hphi_lt {x₁ x₂ : V ⊕ Fin m} (hlt : g (.inl x₁) < g (.inl x₂)) :
      φ (g (.inl x₁)) < φ (g (.inl x₂)) ∧
        (g (.inl x₁) + 2 ≤ g (.inl x₂) → φ (g (.inl x₁)) + 2 ≤ φ (g (.inl x₂))) := by
    set a := g (.inl x₁)
    set b := g (.inl x₂)
    have hdisj : Disjoint (below a) (mid a b) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have huniv : below b = below a ∪ mid a b := by
      ext y
      simp only [below, mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : a ≠ g (.inr y) := fun h ↦ absurd (hginj h) (by simp)
      omega
    have hcard_b : (below b).card = (below a).card + (mid a b).card := by
      rw [huniv, Finset.card_union_of_disjoint hdisj]
    let S := (mid a b).image (fun y ↦ g (.inr y))
    have hScard : S.card = (mid a b).card :=
      Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ by
        rcases hginj h with ⟨⟩; rfl)
    have hmid_bound : (mid a b).Nonempty → a + 2 * (mid a b).card + 2 ≤ b := fun hNE ↦ by
      have hSne : S.Nonempty := Finset.image_nonempty.mpr hNE
      have hsep := himg_sep (S := mid a b)
      have hlo : ∀ c ∈ S, a + 2 ≤ c := fun c hc ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        have := (Finset.mem_filter.mp hy).2.1
        have := hcross_sep x₁ y
        omega
      have hhi : ∀ c ∈ S, c ≤ b - 2 := fun c hc ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        have := (Finset.mem_filter.mp hy).2.2
        have := hcross_sep x₂ y
        omega
      have hle := two_mul_pred_le_of_separated hSne hsep hlo hhi
      have hb2 : 2 ≤ b := by
        obtain ⟨y, hy⟩ := hNE
        have := (Finset.mem_filter.mp hy).2.2
        omega
      omega
    have hba1 : 2 * (below a).card ≤ a := hbelow_le x₁
    have hba2 : 2 * (below b).card ≤ b := hbelow_le x₂
    rcases (mid a b).eq_empty_or_nonempty with hE | hNE
    · have hm0 : (mid a b).card = 0 := Finset.card_eq_zero.mpr hE
      dsimp only [φ]
      change a - 2 * (below a).card < b - 2 * (below b).card ∧
        (a + 2 ≤ b → a - 2 * (below a).card + 2 ≤ b - 2 * (below b).card)
      rw [hcard_b, hm0, add_zero]
      exact ⟨by omega, fun h2 ↦ by omega⟩
    · have hm_bound := hmid_bound hNE
      dsimp only [φ]
      change a - 2 * (below a).card < b - 2 * (below b).card ∧
        (a + 2 ≤ b → a - 2 * (below a).card + 2 ≤ b - 2 * (below b).card)
      rw [hcard_b]
      exact ⟨by omega, fun _ ↦ by omega⟩
  let h : V ⊕ Fin m → ℕ := fun x ↦ φ (g (.inl x))
  have h_inj : Function.Injective h := fun x₁ x₂ heq ↦ by
    by_contra hne
    have hgne : g (.inl x₁) ≠ g (.inl x₂) := fun h' ↦ hne (Sum.inl.inj (hginj h'))
    rcases lt_or_gt_of_ne hgne with hlt | hgt
    · exact absurd heq (Nat.ne_of_lt (hphi_lt hlt).1)
    · exact absurd heq.symm (Nat.ne_of_lt (hphi_lt hgt).1)
  have hs_le : s ≤ L - 2 * n := by
    refine lambdaNumber_le_of_isL21Labeling (f := fun v ↦ h (.inl v)) ?_
      (fun v ↦ hphi_le (.inl v))
    refine IsL21Labeling.of_injective (fun u v huv ↦ Sum.inl.inj (h_inj huv)) fun u v hadj ↦ ?_
    have h2 := hg.adj ((completeJoin_adj_inl _ _ (.inl u) (.inl v)).mpr (sum_adj_inl.mpr hadj))
    have hne : g (.inl (.inl u)) ≠ g (.inl (.inl v)) := fun heq ↦ hadj.ne (by omega)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hphi_lt hlt).2 (by omega)
      dsimp only [h]; omega
    · have := (hphi_lt hgt).2 (by omega)
      dsimp only [h]; omega
  have hcard_sum_le : Fintype.card V + m ≤ L - 2 * n + 1 := by
    have hinj' : Function.Injective (fun x : V ⊕ Fin m ↦ (⟨h x, Nat.lt_succ_of_le (hphi_le x)⟩ :
        Fin (L - 2 * n + 1))) := fun x₁ x₂ hx ↦ h_inj (congrArg Fin.val hx)
    simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj'
  have hne_V : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- **Lemma `Lem \ref{ln}` (`main.tex:464-479`)**: for any finite nonempty simple graph `G` of
extended diameter at most `2` (in particular, diameter `2` or complete), adding `m` isolated and
`n ≥ 1` dominating vertices increases its $\lambda$-number by `(m - k) + 2n`, where
`k = G.lambdaNumber + 1 - Fintype.card V` is the number of holes in an optimal labeling. -/
theorem lambdaNumber_join_bot_top {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hdiam : G.ediam ≤ 2) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((G ⊕g (⊥ : SimpleGraph (Fin m))).completeJoin (⊤ : SimpleGraph (Fin n))).lambdaNumber =
      G.lambdaNumber + (m - (G.lambdaNumber + 1 - Fintype.card V)) + 2 * n :=
  le_antisymm (lambdaNumber_join_bot_top_le hdiam m hn) (le_lambdaNumber_join_bot_top hdiam m hn)

end JoinBotTop

/-! ### 2. $\lambda$-Chromatic Number of Threshold Graphs (`Thm@482`) -/

section ThresholdLambda

/-- Literal non-cumulative hole term $h_i = t_i + \max(t_{i-1} - s_i, 0)$ (with $h_0 = t_0$)
from `Thm@482` (`main.tex:484`). -/
def lambdaThreshPaperHole {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) : ℕ :=
  if i.1 = 0 then t i else t i + (t ⟨i.1 - 1, by omega⟩ - s i)

/-- Definitional expansion of `lambdaThreshPaperHole`. -/
theorem lambdaThreshPaperHole_def {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) :
    lambdaThreshPaperHole s t i =
      if i.1 = 0 then t i else t i + (t ⟨i.1 - 1, by omega⟩ - s i) := by rfl

@[simp]
theorem lambdaThreshPaperHole_zero {k : ℕ} (s t : Fin (k + 1) → ℕ) :
    lambdaThreshPaperHole s t 0 = t 0 := by rfl

@[simp]
theorem lambdaThreshPaperHole_succ {k : ℕ} (s t : Fin (k + 1) → ℕ) (i : Fin k) :
    lambdaThreshPaperHole s t i.succ = t i.succ + (t i.castSucc - s i.succ) := by
  rw [lambdaThreshPaperHole_def]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rfl

/-- Literal non-cumulative $\lambda$-chromatic formula from `Thm@482` (`main.tex:484`):
$2\sum_{i=1}^k t_i + (s_1 - 1) + \sum_{i=1}^{k-1} \max(s_{i+1} - h_i, 0)$ using the paper's
local hole expression `lambdaThreshPaperHole`. -/
def lambdaThreshPaperFormula : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → ℕ) → ℕ
  | 0, _, _ => 0
  | k + 1, s, t =>
      2 * (∑ i : Fin (k + 1), t i) + (s 0 - 1) +
        ∑ i : Fin k, (s i.succ - lambdaThreshPaperHole s t i.castSucc)

/-- Definitional expansion of `lambdaThreshPaperFormula` on `0` blocks. -/
@[simp]
theorem lambdaThreshPaperFormula_zero (s t : Fin 0 → ℕ) :
    lambdaThreshPaperFormula s t = 0 := by rfl

/-- Definitional expansion of `lambdaThreshPaperFormula` on `k + 1` blocks. -/
theorem lambdaThreshPaperFormula_succ {k : ℕ} (s t : Fin (k + 1) → ℕ) :
    lambdaThreshPaperFormula s t =
      2 * (∑ i : Fin (k + 1), t i) + (s 0 - 1) +
        ∑ i : Fin k, (s i.succ - lambdaThreshPaperHole s t i.castSucc) := by rfl

private def creationThresholdGraphAppendFalseIso (b : List Bool) (m : ℕ) :
    creationThresholdGraph b ⊕g (⊥ : SimpleGraph (Fin m)) ≃g
      creationThresholdGraph (b ++ List.replicate m false) where
  toEquiv := finSumFinEquiv.trans (finCongr (by simp))
  map_rel_iff' {x y} := by
    rcases x with u | i <;> rcases y with v | j
    · simp only [Equiv.trans_apply, finCongr_apply, creationThresholdGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd, sum_adj_inl]
      rw [List.getElem_append_left (max_lt u.isLt v.isLt)]
    · have hlt : b.length ≤ max u.1 (b.length + j.1) :=
        le_trans (Nat.le_add_right _ _) (le_max_right _ _)
      simp only [Equiv.trans_apply, finCongr_apply, creationThresholdGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd,
        finSumFinEquiv_apply_right, Fin.val_natAdd, not_adj_sum_inl_inr, iff_false, not_and]
      intro _
      rw [List.getElem_append_right (by simp [hlt]), List.getElem_replicate]
      decide
    · have hlt : b.length ≤ max (b.length + i.1) v.1 :=
        le_trans (Nat.le_add_right _ _) (le_max_left _ _)
      simp only [Equiv.trans_apply, finCongr_apply, creationThresholdGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
        finSumFinEquiv_apply_left, Fin.val_castAdd]
      refine iff_of_false ?_ (fun h ↦ not_adj_sum_inl_inr _ _ h.symm)
      rintro ⟨_, hget⟩
      rw [List.getElem_append_right (by simp [hlt]), List.getElem_replicate] at hget
      exact Bool.false_ne_true hget
    · simp only [Equiv.trans_apply, finCongr_apply, creationThresholdGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd, sum_adj_inr,
        bot_adj, iff_false, not_and]
      intro _
      rw [List.getElem_append_right (by simp), List.getElem_replicate]
      decide

private def creationThresholdGraphAppendTrueIso (b : List Bool) (n : ℕ) :
    (creationThresholdGraph b).completeJoin (⊤ : SimpleGraph (Fin n)) ≃g
      creationThresholdGraph (b ++ List.replicate n true) where
  toEquiv := finSumFinEquiv.trans (finCongr (by simp))
  map_rel_iff' {x y} := by
    rcases x with u | i <;> rcases y with v | j
    · simp only [Equiv.trans_apply, finCongr_apply, creationThresholdGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd,
        completeJoin_adj_inl]
      rw [List.getElem_append_left (max_lt u.isLt v.isLt)]
    · have hlt : b.length ≤ max u.1 (b.length + j.1) :=
        le_trans (Nat.le_add_right _ _) (le_max_right _ _)
      have hne : u.1 ≠ b.length + j.1 := by have := u.isLt; omega
      simp only [Equiv.trans_apply, finCongr_apply, creationThresholdGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd,
        finSumFinEquiv_apply_right, Fin.val_natAdd, completeJoin_adj_inl_inr, iff_true]
      refine ⟨hne, ?_⟩
      rw [List.getElem_append_right (by simp [hlt]), List.getElem_replicate]
    · have hlt : b.length ≤ max (b.length + i.1) v.1 :=
        le_trans (Nat.le_add_right _ _) (le_max_left _ _)
      have hne : b.length + i.1 ≠ v.1 := by have := v.isLt; omega
      simp only [Equiv.trans_apply, finCongr_apply, creationThresholdGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
        finSumFinEquiv_apply_left, Fin.val_castAdd, completeJoin_adj_inr_inl, iff_true]
      refine ⟨hne, ?_⟩
      rw [List.getElem_append_right (by simp [hlt]), List.getElem_replicate]
    · simp only [Equiv.trans_apply, finCongr_apply, creationThresholdGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
        completeJoin_adj_inr, top_adj]
      refine ⟨fun ⟨hne, _⟩ h ↦ hne (by simp [h]), fun hne ↦ ⟨by omega, ?_⟩⟩
      rw [List.getElem_append_right (by simp), List.getElem_replicate]

private def isoCompleteJoinCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    G₁.completeJoin H₁ ≃g G₂.completeJoin H₂ where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with _ | _ <;> rcases y with _ | _ <;> simp [e₁.map_adj_iff, e₂.map_adj_iff]

private lemma blockBinaryString_snoc {k : ℕ} (s t : Fin (k + 1) → ℕ) :
    blockBinaryString s t =
      blockBinaryString (s ∘ Fin.castSucc) (t ∘ Fin.castSucc) ++
        (List.replicate (s (Fin.last k)) false ++ List.replicate (t (Fin.last k)) true) := by
  rw [blockBinaryString_def, blockBinaryString_def, List.finRange_succ_last, List.flatMap_append,
    List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private lemma list_ofFn_snoc {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin k ↦ f i.castSucc) ++ [f (Fin.last k)] := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.finRange_succ_last, List.map_append, List.map_map]
  simp [Function.comp_def]

private lemma lambdaThreshState_blockBinaryString :
    ∀ (k : ℕ) (s t : Fin (k + 1) → ℕ), (∀ i, 1 ≤ s i) → (∀ i, 1 ≤ t i) →
      let st := lambdaThreshState (List.ofFn fun i : Fin k ↦ (s i.succ, t i.succ))
        (t 0) (2 * t 0 + (s 0 - 1))
      st.2 = (creationThresholdGraph (blockBinaryString s t)).lambdaNumber ∧
        st.1 = st.2 + 1 - ∑ i : Fin (k + 1), (s i + t i)
  | 0, s, t, hs, ht => by
    have hs0 : 1 ≤ s 0 := hs 0
    have ht0 : 1 ≤ t 0 := ht 0
    have hb_eq : blockBinaryString s t =
        ([false] ++ List.replicate (s 0 - 1) false) ++ List.replicate (t 0) true := by
      have hrep : List.replicate (s 0) false = [false] ++ List.replicate (s 0 - 1) false := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s 0 ≠ 0)
        rw [hm, List.replicate_succ]; simp
      rw [blockBinaryString_succ, blockBinaryString_zero, List.append_nil, hrep]
    let e1 : (⊥ : SimpleGraph (Fin 1)) ≃g creationThresholdGraph [false] :=
      { toEquiv := finCongr (by decide : 1 = [false].length)
        map_rel_iff' {u v} := by
          have : Subsingleton (Fin 1) := inferInstance
          obtain rfl : u = v := Subsingleton.elim u v
          simp }
    have e : ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊥ : SimpleGraph (Fin (s 0 - 1)))).completeJoin
        (⊤ : SimpleGraph (Fin (t 0))) ≃g creationThresholdGraph (blockBinaryString s t) := by
      refine (isoCompleteJoinCongr (Iso.sumCongr e1 Iso.refl) Iso.refl).trans ?_
      refine (isoCompleteJoinCongr (creationThresholdGraphAppendFalseIso [false] (s 0 - 1))
        Iso.refl).trans ?_
      refine (creationThresholdGraphAppendTrueIso ([false] ++ List.replicate (s 0 - 1) false)
        (t 0)).trans ?_
      exact {
        toEquiv := finCongr (congrArg List.length hb_eq.symm)
        map_rel_iff' {u v} := by
          have hget :
              (blockBinaryString s t)[max ((finCongr (congrArg List.length hb_eq.symm)) u).1
                  ((finCongr (congrArg List.length hb_eq.symm)) v).1]'
                (max_lt ((finCongr _ u).isLt) ((finCongr _ v).isLt)) =
              ([false] ++ List.replicate (s 0 - 1) false ++
                List.replicate (t 0) true)[max u.1 v.1]'
                (max_lt u.isLt v.isLt) := by
            rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
            simp [hb_eq]
          simp only [creationThresholdGraph_adj, Fin.ext_iff, ne_eq]
          exact and_congr_right fun _ ↦ by rw [hget] }
    have hdiam : (⊥ : SimpleGraph (Fin 1)).ediam ≤ 2 := by
      refine ediam_le_of_edist_le fun u v ↦ ?_
      obtain rfl : u = v := Subsingleton.elim u v
      simp
    have hlam := lambdaNumber_join_bot_top hdiam (s 0 - 1) ht0
    simp only [lambdaNumber_bot, Fintype.card_fin] at hlam
    rw [e.lambdaNumber_eq] at hlam
    dsimp only
    rw [List.ofFn_zero, lambdaThreshState_nil]
    refine ⟨by omega, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
    omega
  | k + 1, s, t, hs, ht => by
    let s₀ : Fin (k + 1) → ℕ := s ∘ Fin.castSucc
    let t₀ : Fin (k + 1) → ℕ := t ∘ Fin.castSucc
    have hs₀ : ∀ i, 1 ≤ s₀ i := fun i ↦ hs i.castSucc
    have ht₀ : ∀ i, 1 ≤ t₀ i := fun i ↦ ht i.castSucc
    obtain ⟨ih_lam, ih_hole⟩ := lambdaThreshState_blockBinaryString k s₀ t₀ hs₀ ht₀
    let m := s (Fin.last (k + 1))
    let n := t (Fin.last (k + 1))
    have hm : 1 ≤ m := hs (Fin.last (k + 1))
    have hn : 1 ≤ n := ht (Fin.last (k + 1))
    have hlist : (List.ofFn fun i : Fin (k + 1) ↦ (s i.succ, t i.succ)) =
        (List.ofFn fun i : Fin k ↦ (s₀ i.succ, t₀ i.succ)) ++ [(m, n)] := by
      rw [list_ofFn_snoc]
      simp only [s₀, t₀, m, n, Function.comp_apply, Fin.succ_castSucc, Fin.succ_last]
    let st₀ := lambdaThreshState (List.ofFn fun i : Fin k ↦ (s₀ i.succ, t₀ i.succ))
      (t₀ 0) (2 * t₀ 0 + (s₀ 0 - 1))
    change st₀.2 = _ at ih_lam
    change st₀.1 = st₀.2 + 1 - ∑ i : Fin (k + 1), (s₀ i + t₀ i) at ih_hole
    have hst_eq : lambdaThreshState (List.ofFn fun i : Fin (k + 1) ↦ (s i.succ, t i.succ))
        (t 0) (2 * t 0 + (s 0 - 1)) =
        (n + (st₀.1 - m), st₀.2 + 2 * n + (m - st₀.1)) := by
      change lambdaThreshState (List.ofFn fun i : Fin (k + 1) ↦ (s i.succ, t i.succ))
        (t₀ 0) (2 * t₀ 0 + (s₀ 0 - 1)) = _
      rw [hlist, lambdaThreshState_append]
      simp [st₀, m, n]
    have hdiam : (creationThresholdGraph (blockBinaryString s₀ t₀)).ediam ≤ 2 :=
      creationThresholdGraph_blockBinaryString_ediam_le_two (by omega) hs₀ ht₀
    have e : ((creationThresholdGraph (blockBinaryString s₀ t₀) ⊕g
        (⊥ : SimpleGraph (Fin m))).completeJoin (⊤ : SimpleGraph (Fin n))) ≃g
        creationThresholdGraph (blockBinaryString s t) := by
      refine (isoCompleteJoinCongr (creationThresholdGraphAppendFalseIso _ m) Iso.refl).trans ?_
      refine (creationThresholdGraphAppendTrueIso _ n).trans ?_
      have hb_eq : (blockBinaryString s₀ t₀ ++ List.replicate m false) ++ List.replicate n true =
          blockBinaryString s t := by
        rw [blockBinaryString_snoc s t, List.append_assoc]
      have hget : ∀ (u v : Fin ((blockBinaryString s₀ t₀ ++ List.replicate m false) ++
          List.replicate n true).length),
          (blockBinaryString s t)[max ((finCongr (congrArg List.length hb_eq)) u).1
            ((finCongr (congrArg List.length hb_eq)) v).1]'
              (max_lt ((finCongr _ u).isLt) ((finCongr _ v).isLt)) =
            ((blockBinaryString s₀ t₀ ++ List.replicate m false) ++
              List.replicate n true)[max u.1 v.1]'(max_lt u.isLt v.isLt) := fun u v ↦ by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
        simp [hb_eq]
      exact {
        toEquiv := finCongr (congrArg List.length hb_eq)
        map_rel_iff' {u v} := by
          simp only [creationThresholdGraph_adj, Fin.ext_iff, ne_eq]
          exact and_congr_right fun _ ↦ by rw [hget u v] }
    have hne_vert : Nonempty (Fin (blockBinaryString s₀ t₀).length) :=
      ⟨⟨0, lt_of_lt_of_le (by decide)
        (length_blockBinaryString_ge_two (by omega) hs₀ ht₀)⟩⟩
    have hlam := lambdaNumber_join_bot_top hdiam m hn
    simp only [Fintype.card_fin, length_blockBinaryString] at hlam
    rw [e.lambdaNumber_eq] at hlam
    have hcard_le : ∑ i : Fin (k + 1), (s₀ i + t₀ i) ≤ st₀.2 + 1 := by
      obtain ⟨f, hf, hfs⟩ := hasL21Span_iff_exists.mp
        (creationThresholdGraph (blockBinaryString s₀ t₀)).lambdaNumber_spec
      have hinj := (card_holes_optimal_l21 hdiam hf hfs).1
      have hle := Fintype.card_le_of_injective
        (fun v ↦ (⟨f v, Nat.lt_succ_of_le (hfs v)⟩ :
          Fin ((creationThresholdGraph (blockBinaryString s₀ t₀)).lambdaNumber + 1)))
        (fun u v huv ↦ hinj (congrArg (Fin.val : Fin _ → ℕ) huv))
      simp only [Fintype.card_fin, length_blockBinaryString] at hle
      rw [← ih_lam] at hle
      exact hle
    have hsum : ∑ i : Fin (k + 2), (s i + t i) =
        (∑ i : Fin (k + 1), (s₀ i + t₀ i)) + (m + n) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    dsimp only
    rw [hst_eq]
    rw [← ih_lam] at hlam
    rw [← ih_hole] at hlam
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hlam]
      omega
    · dsimp only
      rw [hsum]
      omega

/-- **Theorem `Thm@482` (counterexample to literal paper formula, `main.tex:482-493`)**:
on `01^2 01 01 0^2 1`, the true $\lambda$-number is `10` whereas the literal non-cumulative
formula `lambdaThreshPaperFormula` returns `11`. -/
theorem thm_482_literal_counterexample :
    let s : Fin 4 → ℕ := ![1, 1, 1, 2]
    let t : Fin 4 → ℕ := ![2, 1, 1, 1]
    (creationThresholdGraph (blockBinaryString s t)).lambdaNumber = 10 ∧
      lambdaThreshPaperFormula s t = 11 ∧
      (creationThresholdGraph (blockBinaryString s t)).lambdaNumber ≠
        lambdaThreshPaperFormula s t := by
  intro s t
  have htrue : (creationThresholdGraph (blockBinaryString s t)).lambdaNumber = 10 := by
    have h := (lambdaThreshState_blockBinaryString 3 s t
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)).1
    rw [← h]
    simp only [List.ofFn_succ, List.ofFn_zero, lambdaThreshState_cons, lambdaThreshState_nil,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    decide
  have hpaper : lambdaThreshPaperFormula s t = 11 := by
    rw [lambdaThreshPaperFormula_succ]
    simp only [Fin.sum_univ_three, lambdaThreshPaperHole_def]
    decide
  exact ⟨htrue, hpaper, by omega⟩

/-- **Theorem `Thm@482` (sharp cumulative repair, `main.tex:482-493`)**: for `1 ≤ k` and positive
block sizes `1 ≤ s i, t i`, `(creationThresholdGraph (blockBinaryString s t)).lambdaNumber` equals
`lambdaThreshFormula s t`. -/
theorem lambdaNumber_creationThresholdGraph_blockBinaryString {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (creationThresholdGraph (blockBinaryString s t)).lambdaNumber = lambdaThreshFormula s t := by
  rcases k with _ | m
  · omega
  · rw [lambdaThreshFormula_succ, lambdaThreshAux_eq_state_snd]
    exact (lambdaThreshState_blockBinaryString m s t hs ht).1.symm

end ThresholdLambda

/-! ### 3. $\lambda$-Chromatic Number of Chain Graphs (`Algorithm-(b)`) -/

section ChainLambda

private lemma lambdaNumber_doubleNestedGraph_le {l : ℕ} (hl : 1 ≤ l) {m n : Fin l → ℕ}
    (hm : ∀ i, 1 ≤ m i) :
    (doubleNestedGraph m n).lambdaNumber ≤ lambdaChainFormula m n := by
  set K := lambdaChainFormula m n
  let prefM (i : Fin l) : ℕ := ∑ p ∈ Finset.univ.filter (fun p : Fin l ↦ p < i), m p
  let prefN (j : Fin l) : ℕ := ∑ q ∈ Finset.univ.filter (fun q : Fin l ↦ q < j), n q
  have hprefM_inj : Function.Injective (fun u : Σ i : Fin l, Fin (m i) ↦ prefM u.1 + u.2.1) := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
    have hlt_step {i₁ i₂ : Fin l} {a₁ : Fin (m i₁)} {a₂ : Fin (m i₂)} (hlt : i₁ < i₂) :
        prefM i₁ + a₁.1 < prefM i₂ + a₂.1 := by
      have h1 : prefM i₁ + a₁.1 < prefM i₁ + m i₁ := Nat.add_lt_add_left a₁.isLt _
      have hsub : insert i₁ (Finset.univ.filter (fun p : Fin l ↦ p < i₁)) ⊆
          Finset.univ.filter (fun p : Fin l ↦ p < i₂) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        · have hp_lt := (Finset.mem_filter.mp hp').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt.trans hlt⟩
      have hnot : i₁ ∉ Finset.univ.filter (fun p : Fin l ↦ p < i₁) := by simp
      have h2 : prefM i₁ + m i₁ ≤ prefM i₂ := by
        calc prefM i₁ + m i₁
            = ∑ p ∈ insert i₁ (Finset.univ.filter (fun p : Fin l ↦ p < i₁)), m p := by
                rw [Finset.sum_insert hnot, Nat.add_comm]
          _ ≤ prefM i₂ := Finset.sum_le_sum_of_subset hsub
      omega
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (Nat.ne_of_lt (hlt_step hlt))
    · dsimp only at heq; exact congrArg (Sigma.mk i₁) (Fin.ext (by omega))
    · exact absurd heq.symm (Nat.ne_of_lt (hlt_step hgt))
  have hprefN_inj : Function.Injective (fun w : Σ j : Fin l, Fin (n j) ↦ prefN w.1 + w.2.1) := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
    have hlt_step {j₁ j₂ : Fin l} {b₁ : Fin (n j₁)} {b₂ : Fin (n j₂)} (hlt : j₁ < j₂) :
        prefN j₁ + b₁.1 < prefN j₂ + b₂.1 := by
      have h1 : prefN j₁ + b₁.1 < prefN j₁ + n j₁ := Nat.add_lt_add_left b₁.isLt _
      have hsub : insert j₁ (Finset.univ.filter (fun q : Fin l ↦ q < j₁)) ⊆
          Finset.univ.filter (fun q : Fin l ↦ q < j₂) := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        · have hq_lt := (Finset.mem_filter.mp hq').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_lt.trans hlt⟩
      have hnot : j₁ ∉ Finset.univ.filter (fun q : Fin l ↦ q < j₁) := by simp
      have h2 : prefN j₁ + n j₁ ≤ prefN j₂ := by
        calc prefN j₁ + n j₁
            = ∑ q ∈ insert j₁ (Finset.univ.filter (fun q : Fin l ↦ q < j₁)), n q := by
                rw [Finset.sum_insert hnot, Nat.add_comm]
          _ ≤ prefN j₂ := Finset.sum_le_sum_of_subset hsub
      omega
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (Nat.ne_of_lt (hlt_step hlt))
    · dsimp only at heq; exact congrArg (Sigma.mk j₁) (Fin.ext (by omega))
    · exact absurd heq.symm (Nat.ne_of_lt (hlt_step hgt))
  have hK_def : K = Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun r : Fin l ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), m i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1), n j) :=
    lambdaChainFormula_of_pos hl m n
  have hsum_step (r : Fin l) (f : Fin l → ℕ) :
      (∑ p ∈ Finset.univ.filter (fun p : Fin l ↦ p < r), f p) + f r =
        ∑ p ∈ Finset.univ.filter (fun p : Fin l ↦ p ≤ r), f p := by
    have hnot : r ∉ Finset.univ.filter (fun p : Fin l ↦ p < r) := by simp
    have heq : insert r (Finset.univ.filter (fun p : Fin l ↦ p < r)) =
        Finset.univ.filter (fun p : Fin l ↦ p ≤ r) := by
      ext p; simp [le_iff_lt_or_eq, or_comm]
    rw [← heq, Finset.sum_insert hnot, Nat.add_comm]
  have hprefN_le (j : Fin l) (b : Fin (n j)) : prefN j + b.1 < K := by
    have h1 : prefN j + b.1 < prefN j + n j := Nat.add_lt_add_left b.isLt _
    have h2 : prefN j + n j = ∑ q ∈ Finset.univ.filter (fun q : Fin l ↦ q ≤ j), n q :=
      hsum_step j n
    have h3 : (∑ q ∈ Finset.univ.filter (fun q : Fin l ↦ q ≤ j), n q) ≤ ∑ q : Fin l, n q :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h4 : m ⟨0, hl⟩ + ∑ q : Fin l, n q ≤ K := by
      rw [hK_def]
      refine le_trans ?_ (Finset.le_sup' (fun r : Fin l ↦
        (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), m i) +
          (∑ q ∈ Finset.univ.filter (fun q : Fin l ↦ q.1 < l - r.1), n q))
        (Finset.mem_univ (⟨0, hl⟩ : Fin l)))
      have hm0 : Finset.univ.filter (fun i : Fin l ↦ i ≤ ⟨0, hl⟩) = {⟨0, hl⟩} := by
        ext i; simp [Fin.le_iff_val_le_val, Fin.ext_iff]
      have hn0 : Finset.univ.filter (fun q : Fin l ↦ q.1 < l - 0) = Finset.univ := by
        ext q; simp
      rw [hm0, hn0, Finset.sum_singleton]
    have hm_pos := hm ⟨0, hl⟩
    omega
  have hprefM_le (i : Fin l) (a : Fin (m i)) : prefM i + a.1 ≤ K := by
    have h1 : prefM i + a.1 < prefM i + m i := Nat.add_lt_add_left a.isLt _
    have h2 : prefM i + m i = ∑ p ∈ Finset.univ.filter (fun p : Fin l ↦ p ≤ i), m p :=
      hsum_step i m
    have h3 : (∑ p ∈ Finset.univ.filter (fun p : Fin l ↦ p ≤ i), m p) ≤ K := by
      rw [hK_def]
      exact le_trans (Nat.le_add_right _ _) (Finset.le_sup' (fun r : Fin l ↦
        (∑ p ∈ Finset.univ.filter (fun p : Fin l ↦ p ≤ r), m p) +
          (∑ q ∈ Finset.univ.filter (fun q : Fin l ↦ q.1 < l - r.1), n q))
        (Finset.mem_univ i))
    omega
  let g : DoubleNestedVert m n → ℕ
    | .inl ⟨i, a⟩ => prefM i + a.1
    | .inr ⟨j, b⟩ => K - (prefN j + b.1)
  have hcross : ∀ (i : Fin l) (a : Fin (m i)) (j : Fin l) (b : Fin (n j)),
      i.1 + j.1 < l → 2 ≤ ((g (.inl ⟨i, a⟩) : ℤ) - g (.inr ⟨j, b⟩)).natAbs := by
    intro i a j b hadj
    have h1 : prefM i + a.1 < prefM i + m i := Nat.add_lt_add_left a.isLt _
    have h2 : prefN j + b.1 < prefN j + n j := Nat.add_lt_add_left b.isLt _
    have hsumM := hsum_step i m
    have hsumN := hsum_step j n
    have hsubN : Finset.univ.filter (fun q : Fin l ↦ q ≤ j) ⊆
        Finset.univ.filter (fun q : Fin l ↦ q.1 < l - i.1) := fun q hq ↦ by
      have hqj := (Finset.mem_filter.mp hq).2
      rw [Fin.le_iff_val_le_val] at hqj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hsum_le : (∑ p ∈ Finset.univ.filter (fun p : Fin l ↦ p ≤ i), m p) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin l ↦ q ≤ j), n q) ≤ K := by
      rw [hK_def]
      refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsubN) _) ?_
      exact Finset.le_sup' (fun r : Fin l ↦
        (∑ p ∈ Finset.univ.filter (fun p : Fin l ↦ p ≤ r), m p) +
          (∑ q ∈ Finset.univ.filter (fun q : Fin l ↦ q.1 < l - r.1), n q))
        (Finset.mem_univ i)
    have hN_lt := hprefN_le j b
    dsimp only [g, prefM, prefN] at h1 h2 hsumM hsumN hN_lt ⊢
    omega
  refine lambdaNumber_le_of_isL21Labeling (f := g) ⟨fun x y hadj ↦ ?_, fun x y hed ↦ ?_⟩ ?_
  · rcases x with ⟨i, a⟩ | ⟨j, b⟩ <;> rcases y with ⟨i', a'⟩ | ⟨j', b'⟩
    · simp at hadj
    · rw [doubleNestedGraph_adj_inl_inr] at hadj; exact hcross i a j' b' hadj
    · rw [doubleNestedGraph_adj_inr_inl] at hadj
      have h := hcross i' a' j b hadj
      omega
    · simp at hadj
  · obtain ⟨hne, _, z, hz⟩ := edist_eq_two_iff.mp hed
    rw [mem_commonNeighbors] at hz
    rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · have hne' : g (.inl u₁) ≠ g (.inl u₂) := fun h ↦ hne (congrArg Sum.inl (hprefM_inj h))
      omega
    · rcases z with u₃ | w₃ <;> simp at hz
    · rcases z with u₃ | w₃ <;> simp at hz
    · have hlt1 := hprefN_le w₁.1 w₁.2
      have hlt2 := hprefN_le w₂.1 w₂.2
      have hne_pre : prefN w₁.1 + w₁.2.1 ≠ prefN w₂.1 + w₂.2.1 :=
        fun h ↦ hne (congrArg Sum.inr (hprefN_inj h))
      dsimp [g]; omega
  · rintro (⟨i, a⟩ | ⟨j, b⟩)
    · exact hprefM_le i a
    · exact Nat.sub_le _ _

private lemma le_lambdaNumber_doubleNestedGraph {l : ℕ} (hl : 1 ≤ l) {m n : Fin l → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j) :
    lambdaChainFormula m n ≤ (doubleNestedGraph m n).lambdaNumber := by
  classical
  rw [lambdaChainFormula_of_pos hl]
  refine le_lambdaNumber_iff.mpr fun L hspan ↦ ?_
  obtain ⟨f, hf, hfL⟩ := hasL21Span_iff_exists.mp hspan
  refine Finset.sup'_le _ _ fun r _ ↦ ?_
  let A : Finset (DoubleNestedVert m n) :=
    ((Finset.univ.filter fun i : Fin l ↦ i ≤ r).sigma fun _ ↦ Finset.univ).map
      ⟨Sum.inl, Sum.inl_injective⟩
  let B : Finset (DoubleNestedVert m n) :=
    ((Finset.univ.filter fun j : Fin l ↦ j.1 < l - r.1).sigma fun _ ↦ Finset.univ).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have hA_card : A.card = ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), m i := by
    simp [A]
  have hB_card : B.card = ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1), n j := by
    simp [B]
  have hA_ne : A.Nonempty :=
    ⟨.inl ⟨⟨0, hl⟩, ⟨0, hm ⟨0, hl⟩⟩⟩, Finset.mem_map.mpr
      ⟨⟨⟨0, hl⟩, ⟨0, hm ⟨0, hl⟩⟩⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (Nat.zero_le _)⟩,
          Finset.mem_univ _⟩, rfl⟩⟩
  have hB_ne : B.Nonempty :=
    ⟨.inr ⟨⟨0, hl⟩, ⟨0, hn ⟨0, hl⟩⟩⟩, Finset.mem_map.mpr
      ⟨⟨⟨0, hl⟩, ⟨0, hn ⟨0, hl⟩⟩⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := r.isLt; dsimp; omega⟩,
          Finset.mem_univ _⟩, rfl⟩⟩
  have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, (doubleNestedGraph m n).Adj a b := by
    intro a ha b hb
    simp only [A, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at ha
    simp only [B, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hb
    rcases ha with ⟨⟨i, a'⟩, hi, rfl⟩
    rcases hb with ⟨⟨j, b'⟩, hj, rfl⟩
    rw [doubleNestedGraph_adj_inl_inr]
    rw [Fin.le_iff_val_le_val] at hi
    dsimp at hi hj ⊢; omega
  have hf_injA : Set.InjOn f A := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    obtain ⟨b, hb⟩ := hB_ne
    have hed : (doubleNestedGraph m n).edist a₁ a₂ ≤ 2 := by
      calc (doubleNestedGraph m n).edist a₁ a₂
          ≤ (doubleNestedGraph m n).edist a₁ b + (doubleNestedGraph m n).edist b a₂ :=
            (doubleNestedGraph m n).edist_triangle
        _ = 1 + 1 := by
            rw [edist_eq_one_iff_adj.mpr (hAB_adj a₁ ha₁ b hb),
              edist_eq_one_iff_adj.mpr (hAB_adj a₂ ha₂ b hb).symm]
        _ = 2 := by norm_num
    exact hf.ne_of_edist_le_two hne hed heq
  have hf_injB : Set.InjOn f B := by
    intro b₁ hb₁ b₂ hb₂ heq
    by_contra hne
    obtain ⟨a, ha⟩ := hA_ne
    have hed : (doubleNestedGraph m n).edist b₁ b₂ ≤ 2 := by
      calc (doubleNestedGraph m n).edist b₁ b₂
          ≤ (doubleNestedGraph m n).edist b₁ a + (doubleNestedGraph m n).edist a b₂ :=
            (doubleNestedGraph m n).edist_triangle
        _ = 1 + 1 := by
            rw [edist_eq_one_iff_adj.mpr (hAB_adj a ha b₁ hb₁).symm,
              edist_eq_one_iff_adj.mpr (hAB_adj a ha b₂ hb₂)]
        _ = 2 := by norm_num
    exact hf.ne_of_edist_le_two hne hed heq
  let S_A := A.image f
  let S_B := B.image f
  have hSA_ne : S_A.Nonempty := Finset.image_nonempty.mpr hA_ne
  have hSB_ne : S_B.Nonempty := Finset.image_nonempty.mpr hB_ne
  have hgap : ∀ x ∈ S_A, ∀ y ∈ S_B, 2 ≤ ((x : ℤ) - y).natAbs := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hf.adj (hAB_adj a ha b hb)
  have hdisj : Disjoint S_A S_B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
    have := hgap z hzA z hzB
    omega
  have hsub : S_A ∪ S_B ⊆ Finset.Icc 0 L := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzA | hzB
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzA
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hfL a⟩
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hzB
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hfL b⟩
  let MA := S_A.max' hSA_ne
  let MB := S_B.max' hSB_ne
  have hMA_mem : MA ∈ S_A := Finset.max'_mem S_A hSA_ne
  have hMB_mem : MB ∈ S_B := Finset.max'_mem S_B hSB_ne
  have hMA_MB_gap : 2 ≤ ((MA : ℤ) - MB).natAbs := hgap MA hMA_mem MB hMB_mem
  have hssub : S_A ∪ S_B ⊂ Finset.Icc 0 L := by
    refine Finset.ssubset_iff_of_subset hsub |>.mpr ?_
    rcases lt_or_gt_of_ne (by omega : MA ≠ MB) with hlt | hgt
    · refine ⟨MA + 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
        have := (Finset.mem_Icc.mp (hsub (Finset.mem_union_right _ hMB_mem))).2; omega⟩, ?_⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with hA | hB
      · have := Finset.le_max' S_A (MA + 1) hA; omega
      · have := hgap MA hMA_mem (MA + 1) hB; omega
    · refine ⟨MB + 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
        have := (Finset.mem_Icc.mp (hsub (Finset.mem_union_left _ hMA_mem))).2; omega⟩, ?_⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with hA | hB
      · have := hgap (MB + 1) hA MB hMB_mem; omega
      · have := Finset.le_max' S_B (MB + 1) hB; omega
  have hcard_lt : (S_A ∪ S_B).card < (Finset.Icc 0 L).card := Finset.card_lt_card hssub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf_injA,
    Finset.card_image_of_injOn hf_injB, hA_card, hB_card, Nat.card_Icc, Nat.sub_zero] at hcard_lt
  omega

/-- **Algorithm-(b) (`main.tex:500-526`)**: for `1 ≤ l` and positive cell sizes `1 ≤ m i, n j`,
`(doubleNestedGraph m n).lambdaNumber = lambdaChainFormula m n`. -/
theorem lambdaNumber_doubleNestedGraph {l : ℕ} (hl : 1 ≤ l) {m n : Fin l → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j) :
    (doubleNestedGraph m n).lambdaNumber = lambdaChainFormula m n :=
  le_antisymm (lambdaNumber_doubleNestedGraph_le hl hm)
    (le_lambdaNumber_doubleNestedGraph hl hm hn)

end ChainLambda

/-! ### 4. Extremal Bounds and Refuted Literal Upper Bound (`Thm \ref{25}`) -/

section Theorem25

private lemma chainBlockSum_step {l : ℕ} (m n : Fin l → ℕ) (t : ℕ) (ht : t + 1 < l) :
    ((∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ ⟨l - 1 - (t + 1), by omega⟩), (m i : ℤ)) +
        ∑ j ∈ Finset.univ.filter
          (fun j : Fin l ↦ j.1 < l - (⟨l - 1 - (t + 1), by omega⟩ : Fin l).1), (n j : ℤ)) -
      ((∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ ⟨l - 1 - t, by omega⟩), (m i : ℤ)) +
        ∑ j ∈ Finset.univ.filter
          (fun j : Fin l ↦ j.1 < l - (⟨l - 1 - t, by omega⟩ : Fin l).1), (n j : ℤ)) =
      (n ⟨t + 1, ht⟩ : ℤ) - (m ⟨l - 1 - t, by omega⟩ : ℤ) := by
  let r₁ : Fin l := ⟨l - 1 - t, by omega⟩
  let r₂ : Fin l := ⟨l - 1 - (t + 1), by omega⟩
  have hm_eq : Finset.univ.filter (fun i : Fin l ↦ i ≤ r₁) =
      insert r₁ (Finset.univ.filter (fun i : Fin l ↦ i ≤ r₂)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    dsimp [r₁, r₂]; omega
  have hm_not : r₁ ∉ Finset.univ.filter (fun i : Fin l ↦ i ≤ r₂) := by
    simp [r₁, r₂, Fin.le_iff_val_le_val]; omega
  have hn_eq : Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r₂.1) =
      insert ⟨t + 1, ht⟩ (Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r₁.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    dsimp [r₁, r₂]; omega
  have hn_not : (⟨t + 1, ht⟩ : Fin l) ∉
      Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r₁.1) := by
    simp [r₁]; omega
  change ((∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r₂), (m i : ℤ)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r₂.1), (n j : ℤ)) -
      ((∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r₁), (m i : ℤ)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r₁.1), (n j : ℤ)) =
      (n ⟨t + 1, ht⟩ : ℤ) - (m ⟨l - 1 - t, by omega⟩ : ℤ)
  rw [hm_eq, Finset.sum_insert hm_not, hn_eq, Finset.sum_insert hn_not]
  dsimp [r₁]
  ring

private lemma chainBlockSum_telescope {l : ℕ} (hl : 1 ≤ l) (m n : Fin l → ℕ)
    (t : ℕ) (ht : t < l) (r : Fin l) (hr : r.1 = l - 1 - t) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), (m i : ℤ)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1), (n j : ℤ) =
      (∑ i : Fin l, (m i : ℤ)) + (n ⟨0, hl⟩ : ℤ) +
        ∑ i : Fin t, ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨l - 1 - i.1, by omega⟩ : ℤ)) := by
  induction t generalizing r with
  | zero =>
    have hm_eq : Finset.univ.filter (fun i : Fin l ↦ i ≤ r) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Fin.le_iff_val_le_val]
      have := i.isLt; omega
    have hn_eq : Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1) = {⟨0, hl⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    rw [hm_eq, hn_eq, Finset.sum_singleton, Fin.sum_univ_zero, add_zero]
  | succ t ih =>
    let r₁ : Fin l := ⟨l - 1 - t, by omega⟩
    have hr_eq : r = ⟨l - 1 - (t + 1), by omega⟩ := Fin.ext hr
    have hstep := chainBlockSum_step m n t ht
    have ih' := ih (Nat.lt_of_succ_lt ht) r₁ rfl
    rw [hr_eq, Fin.sum_univ_castSucc]
    simp only [Fin.val_last]
    have hcongr : (∑ i : Fin t,
        ((n ⟨(Fin.castSucc i).1 + 1, by omega⟩ : ℤ) -
          (m ⟨l - 1 - (Fin.castSucc i).1, by omega⟩ : ℤ))) =
        ∑ i : Fin t, ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨l - 1 - i.1, by omega⟩ : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hcongr]
    dsimp only [r₁] at ih'
    linarith

/-- **Theorem `Thm \ref{25}` (lower bound, `main.tex:530`)**:
$\sum_{i=1}^l m_i + n_1 \le \lambda(G(m_1, \dots, m_l; n_1, \dots, n_l))$. -/
theorem thm_25_lower_bound {l : ℕ} (hl : 1 ≤ l) {m n : Fin l → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j) :
    (∑ i : Fin l, m i) + n ⟨0, hl⟩ ≤ (doubleNestedGraph m n).lambdaNumber := by
  rw [lambdaNumber_doubleNestedGraph hl hm hn, lambdaChainFormula_of_pos hl]
  let rLast : Fin l := ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩
  refine le_trans ?_ (Finset.le_sup' (fun r : Fin l ↦
    (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), m i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1), n j)) (Finset.mem_univ rLast))
  have hm_eq : Finset.univ.filter (fun i : Fin l ↦ i ≤ rLast) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.le_iff_val_le_val]
    have := i.isLt; dsimp [rLast]; omega
  have hn_eq : Finset.univ.filter (fun j : Fin l ↦ j.1 < l - rLast.1) = {⟨0, hl⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]
    dsimp [rLast]; omega
  rw [hm_eq, hn_eq, Finset.sum_singleton]

/-- **Theorem `Thm \ref{25}` (minimum-attainment clause, `main.tex:530`)**: if
$n_{i+1} \le m_{l+1-i}$ for all $1 \le i \le l - 1$, then
$\lambda(G) = \sum_{i=1}^l m_i + n_1$. -/
theorem thm_25_attains_min {l : ℕ} (hl : 1 ≤ l) {m n : Fin l → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hmin : ∀ i : Fin (l - 1), n ⟨i.1 + 1, by omega⟩ ≤ m ⟨l - 1 - i.1, by omega⟩) :
    (doubleNestedGraph m n).lambdaNumber = (∑ i : Fin l, m i) + n ⟨0, hl⟩ := by
  refine le_antisymm ?_ (thm_25_lower_bound hl hm hn)
  rw [lambdaNumber_doubleNestedGraph hl hm hn, lambdaChainFormula_of_pos hl]
  refine Finset.sup'_le _ _ fun r _ ↦ ?_
  let t := l - 1 - r.1
  have ht : t < l := by omega
  have htel := chainBlockSum_telescope hl m n t ht r (by have := r.isLt; dsimp [t]; omega)
  have hnonpos : ∑ i : Fin t, ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨l - 1 - i.1, by omega⟩ : ℤ)) ≤
      0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hi := hmin ⟨i.1, by omega⟩
    dsimp only at hi
    omega
  refine Int.ofNat_le.mp ?_
  push_cast
  linarith

/-- **Theorem `Thm \ref{25}` (maximum-attainment clause, `main.tex:530`)**: if
$m_{l+1-i} < n_{i+1}$ for all $1 \le i \le l - 1$, then
$\lambda(G) = \sum_{i=1}^l m_i + n_1 + \sum_{i=1}^{l-1}(n_{i+1} - m_{l+1-i})$. -/
theorem thm_25_attains_max {l : ℕ} (hl : 1 ≤ l) {m n : Fin l → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hmax : ∀ i : Fin (l - 1), m ⟨l - 1 - i.1, by omega⟩ < n ⟨i.1 + 1, by omega⟩) :
    (doubleNestedGraph m n).lambdaNumber =
      (∑ i : Fin l, m i) + n ⟨0, hl⟩ +
        ∑ i : Fin (l - 1), (n ⟨i.1 + 1, by omega⟩ - m ⟨l - 1 - i.1, by omega⟩) := by
  rw [lambdaNumber_doubleNestedGraph hl hm hn, lambdaChainFormula_of_pos hl]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun r _ ↦ ?_
    let t := l - 1 - r.1
    have ht : t < l := by omega
    have htel := chainBlockSum_telescope hl m n t ht r (by have := r.isLt; dsimp [t]; omega)
    have hle_sum :
        (∑ i : Fin t, ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨l - 1 - i.1, by omega⟩ : ℤ))) ≤
        ∑ i : Fin (l - 1), ((n ⟨i.1 + 1, by omega⟩ - m ⟨l - 1 - i.1, by omega⟩ : ℕ) : ℤ) := by
      let f : ℕ → ℤ := fun i ↦ if hi : i < l - 1 then
        ((n ⟨i + 1, by omega⟩ - m ⟨l - 1 - i, by omega⟩ : ℕ) : ℤ) else 0
      have hsub : (∑ i : Fin t, ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨l - 1 - i.1, by omega⟩ : ℤ))) =
          ∑ i ∈ Finset.range t, f i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.1 < l - 1 := by omega
        have hi_lt := hmax ⟨i.1, hi⟩
        simp only [f, hi, ↓reduceDIte]
        dsimp only at hi_lt
        omega
      have hsup : (∑ i : Fin (l - 1),
          ((n ⟨i.1 + 1, by omega⟩ - m ⟨l - 1 - i.1, by omega⟩ : ℕ) : ℤ)) =
          ∑ i ∈ Finset.range (l - 1), f i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f, i.isLt, ↓reduceDIte]
      rw [hsub, hsup]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun i _ _ ↦ by dsimp [f]; split_ifs <;> omega
    refine Int.ofNat_le.mp ?_
    push_cast
    linarith
  · refine le_trans ?_ (Finset.le_sup' (fun r : Fin l ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), m i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1), n j))
      (Finset.mem_univ (⟨0, hl⟩ : Fin l)))
    have htel := chainBlockSum_telescope hl m n (l - 1) (by omega) ⟨0, hl⟩ (by simp)
    have hnat :
        (∑ i : Fin (l - 1), ((n ⟨i.1 + 1, by omega⟩ - m ⟨l - 1 - i.1, by omega⟩ : ℕ) : ℤ)) =
        ∑ i : Fin (l - 1), ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨l - 1 - i.1, by omega⟩ : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hmax i
      omega
    refine Int.ofNat_le.mp ?_
    push_cast
    linarith

/-- **Theorem `Thm \ref{25}` (repaired truncated upper bound, `main.tex:530`)**:
$\lambda(G) \le \sum_{i=1}^l m_i + n_1 + \sum_{i=1}^{l-1} \max(n_{i+1} - m_{l+1-i}, 0)$. -/
theorem thm_25_truncated_upper_bound {l : ℕ} (hl : 1 ≤ l) {m n : Fin l → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j) :
    (doubleNestedGraph m n).lambdaNumber ≤
      (∑ i : Fin l, m i) + n ⟨0, hl⟩ +
        ∑ i : Fin (l - 1), (n ⟨i.1 + 1, by omega⟩ - m ⟨l - 1 - i.1, by omega⟩) := by
  rw [lambdaNumber_doubleNestedGraph hl hm hn, lambdaChainFormula_of_pos hl]
  refine Finset.sup'_le _ _ fun r _ ↦ ?_
  let t := l - 1 - r.1
  have ht : t < l := by omega
  have htel := chainBlockSum_telescope hl m n t ht r (by have := r.isLt; dsimp [t]; omega)
  let f : ℕ → ℤ := fun i ↦ if hi : i < l - 1 then
    ((n ⟨i + 1, by omega⟩ - m ⟨l - 1 - i, by omega⟩ : ℕ) : ℤ) else 0
  have hsub : (∑ i : Fin t, ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨l - 1 - i.1, by omega⟩ : ℤ))) ≤
      ∑ i ∈ Finset.range t, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : i.1 < l - 1 := by omega
    simp only [f, hi, ↓reduceDIte]
    omega
  have hsup : (∑ i : Fin (l - 1),
      ((n ⟨i.1 + 1, by omega⟩ - m ⟨l - 1 - i.1, by omega⟩ : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (l - 1), f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, i.isLt, ↓reduceDIte]
  have hmono : ∑ i ∈ Finset.range t, f i ≤ ∑ i ∈ Finset.range (l - 1), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ ↦ by dsimp [f]; split_ifs <;> omega
  refine Int.ofNat_le.mp ?_
  push_cast
  linarith

/-- Concrete 2-block counterexample (`4 > 3`) to the literal `ℤ`-subtraction upper bound of
`Thm \ref{25}`. -/
theorem thm_25_literal_counterexample_two :
    let m : Fin 2 → ℕ := ![1, 2]
    let n : Fin 2 → ℕ := ![1, 1]
    (doubleNestedGraph m n).lambdaNumber = 4 ∧
      (∑ i : Fin 2, (m i : ℤ)) + (n ⟨0, by decide⟩ : ℤ) +
        ∑ i : Fin 1, ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨1 - i.1, by omega⟩ : ℤ)) = 3 := by
  intro m n
  have hlam : (doubleNestedGraph m n).lambdaNumber = 4 := by
    rw [lambdaNumber_doubleNestedGraph (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun j ↦ by fin_cases j <;> decide),
      lambdaChainFormula_of_pos (by decide)]
    decide
  refine ⟨hlam, ?_⟩
  decide

/-- Concrete 4-block counterexample (`8 > 7`) with mixed-sign differences to the literal
`ℤ`-subtraction upper bound of `Thm \ref{25}`. -/
theorem thm_25_literal_counterexample_four :
    let m : Fin 4 → ℕ := ![1, 2, 2, 1]
    let n : Fin 4 → ℕ := ![1, 1, 3, 1]
    (doubleNestedGraph m n).lambdaNumber = 8 ∧
      (∑ i : Fin 4, (m i : ℤ)) + (n ⟨0, by decide⟩ : ℤ) +
        ∑ i : Fin 3, ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨3 - i.1, by omega⟩ : ℤ)) = 7 := by
  intro m n
  have hlam : (doubleNestedGraph m n).lambdaNumber = 8 := by
    rw [lambdaNumber_doubleNestedGraph (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun j ↦ by fin_cases j <;> decide),
      lambdaChainFormula_of_pos (by decide)]
    decide
  refine ⟨hlam, ?_⟩
  decide

/-- **Case 2 Disproof of the literal upper bound in `Thm \ref{25}` (`main.tex:530`)**: under
standard Lean axioms only and all standing hypotheses (`1 ≤ l`, `∀ i, 1 ≤ m i`, `∀ j, 1 ≤ n j`),
the signed upper bound $\lambda(G) \le \sum m_i + n_1 + \sum (n_{i+1} - m_{l+1-i})$ is false. -/
theorem thm_25_literal_upper_bound_refuted :
    ¬ ∀ {l : ℕ} (hl : 1 ≤ l) (m n : Fin l → ℕ),
      (∀ i, 1 ≤ m i) → (∀ j, 1 ≤ n j) →
      ((doubleNestedGraph m n).lambdaNumber : ℤ) ≤
        (∑ i : Fin l, (m i : ℤ)) + (n ⟨0, hl⟩ : ℤ) +
          ∑ i : Fin (l - 1),
            ((n ⟨i.1 + 1, by omega⟩ : ℤ) - (m ⟨l - 1 - i.1, by omega⟩ : ℤ)) := by
  intro hall
  have h2 := hall (by decide : 1 ≤ 2) ![1, 2] ![1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun j ↦ by fin_cases j <;> decide)
  have hlam : (doubleNestedGraph ![1, 2] ![1, 1]).lambdaNumber = 4 :=
    thm_25_literal_counterexample_two.1
  have hrhs2 :
      (∑ i : Fin 2, ((![1, 2] i : ℕ) : ℤ)) + ((![1, 1] ⟨0, by decide⟩ : ℕ) : ℤ) +
        ∑ i : Fin (2 - 1),
          (((![1, 1] ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((![1, 2] ⟨2 - 1 - i.1, by omega⟩ : ℕ) : ℤ)) = 3 := by
    decide
  rw [hlam, hrhs2] at h2
  omega

/-- Non-vacuity witness for `Thm \ref{25}`: there exists a nontrivial connected double nested
chain graph satisfying all standing hypotheses (`1 ≤ l`, `1 ≤ m i`, `1 ≤ n j`, `IsChainGraph`,
`Connected`). -/
theorem thm_25_nonvacuity :
    ∃ (l : ℕ) (_ : 1 ≤ l) (m n : Fin l → ℕ),
      (∀ i, 1 ≤ m i) ∧ (∀ j, 1 ≤ n j) ∧
      (doubleNestedGraph m n).IsChainGraph ∧ (doubleNestedGraph m n).Connected :=
  ⟨2, by decide, ![1, 2], ![1, 1],
    fun i ↦ by fin_cases i <;> decide,
    fun j ↦ by fin_cases j <;> decide,
    isChainGraph_doubleNestedGraph _ _,
    connected_doubleNestedGraph (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun j ↦ by fin_cases j <;> decide)⟩

end Theorem25

/-! ### 5. Worked 7-Block Chain Graph Example (`Exm@565`) -/

section Example565

/-- **Example `Exm@565` (`main.tex:565-594`)**: the 7-block double nested chain graph
$G(5, 2, 3, 2, 4, 3, 3;\; 2, 2, 5, 3, 6, 2, 5)$ has $\lambda$-chromatic number `30`. -/
theorem exm_565_lambdaNumber :
    (doubleNestedGraph ![5, 2, 3, 2, 4, 3, 3] ![2, 2, 5, 3, 6, 2, 5]).lambdaNumber = 30 := by
  rw [lambdaNumber_doubleNestedGraph (by decide)
    (fun i ↦ by fin_cases i <;> decide) (fun j ↦ by fin_cases j <;> decide),
    lambdaChainFormula_of_pos (by decide)]
  decide

end Example565

end Papers.arxiv_2211_12309
