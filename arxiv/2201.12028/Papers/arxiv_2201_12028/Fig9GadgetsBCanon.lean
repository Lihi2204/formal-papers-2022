module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.Fig9Gadgets

/-!
# Figure 9 Reduction Gadget `(b)`: Canonical `(0, 9)`-Chorded Cases

Base `10`-vertex graph (`fig9bBaseGraph`) and canonical `0–9`-chorded graphs
(`fig9b09NoneGraph`, `fig9b09OneGraph`, `fig9b09TwoGraph`) together with their `(a, b)`
DP-colorability reductions (`2 ≤ b`) for Lemma 4.8 (`(b)`).

## Main declarations

* `Papers.arxiv_2201_12028.fig9bBaseGraph`, `Papers.arxiv_2201_12028.fig9b09NoneGraph`,
  `Papers.arxiv_2201_12028.fig9b09OneGraph`, `Papers.arxiv_2201_12028.fig9b09TwoGraph`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_fig9b09None`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_fig9b09One`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_fig9b09Two`.

## Source correspondence

Supports Lemma 4.8 in `2021-10-16.tex`:
* Lines 789–820 and Figure `2.png` `(b)`.

## Formalization notes

See `Papers/arxiv_2201_12028/README.md` (`## Formalization Notes`) regarding allowed chords
omitted by line 808 of the paper.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### Base Graph and Canonical `(0, 9)`-Chorded Cases -/

/-- Base `10`-vertex graph of Figure 9 `(b)` (`0..9 ↔ v₁..v₁₀`), with edges
`0–3, 0–5, 3–7, 5–7, 3–1, 3–2, 5–4, 5–6, 7–8, 8–9`. -/
@[expose] def fig9bBaseGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(3, 7) ∨ s(u, v) = s(5, 7) ∨
      s(u, v) = s(3, 1) ∨ s(u, v) = s(3, 2) ∨ s(u, v) = s(5, 4) ∨ s(u, v) = s(5, 6) ∨
      s(u, v) = s(7, 8) ∨ s(u, v) = s(8, 9)
  symm := ⟨fun _ _ h ↦ by rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem fig9bBaseGraph_adj (u v : Fin 10) :
    fig9bBaseGraph.Adj u v ↔
      s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(3, 7) ∨ s(u, v) = s(5, 7) ∨
        s(u, v) = s(3, 1) ∨ s(u, v) = s(3, 2) ∨ s(u, v) = s(5, 4) ∨ s(u, v) = s(5, 6) ∨
        s(u, v) = s(7, 8) ∨ s(u, v) = s(8, 9) :=
  Iff.rfl

instance instDecidableRelFig9bBaseGraphAdj : DecidableRel fig9bBaseGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig9bBaseGraph_adj u v).symm

/-- Canonical Figure 9 `(b)` with chord `0–9` and no matching chords. -/
@[expose] def fig9b09NoneGraph : SimpleGraph (Fin 10) where
  Adj u v := fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9)
  symm := ⟨fun _ _ h ↦ h.elim (fun x ↦ Or.inl x.symm)
    (fun x ↦ Or.inr (by rw [Sym2.eq_swap]; exact x))⟩
  loopless := ⟨fun u h ↦ h.elim (fig9bBaseGraph.loopless.irrefl u) (fun x ↦ by revert u x; decide)⟩

@[simp] theorem fig9b09NoneGraph_adj (u v : Fin 10) :
    fig9b09NoneGraph.Adj u v ↔ fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) := Iff.rfl

instance instDecidableRelFig9b09NoneGraphAdj : DecidableRel fig9b09NoneGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig9b09NoneGraph_adj u v).symm

/-- Canonical Figure 9 `(b)` with chords `0–9` and `1–4`. -/
@[expose] def fig9b09OneGraph : SimpleGraph (Fin 10) where
  Adj u v := fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨ s(u, v) = s(1, 4)
  symm := ⟨fun _ _ h ↦ by
    rcases h with x | x | x
    · exact Or.inl x.symm
    · rw [Sym2.eq_swap]; exact Or.inr (Or.inl x)
    · rw [Sym2.eq_swap]; exact Or.inr (Or.inr x)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with x | x | x
    · exact fig9bBaseGraph.loopless.irrefl u x
    · revert u x; decide
    · revert u x; decide⟩

@[simp] theorem fig9b09OneGraph_adj (u v : Fin 10) :
    fig9b09OneGraph.Adj u v ↔
      fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨ s(u, v) = s(1, 4) := Iff.rfl

instance instDecidableRelFig9b09OneGraphAdj : DecidableRel fig9b09OneGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig9b09OneGraph_adj u v).symm

/-- Canonical Figure 9 `(b)` with chords `0–9`, `1–4`, and `2–6`. -/
@[expose] def fig9b09TwoGraph : SimpleGraph (Fin 10) where
  Adj u v := fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 6)
  symm := ⟨fun _ _ h ↦ by
    rcases h with x | x | x | x
    · exact Or.inl x.symm
    · rw [Sym2.eq_swap]; exact Or.inr (Or.inl x)
    · rw [Sym2.eq_swap]; exact Or.inr (Or.inr (Or.inl x))
    · rw [Sym2.eq_swap]; exact Or.inr (Or.inr (Or.inr x))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with x | x | x | x
    · exact fig9bBaseGraph.loopless.irrefl u x
    · revert u x; decide
    · revert u x; decide
    · revert u x; decide⟩

@[simp] theorem fig9b09TwoGraph_adj (u v : Fin 10) :
    fig9b09TwoGraph.Adj u v ↔
      fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 6) :=
  Iff.rfl

instance instDecidableRelFig9b09TwoGraphAdj : DecidableRel fig9b09TwoGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig9b09TwoGraph_adj u v).symm

private lemma isMultiDpColorable_induce_erase_to {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S S' : Set V}
    [DecidablePred (· ∈ S')]
    {v₀ : V} (hv₀ : v₀ ∈ S) (hEq : S \ {v₀} = S') {f g : V → ℕ}
    (hsafe : ∑ u ∈ (G.neighborFinset v₀).filter (· ∈ S'), g u + g v₀ ≤ f v₀)
    (hInd : (G.induce S').IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1)) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1) := by
  classical
  refine isMultiDpColorable_induce_of_erase_safe hv₀ ?_ (hEq ▸ hInd)
  have hfeq : (G.neighborFinset v₀).filter (· ∈ S \ {v₀}) =
      (G.neighborFinset v₀).filter (· ∈ S') := by
    ext x; simp [hEq]
  rwa [hfeq]

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

private lemma choose_avoid_step3_fin10 {H : SimpleGraph (Fin 10)}
    (b : ℕ) (w : Fin 10) (hne : (3 : Fin 10) ≠ w) (f₀ f₁ g₁ : Fin 10 → ℕ)
    (adjU : Fin 10 → Bool)
    (hadjU : ∀ v : Fin 10, (v = 3 ∨ (v ≠ w ∧ H.Adj 3 v)) ↔ adjU v = true)
    (hfu : b / 2 ≤ f₀ 3 - f₀ w)
    (hfle : ∀ v : Fin 10, f₁ v ≤ f₀ v - (if adjU v then b / 2 else 0))
    (hgle : ∀ v : Fin 10, (if v = 3 then b - b / 2 else b) ≤ g₁ v)
    (hred : (H.induce (Set.univ : Set (Fin 10))).IsMultiDpColorable
      (fun v ↦ f₁ v.1) (fun v ↦ g₁ v.1)) :
    H.IsMultiDpColorable f₀ (fun _ ↦ b) := by
  classical
  intro C ℋ hcov
  refine (isMultiDpColorable_of_induce_univ (G := H) (f := f₀) (g := fun _ ↦ b) ?_) ℋ hcov
  refine isMultiDpColorable_induce_of_choose_avoid_nbr (G := H) (S := Set.univ)
    (u := 3) trivial (w := w) trivial hne (s := b / 2) (f := f₀) (g := fun _ ↦ b)
    (f' := f₁) (g' := g₁) (Nat.div_le_self b 2) hfu (fun v _ ↦ ?_) (fun v _ ↦ ?_) hred
  · have h := hfle v
    by_cases hvw : v = w
    · have hw3 : w ≠ 3 := hne.symm
      have hfa : adjU w = false := by
        cases hc : adjU w
        · rfl
        · rcases (hadjU w).mpr hc with h3 | ⟨hww, _⟩
          · exact absurd h3 hw3
          · exact absurd rfl hww
      subst hvw; simpa [hw3, hfa] using h
    · by_cases hv3 : v = 3
      · have htr : adjU 3 = true := (hadjU 3).mp (Or.inl rfl)
        subst hv3; simpa [hne, htr] using h
      · by_cases had : H.Adj 3 v
        · have htr : adjU v = true := (hadjU v).mp (Or.inr ⟨hvw, had⟩)
          simpa [hvw, hv3, had, htr] using h
        · have hfa : adjU v = false := by
            cases hc : adjU v
            · rfl
            · rcases (hadjU v).mpr hc with h3 | ⟨_, ha⟩
              · exact absurd h3 hv3
              · exact absurd ha had
          simpa [hvw, hv3, had, hfa] using h
  · have hg := hgle v
    split_ifs at hg ⊢ <;> omega

/-- Canonical `(0, 9)`-chorded Figure 9 `(b)` with no matching chords is `(f₀, b)`-DP-colorable. -/
theorem isMultiDpColorable_fig9b09None {b : ℕ} (hb : 2 ≤ b) :
    fig9b09NoneGraph.IsMultiDpColorable
      ![(7 * b + 1) / 2 - b, (7 * b + 1) / 2 - 2 * b, (7 * b + 1) / 2 - 2 * b,
        (7 * b + 1) / 2, (7 * b + 1) / 2 - 2 * b, (7 * b + 1) / 2,
        (7 * b + 1) / 2 - 2 * b, (7 * b + 1) / 2 - b,
        (7 * b + 1) / 2 - b, (7 * b + 1) / 2 - b]
      (fun _ ↦ b) := by
  classical
  let a₀ := (7 * b + 1) / 2
  let lo := b / 2
  let f₀ : Fin 10 → ℕ :=
    ![a₀ - b, a₀ - 2 * b, a₀ - 2 * b, a₀, a₀ - 2 * b, a₀, a₀ - 2 * b, a₀ - b, a₀ - b, a₀ - b]
  let f₁ : Fin 10 → ℕ :=
    ![a₀ - b, a₀ - 2 * b - lo, a₀ - 2 * b - lo, a₀ - lo, a₀ - 2 * b, a₀,
      a₀ - 2 * b, a₀ - b - lo, a₀ - b, a₀ - b]
  let g₁ : Fin 10 → ℕ := ![b, b, b, b - lo, b, b, b, b, b, b]
  let f₂ : Fin 10 → ℕ :=
    ![a₀ - b - lo, a₀ - 2 * b - lo, a₀ - 2 * b - lo, a₀ - lo, a₀ - 2 * b, a₀ - lo,
      a₀ - 2 * b, a₀ - b - 2 * lo, a₀ - b, a₀ - b]
  let g₂ : Fin 10 → ℕ := ![b, b, b, b - lo, b, b - lo, b, b, b, b]
  let f₃ : Fin 10 → ℕ :=
    ![a₀ - b - lo, a₀ - 2 * b - lo, a₀ - 2 * b - lo, a₀ - lo, 0, 0,
      0, a₀ - b - 2 * lo, a₀ - b - lo, a₀ - b - lo]
  let g₃ : Fin 10 → ℕ := ![b, b, b, b - lo, 0, 0, 0, b, b, b - lo]
  intro C ℋ hcov
  refine (choose_avoid_step3_fin10 (H := fig9b09NoneGraph) b 0 (by decide) f₀ f₁ g₁
    ![false, true, true, true, false, false, false, true, false, false] (by decide)
    (by dsimp [f₀, a₀]; omega) (fun v ↦ by fin_cases v <;> dsimp [f₀, f₁, a₀, lo] <;> omega)
    (fun v ↦ by fin_cases v <;> dsimp [g₁, lo] <;> omega) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_induce_of_choose_avoid_finset (G := fig9b09NoneGraph) (S := Set.univ)
    (u := 5) trivial (W := ({4, 6} : Finset (Fin 10))) (fun _ _ ↦ trivial) (by decide) (s := lo)
    (f := f₁) (g := g₁) (f' := f₂) (g' := g₂) (by dsimp [g₁, lo]; omega)
    (by rw [Finset.sum_pair (by decide)]; dsimp [f₁, a₀, lo]; omega)
    (fun v _ ↦ by
      fin_cases v <;> (
        dsimp only
        repeat (first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)])
        dsimp [f₁, f₂, a₀, lo]; omega))
    (fun v _ ↦ by fin_cases v <;> simp [g₁, g₂]) ?_) ℋ₁ hcov₁
  let S₀ : Set (Fin 10) := Set.univ
  let S₁ : Set (Fin 10) := (↑({0, 1, 2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₂ : Set (Fin 10) := (↑({0, 1, 2, 3, 5, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₃ : Set (Fin 10) := (↑({0, 1, 2, 3, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₄ : Set (Fin 10) := (↑({1, 2, 3, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₅ : Set (Fin 10) := (↑({1, 2, 3, 7, 8} : Finset (Fin 10)) : Set (Fin 10))
  let S₆ : Set (Fin 10) := (↑({1, 2, 3, 7} : Finset (Fin 10)) : Set (Fin 10))
  let S₇ : Set (Fin 10) := (↑({1, 2, 3} : Finset (Fin 10)) : Set (Fin 10))
  let S₈ : Set (Fin 10) := (↑({1, 2} : Finset (Fin 10)) : Set (Fin 10))
  intro C₂ ℋ₂ hcov₂
  refine (isMultiDpColorable_induce_erase_to (S := S₀) (S' := S₁) (v₀ := 4) trivial
    (by ext x; fin_cases x <;> simp [S₀, S₁]) ?_ ?_) ℋ₂ hcov₂
  · have hsub : (fig9b09NoneGraph.neighborFinset 4).filter (· ∈ S₁) ⊆ {5} := fun w hw ↦ by
      have hadj := (fig9b09NoneGraph.mem_neighborFinset 4 w).mp (Finset.mem_filter.mp hw).1
      fin_cases w <;> (try exact absurd hadj (by decide)); simp
    have hsum : ∑ w ∈ (fig9b09NoneGraph.neighborFinset 4).filter (· ∈ S₁), g₂ w ≤ b - lo :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₂])
    change ∑ w ∈ (fig9b09NoneGraph.neighborFinset 4).filter (· ∈ S₁), g₂ w + g₂ 4 ≤ f₂ 4
    have hfg : g₂ 4 = b ∧ f₂ 4 = a₀ - 2 * b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₃ ℋ₃ hcov₃
  refine (isMultiDpColorable_induce_erase_to (S := S₁) (S' := S₂) (v₀ := 6) (by simp [S₁])
    (by ext x; fin_cases x <;> simp [S₁, S₂]) ?_ ?_) ℋ₃ hcov₃
  · have hsub : (fig9b09NoneGraph.neighborFinset 6).filter (· ∈ S₂) ⊆ {5} := fun w hw ↦ by
      have hadj := (fig9b09NoneGraph.mem_neighborFinset 6 w).mp (Finset.mem_filter.mp hw).1
      fin_cases w <;> (try exact absurd hadj (by decide)); simp
    have hsum : ∑ w ∈ (fig9b09NoneGraph.neighborFinset 6).filter (· ∈ S₂), g₂ w ≤ b - lo :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₂])
    change ∑ w ∈ (fig9b09NoneGraph.neighborFinset 6).filter (· ∈ S₂), g₂ w + g₂ 6 ≤ f₂ 6
    have hfg : g₂ 6 = b ∧ f₂ 6 = a₀ - 2 * b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₄ ℋ₄ hcov₄
  refine (isMultiDpColorable_induce_erase_to (S := S₂) (S' := S₃) (v₀ := 5) (by simp [S₂])
    (by ext x; fin_cases x <;> simp [S₂, S₃]) ?_ ?_) ℋ₄ hcov₄
  · have hsub : (fig9b09NoneGraph.neighborFinset 5).filter (· ∈ S₃) ⊆ {0, 7} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09NoneGraph.mem_neighborFinset 5 w).mp hadj
      dsimp only [S₃] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09NoneGraph.neighborFinset 5).filter (· ∈ S₃), g₂ w ≤ b + b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₂])
    change ∑ w ∈ (fig9b09NoneGraph.neighborFinset 5).filter (· ∈ S₃), g₂ w + g₂ 5 ≤ f₂ 5
    have hfg : g₂ 5 = b - lo ∧ f₂ 5 = a₀ - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₅ ℋ₅ hcov₅
  refine (isMultiDpColorable_induce_of_choose_avoid_nbr (G := fig9b09NoneGraph) (S := S₃)
    (u := 9) (by simp [S₃]) (w := 0) (by simp [S₃]) (by decide)
    (s := lo) (f := f₂) (g := g₂) (f' := f₃) (g' := g₃)
    (by dsimp [g₂, lo]; omega) (by dsimp [f₂, a₀, lo]; omega)
    (fun v _ ↦ by
      fin_cases v <;> (
        dsimp only
        repeat (first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)])
        dsimp [f₂, f₃, a₀, lo]; omega))
    (fun v hv ↦ by fin_cases v <;> simp [S₃] at hv <;> simp [g₂, g₃]) ?_) ℋ₅ hcov₅
  intro C₆ ℋ₆ hcov₆
  refine (isMultiDpColorable_induce_erase_to (S := S₃) (S' := S₄) (v₀ := 0) (by simp [S₃])
    (by ext x; fin_cases x <;> simp [S₃, S₄]) ?_ ?_) ℋ₆ hcov₆
  · have hsub : (fig9b09NoneGraph.neighborFinset 0).filter (· ∈ S₄) ⊆ {3, 9} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09NoneGraph.mem_neighborFinset 0 w).mp hadj
      dsimp only [S₄] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09NoneGraph.neighborFinset 0).filter (· ∈ S₄), g₃ w ≤
        (b - lo) + (b - lo) :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₃])
    change ∑ w ∈ (fig9b09NoneGraph.neighborFinset 0).filter (· ∈ S₄), g₃ w + g₃ 0 ≤ f₃ 0
    have hfg : g₃ 0 = b ∧ f₃ 0 = a₀ - b - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₇ ℋ₇ hcov₇
  refine (isMultiDpColorable_induce_erase_to (S := S₄) (S' := S₅) (v₀ := 9) (by simp [S₄])
    (by ext x; fin_cases x <;> simp [S₄, S₅]) ?_ ?_) ℋ₇ hcov₇
  · have hsub : (fig9b09NoneGraph.neighborFinset 9).filter (· ∈ S₅) ⊆ {8} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09NoneGraph.mem_neighborFinset 9 w).mp hadj
      dsimp only [S₅] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09NoneGraph.neighborFinset 9).filter (· ∈ S₅), g₃ w ≤ b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₃])
    change ∑ w ∈ (fig9b09NoneGraph.neighborFinset 9).filter (· ∈ S₅), g₃ w + g₃ 9 ≤ f₃ 9
    have hfg : g₃ 9 = b - lo ∧ f₃ 9 = a₀ - b - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₈ ℋ₈ hcov₈
  refine (isMultiDpColorable_induce_erase_to (S := S₅) (S' := S₆) (v₀ := 8) (by simp [S₅])
    (by ext x; fin_cases x <;> simp [S₅, S₆]) ?_ ?_) ℋ₈ hcov₈
  · have hsub : (fig9b09NoneGraph.neighborFinset 8).filter (· ∈ S₆) ⊆ {7} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09NoneGraph.mem_neighborFinset 8 w).mp hadj
      dsimp only [S₆] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09NoneGraph.neighborFinset 8).filter (· ∈ S₆), g₃ w ≤ b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₃])
    change ∑ w ∈ (fig9b09NoneGraph.neighborFinset 8).filter (· ∈ S₆), g₃ w + g₃ 8 ≤ f₃ 8
    have hfg : g₃ 8 = b ∧ f₃ 8 = a₀ - b - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₉ ℋ₉ hcov₉
  refine (isMultiDpColorable_induce_erase_to (S := S₆) (S' := S₇) (v₀ := 7) (by simp [S₆])
    (by ext x; fin_cases x <;> simp [S₆, S₇]) ?_ ?_) ℋ₉ hcov₉
  · have hsub : (fig9b09NoneGraph.neighborFinset 7).filter (· ∈ S₇) ⊆ {3} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09NoneGraph.mem_neighborFinset 7 w).mp hadj
      dsimp only [S₇] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09NoneGraph.neighborFinset 7).filter (· ∈ S₇), g₃ w ≤ b - lo :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₃])
    change ∑ w ∈ (fig9b09NoneGraph.neighborFinset 7).filter (· ∈ S₇), g₃ w + g₃ 7 ≤ f₃ 7
    have hfg : g₃ 7 = b ∧ f₃ 7 = a₀ - b - 2 * lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₁₀ ℋ₁₀ hcov₁₀
  refine (isMultiDpColorable_induce_erase_to (S := S₇) (S' := S₈) (v₀ := 3) (by simp [S₇])
    (by ext x; fin_cases x <;> simp [S₇, S₈]) ?_ ?_) ℋ₁₀ hcov₁₀
  · have hsub : (fig9b09NoneGraph.neighborFinset 3).filter (· ∈ S₈) ⊆ {1, 2} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09NoneGraph.mem_neighborFinset 3 w).mp hadj
      dsimp only [S₈] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09NoneGraph.neighborFinset 3).filter (· ∈ S₈), g₃ w ≤ b + b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₃])
    change ∑ w ∈ (fig9b09NoneGraph.neighborFinset 3).filter (· ∈ S₈), g₃ w + g₃ 3 ≤ f₃ 3
    have hfg : g₃ 3 = b - lo ∧ f₃ 3 = a₀ - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₁₁ ℋ₁₁ hcov₁₁
  exact (isMultiDpColorable_induce_of_edgeless
    (fun u hu v hv hadj ↦ by
      fin_cases u <;> simp [S₈] at hu <;> fin_cases v <;> simp [S₈] at hv <;>
        exact absurd hadj (by decide))
    (fun u hu ↦ by
      rcases (by simpa [S₈] using hu : u = 1 ∨ u = 2) with rfl | rfl <;>
        (dsimp [f₃, g₃, a₀, lo]; omega))) ℋ₁₁ hcov₁₁

private lemma isMultiDpColorable_induce_of_cut_threePath_ends {V : Type*} [Finite V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S S' : Set V} {v₁ v₂ v₃ : V}
    (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hv₃ : v₃ ∈ S) (hEq : S \ {v₂} = S')
    (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) (h13 : v₁ ≠ v₃)
    (hadj12 : G.Adj v₁ v₂) (hadj23 : G.Adj v₂ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hiso2 : ∀ w ∈ S, G.Adj v₂ w → w = v₁ ∨ w = v₃) {p : ℕ} {f g f' g' : V → ℕ}
    (hp1 : p ≤ g v₁) (hp3 : p ≤ g v₃) (hgf : ∀ v ∈ ({v₁, v₂, v₃} : Set V), g v ≤ f v)
    (hsumf : f v₂ + p ≤ f v₁ + f v₃) (hsumg : g v₁ + g v₂ + g v₃ ≤ f v₂ + p)
    (hf' : ∀ v ∈ S', f' v ≤
      if v = v₁ ∨ v = v₃ then f v - p else
        f v - p * ((if G.Adj v v₁ then 1 else 0) + (if G.Adj v v₃ then 1 else 0)))
    (hg' : ∀ v ∈ S', (if v = v₁ ∨ v = v₃ then g v - p else g v) ≤ g' v)
    (hred : (G.induce S').IsMultiDpColorable (fun u ↦ f' u.1) (fun u ↦ g' u.1)) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1) := by
  subst hEq
  classical
  have : Fintype S := Fintype.ofFinite S
  let X : Set S := {⟨v₁, hv₁⟩, ⟨v₃, hv₃⟩}
  let V₁ : Set S := {⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩}
  let V₂ : Set S := Subtype.val ⁻¹' (S \ {v₂})
  let hfn : S → ℕ := fun u ↦ if u.1 = v₁ ∨ u.1 = v₃ then p else 0
  have hsep : IsCutSeparation (G.induce S) X V₁ V₂ := by
    refine IsCutSeparation.of_not_adj_sdiff ?_ ?_ fun u v hu hv hadj ↦ ?_
    · ext ⟨x, hx⟩
      by_cases h2 : x = v₂ <;> simp [V₁, V₂, Subtype.ext_iff, h2]
    · ext ⟨x, hx⟩
      by_cases h1 : x = v₁ <;> by_cases h2 : x = v₂ <;> by_cases h3 : x = v₃ <;>
        simp [X, V₁, V₂, Subtype.ext_iff, h1, h2, h3, h12, h23, h12.symm, h23.symm]
    · rcases hu with ⟨hu1, huX⟩; rcases hv with ⟨hv2, hvX⟩
      have hu2 : u.1 = v₂ := by
        rcases hu1 with rfl | rfl | rfl
        · exact absurd (Or.inl rfl) huX
        · rfl
        · exact absurd (Or.inr rfl) huX
      have hv_not : v.1 ≠ v₁ ∧ v.1 ≠ v₂ ∧ v.1 ≠ v₃ :=
        ⟨fun h ↦ hvX (Or.inl (Subtype.ext h)), fun h ↦ hv2.2 h,
          fun h ↦ hvX (Or.inr (Subtype.ext h))⟩
      rcases hiso2 v.1 v.2 (by change G.Adj u.1 v.1 at hadj; rw [hu2] at hadj; exact hadj) with
        h1 | h3
      · exact hv_not.1 h1
      · exact hv_not.2.2 h3
  have hSE : StronglyExtendable ((G.induce S).induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f u.1.1) (fun u ↦ g u.1.1) (fun u ↦ hfn u.1) := by
    refine stronglyExtendable_induce_threePath (G := G.induce S)
      (v₁ := ⟨v₁, hv₁⟩) (v₂ := ⟨v₂, hv₂⟩) (v₃ := ⟨v₃, hv₃⟩)
      (fun h ↦ h12 (congrArg Subtype.val h))
      (fun h ↦ h23 (congrArg Subtype.val h))
      (fun h ↦ h13 (congrArg Subtype.val h))
      hadj12 hadj23 hn13 (f := fun u : S ↦ f u.1) (g := fun u : S ↦ g u.1) (h := hfn) (p := p)
      (by simp [hfn]) (by simp [hfn, h12.symm, h23]) (by simp [hfn]) hp1 hp3
      (fun u hu ↦ by
        rcases hu with rfl | rfl | rfl <;> exact hgf _ (by simp))
      hsumf hsumg
  refine fun {C₀} ℋ₀ hcov₀ ↦ (stronglyExtendable_cut_dpColorable hsep
    (f := fun u : S ↦ f u.1) (g := fun u : S ↦ g u.1) (h := hfn)
    (fun v hv ↦ by rcases hv with rfl | rfl <;> simp [hfn, h13, hp1, hp3]) hSE ?_) ℋ₀ hcov₀
  let e : ((G.induce S).induce V₂) ≃g G.induce (S \ {v₂}) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hiso : ((G.induce S).induce V₂).IsMultiDpColorable (fun u ↦ f' u.1.1)
      (fun u ↦ g' u.1.1) := fun {C'} ℋ' hcov' ↦
    (SimpleGraph.Iso.isMultiDpColorable_iff e (f := fun u ↦ f' u.1) (g := fun u ↦ g' u.1)).mpr
      hred ℋ' hcov'
  have hf_le : ∀ u : V₂,
      f' u.1.1 ≤ cutReducedListSize (G.induce S) X V₂ (fun w ↦ f w.1) hfn u.1 := by
    rintro ⟨u, huV₂⟩
    rw [cutReducedListSize_of_mem huV₂]
    by_cases hu13 : u.1 = v₁ ∨ u.1 = v₃
    · have huX : u ∈ X := hu13.imp Subtype.ext Subtype.ext
      have hEmp : ((G.induce S).neighborFinset u).filter (· ∈ X) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun w hw ↦ by
          obtain ⟨hadj, hwX⟩ := Finset.mem_filter.mp hw
          have hadj' : G.Adj u.1 w.1 := (mem_neighborFinset (G.induce S) u w).mp hadj
          rcases hu13 with h | h <;> rcases hwX with rfl | rfl
          · exact G.loopless.irrefl _ (h ▸ hadj')
          · exact hn13 (h ▸ hadj')
          · exact hn13 (h ▸ hadj'.symm)
          · exact G.loopless.irrefl _ (h ▸ hadj')
      simp only [huX, ↓reduceIte, hEmp, Finset.sum_empty, add_zero, hfn, hu13]
      have hfu := hf' u.1 huV₂
      rw [ite_true_eq hu13] at hfu
      exact hfu
    · have huX : u ∉ X := fun hx ↦ by
        rcases hx with rfl | rfl <;> simp at hu13
      have hsub : ((G.induce S).neighborFinset u).filter (· ∈ X) ⊆
          (if G.Adj u.1 v₁ then ({⟨v₁, hv₁⟩} : Finset S) else ∅) ∪
            (if G.Adj u.1 v₃ then ({⟨v₃, hv₃⟩} : Finset S) else ∅) := fun w hw ↦ by
        obtain ⟨hadj, hwX⟩ := Finset.mem_filter.mp hw
        have hadj' : G.Adj u.1 w.1 := (mem_neighborFinset (G.induce S) u w).mp hadj
        rcases hwX with rfl | rfl
        · exact Finset.mem_union_left _ (by simp [hadj'])
        · exact Finset.mem_union_right _ (by simp [hadj'])
      have hcard_le : (((G.induce S).neighborFinset u).filter (· ∈ X)).card ≤
          (if G.Adj u.1 v₁ then 1 else 0) + (if G.Adj u.1 v₃ then 1 else 0) := by
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        split_ifs <;> simp
      have hsum_eq : ∑ w ∈ ((G.induce S).neighborFinset u).filter (· ∈ X), hfn w =
          (((G.induce S).neighborFinset u).filter (· ∈ X)).card * p := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rcases (Finset.mem_filter.mp hw).2 with rfl | rfl <;> simp [hfn]
      have hsum_le : ∑ w ∈ ((G.induce S).neighborFinset u).filter (· ∈ X), hfn w ≤
          p * ((if G.Adj u.1 v₁ then 1 else 0) + (if G.Adj u.1 v₃ then 1 else 0)) := by
        rw [hsum_eq, mul_comm]
        exact Nat.mul_le_mul_left p hcard_le
      simp only [huX, ↓reduceIte, zero_add]
      have hfu := hf' u.1 huV₂
      rw [ite_false_eq hu13] at hfu
      exact hfu.trans (Nat.sub_le_sub_left hsum_le (f u.1))
  have hg_le : ∀ u : V₂,
      cutReducedTargetSize X (fun w ↦ g w.1) hfn u.1 ≤ g' u.1.1 := by
    rintro ⟨u, huV₂⟩
    have hgu := hg' u.1 huV₂
    by_cases hu13 : u.1 = v₁ ∨ u.1 = v₃
    · have huX : u ∈ X := hu13.imp Subtype.ext Subtype.ext
      simp only [cutReducedTargetSize_of_mem huX, hfn, hu13, ↓reduceIte]
      rw [ite_true_eq hu13] at hgu
      exact hgu
    · have huX : u ∉ X := fun hx ↦ by
        rcases hx with rfl | rfl <;> simp at hu13
      simp only [cutReducedTargetSize_of_notMem huX]
      rw [ite_false_eq hu13] at hgu
      exact hgu
  exact fun {C'} ℋ' hcov' ↦
    (IsMultiDpColorable.mono_right hg_le (IsMultiDpColorable.mono_left hf_le hiso)) ℋ' hcov'

/-- Canonical `(0, 9)`-chorded Figure 9 `(b)` with matching chord `1–4` is
`(f₀, b)`-DP-colorable. -/
theorem isMultiDpColorable_fig9b09One {b : ℕ} (hb : 2 ≤ b) :
    fig9b09OneGraph.IsMultiDpColorable
      ![(7 * b + 1) / 2 - b, (7 * b + 1) / 2 - b, (7 * b + 1) / 2 - 2 * b,
        (7 * b + 1) / 2, (7 * b + 1) / 2 - b, (7 * b + 1) / 2,
        (7 * b + 1) / 2 - 2 * b, (7 * b + 1) / 2 - b,
        (7 * b + 1) / 2 - b, (7 * b + 1) / 2 - b]
      (fun _ ↦ b) := by
  classical
  let a₀ := (7 * b + 1) / 2
  let lo := b / 2
  let f₀ : Fin 10 → ℕ :=
    ![a₀ - b, a₀ - b, a₀ - 2 * b, a₀, a₀ - b, a₀, a₀ - 2 * b, a₀ - b, a₀ - b, a₀ - b]
  let f₁ : Fin 10 → ℕ :=
    ![a₀ - b, a₀ - b - lo, a₀ - 2 * b - lo, a₀ - lo, a₀ - b, a₀,
      a₀ - 2 * b, a₀ - b - lo, a₀ - b, a₀ - b]
  let g₁ : Fin 10 → ℕ := ![b, b, b, b - lo, b, b, b, b, b, b]
  let f₂ : Fin 10 → ℕ :=
    ![a₀ - b - lo, a₀ - b - lo, a₀ - 2 * b - lo, a₀ - lo, a₀ - b, a₀ - lo,
      a₀ - 2 * b - lo, a₀ - b - 2 * lo, a₀ - b, a₀ - b]
  let g₂ : Fin 10 → ℕ := ![b, b, b, b - lo, b, b - lo, b, b, b, b]
  let f₃ : Fin 10 → ℕ :=
    ![a₀ - 2 * b, 0, a₀ - 2 * b - lo, a₀ - b, 0, a₀ - b,
      a₀ - 2 * b - lo, a₀ - 2 * b - lo, a₀ - 2 * b + lo, 0]
  let g₃ : Fin 10 → ℕ := ![lo, 0, b, b - lo, 0, b - lo, b, b, lo, 0]
  intro C ℋ hcov
  refine (choose_avoid_step3_fin10 (H := fig9b09OneGraph) b 0 (by decide) f₀ f₁ g₁
    ![false, true, true, true, false, false, false, true, false, false] (by decide)
    (by dsimp [f₀, a₀]; omega) (fun v ↦ by fin_cases v <;> dsimp [f₀, f₁, a₀, lo] <;> omega)
    (fun v ↦ by fin_cases v <;> dsimp [g₁, lo] <;> omega) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_induce_of_choose_avoid_nbr (G := fig9b09OneGraph) (S := Set.univ)
    (u := 5) trivial (w := 4) trivial (by decide) (s := lo) (f := f₁) (g := g₁)
    (f' := f₂) (g' := g₂) (by dsimp [g₁, lo]; omega) (by dsimp [f₁, a₀, lo]; omega)
    (fun v _ ↦ by
      fin_cases v <;> (
        dsimp only
        repeat (first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)])
        dsimp [f₁, f₂, a₀, lo]; omega))
    (fun v _ ↦ by fin_cases v <;> simp [g₁, g₂]) ?_) ℋ₁ hcov₁
  let S₀ : Set (Fin 10) := Set.univ
  let S₁ : Set (Fin 10) := (↑({0, 1, 2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₂ : Set (Fin 10) := (↑({0, 2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₃ : Set (Fin 10) := (↑({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 10)) : Set (Fin 10))
  let S₄ : Set (Fin 10) := (↑({2, 3, 5, 6, 7, 8} : Finset (Fin 10)) : Set (Fin 10))
  let S₅ : Set (Fin 10) := (↑({2, 3, 5, 6, 7} : Finset (Fin 10)) : Set (Fin 10))
  let S₆ : Set (Fin 10) := (↑({2, 5, 6, 7} : Finset (Fin 10)) : Set (Fin 10))
  let S₇ : Set (Fin 10) := (↑({2, 6, 7} : Finset (Fin 10)) : Set (Fin 10))
  intro C₂ ℋ₂ hcov₂
  refine (isMultiDpColorable_induce_erase_to (S := S₀) (S' := S₁) (v₀ := 4) trivial
    (by ext x; fin_cases x <;> simp [S₀, S₁]) ?_ ?_) ℋ₂ hcov₂
  · have hsub : (fig9b09OneGraph.neighborFinset 4).filter (· ∈ S₁) ⊆ {1, 5} := fun w hw ↦ by
      have hadj := (fig9b09OneGraph.mem_neighborFinset 4 w).mp (Finset.mem_filter.mp hw).1
      fin_cases w <;> (first | exact absurd hadj (by decide) | simp)
    have hsum : ∑ w ∈ (fig9b09OneGraph.neighborFinset 4).filter (· ∈ S₁), g₂ w ≤ b + (b - lo) :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₂])
    change ∑ w ∈ (fig9b09OneGraph.neighborFinset 4).filter (· ∈ S₁), g₂ w + g₂ 4 ≤ f₂ 4
    have hfg : g₂ 4 = b ∧ f₂ 4 = a₀ - b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₃ ℋ₃ hcov₃
  refine (isMultiDpColorable_induce_erase_to (S := S₁) (S' := S₂) (v₀ := 1) (by simp [S₁])
    (by ext x; fin_cases x <;> simp [S₁, S₂]) ?_ ?_) ℋ₃ hcov₃
  · have hsub : (fig9b09OneGraph.neighborFinset 1).filter (· ∈ S₂) ⊆ {3} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09OneGraph.mem_neighborFinset 1 w).mp hadj
      dsimp only [S₂] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09OneGraph.neighborFinset 1).filter (· ∈ S₂), g₂ w ≤ b - lo :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₂])
    change ∑ w ∈ (fig9b09OneGraph.neighborFinset 1).filter (· ∈ S₂), g₂ w + g₂ 1 ≤ f₂ 1
    have hfg : g₂ 1 = b ∧ f₂ 1 = a₀ - b - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₄ ℋ₄ hcov₄
  refine (isMultiDpColorable_induce_of_cut_threePath_ends (G := fig9b09OneGraph) (S := S₂)
    (S' := S₃) (v₁ := 0) (v₂ := 9) (v₃ := 8) (by simp [S₂]) (by simp [S₂]) (by simp [S₂])
    (by ext x; fin_cases x <;> simp [S₂, S₃]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun w _ hadj ↦ by revert w hadj; decide)
    (p := b - lo) (f := f₂) (g := g₂) (f' := f₃) (g' := g₃)
    (by dsimp [g₂, lo]; omega) (by dsimp [g₂, lo]; omega)
    (fun v hv ↦ by
      rcases hv with rfl | rfl | rfl <;> dsimp [f₂, g₂, a₀, lo] <;> omega)
    (by dsimp [f₂, a₀, lo]; omega) (by dsimp [f₂, g₂, a₀, lo]; omega)
    (fun v hv ↦ by
      rcases (by simpa [S₃] using hv :
          v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
        repeat (first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)])
        dsimp [f₂, f₃, a₀, lo]; omega))
    (fun v hv ↦ by
      rcases (by simpa [S₃] using hv :
          v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
        repeat (first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)])
        dsimp [g₂, g₃, lo]; omega))
    ?_) ℋ₄ hcov₄
  intro C₅ ℋ₅ hcov₅
  refine (isMultiDpColorable_induce_erase_to (S := S₃) (S' := S₄) (v₀ := 0) (by simp [S₃])
    (by ext x; fin_cases x <;> simp [S₃, S₄]) ?_ ?_) ℋ₅ hcov₅
  · have hsub : (fig9b09OneGraph.neighborFinset 0).filter (· ∈ S₄) ⊆ {3, 5} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09OneGraph.mem_neighborFinset 0 w).mp hadj
      dsimp only [S₄] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09OneGraph.neighborFinset 0).filter (· ∈ S₄), g₃ w ≤
        (b - lo) + (b - lo) :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₃])
    change ∑ w ∈ (fig9b09OneGraph.neighborFinset 0).filter (· ∈ S₄), g₃ w + g₃ 0 ≤ f₃ 0
    have hfg : g₃ 0 = lo ∧ f₃ 0 = a₀ - 2 * b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₆ ℋ₆ hcov₆
  refine (isMultiDpColorable_induce_erase_to (S := S₄) (S' := S₅) (v₀ := 8) (by simp [S₄])
    (by ext x; fin_cases x <;> simp [S₄, S₅]) ?_ ?_) ℋ₆ hcov₆
  · have hsub : (fig9b09OneGraph.neighborFinset 8).filter (· ∈ S₅) ⊆ {7} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09OneGraph.mem_neighborFinset 8 w).mp hadj
      dsimp only [S₅] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09OneGraph.neighborFinset 8).filter (· ∈ S₅), g₃ w ≤ b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₃])
    change ∑ w ∈ (fig9b09OneGraph.neighborFinset 8).filter (· ∈ S₅), g₃ w + g₃ 8 ≤ f₃ 8
    have hfg : g₃ 8 = lo ∧ f₃ 8 = a₀ - 2 * b + lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₇ ℋ₇ hcov₇
  refine (isMultiDpColorable_induce_erase_to (S := S₅) (S' := S₆) (v₀ := 3) (by simp [S₅])
    (by ext x; fin_cases x <;> simp [S₅, S₆]) ?_ ?_) ℋ₇ hcov₇
  · have hsub : (fig9b09OneGraph.neighborFinset 3).filter (· ∈ S₆) ⊆ {2, 7} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09OneGraph.mem_neighborFinset 3 w).mp hadj
      dsimp only [S₆] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09OneGraph.neighborFinset 3).filter (· ∈ S₆), g₃ w ≤ b + b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₃])
    change ∑ w ∈ (fig9b09OneGraph.neighborFinset 3).filter (· ∈ S₆), g₃ w + g₃ 3 ≤ f₃ 3
    have hfg : g₃ 3 = b - lo ∧ f₃ 3 = a₀ - b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₈ ℋ₈ hcov₈
  refine (isMultiDpColorable_induce_erase_to (S := S₆) (S' := S₇) (v₀ := 5) (by simp [S₆])
    (by ext x; fin_cases x <;> simp [S₆, S₇]) ?_ ?_) ℋ₈ hcov₈
  · have hsub : (fig9b09OneGraph.neighborFinset 5).filter (· ∈ S₇) ⊆ {6, 7} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09OneGraph.mem_neighborFinset 5 w).mp hadj
      dsimp only [S₇] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09OneGraph.neighborFinset 5).filter (· ∈ S₇), g₃ w ≤ b + b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₃])
    change ∑ w ∈ (fig9b09OneGraph.neighborFinset 5).filter (· ∈ S₇), g₃ w + g₃ 5 ≤ f₃ 5
    have hfg : g₃ 5 = b - lo ∧ f₃ 5 = a₀ - b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₉ ℋ₉ hcov₉
  exact (isMultiDpColorable_induce_of_edgeless
    (fun u hu v hv hadj ↦ by
      dsimp only [S₇] at hu hv; rw [Finset.mem_coe] at hu hv
      revert u v hu hv hadj; decide)
    (fun u hu ↦ by
      rcases (by simpa [S₇] using hu : u = 2 ∨ u = 6 ∨ u = 7) with rfl | rfl | rfl <;>
        (dsimp [f₃, g₃, a₀, lo]; omega))) ℋ₉ hcov₉

/-- Canonical `(0, 9)`-chorded Figure 9 `(b)` with matching chords `1–4`, `2–6` is
`(f₀, b)`-DP-colorable. -/
theorem isMultiDpColorable_fig9b09Two {b : ℕ} (hb : 2 ≤ b) :
    fig9b09TwoGraph.IsMultiDpColorable
      ![(7 * b + 1) / 2 - b, (7 * b + 1) / 2 - b, (7 * b + 1) / 2 - b, (7 * b + 1) / 2,
        (7 * b + 1) / 2 - b, (7 * b + 1) / 2, (7 * b + 1) / 2 - b, (7 * b + 1) / 2 - b,
        (7 * b + 1) / 2 - b, (7 * b + 1) / 2 - b]
      (fun _ ↦ b) := by
  classical
  let a₀ := (7 * b + 1) / 2
  let lo := b / 2
  let f₀ : Fin 10 → ℕ :=
    ![a₀ - b, a₀ - b, a₀ - b, a₀, a₀ - b, a₀, a₀ - b, a₀ - b, a₀ - b, a₀ - b]
  let f₁ : Fin 10 → ℕ :=
    ![a₀ - b - lo, a₀ - b, a₀ - b - lo, a₀ - lo, a₀ - b, a₀,
      a₀ - b, a₀ - b - lo, a₀ - b, a₀ - b]
  let g₁ : Fin 10 → ℕ := ![b, b, b, b - lo, b, b, b, b, b, b]
  let f₂ : Fin 10 → ℕ :=
    ![a₀ - b - lo, 0, a₀ - b - lo, a₀ - lo, 0, a₀ - lo,
      a₀ - b - lo, a₀ - b - lo, a₀ - b, a₀ - b]
  let g₂ : Fin 10 → ℕ := ![b, 0, b, b - lo, 0, b, b - lo, b, b, b]
  let S₀ : Set (Fin 10) := Set.univ
  let S₁ : Set (Fin 10) := (↑({0, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₂ : Set (Fin 10) := (↑({0, 2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₃ : Set (Fin 10) := (↑({0, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₄ : Set (Fin 10) := (↑({0, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₅ : Set (Fin 10) := (↑({0, 5, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₆ : Set (Fin 10) := (↑({0, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₇ : Set (Fin 10) := (↑({7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₈ : Set (Fin 10) := (↑({8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₉ : Set (Fin 10) := (↑({9} : Finset (Fin 10)) : Set (Fin 10))
  intro C ℋ hcov
  refine (choose_avoid_step3_fin10 (H := fig9b09TwoGraph) b 1 (by decide) f₀ f₁ g₁
    ![true, false, true, true, false, false, false, true, false, false] (by decide)
    (by dsimp [f₀, a₀]; omega) (fun v ↦ by fin_cases v <;> dsimp [f₀, f₁, a₀, lo] <;> omega)
    (fun v ↦ by fin_cases v <;> dsimp [g₁, lo] <;> omega) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_induce_erase_to (S := S₀) (S' := S₁) (v₀ := 1) trivial
    (by ext x; fin_cases x <;> simp [S₀, S₁]) ?_ ?_) ℋ₁ hcov₁
  · have hsub : (fig9b09TwoGraph.neighborFinset 1).filter (· ∈ S₁) ⊆ {3, 4} := fun w hw ↦ by
      have hadj := (fig9b09TwoGraph.mem_neighborFinset 1 w).mp (Finset.mem_filter.mp hw).1
      fin_cases w <;> (first | exact absurd hadj (by decide) | simp)
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 1).filter (· ∈ S₁), g₁ w ≤ (b - lo) + b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₁])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 1).filter (· ∈ S₁), g₁ w + g₁ 1 ≤ f₁ 1
    have hfg : g₁ 1 = b ∧ f₁ 1 = a₀ - b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₂ ℋ₂ hcov₂
  refine (isMultiDpColorable_induce_erase_to (S := S₁) (S' := S₂) (v₀ := 4) (by simp [S₁])
    (by ext x; fin_cases x <;> simp [S₁, S₂]) ?_ ?_) ℋ₂ hcov₂
  · have hsub : (fig9b09TwoGraph.neighborFinset 4).filter (· ∈ S₂) ⊆ {5} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09TwoGraph.mem_neighborFinset 4 w).mp hadj
      dsimp only [S₂] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 4).filter (· ∈ S₂), g₁ w ≤ b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₁])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 4).filter (· ∈ S₂), g₁ w + g₁ 4 ≤ f₁ 4
    have hfg : g₁ 4 = b ∧ f₁ 4 = a₀ - b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₃ ℋ₃ hcov₃
  refine (isMultiDpColorable_induce_of_choose_avoid_nbr (G := fig9b09TwoGraph) (S := S₂)
    (u := 6) (by simp [S₂]) (w := 2) (by simp [S₂]) (by decide)
    (s := lo) (f := f₁) (g := g₁) (f' := f₂) (g' := g₂)
    (by dsimp [g₁, lo]; omega) (by dsimp [f₁, a₀, lo]; omega)
    (fun v _ ↦ by
      fin_cases v <;> (
        dsimp only
        repeat (first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)])
        dsimp [f₁, f₂, a₀, lo]; omega))
    (fun v hv ↦ by fin_cases v <;> simp [S₂] at hv <;> simp [g₁, g₂]) ?_) ℋ₃ hcov₃
  intro C₄ ℋ₄ hcov₄
  refine (isMultiDpColorable_induce_erase_to (S := S₂) (S' := S₃) (v₀ := 2) (by simp [S₂])
    (by ext x; fin_cases x <;> simp [S₂, S₃]) ?_ ?_) ℋ₄ hcov₄
  · have hsub : (fig9b09TwoGraph.neighborFinset 2).filter (· ∈ S₃) ⊆ {3, 6} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09TwoGraph.mem_neighborFinset 2 w).mp hadj
      dsimp only [S₃] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 2).filter (· ∈ S₃), g₂ w ≤
        (b - lo) + (b - lo) :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₂])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 2).filter (· ∈ S₃), g₂ w + g₂ 2 ≤ f₂ 2
    have hfg : g₂ 2 = b ∧ f₂ 2 = a₀ - b - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₅ ℋ₅ hcov₅
  refine (isMultiDpColorable_induce_erase_to (S := S₃) (S' := S₄) (v₀ := 3) (by simp [S₃])
    (by ext x; fin_cases x <;> simp [S₃, S₄]) ?_ ?_) ℋ₅ hcov₅
  · have hsub : (fig9b09TwoGraph.neighborFinset 3).filter (· ∈ S₄) ⊆ {0, 7} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09TwoGraph.mem_neighborFinset 3 w).mp hadj
      dsimp only [S₄] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 3).filter (· ∈ S₄), g₂ w ≤ b + b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₂])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 3).filter (· ∈ S₄), g₂ w + g₂ 3 ≤ f₂ 3
    have hfg : g₂ 3 = b - lo ∧ f₂ 3 = a₀ - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₆ ℋ₆ hcov₆
  refine (isMultiDpColorable_induce_erase_to (S := S₄) (S' := S₅) (v₀ := 6) (by simp [S₄])
    (by ext x; fin_cases x <;> simp [S₄, S₅]) ?_ ?_) ℋ₆ hcov₆
  · have hsub : (fig9b09TwoGraph.neighborFinset 6).filter (· ∈ S₅) ⊆ {5} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09TwoGraph.mem_neighborFinset 6 w).mp hadj
      dsimp only [S₅] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 6).filter (· ∈ S₅), g₂ w ≤ b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₂])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 6).filter (· ∈ S₅), g₂ w + g₂ 6 ≤ f₂ 6
    have hfg : g₂ 6 = b - lo ∧ f₂ 6 = a₀ - b - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₇ ℋ₇ hcov₇
  refine (isMultiDpColorable_induce_erase_to (S := S₅) (S' := S₆) (v₀ := 5) (by simp [S₅])
    (by ext x; fin_cases x <;> simp [S₅, S₆]) ?_ ?_) ℋ₇ hcov₇
  · have hsub : (fig9b09TwoGraph.neighborFinset 5).filter (· ∈ S₆) ⊆ {0, 7} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09TwoGraph.mem_neighborFinset 5 w).mp hadj
      dsimp only [S₆] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 5).filter (· ∈ S₆), g₂ w ≤ b + b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by rw [Finset.sum_pair (by decide)]; simp [g₂])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 5).filter (· ∈ S₆), g₂ w + g₂ 5 ≤ f₂ 5
    have hfg : g₂ 5 = b ∧ f₂ 5 = a₀ - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₈ ℋ₈ hcov₈
  refine (isMultiDpColorable_induce_erase_to (S := S₆) (S' := S₇) (v₀ := 0) (by simp [S₆])
    (by ext x; fin_cases x <;> simp [S₆, S₇]) ?_ ?_) ℋ₈ hcov₈
  · have hsub : (fig9b09TwoGraph.neighborFinset 0).filter (· ∈ S₇) ⊆ {9} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09TwoGraph.mem_neighborFinset 0 w).mp hadj
      dsimp only [S₇] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 0).filter (· ∈ S₇), g₂ w ≤ b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₂])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 0).filter (· ∈ S₇), g₂ w + g₂ 0 ≤ f₂ 0
    have hfg : g₂ 0 = b ∧ f₂ 0 = a₀ - b - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₉ ℋ₉ hcov₉
  refine (isMultiDpColorable_induce_erase_to (S := S₇) (S' := S₈) (v₀ := 7) (by simp [S₇])
    (by ext x; fin_cases x <;> simp [S₇, S₈]) ?_ ?_) ℋ₉ hcov₉
  · have hsub : (fig9b09TwoGraph.neighborFinset 7).filter (· ∈ S₈) ⊆ {8} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09TwoGraph.mem_neighborFinset 7 w).mp hadj
      dsimp only [S₈] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 7).filter (· ∈ S₈), g₂ w ≤ b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₂])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 7).filter (· ∈ S₈), g₂ w + g₂ 7 ≤ f₂ 7
    have hfg : g₂ 7 = b ∧ f₂ 7 = a₀ - b - lo := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₁₀ ℋ₁₀ hcov₁₀
  refine (isMultiDpColorable_induce_erase_to (S := S₈) (S' := S₉) (v₀ := 8) (by simp [S₈])
    (by ext x; fin_cases x <;> simp [S₈, S₉]) ?_ ?_) ℋ₁₀ hcov₁₀
  · have hsub : (fig9b09TwoGraph.neighborFinset 8).filter (· ∈ S₉) ⊆ {9} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have hadj' := (fig9b09TwoGraph.mem_neighborFinset 8 w).mp hadj
      dsimp only [S₉] at hmem; rw [Finset.mem_coe] at hmem
      revert w hadj' hmem; decide
    have hsum : ∑ w ∈ (fig9b09TwoGraph.neighborFinset 8).filter (· ∈ S₉), g₂ w ≤ b :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simp [g₂])
    change ∑ w ∈ (fig9b09TwoGraph.neighborFinset 8).filter (· ∈ S₉), g₂ w + g₂ 8 ≤ f₂ 8
    have hfg : g₂ 8 = b ∧ f₂ 8 = a₀ - b := ⟨rfl, rfl⟩
    rw [hfg.1, hfg.2]; dsimp [a₀, lo] at hsum ⊢; omega
  intro C₁₁ ℋ₁₁ hcov₁₁
  exact (isMultiDpColorable_induce_of_edgeless
    (fun u hu v hv hadj ↦ by
      dsimp only [S₉] at hu hv; rw [Finset.mem_coe] at hu hv
      revert u v hu hv hadj; decide)
    (fun u hu ↦ by
      have : u = 9 := by simpa [S₉] using hu
      subst u; dsimp [f₂, g₂, a₀, lo]; omega)) ℋ₁₁ hcov₁₁

end Papers.arxiv_2201_12028
