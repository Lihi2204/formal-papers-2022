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

public import Papers.arxiv_2201_12028.Fig9Helpers

/-!
# Figure 9 Reduction Gadgets (`(a)`, `(c)`, `(d)`, `(e)`)

Flat induced-subgraph DP-colorability reductions for Figure 9 configurations `(a)`, `(c)`, `(d)`
(both unchorded and chorded `v₄–v₇`), and `(e)` of Zhou–Zhu under arbitrary allowed chords and
general `(a, b)` satisfying `7 * b ≤ 2 * a`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.isMultiDpColorable_of_induce_univ`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_color_singleton`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_threePath_reduce_peel`: reusable flat
  reduction wrappers on `G.induce S`.
* `Papers.arxiv_2201_12028.fig9aBaseGraph`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_fig9a`: Figure 9 `(a)` with allowed chords
  between `{v₁, v₃}` and `{v₄, v₆}`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_fig9c`: Figure 9 `(c)` via `cor4p3p3pRightGraph`.
* `Papers.arxiv_2201_12028.fig9dChordGraph`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_fig9d_no_chord`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_fig9d_chord`: Figure 9 `(d)` without and with
  chord `v₄–v₇`.
* `Papers.arxiv_2201_12028.fig9eGraph`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_fig9e`: Figure 9 `(e)`.

## Source correspondence

Supports Lemma 4.8 in `2021-10-16.tex`:
* Lines 789–825 and Figures `1.png` `(a)`, `2.png` `(c)`, `3.png` `(d)`, `(e)`.

## Formalization notes

See `Papers/arxiv_2201_12028/README.md` (`## Formalization Notes`) regarding allowed chords
omitted by line 808 of the paper.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### Reusable Flat `G.induce S` Reduction Helpers -/

section FlatHelpers

/-- Equivalence between `G` and `G.induce Set.univ`. -/
private def isoInduceUniv {V : Type*} (G : SimpleGraph V) : G ≃g G.induce (Set.univ : Set V) where
  toFun v := ⟨v, trivial⟩
  invFun u := u.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Transfer `(G.induce Set.univ).IsMultiDpColorable` back to `G.IsMultiDpColorable`. -/
theorem isMultiDpColorable_of_induce_univ {V : Type*} {G : SimpleGraph V} {f g : V → ℕ}
    (hInd : (G.induce (Set.univ : Set V)).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1)) :
    G.IsMultiDpColorable f g :=
  fun ℋ hcov ↦
    ((SimpleGraph.Iso.isMultiDpColorable_iff (isoInduceUniv G)
      (f := fun u ↦ f u.1) (g := fun u ↦ g u.1)).mpr hInd) ℋ hcov

/-- Color a single vertex `u ∈ S` first with `g u` colors (`g u ≤ f u`) and subtract `g u` from
the list sizes of its neighbors in `S \ {u}`. -/
theorem isMultiDpColorable_induce_of_color_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {u : V} (hu : u ∈ S)
    {f g f' : V → ℕ} (hle : g u ≤ f u)
    (hf' : ∀ v ∈ S \ {u}, f' v ≤ if G.Adj v u then f v - g u else f v)
    (hST : (G.induce (S \ {u})).IsMultiDpColorable (fun v ↦ f' v.1) (fun v ↦ g v.1)) :
    (G.induce S).IsMultiDpColorable (fun v ↦ f v.1) (fun v ↦ g v.1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro C ℋ hcov
  refine (isMultiDpColorable_induce_of_color_subset ({u} : Set V) S
    (Set.singleton_subset_iff.mpr hu) (f := f) (g := g) (f' := f') (fun v hv ↦ ?_)
    (isMultiDpColorable_induce_of_edgeless
      (fun x hx y hy hxy ↦ by
        rw [Set.mem_singleton_iff] at hx hy; rw [hx, hy] at hxy; exact G.loopless.irrefl _ hxy)
      (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hle))
    hST) ℋ hcov
  have hsub : (G.neighborFinset v).filter (· ∈ ({u} : Set V)) ⊆
      if G.Adj v u then {u} else ∅ := fun w hw ↦ by
    obtain ⟨hadj, hwu⟩ := Finset.mem_filter.mp hw
    rw [Set.mem_singleton_iff] at hwu; rw [hwu] at hadj ⊢
    have hvw : G.Adj v u := (G.mem_neighborFinset v u).mp hadj
    simp [hvw]
  have hsum : ∑ w ∈ (G.neighborFinset v).filter (· ∈ ({u} : Set V)), g w ≤
      if G.Adj v u then g u else 0 := by
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    split_ifs <;> simp
  refine (hf' v hv).trans ?_
  convert Nat.sub_le_sub_left hsum (f v) using 1
  by_cases hadj : G.Adj v u <;> simp [hadj]

/-- Flat Corollary 2.7 reduction along an induced `3`-path `v₁ — v₂ — v₃` in `S` whose endpoints
have target `g v₁ = g v₃ = k` and whose midpoint `v₂` has no other neighbors in `S`, immediately
deleting all three vertices `{v₁, v₂, v₃}` from `S`. -/
theorem isMultiDpColorable_induce_of_threePath_reduce_peel {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {v₁ v₂ v₃ : V}
    (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hv₃ : v₃ ∈ S)
    (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) (h13 : v₁ ≠ v₃)
    (hadj12 : G.Adj v₁ v₂) (hadj23 : G.Adj v₂ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hiso2 : ∀ w ∈ S, G.Adj v₂ w → w = v₁ ∨ w = v₃)
    {k : ℕ} {f g f' : V → ℕ}
    (hg1 : g v₁ = k) (hg3 : g v₃ = k) (hgf : ∀ v ∈ S, g v ≤ f v)
    (hsumf : f v₂ + k ≤ f v₁ + f v₃) (hmid : g v₂ ≤ f v₂ - k)
    (hf' : ∀ v ∈ S \ {v₁, v₂, v₃}, f' v ≤
      f v - k * ((if G.Adj v v₁ then 1 else 0) + (if G.Adj v v₃ then 1 else 0)))
    (hred : (G.induce (S \ {v₁, v₂, v₃})).IsMultiDpColorable
      (fun u ↦ f' u.1) (fun u ↦ g u.1)) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let s₁ : S := ⟨v₁, hv₁⟩; let s₂ : S := ⟨v₂, hv₂⟩; let s₃ : S := ⟨v₃, hv₃⟩
  have hs12 : s₁ ≠ s₂ := fun h ↦ h12 (congrArg Subtype.val h)
  have hs23 : s₂ ≠ s₃ := fun h ↦ h23 (congrArg Subtype.val h)
  have hs13 : s₁ ≠ s₃ := fun h ↦ h13 (congrArg Subtype.val h)
  let f₁ := threePathReduceListSize (G.induce S) s₁ s₂ s₃ k (fun u ↦ f u.1)
  let g₁ := threePathReduceTargetSize s₁ s₃ k (fun u ↦ g u.1)
  let f₁' : V → ℕ := fun v ↦ if hv : v ∈ S then f₁ ⟨v, hv⟩ else 0
  let g₁' : V → ℕ := fun v ↦ if hv : v ∈ S then g₁ ⟨v, hv⟩ else 0
  have hf₁'_eq : (fun u : S ↦ f₁ u) = (fun u : S ↦ f₁' u.1) := funext fun u ↦ by simp [f₁', u.2]
  have hg₁'_eq : (fun u : S ↦ g₁ u) = (fun u : S ↦ g₁' u.1) := funext fun u ↦ by simp [g₁', u.2]
  have hdel : (G.induce (S \ {v₁, v₂, v₃})).IsMultiDpColorable
      (fun u ↦ f₁' u.1) (fun u ↦ g₁' u.1) := by
    refine IsMultiDpColorable.mono_right (fun u ↦ ?_)
      (IsMultiDpColorable.mono_left (fun u ↦ ?_) hred)
    · have hu1 : u.1 ≠ v₁ := fun h ↦ u.2.2 (Or.inl h)
      have hu3 : u.1 ≠ v₃ := fun h ↦ u.2.2 (Or.inr (Or.inr h))
      have hne1 : (⟨u.1, u.2.1⟩ : S) ≠ s₁ := fun h ↦ hu1 (congrArg Subtype.val h)
      have hne3 : (⟨u.1, u.2.1⟩ : S) ≠ s₃ := fun h ↦ hu3 (congrArg Subtype.val h)
      simp [g₁', u.2.1, g₁, hne1, hne3]
    · have hu1 : u.1 ≠ v₁ := fun h ↦ u.2.2 (Or.inl h)
      have hu2 : u.1 ≠ v₂ := fun h ↦ u.2.2 (Or.inr (Or.inl h))
      have hu3 : u.1 ≠ v₃ := fun h ↦ u.2.2 (Or.inr (Or.inr h))
      have hne1 : (⟨u.1, u.2.1⟩ : S) ≠ s₁ := fun h ↦ hu1 (congrArg Subtype.val h)
      have hne2 : (⟨u.1, u.2.1⟩ : S) ≠ s₂ := fun h ↦ hu2 (congrArg Subtype.val h)
      have hne3 : (⟨u.1, u.2.1⟩ : S) ≠ s₃ := fun h ↦ hu3 (congrArg Subtype.val h)
      refine (hf' u.1 u.2).trans ?_
      simp only [f₁', u.2.1, ↓reduceDIte]
      dsimp only [f₁]
      rw [threePathReduceListSize_of_ne_mid hne2]
      simp only [hne1, hne3, false_or]
      exact le_rfl
  have hS_eq : ((S \ {v₁}) \ {v₃}) \ {v₂} = S \ {v₁, v₂, v₃} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  let heqv : (G.induce (((S \ {v₁}) \ {v₃}) \ {v₂})) ≃g G.induce (S \ {v₁, v₂, v₃}) :=
    { toFun := fun u ↦ ⟨u.1, hS_eq ▸ u.2⟩
      invFun := fun u ↦ ⟨u.1, hS_eq.symm ▸ u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hdel' : (G.induce (((S \ {v₁}) \ {v₃}) \ {v₂})).IsMultiDpColorable
      (fun u ↦ f₁' u.1) (fun u ↦ g₁' u.1) := by
    intro C' ℋ' hcov'
    have hf_eq : (fun u : ↥(S \ {v₁, v₂, v₃}) ↦ f₁' u.1) ∘ heqv =
        fun u : ↥(((S \ {v₁}) \ {v₃}) \ {v₂}) ↦ f₁' u.1 := by funext u; rfl
    have hg_eq : (fun u : ↥(S \ {v₁, v₂, v₃}) ↦ g₁' u.1) ∘ heqv =
        fun u : ↥(((S \ {v₁}) \ {v₃}) \ {v₂}) ↦ g₁' u.1 := by funext u; rfl
    rw [← hf_eq] at hcov'
    rw [← hg_eq]
    exact ((SimpleGraph.Iso.isMultiDpColorable_iff heqv
      (f := fun u ↦ f₁' u.1) (g := fun u ↦ g₁' u.1)).mpr hdel) ℋ' hcov'
  have hpeel2 : (G.induce ((S \ {v₁}) \ {v₃})).IsMultiDpColorable
      (fun u ↦ f₁' u.1) (fun u ↦ g₁' u.1) := by
    intro C₂ ℋ₂ hcov₂
    refine (isMultiDpColorable_induce_of_erase_safe (G := G) (S := (S \ {v₁}) \ {v₃})
      (v₀ := v₂) ⟨⟨hv₂, h12.symm⟩, h23⟩ ?_ hdel') ℋ₂ hcov₂
    have hEmp : ((G.neighborFinset v₂).filter (· ∈ ((S \ {v₁}) \ {v₃}) \ {v₂})) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun w hw ↦ by
        obtain ⟨hadj, ⟨⟨hwS, hw1⟩, hw3⟩, hw2⟩ := Finset.mem_filter.mp hw
        rcases hiso2 w hwS ((G.mem_neighborFinset v₂ w).mp hadj) with rfl | rfl
        exacts [hw1 rfl, hw3 rfl]
    rw [hEmp, Finset.sum_empty, zero_add]
    have hg1_v2 : g₁' v₂ = g v₂ := by
      simp [g₁', hv₂, g₁, s₁, s₂, s₃, hs12.symm, hs23]
    have hf1_v2 : f₁' v₂ = f v₂ - k := by simp [f₁', hv₂, f₁, s₂]
    rw [hg1_v2, hf1_v2]; exact hmid
  have hpeel3 : (G.induce (S \ {v₁})).IsMultiDpColorable
      (fun u ↦ f₁' u.1) (fun u ↦ g₁' u.1) := by
    intro C₃ ℋ₃ hcov₃
    refine (isMultiDpColorable_induce_of_target_zero (G := G) (S := S \ {v₁}) (u := v₃)
      ⟨hv₃, h13.symm⟩ ?_ hpeel2) ℋ₃ hcov₃
    simp [g₁', hv₃, g₁, s₃, hg3]
  have hpeel1 : (G.induce S).IsMultiDpColorable (fun u ↦ f₁' u.1) (fun u ↦ g₁' u.1) := by
    intro C₁ ℋ₁ hcov₁
    refine (isMultiDpColorable_induce_of_target_zero (G := G) (S := S) (u := v₁) hv₁ ?_ hpeel3)
      ℋ₁ hcov₁
    simp [g₁', hv₁, g₁, s₁, hg1]
  rw [← hf₁'_eq, ← hg₁'_eq] at hpeel1
  intro C ℋ hcov
  exact (isMultiDpColorable_of_threePath_reduce (G := G.induce S)
    hs12 hs23 hs13 hadj12 hadj23 hn13 (k := k)
    (f := fun u ↦ f u.1) (g := fun u ↦ g u.1) (by simp [s₁, hg1]) (by simp [s₃, hg3])
    (fun u ↦ hgf u.1 u.2) hsumf hpeel1) ℋ hcov

end FlatHelpers

/-! ### Figure 9 `(a)` -/

section Fig9a

/-- Base `9`-vertex graph of Figure 9 `(a)` (`0..8 ↔ v₁..v₉`), with edges
`0–1, 2–1, 1–8, 3–4, 5–4, 4–8, 6–8, 7–8`. -/
def fig9aBaseGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 1) ∨ s(u, v) = s(1, 8) ∨ s(u, v) = s(3, 4) ∨
      s(u, v) = s(5, 4) ∨ s(u, v) = s(4, 8) ∨ s(u, v) = s(6, 8) ∨ s(u, v) = s(7, 8)
  symm := ⟨fun _ _ h ↦ by rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem fig9aBaseGraph_adj (u v : Fin 9) :
    fig9aBaseGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 1) ∨ s(u, v) = s(1, 8) ∨ s(u, v) = s(3, 4) ∨
        s(u, v) = s(5, 4) ∨ s(u, v) = s(4, 8) ∨ s(u, v) = s(6, 8) ∨ s(u, v) = s(7, 8) :=
  Iff.rfl

instance instDecidableRelFig9aBaseGraphAdj : DecidableRel fig9aBaseGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig9aBaseGraph_adj u v).symm

/-- Reducibility of Figure 9 `(a)` in unified `(a, b)` form (`7 * b ≤ 2 * a`), allowing any
matching of chords between `{0, 2}` and `{3, 5}` (`v₁, v₃` and `v₄, v₆`). -/
theorem isMultiDpColorable_fig9a {H : SimpleGraph (Fin 9)} [DecidableRel H.Adj]
    (hsub : fig9aBaseGraph ≤ H)
    (hchord : ∀ u v : Fin 9, H.Adj u v → fig9aBaseGraph.Adj u v ∨
      (u ∈ ({0, 2} : Finset (Fin 9)) ∧ v ∈ ({3, 5} : Finset (Fin 9))) ∨
      (v ∈ ({0, 2} : Finset (Fin 9)) ∧ u ∈ ({3, 5} : Finset (Fin 9))))
    (hdeg35 : ∀ v ∈ ({3, 5} : Finset (Fin 9)),
      ((Finset.univ.filter fun u : Fin 9 ↦ u ∈ ({0, 2} : Finset (Fin 9)) ∧ H.Adj u v).card ≤ 1))
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f : Fin 9 → ℕ}
    (hf1 : a - b ≤ f 1) (hf4 : a - b ≤ f 4) (hf8 : a ≤ f 8) (hflo : ∀ i, a - 2 * b ≤ f i)
    (hf35 : ∀ v ∈ ({3, 5} : Finset (Fin 9)),
      (∃ u ∈ ({0, 2} : Finset (Fin 9)), H.Adj u v) → a - b ≤ f v) :
    H.IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  let a₀ := (7 * b + 1) / 2
  have ha₀ : a₀ ≤ a := by omega
  let hasC : Fin 9 → Bool := fun i ↦
    if i ∈ ({3, 5} : Finset (Fin 9)) then
      decide (∃ u ∈ ({0, 2} : Finset (Fin 9)), H.Adj u i)
    else false
  let f₀ : Fin 9 → ℕ := fun i ↦
    if i = 8 then a₀ else if i = 1 ∨ i = 4 ∨ hasC i then a₀ - b else a₀ - 2 * b
  have hf₀_le : ∀ i, f₀ i ≤ f i := fun i ↦ by
    rcases (by revert i; decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hf0 : f₀ 0 = a₀ - 2 * b := by simp [f₀, hasC]
      rw [hf0]; exact (Nat.sub_le_sub_right ha₀ (2 * b)).trans (hflo 0)
    · have hf01 : f₀ 1 = a₀ - b := by simp [f₀]
      rw [hf01]; exact (Nat.sub_le_sub_right ha₀ b).trans hf1
    · have hf02' : f₀ 2 = a₀ - 2 * b := by simp [f₀, hasC]
      rw [hf02']; exact (Nat.sub_le_sub_right ha₀ (2 * b)).trans (hflo 2)
    · by_cases h3 : H.Adj 0 3 ∨ H.Adj 2 3
      · have hf03 : f₀ 3 = a₀ - b := by simp [f₀, hasC, h3]
        rw [hf03]; exact (Nat.sub_le_sub_right ha₀ b).trans (hf35 3 (by decide) (by simpa using h3))
      · have hf03 : f₀ 3 = a₀ - 2 * b := by simp [f₀, hasC, h3]
        rw [hf03]; exact (Nat.sub_le_sub_right ha₀ (2 * b)).trans (hflo 3)
    · have hf04 : f₀ 4 = a₀ - b := by simp [f₀]
      rw [hf04]; exact (Nat.sub_le_sub_right ha₀ b).trans hf4
    · by_cases h5 : H.Adj 0 5 ∨ H.Adj 2 5
      · have hf05 : f₀ 5 = a₀ - b := by simp [f₀, hasC, h5]
        rw [hf05]; exact (Nat.sub_le_sub_right ha₀ b).trans (hf35 5 (by decide) (by simpa using h5))
      · have hf05 : f₀ 5 = a₀ - 2 * b := by simp [f₀, hasC, h5]
        rw [hf05]; exact (Nat.sub_le_sub_right ha₀ (2 * b)).trans (hflo 5)
    · have hf06 : f₀ 6 = a₀ - 2 * b := by simp [f₀, hasC]
      rw [hf06]; exact (Nat.sub_le_sub_right ha₀ (2 * b)).trans (hflo 6)
    · have hf07 : f₀ 7 = a₀ - 2 * b := by simp [f₀, hasC]
      rw [hf07]; exact (Nat.sub_le_sub_right ha₀ (2 * b)).trans (hflo 7)
    · simp only [f₀, ↓reduceIte]; exact ha₀.trans hf8
  intro C ℋ hcov
  refine IsMultiDpColorable.mono_left hf₀_le (isMultiDpColorable_of_induce_univ ?_) ℋ hcov
  let s := b / 2
  let f₁ : Fin 9 → ℕ := fun i ↦
    if i = 8 then a₀ - s else if i = 1 ∨ i = 4 then a₀ - b - s else f₀ i
  let g₁ : Fin 9 → ℕ := fun i ↦ if i = 8 then b - s else b
  have hn8 : ∀ v : Fin 9, v ≠ 1 → v ≠ 4 → v ≠ 6 → v ≠ 7 → ¬ H.Adj 8 v :=
    fun v h1 h4 h6 h7 hadj ↦ by
      rcases hchord 8 v hadj with hb | ⟨ha, _⟩ | ⟨_, hb⟩
      · fin_cases v <;> simp at h1 h4 h6 h7 hb
      · simp at ha
      · simp at hb
  have h80 := hn8 0 (by decide) (by decide) (by decide) (by decide)
  have h82 := hn8 2 (by decide) (by decide) (by decide) (by decide)
  have h83 := hn8 3 (by decide) (by decide) (by decide) (by decide)
  have h85 := hn8 5 (by decide) (by decide) (by decide) (by decide)
  have hf₀_8 : f₀ 8 = a₀ := by simp [f₀]
  have hf₀_1 : f₀ 1 = a₀ - b := by simp [f₀]
  have hf₀_4 : f₀ 4 = a₀ - b := by simp [f₀]
  have hf₀_6 : f₀ 6 = a₀ - 2 * b := by simp [f₀, hasC]
  have hf₀_7 : f₀ 7 = a₀ - 2 * b := by simp [f₀, hasC]
  intro C₀ ℋ₀ hcov₀
  refine (isMultiDpColorable_induce_of_choose_avoid_finset (G := H) (S := Set.univ)
    (u := 8) trivial (W := ({6, 7} : Finset (Fin 9))) (fun _ _ ↦ trivial) (by decide)
    (s := s) (f := f₀) (g := fun _ ↦ b) (f' := f₁) (g' := g₁)
    (by omega) (by rw [Finset.sum_pair (by decide), hf₀_8, hf₀_6, hf₀_7]; dsimp [s, a₀]; omega)
    (fun v _ ↦ ?_) (fun v _ ↦ ?_) ?_) ℋ₀ hcov₀
  · rcases (by revert v; decide : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨
        v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [f₁, h80]
    · simp [f₁, hf₀_1, hsub (by decide : fig9aBaseGraph.Adj 8 1)]
    · simp [f₁, h82]
    · simp [f₁, h83]
    · simp [f₁, hf₀_4, hsub (by decide : fig9aBaseGraph.Adj 8 4)]
    · simp [f₁, h85]
    · simp [f₁]
    · simp [f₁]
    · simp [f₁, hf₀_8]
  · fin_cases v <;> simp [g₁]
  · have hiso6 : ∀ w ∈ (Set.univ \ ({6} : Set (Fin 9))),
        H.Adj 6 w → w = 8 := fun w _ hadj ↦ by
      rcases hchord 6 w hadj with hb | ⟨h1, _⟩ | ⟨_, h2⟩
      · fin_cases w <;> simp at hb ⊢
      · simp at h1
      · simp at h2
    have hiso7 : ∀ w ∈ ((Set.univ \ ({6} : Set (Fin 9))) \ {7}),
        H.Adj 7 w → w = 8 := fun w _ hadj ↦ by
      rcases hchord 7 w hadj with hb | ⟨h1, _⟩ | ⟨_, h2⟩
      · fin_cases w <;> simp at hb ⊢
      · simp at h1
      · simp at h2
    have hiso8 : ∀ w ∈ (((Set.univ \ ({6} : Set (Fin 9))) \ {7}) \ {8}),
        H.Adj 8 w → w = 1 ∨ w = 4 := fun w hw hadj ↦ by
      rcases hchord 8 w hadj with hb | ⟨h1, _⟩ | ⟨_, h2⟩
      · simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hw
        fin_cases w <;> simp at hw hb ⊢
      · simp at h1
      · simp at h2
    intro C₆ ℋ₆ hcov₆
    refine (isMultiDpColorable_induce_of_erase_safe (v₀ := 6) trivial ?_ ?_) ℋ₆ hcov₆
    · have hsub6 : (H.neighborFinset 6).filter (· ∈ (Set.univ : Set (Fin 9)) \ {6}) ⊆ {8} :=
        fun w hw ↦ Finset.mem_singleton.mpr (hiso6 w (Finset.mem_filter.mp hw).2
          ((H.mem_neighborFinset 6 w).mp (Finset.mem_filter.mp hw).1))
      have hsum6 : ∑ w ∈ (H.neighborFinset 6).filter
          (· ∈ (Set.univ : Set (Fin 9)) \ {6}), g₁ w ≤ b - s :=
        (Finset.sum_le_sum_of_subset hsub6).trans (by simp [g₁])
      have hf6 : f₁ 6 = a₀ - 2 * b := by simp [f₁, hf₀_6]
      have hg6 : g₁ 6 = b := by simp [g₁]
      rw [hf6, hg6]; omega
    · intro C₇ ℋ₇ hcov₇
      refine (isMultiDpColorable_induce_of_erase_safe (v₀ := 7) (by simp) ?_ ?_) ℋ₇ hcov₇
      · have hsub7 : (H.neighborFinset 7).filter
            (· ∈ ((Set.univ : Set (Fin 9)) \ {6}) \ {7}) ⊆ {8} := fun w hw ↦
          Finset.mem_singleton.mpr (hiso7 w (Finset.mem_filter.mp hw).2
            ((H.mem_neighborFinset 7 w).mp (Finset.mem_filter.mp hw).1))
        have hsum7 : ∑ w ∈ (H.neighborFinset 7).filter
            (· ∈ ((Set.univ : Set (Fin 9)) \ {6}) \ {7}), g₁ w ≤ b - s :=
          (Finset.sum_le_sum_of_subset hsub7).trans (by simp [g₁])
        have hf7 : f₁ 7 = a₀ - 2 * b := by simp [f₁, hf₀_7]
        have hg7 : g₁ 7 = b := by simp [g₁]
        rw [hf7, hg7]; omega
      · intro C₈ ℋ₈ hcov₈
        refine (isMultiDpColorable_induce_of_erase_safe (v₀ := 8) (by simp) ?_ ?_) ℋ₈ hcov₈
        · have hsub8 : (H.neighborFinset 8).filter
              (· ∈ (((Set.univ : Set (Fin 9)) \ {6}) \ {7}) \ {8}) ⊆ {1, 4} := fun w hw ↦ by
            have := hiso8 w (Finset.mem_filter.mp hw).2
              ((H.mem_neighborFinset 8 w).mp (Finset.mem_filter.mp hw).1)
            simpa using this
          have hsum8 : ∑ w ∈ (H.neighborFinset 8).filter
              (· ∈ (((Set.univ : Set (Fin 9)) \ {6}) \ {7}) \ {8}), g₁ w ≤ b + b :=
            (Finset.sum_le_sum_of_subset hsub8).trans (by
              rw [Finset.sum_pair (by decide)]; simp [g₁])
          have hf8' : f₁ 8 = a₀ - s := by simp [f₁]
          have hg8' : g₁ 8 = b - s := by simp [g₁]
          rw [hf8', hg8']; omega
        · let S₆ : Set (Fin 9) := (((Set.univ \ ({6} : Set (Fin 9))) \ {7}) \ {8})
          have hg₁_eq : ∀ u : S₆, g₁ u.1 = b := fun ⟨u, hu⟩ ↦ by
            have hu8 : u ≠ 8 := fun h ↦ hu.2 (by simp [h])
            simp [g₁, hu8]
          have hS₆_eq : S₆ = ({0, 1, 2, 3, 4, 5} : Set (Fin 9)) := by
            ext x; fin_cases x <;> simp [S₆]
          let T : Set (Fin 9) := {0, 1, 2}
          let R : Set (Fin 9) := {3, 4, 5}
          have hTS : T ⊆ S₆ := fun x hx ↦ by rw [hS₆_eq]; rcases hx with rfl | rfl | rfl <;> simp
          have hSR : S₆ \ T = R := by
            rw [hS₆_eq]; ext x; fin_cases x <;> simp [T, R]
          let f₂ : Fin 9 → ℕ := fun i ↦ if i = 4 then a₀ - b - s else a₀ - 2 * b
          have hg_rw : (fun u : S₆ ↦ g₁ u.1) = (fun _ ↦ b) := funext hg₁_eq
          intro C₁ ℋ₁ hcov₁
          rw [hg_rw]
          refine (isMultiDpColorable_induce_of_color_subset (G := H) T S₆ hTS
            (f := f₁) (g := fun _ ↦ b) (f' := f₂) (fun v hv ↦ ?_) ?_ ?_) ℋ₁ hcov₁
          · have hvR : v ∈ R := hSR ▸ hv
            have hv4 : v = 3 ∨ v = 4 ∨ v = 5 := by simpa [R] using hvR
            have hm1 : (1 : Fin 9) ∉ ({0, 2} : Finset (Fin 9)) := by decide
            have hn13 : ¬ H.Adj 1 3 := fun hadj ↦ by
              rcases hchord 1 3 hadj with h | h | h <;> revert h <;> decide
            have hn15 : ¬ H.Adj 1 5 := fun hadj ↦ by
              rcases hchord 1 5 hadj with h | h | h <;> revert h <;> decide
            rcases hv4 with rfl | rfl | rfl
            · have hm3a : (3 : Fin 9) ∉ ({0, 2} : Finset (Fin 9)) := by decide
              have hm3b : (3 : Fin 9) ∈ ({3, 5} : Finset (Fin 9)) := by decide
              have hle1 : ((H.neighborFinset 3).filter (· ∈ T)).card ≤ 1 := by
                have hsub3 : (H.neighborFinset 3).filter (· ∈ T) ⊆
                    Finset.univ.filter fun u : Fin 9 ↦
                      u ∈ ({0, 2} : Finset (Fin 9)) ∧ H.Adj u 3 := fun u hu ↦ by
                  obtain ⟨hadj, huT⟩ := Finset.mem_filter.mp hu
                  have hadj' : H.Adj u 3 := ((H.mem_neighborFinset 3 u).mp hadj).symm
                  rcases huT with rfl | rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hadj'⟩
                  · exact False.elim (hn13 hadj')
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hadj'⟩
                exact (Finset.card_le_card hsub3).trans (hdeg35 3 hm3b)
              have hsum : ∑ w ∈ (H.neighborFinset 3).filter (· ∈ T), b ≤
                  if (∃ u ∈ ({0, 2} : Finset (Fin 9)), H.Adj u 3) then b else 0 := by
                split_ifs with h
                · rw [Finset.sum_const, smul_eq_mul]
                  simpa using Nat.mul_le_mul_right b hle1
                · have hEmp : (H.neighborFinset 3).filter (· ∈ T) = ∅ :=
                    Finset.eq_empty_of_forall_notMem fun u hu ↦ by
                      obtain ⟨hadj, huT⟩ := Finset.mem_filter.mp hu
                      have hadj' : H.Adj u 3 := ((H.mem_neighborFinset 3 u).mp hadj).symm
                      rcases huT with rfl | rfl | rfl
                      · exact h ⟨0, by decide, hadj'⟩
                      · exact hn13 hadj'
                      · exact h ⟨2, by decide, hadj'⟩
                  rw [hEmp, Finset.sum_empty]
              have hf3 : f₁ 3 = if (∃ u ∈ ({0, 2} : Finset (Fin 9)), H.Adj u 3)
                  then a₀ - b else a₀ - 2 * b := by
                by_cases h3 : H.Adj 0 3 ∨ H.Adj 2 3
                · simp [f₁, f₀, hasC, h3]
                · simp [f₁, f₀, hasC, h3]
              rw [hf3]; dsimp [f₂]; split_ifs at hsum ⊢ <;> omega
            · have hEmp : (H.neighborFinset 4).filter (· ∈ T) = ∅ :=
                Finset.eq_empty_of_forall_notMem fun u hu ↦ by
                  obtain ⟨hadj, huT⟩ := Finset.mem_filter.mp hu
                  have hadj' : H.Adj 4 u := (H.mem_neighborFinset 4 u).mp hadj
                  rcases hchord 4 u hadj' with hb | hb | hb
                  · rcases huT with rfl | rfl | rfl <;> revert hb <;> decide
                  · simp at hb
                  · rcases huT with rfl | rfl | rfl <;> revert hb <;> decide
              rw [hEmp, Finset.sum_empty]; simp [f₂, f₁]
            · have hm5b : (5 : Fin 9) ∈ ({3, 5} : Finset (Fin 9)) := by decide
              have hle1 : ((H.neighborFinset 5).filter (· ∈ T)).card ≤ 1 := by
                have hsub5 : (H.neighborFinset 5).filter (· ∈ T) ⊆
                    Finset.univ.filter fun u : Fin 9 ↦
                      u ∈ ({0, 2} : Finset (Fin 9)) ∧ H.Adj u 5 := fun u hu ↦ by
                  obtain ⟨hadj, huT⟩ := Finset.mem_filter.mp hu
                  have hadj' : H.Adj u 5 := ((H.mem_neighborFinset 5 u).mp hadj).symm
                  rcases huT with rfl | rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hadj'⟩
                  · exact False.elim (hn15 hadj')
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hadj'⟩
                exact (Finset.card_le_card hsub5).trans (hdeg35 5 hm5b)
              have hsum : ∑ w ∈ (H.neighborFinset 5).filter (· ∈ T), b ≤
                  if (∃ u ∈ ({0, 2} : Finset (Fin 9)), H.Adj u 5) then b else 0 := by
                split_ifs with h
                · rw [Finset.sum_const, smul_eq_mul]
                  simpa using Nat.mul_le_mul_right b hle1
                · have hEmp : (H.neighborFinset 5).filter (· ∈ T) = ∅ :=
                    Finset.eq_empty_of_forall_notMem fun u hu ↦ by
                      obtain ⟨hadj, huT⟩ := Finset.mem_filter.mp hu
                      have hadj' : H.Adj u 5 := ((H.mem_neighborFinset 5 u).mp hadj).symm
                      rcases huT with rfl | rfl | rfl
                      · exact h ⟨0, by decide, hadj'⟩
                      · exact hn15 hadj'
                      · exact h ⟨2, by decide, hadj'⟩
                  rw [hEmp, Finset.sum_empty]
              have hf5 : f₁ 5 = if (∃ u ∈ ({0, 2} : Finset (Fin 9)), H.Adj u 5)
                  then a₀ - b else a₀ - 2 * b := by
                by_cases h5 : H.Adj 0 5 ∨ H.Adj 2 5
                · simp [f₁, f₀, hasC, h5]
                · simp [f₁, f₀, hasC, h5]
              rw [hf5]; dsimp [f₂]; split_ifs at hsum ⊢ <;> omega
          · have hn02 : ¬ H.Adj 0 2 := fun hadj ↦ by
              rcases hchord 0 2 hadj with h | h | h <;> revert h <;> decide
            have hn20 : ¬ H.Adj 2 0 := fun h ↦ hn02 h.symm
            let eT : pathGraph 3 ≃g H.induce T :=
              { toFun := fun i ↦ if i = 0 then ⟨0, by simp [T]⟩ else
                  if i = 1 then ⟨1, by simp [T]⟩ else ⟨2, by simp [T]⟩
                invFun := fun u ↦ if u.1 = 0 then 0 else if u.1 = 1 then 1 else 2
                left_inv := fun i ↦ by fin_cases i <;> rfl
                right_inv := fun u ↦ by rcases u with ⟨u, rfl | rfl | rfl⟩ <;> rfl
                map_rel_iff' := fun {x y} ↦ by
                  fin_cases x <;> fin_cases y <;>
                    simp [pathGraph_adj, hsub (by decide : fig9aBaseGraph.Adj 0 1),
                      hsub (by decide : fig9aBaseGraph.Adj 1 0),
                      hsub (by decide : fig9aBaseGraph.Adj 2 1),
                      hsub (by decide : fig9aBaseGraph.Adj 1 2), hn02, hn20] }
            have hf₀_lo : ∀ i : Fin 9, a₀ - 2 * b ≤ f₀ i := fun i ↦ by
              dsimp only [f₀]; split_ifs <;> omega
            intro C' ℋ' hcov'
            exact isMultiDpColorable_induce_p3_x_2b_x (x := a₀ - 2 * b) (b := b)
              (by omega) (by omega) eT (f := f₁) (g := fun _ ↦ b)
              ((hf₀_lo 0).trans_eq (by simp [eT, f₁]))
              (by simp [eT, f₁, s, a₀]; omega)
              ((hf₀_lo 2).trans_eq (by simp [eT, f₁]))
              (fun _ ↦ rfl) ℋ' hcov'
          · have hn35 : ¬ H.Adj 3 5 := fun hadj ↦ by
              rcases hchord 3 5 hadj with h | h | h <;> revert h <;> decide
            have hn53 : ¬ H.Adj 5 3 := fun h ↦ hn35 h.symm
            let eR : pathGraph 3 ≃g H.induce (S₆ \ T) :=
              { toFun := fun i ↦ ⟨if i = 0 then 3 else if i = 1 then 4 else 5,
                  hSR.symm ▸ by fin_cases i <;> simp [R]⟩
                invFun := fun u ↦ if u.1 = 3 then 0 else if u.1 = 4 then 1 else 2
                left_inv := fun i ↦ by fin_cases i <;> rfl
                right_inv := fun u ↦ by
                  rcases u with ⟨u, hu⟩; have huR : u ∈ R := hSR ▸ hu
                  rcases by simpa [R] using huR with rfl | rfl | rfl <;> rfl
                map_rel_iff' := fun {x y} ↦ by
                  fin_cases x <;> fin_cases y <;>
                    simp [pathGraph_adj, hsub (by decide : fig9aBaseGraph.Adj 3 4),
                      hsub (by decide : fig9aBaseGraph.Adj 4 3),
                      hsub (by decide : fig9aBaseGraph.Adj 5 4),
                      hsub (by decide : fig9aBaseGraph.Adj 4 5), hn35, hn53] }
            intro C' ℋ' hcov'
            exact isMultiDpColorable_induce_p3_x_2b_x (x := a₀ - 2 * b) (b := b)
              (by omega) (by omega) eR (f := f₂) (g := fun _ ↦ b)
              (by simp [eR, f₂]) (by simp [eR, f₂, s, a₀]; omega) (by simp [eR, f₂])
              (fun _ ↦ rfl) ℋ' hcov'

end Fig9a

/-! ### Figure 9 `(c)`, `(d)`, `(e)` -/

section Fig9cde

/-- Reducibility of Figure 9 `(c)` (`0..9 ↔ v₁..v₁₀`) directly from `cor4p3p3pRightGraph`. -/
theorem isMultiDpColorable_fig9c {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f : Fin 10 → ℕ}
    (hf : ∀ i : Fin 10,
      ![a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b, a, a - 2 * b, a - 2 * b] i ≤
        f i) :
    cor4p3p3pRightGraph.IsMultiDpColorable f (fun _ ↦ b) :=
  IsMultiDpColorable.mono_left hf (isMultiDpColorable_cor4p3p3pRight hab)

/-- Figure 9 `(d)` with chord `v₄–v₇` (`s(3, 6)` added to `cor4p3p3pLeftGraph`). -/
def fig9dChordGraph : SimpleGraph (Fin 10) where
  Adj u v := cor4p3p3pLeftGraph.Adj u v ∨ s(u, v) = s(3, 6)
  symm := ⟨fun u v h ↦ by
    rcases h with h | h
    · exact Or.inl h.symm
    · rw [Sym2.eq_swap] at h; exact Or.inr h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h
    · exact cor4p3p3pLeftGraph.loopless.irrefl u h
    · revert u h; decide⟩

@[simp] theorem fig9dChordGraph_adj (u v : Fin 10) :
    fig9dChordGraph.Adj u v ↔ cor4p3p3pLeftGraph.Adj u v ∨ s(u, v) = s(3, 6) := Iff.rfl

instance instDecidableRelFig9dChordGraphAdj : DecidableRel fig9dChordGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig9dChordGraph_adj u v).symm

/-- Reducibility of Figure 9 `(d)` without chord `v₄–v₇`. -/
theorem isMultiDpColorable_fig9d_no_chord {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f : Fin 10 → ℕ}
    (hf : ∀ i : Fin 10,
      ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b] i ≤
        f i) :
    cor4p3p3pLeftGraph.IsMultiDpColorable f (fun _ ↦ b) :=
  IsMultiDpColorable.mono_left hf (isMultiDpColorable_cor4p3p3pLeft hab)

/-- Reducibility of Figure 9 `(d)` with chord `v₄–v₇` (`fig9dChordGraph`). -/
theorem isMultiDpColorable_fig9d_chord {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f : Fin 10 → ℕ}
    (hf : ∀ i : Fin 10,
      ![a - 2 * b, a - b, a - b, a - b, a - b, a - b, a - b, a, a - 2 * b, a - 2 * b] i ≤ f i) :
    fig9dChordGraph.IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  let a₀ := (7 * b + 1) / 2
  have ha₀ : a₀ ≤ a := by omega
  let f₀ : Fin 10 → ℕ :=
    ![a₀ - 2 * b, a₀ - b, a₀ - b, a₀ - b, a₀ - b, a₀ - b, a₀ - b, a₀, a₀ - 2 * b, a₀ - 2 * b]
  have hf₀_le : ∀ i, f₀ i ≤ f i := fun i ↦ by
    refine le_trans ?_ (hf i)
    fin_cases i <;> simp [f₀] <;> omega
  intro C ℋ hcov
  refine IsMultiDpColorable.mono_left hf₀_le (isMultiDpColorable_of_induce_univ ?_) ℋ hcov
  let f₁ : Fin 10 → ℕ :=
    ![a₀ - 2 * b, 0, a₀ - 2 * b, a₀ - b, a₀ - b, a₀ - b, a₀ - b, a₀, a₀ - 2 * b, a₀ - 2 * b]
  let g₁ : Fin 10 → ℕ := ![b, 0, b, b, b, b, b, b, b, b]
  intro C₀ ℋ₀ hcov₀
  refine (isMultiDpColorable_induce_of_choose_avoid_nbr (G := fig9dChordGraph) (S := Set.univ)
    (u := 1) trivial (w := 0) trivial (by decide) (s := b) (f := f₀) (g := fun _ ↦ b)
    (f' := f₁) (g' := g₁) le_rfl (by simp [f₀, a₀]; omega)
    (fun v _ ↦ by fin_cases v <;> simp [f₀, f₁]; omega)
    (fun v _ ↦ by fin_cases v <;> simp [g₁]) ?_) ℋ₀ hcov₀
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_induce_of_target_zero (u := 1) trivial
    (by simp [g₁]) ?_) ℋ₁ hcov₁
  intro C₂ ℋ₂ hcov₂
  refine (isMultiDpColorable_induce_of_erase_safe (v₀ := 0) (by simp) ?_ ?_) ℋ₂ hcov₂
  · have hEmp : (fig9dChordGraph.neighborFinset 0).filter
        (· ∈ ((Set.univ : Set (Fin 10)) \ {1}) \ {0}) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun w hw ↦ by
        obtain ⟨hadj, hwS, hw0⟩ := Finset.mem_filter.mp hw
        have hadj' := (fig9dChordGraph.mem_neighborFinset 0 w).mp hadj
        fin_cases w <;> simp [fig9dChordGraph_adj, cor4p3p3pLeftGraph_adj] at hwS hw0 hadj'
    rw [hEmp, Finset.sum_empty, zero_add]; simp [f₁, g₁, a₀]; omega
  · let S₂ : Set (Fin 10) := (((Set.univ : Set (Fin 10)) \ {1}) \ {0})
    have hg₁_eq : ∀ u : S₂, g₁ u.1 = b := fun ⟨u, hu⟩ ↦ by
      have hu1 : u ≠ 1 := fun h ↦ hu.1.2 (by simp [h])
      fin_cases u <;> simp [g₁] at hu1 ⊢
    have hg_rw : (fun u : S₂ ↦ g₁ u.1) = (fun _ ↦ b) := funext hg₁_eq
    intro C₃ ℋ₃ hcov₃
    rw [hg_rw]
    let f₂ : Fin 10 → ℕ :=
      ![0, 0, a₀ - 2 * b, 0, a₀ - b, a₀ - b, a₀ - 2 * b, a₀ - b, a₀ - 2 * b, a₀ - 2 * b]
    let g₂ : Fin 10 → ℕ := ![b, b, b, 0, b, b, b, b, b, b]
    refine (isMultiDpColorable_induce_of_choose_avoid_nbr (G := fig9dChordGraph) (S := S₂)
      (u := 3) (by simp [S₂]) (w := 2) (by simp [S₂]) (by decide)
      (s := b) (f := f₁) (g := fun _ ↦ b) (f' := f₂) (g' := g₂)
      le_rfl (by simp [f₁, a₀]; omega) (fun v hv ↦ ?_) (fun v _ ↦ ?_) ?_) ℋ₃ hcov₃
    · fin_cases v <;> simp [S₂] at hv <;> simp [f₁, f₂]; omega
    · fin_cases v <;> simp [g₂]
    · intro C₄ ℋ₄ hcov₄
      refine (isMultiDpColorable_induce_of_target_zero (u := 3) (by simp [S₂])
        (by simp [g₂]) ?_) ℋ₄ hcov₄
      let S₃ : Set (Fin 10) := S₂ \ {3}
      have hg₂_eq : ∀ u : S₃, g₂ u.1 = b := fun ⟨u, hu⟩ ↦ by
        have hu3 : u ≠ 3 := fun h ↦ hu.2 (by simp [h])
        fin_cases u <;> simp [g₂] at hu3 ⊢
      have hg_rw2 : (fun u : S₃ ↦ g₂ u.1) = (fun _ ↦ b) := funext hg₂_eq
      intro C₅ ℋ₅ hcov₅
      rw [hg_rw2]
      let eR : cor4p3pRightGraph ≃g fig9dChordGraph.induce S₃ :=
        { toFun := fun i ↦
            let v : Fin 10 := ![6, 5, 4, 2, 7, 8, 9] i
            ⟨v, by fin_cases i <;> simp [S₃, S₂, v]⟩
          invFun := fun u ↦ ![9, 9, 3, 9, 2, 1, 0, 4, 5, 6] u.1
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨u, hu⟩ ↦ by
            fin_cases u <;> simp [S₃, S₂] at hu <;> rfl
          map_rel_iff' := fun {x y} ↦ by
            fin_cases x <;> fin_cases y <;> decide }
      have hfR : (fun i : Fin 7 ↦ f₂ (eR i).1) =
          ![a₀ - 2 * b, a₀ - b, a₀ - b, a₀ - 2 * b, a₀ - b, a₀ - 2 * b, a₀ - 2 * b] := by
        funext i; fin_cases i <;> rfl
      have hcor : (fig9dChordGraph.induce S₃).IsMultiDpColorable
          (fun u ↦ f₂ u.1) (fun _ ↦ b) := by
        intro C₆ ℋ₆ hcov₆
        refine ((SimpleGraph.Iso.isMultiDpColorable_iff eR
          (f := fun u ↦ f₂ u.1) (g := fun _ ↦ b)).mp ?_) ℋ₆ hcov₆
        change cor4p3pRightGraph.IsMultiDpColorable (fun i ↦ f₂ (eR i).1) (fun _ ↦ b)
        rw [hfR]
        exact isMultiDpColorable_cor4p3pRight (a := a₀) (b := b) (by omega)
      exact hcor ℋ₅ hcov₅

/-- Nine-vertex graph of Figure 9 `(e)` (`0..8 ↔ v₁..v₉`), with edges
`0–4, 1–4, 2–4, 3–4, 0–5, 5–6, 1–7, 7–8`. -/
def fig9eGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(3, 4) ∨
      s(u, v) = s(0, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(1, 7) ∨ s(u, v) = s(7, 8)
  symm := ⟨fun _ _ h ↦ by rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem fig9eGraph_adj (u v : Fin 9) :
    fig9eGraph.Adj u v ↔
      s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(3, 4) ∨
        s(u, v) = s(0, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(1, 7) ∨ s(u, v) = s(7, 8) :=
  Iff.rfl

instance instDecidableRelFig9eGraphAdj : DecidableRel fig9eGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig9eGraph_adj u v).symm

/-- Reducibility of Figure 9 `(e)` (`0..8 ↔ v₁..v₉`) in unified `(a, b)` form (`7 * b ≤ 2 * a`). -/
theorem isMultiDpColorable_fig9e {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f : Fin 9 → ℕ}
    (hf : ∀ i : Fin 9,
      ![a - 2 * b, a - 2 * b, a - 2 * b, a - 2 * b, a, a - b, a - 2 * b, a - b, a - 2 * b] i ≤
        f i) :
    fig9eGraph.IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  let a₀ := (7 * b + 1) / 2
  have ha₀ : a₀ ≤ a := by omega
  let f₀ : Fin 9 → ℕ :=
    ![a₀ - 2 * b, a₀ - 2 * b, a₀ - 2 * b, a₀ - 2 * b, a₀, a₀ - b, a₀ - 2 * b, a₀ - b, a₀ - 2 * b]
  have hf₀_le : ∀ i, f₀ i ≤ f i := fun i ↦ by
    refine le_trans ?_ (hf i)
    fin_cases i <;> simp [f₀] <;> omega
  intro C ℋ hcov
  refine IsMultiDpColorable.mono_left hf₀_le (isMultiDpColorable_of_induce_univ ?_) ℋ hcov
  let h := b / 2
  intro C₀ ℋ₀ hcov₀
  refine (isMultiDpColorable_induce_of_cut_threePath_mid_one (G := fig9eGraph) (S := Set.univ)
    (v₁ := 6) (v₂ := 5) (v₃ := 0) trivial trivial trivial (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun w _ hadj ↦ by revert w hadj; decide)
    (fun w _ hadj ↦ by revert w hadj; decide)
    (a := a₀) (b := b) (by omega) (f := f₀) (g := fun _ ↦ b)
    (by simp [f₀]) (by simp [f₀]) (by simp [f₀]) rfl rfl rfl ?_) ℋ₀ hcov₀
  let f₁ : Fin 9 → ℕ := fun u ↦
    if u = 0 then a₀ - 2 * b - h else if fig9eGraph.Adj u 0 then f₀ u - h else f₀ u
  let g₁ : Fin 9 → ℕ := fun u ↦ if u = 0 then b - h else b
  intro C₂ ℋ₂ hcov₂
  refine (isMultiDpColorable_induce_of_cut_threePath_mid_one (G := fig9eGraph)
    (S := (Set.univ : Set (Fin 9)) \ {6, 5})
    (v₁ := 8) (v₂ := 7) (v₃ := 1) (by simp) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w _ hadj ↦ by revert w hadj; decide)
    (fun w _ hadj ↦ by revert w hadj; decide)
    (a := a₀) (b := b) (by omega) (f := f₁) (g := g₁)
    (by simp [f₁, f₀]) (by simp [f₁, f₀]) (by simp [f₁, f₀])
    (by simp [g₁]) (by simp [g₁]) (by simp [g₁]) ?_) ℋ₂ hcov₂
  let f₂ : Fin 9 → ℕ := fun u ↦
    if u = 1 then a₀ - 2 * b - h else if fig9eGraph.Adj u 1 then f₁ u - h else f₁ u
  let g₂ : Fin 9 → ℕ := fun u ↦ if u = 1 then b - h else g₁ u
  let S₅ : Set (Fin 9) := ((Set.univ : Set (Fin 9)) \ {6, 5}) \ {8, 7}
  have h5_0 : (0 : Fin 9) ∈ S₅ := by simp [S₅]
  have h5_1 : (1 : Fin 9) ∈ S₅ := by simp [S₅]
  have h5_2 : (2 : Fin 9) ∈ S₅ := by simp [S₅]
  have h5_3 : (3 : Fin 9) ∈ S₅ := by simp [S₅]
  have h5_4 : (4 : Fin 9) ∈ S₅ := by simp [S₅]
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_threePath_reduce (G := fig9eGraph.induce S₅)
    (v₁ := ⟨2, h5_2⟩) (v₂ := ⟨4, h5_4⟩) (v₃ := ⟨3, h5_3⟩)
    (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff])
    (by change fig9eGraph.Adj 2 4; decide) (by change fig9eGraph.Adj 4 3; decide)
    (by change ¬ fig9eGraph.Adj 2 3; decide) (k := h)
    (f := fun u ↦ f₂ u.1) (g := fun u ↦ g₂ u.1)
    (by simp [g₂, g₁]; omega) (by simp [g₂, g₁]; omega)
    (fun ⟨u, hu⟩ ↦ by
      fin_cases u <;> simp [S₅] at hu <;> simp [f₂, f₁, f₀, g₂, g₁] <;> omega)
    (by simp [f₂, f₁, f₀, h, a₀]; omega) ?_) ℋ₁ hcov₁
  let e₅ : starGraph (4 : Fin 5) ≃g fig9eGraph.induce S₅ :=
    { toFun := fun i ↦ ⟨i.castLE (by decide), by fin_cases i <;> simp [S₅]⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u.1, by fin_cases u <;> simp [S₅] at hu ⊢⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := fun {x y} ↦ by
        fin_cases x <;> fin_cases y <;> decide }
  let s := a₀ - 2 * b - h
  let r := b - h
  have hs_le : r ≤ s := by dsimp [r, s, h, a₀]; omega
  have ht_le : b ≤ 2 * (s - r) := by dsimp [r, s, h, a₀]; omega
  have hstar : (fig9eGraph.induce S₅).IsMultiDpColorable
      (![s, s, s, s, 2 * s] ∘ e₅.symm) (![r, r, r, r, b] ∘ e₅.symm) :=
    (SimpleGraph.Iso.isMultiDpColorable_iff e₅.symm).mpr
      (isMultiDpColorable_starFour_gen r b s hs_le ht_le)
  have hf_le : ∀ u : S₅,
      (![s, s, s, s, 2 * s] ∘ e₅.symm) u ≤
        threePathReduceListSize (fig9eGraph.induce S₅) ⟨2, h5_2⟩ ⟨4, h5_4⟩ ⟨3, h5_3⟩ h
          (fun w ↦ f₂ w.1) u := fun u ↦ by
    obtain ⟨i, rfl⟩ := e₅.surjective u
    change ![s, s, s, s, 2 * s] (e₅.symm (e₅ i)) ≤
      threePathReduceListSize (fig9eGraph.induce S₅) ⟨2, h5_2⟩ ⟨4, h5_4⟩ ⟨3, h5_3⟩ h
        (fun w ↦ f₂ w.1) (e₅ i)
    rw [e₅.symm_apply_apply]
    rcases (by revert i; decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl
    · have hne4 : e₅ 0 ≠ ⟨4, h5_4⟩ := by simp [e₅, Subtype.ext_iff]
      rw [threePathReduceListSize_of_ne_mid hne4]
      simp [e₅, f₂, f₁, f₀, s]
    · have hne4 : e₅ 1 ≠ ⟨4, h5_4⟩ := by simp [e₅, Subtype.ext_iff]
      rw [threePathReduceListSize_of_ne_mid hne4]
      simp [e₅, f₂, f₁, f₀, s]
    · have he2 : e₅ 2 = ⟨2, h5_2⟩ := Subtype.ext rfl
      rw [he2, threePathReduceListSize_left (by simp [Subtype.ext_iff])
        (by simp [Subtype.ext_iff]) (by change ¬ fig9eGraph.Adj 2 3; decide)]
      simp [f₂, f₁, f₀, s]
    · have he3 : e₅ 3 = ⟨3, h5_3⟩ := Subtype.ext rfl
      rw [he3, threePathReduceListSize_right (by simp [Subtype.ext_iff])
        (by simp [Subtype.ext_iff]) (by change ¬ fig9eGraph.Adj 3 2; decide)]
      simp [f₂, f₁, f₀, s]
    · have he4 : e₅ 4 = ⟨4, h5_4⟩ := Subtype.ext rfl
      rw [he4, threePathReduceListSize_mid]
      simp [f₂, f₁, f₀, s, h, a₀]; omega
  have hg_le : ∀ u : S₅,
      threePathReduceTargetSize ⟨2, h5_2⟩ ⟨3, h5_3⟩ h (fun w ↦ g₂ w.1) u ≤
        (![r, r, r, r, b] ∘ e₅.symm) u := fun u ↦ by
    obtain ⟨i, rfl⟩ := e₅.surjective u
    change threePathReduceTargetSize ⟨2, h5_2⟩ ⟨3, h5_3⟩ h (fun w ↦ g₂ w.1) (e₅ i) ≤
      ![r, r, r, r, b] (e₅.symm (e₅ i))
    rw [e₅.symm_apply_apply]
    fin_cases i <;> simp [e₅, g₂, g₁, r]
  intro C₂ ℋ₂ hcov₂
  exact (IsMultiDpColorable.mono_right hg_le (IsMultiDpColorable.mono_left hf_le hstar)) ℋ₂ hcov₂

end Fig9cde

end Papers.arxiv_2201_12028
