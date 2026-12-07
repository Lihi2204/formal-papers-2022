module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028v1, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.TreeGadgets
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Stars and the Four-Cycle Gadget (Lemmas 3.3–3.4, Corollary 3.5)

Formalization of Lemma 3.3, Lemma 3.4, and
Corollary 3.5 of Zhou–Zhu, together with an explicit counterexample to an
intermediate cardinality claim at line 552 of Lemma 3.4, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.isMultiDpColorable_starThree_fin`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_starThree`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_starThree_3m`: Lemma 3.3.
* `Papers.arxiv_2201_12028.isMultiDpColorable_starFour_gen`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_starFour_fin`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_starFour`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_starFour_3m`: Lemma 3.4.
* `Papers.arxiv_2201_12028.not_lem34_step552_starFour`: counterexample to the intermediate
  step at line 552 of Lemma 3.4 (`m = 2`, `k = 1`).
* `Papers.arxiv_2201_12028.cor4c2Graph`, `Papers.arxiv_2201_12028.cor4c2Graph_adj`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4c2`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cor4c2_3m`: Corollary 3.5.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Lemma 3.3: lines 515–528.
* Lemma 3.4: lines 531–563.
* Corollary 3.5: lines 565–587 and `4-face.png`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for a counterexample to the
intermediate claim at line 552 of Lemma 3.4 (`not_lem34_step552_starFour`).
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### Star Isomorphism and Monotonicity Helpers -/

private noncomputable def starGraphIsoFinAux {V : Type*} [Fintype V] {r : V} {n : ℕ}
    (hcard : Fintype.card V = n + 1) : starGraph (Fin.last n) ≃g starGraph r :=
  let e₀ := Fintype.equivFinOfCardEq hcard
  let e := (Equiv.swap (e₀ r) (Fin.last n)).trans e₀.symm
  { toEquiv := e
    map_rel_iff' := fun {x y} ↦ by
      have her : e (Fin.last n) = r := by dsimp [e]; simp
      simp only [starGraph_adj, ne_eq, e.apply_eq_iff_eq]
      rw [← her, e.apply_eq_iff_eq, e.apply_eq_iff_eq] }

private lemma starGraphIsoFinAux_apply_last {V : Type*} [Fintype V] (r : V) {n : ℕ}
    (hcard : Fintype.card V = n + 1) :
    (starGraphIsoFinAux (r := r) hcard) (Fin.last n) = r := by
  dsimp [starGraphIsoFinAux]; simp

private lemma isMultiDpColorable_mono_both {V : Type*} {G : SimpleGraph V} {f₁ f₂ g₁ g₂ : V → ℕ}
    (hf : f₁ ≤ f₂) (hg : g₂ ≤ g₁) (h : G.IsMultiDpColorable f₁ g₁) :
    G.IsMultiDpColorable f₂ g₂ := by
  have h1 : G.IsMultiDpColorable f₂ g₁ := h.mono_left hf
  have h2 : G.IsMultiDpColorable f₂ g₂ := h1.mono_right hg
  intro C ℋ hcov
  exact h2 ℋ hcov

/-! ### Lemma 3.3: Three-Leaf Star (`lem-4-vertex`) -/

section Lemma33

private lemma starThree_base {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    (starGraph (3 : Fin 4)).IsMultiDpColorable
      ![a - 2 * b - 2 * (b / 2), 0, 0, a - 2 * b - b / 2] ![b - 2 * (b / 2), 0, 0, b] := by
  classical
  intro C ℋ hcov
  have h0_ge : b - 2 * (b / 2) ≤ (ℋ.list 0).card := by rw [hcov 0]; simp; omega
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq h0_ge
  let B := (ℋ.list 3).filter fun y ↦ ∃ x ∈ S₀, ℋ.graph.Adj x y
  have hB : B.card ≤ b - 2 * (b / 2) := by
    refine (Finset.card_le_card_of_injOn
      (fun y ↦ if hy : ∃ x ∈ S₀, ℋ.graph.Adj x y then hy.choose else y)
      (fun y hy ↦ by have h := (Finset.mem_filter.mp hy).2; simpa [h] using h.choose_spec.1)
      (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)).trans_eq hS₀card
    have h₁ := Finset.mem_filter.mp hy₁; have h₂ := Finset.mem_filter.mp hy₂
    simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
    exact ℋ.matching_between (by simp [starGraph_adj]) (hS₀sub h₁.2.choose_spec.1) h₁.1 h₂.1
      h₁.2.choose_spec.2 (heq ▸ h₂.2.choose_spec.2)
  have hrem : b ≤ (ℋ.list 3 \ B).card := by
    have := Finset.card_le_card_sdiff_add_card (s := ℋ.list 3) (t := B)
    rw [hcov 3] at this; simp at this; omega
  obtain ⟨S₃, hS₃sub, hS₃card⟩ := Finset.exists_subset_card_eq hrem
  have hS₃list : S₃ ⊆ ℋ.list 3 := hS₃sub.trans Finset.sdiff_subset
  have hadj03 : ∀ x ∈ S₀, ∀ y ∈ S₃, ¬ ℋ.graph.Adj x y := fun x hx y hy hxy ↦
    (Finset.mem_sdiff.mp (hS₃sub hy)).2 (Finset.mem_filter.mpr ⟨hS₃list hy, x, hx, hxy⟩)
  let φ : Fin 4 → Finset C := fun v ↦ if v = 0 then S₀ else if v = 3 then S₃ else ∅
  refine DpCover.IsVertexColoring.toIsColorable (φ := φ) (DpCover.isVertexColoring_iff.mpr
    ⟨fun v ↦ by fin_cases v <;> simp [φ, hS₀sub, hS₃list],
     fun v ↦ by fin_cases v <;> simp [φ, hS₀card, hS₃card],
     fun u v huv x hx y hy ↦ ?_⟩)
  dsimp only [φ] at hx hy
  by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
  · exact absurd (hu0.trans hv0.symm) huv.ne
  · simp only [hu0, ↓reduceIte] at hx
    simp only [hv0, ↓reduceIte] at hy
    split_ifs at hy with hv3
    · exact hadj03 x hx y hy
    · exact (Finset.notMem_empty _ hy).elim
  · simp only [hu0, ↓reduceIte] at hx
    simp only [hv0, ↓reduceIte] at hy
    split_ifs at hx with hu3
    · exact fun hxy ↦ hadj03 y hy x hx hxy.symm
    · exact (Finset.notMem_empty _ hx).elim
  · simp only [hu0, ↓reduceIte] at hx
    simp only [hv0, ↓reduceIte] at hy
    split_ifs at hx with hu3 <;> split_ifs at hy with hv3
    · exact absurd (hu3.trans hv3.symm) huv.ne
    all_goals first
      | exact (Finset.notMem_empty _ hx).elim
      | exact (Finset.notMem_empty _ hy).elim

private lemma starThree_reduce_step (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j)
    {k : ℕ} {f g f' g' : Fin 4 → ℕ} (hki : k ≤ g i) (hkj : k ≤ g j) (hgf : ∀ v, g v ≤ f v)
    (hsumf : f 3 + k ≤ f i + f j)
    (hf' : ∀ v, f' v ≤ threePathReduceListSize (starGraph (3 : Fin 4)) i 3 j k f v)
    (hg' : ∀ v, threePathReduceTargetSize i j k g v ≤ g' v)
    (hred : (starGraph (3 : Fin 4)).IsMultiDpColorable f' g') :
    (starGraph (3 : Fin 4)).IsMultiDpColorable f g :=
  isMultiDpColorable_of_threePath_reduce hi hj.symm hij
    (by simp [starGraph_adj, hi]) (by simp [starGraph_adj, hj.symm])
    (by simp [starGraph_adj, hi, hj]) hki hkj hgf hsumf
    (isMultiDpColorable_mono_both hf' hg' hred)

/-- Lemma 3.3, unified `(a, b)` form on `starGraph (3 : Fin 4)`: for
`7 * b ≤ 2 * a`, `K_{1,3}` is `(![a - 2 * b, a - 2 * b, a - 2 * b, a - b], fun _ ↦ b)`-DP-colorable.
-/
theorem isMultiDpColorable_starThree_fin {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    (starGraph (3 : Fin 4)).IsMultiDpColorable
      ![a - 2 * b, a - 2 * b, a - 2 * b, a - b] (fun _ ↦ b) := by
  classical
  let k₁ := b / 2; let k₂ := b - b / 2
  intro C ℋ hcov
  refine (starThree_reduce_step 0 1 (by decide) (by decide) (by decide) (k := k₁)
    (f := ![a - 2 * b, a - 2 * b, a - 2 * b, a - b]) (g := fun _ ↦ b)
    (f' := ![a - 2 * b - k₁, a - 2 * b - k₁, a - 2 * b, a - b - k₁])
    (g' := ![b - k₁, b - k₁, b, b]) (by dsimp [k₁]; omega) (by dsimp [k₁]; omega)
    (fun v ↦ by fin_cases v <;> simp <;> omega) (by simp [k₁]; omega)
    (fun v ↦ by fin_cases v <;> simp [threePathReduceListSize_def, starGraph_adj])
    (fun v ↦ by fin_cases v <;> simp) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (starThree_reduce_step 1 2 (by decide) (by decide) (by decide) (k := k₂)
    (f := ![a - 2 * b - k₁, a - 2 * b - k₁, a - 2 * b, a - b - k₁])
    (g := ![b - k₁, b - k₁, b, b])
    (f' := ![a - 2 * b - k₁, a - 2 * b - k₁ - k₂, a - 2 * b - k₂, a - b - k₁ - k₂])
    (g' := ![b - k₁, 0, k₁, b]) (by simp [k₂]; omega) (by dsimp [k₂]; omega)
    (fun v ↦ by fin_cases v <;> simp [k₁] <;> omega) (by simp [k₁, k₂]; omega)
    (fun v ↦ by fin_cases v <;> simp [threePathReduceListSize_def, starGraph_adj])
    (fun v ↦ by fin_cases v <;> simp [k₁, k₂]; omega)
    ?_) ℋ₁ hcov₁
  intro C₂ ℋ₂ hcov₂
  refine (starThree_reduce_step 0 2 (by decide) (by decide) (by decide) (k := k₁)
    (f := ![a - 2 * b - k₁, a - 2 * b - k₁ - k₂, a - 2 * b - k₂, a - b - k₁ - k₂])
    (g := ![b - k₁, 0, k₁, b])
    (f' := ![a - 2 * b - 2 * k₁, 0, 0, a - 2 * b - k₁]) (g' := ![b - 2 * k₁, 0, 0, b])
    (by dsimp [k₁]; omega) (by dsimp [k₁]; omega)
    (fun v ↦ by fin_cases v <;> simp [k₁, k₂] <;> omega) (by simp [k₁, k₂]; omega)
    (fun v ↦ by fin_cases v <;>
      simp [threePathReduceListSize_def, starGraph_adj, k₁, k₂] <;> omega)
    (fun v ↦ by fin_cases v <;> simp [k₁]; omega)
    (starThree_base hab)) ℋ₂ hcov₂

/-- Lemma 3.3 on any 4-vertex star `starGraph r`. -/
theorem isMultiDpColorable_starThree {V : Type*} [Finite V] {r : V} (hcard : Nat.card V = 4)
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f : V → ℕ}
    (hr : a - b ≤ f r) (hl : ∀ v : V, v ≠ r → a - 2 * b ≤ f v) :
    (starGraph r).IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  have := Fintype.ofFinite V
  have hfc : Fintype.card V = 4 := by rwa [← Nat.card_eq_fintype_card]
  let e : starGraph (3 : Fin 4) ≃g starGraph r := starGraphIsoFinAux hfc
  have her : e 3 = r := starGraphIsoFinAux_apply_last r hfc
  have hIso : (starGraph r).IsMultiDpColorable
      (![a - 2 * b, a - 2 * b, a - 2 * b, a - b] ∘ e.symm) ((fun _ ↦ b) ∘ e.symm) :=
    (SimpleGraph.Iso.isMultiDpColorable_iff e.symm).mpr (isMultiDpColorable_starThree_fin hab)
  have hvec (x y : ℕ) (k : Fin 4) : ![x, x, x, y] k = if k = 3 then y else x := by
    fin_cases k <;> rfl
  intro C ℋ hcov
  refine (hIso.mono_left fun v ↦ ?_) ℋ hcov
  change ![a - 2 * b, a - 2 * b, a - 2 * b, a - b] (e.symm v) ≤ f v
  rw [hvec]; split_ifs with hv
  · have hvr : v = r := her ▸ e.symm_apply_eq.mp hv; exact hvr ▸ hr
  · exact hl v fun hvr ↦ hv (e.symm_apply_eq.mpr (hvr.symm ▸ her.symm))

/-- Lemma 3.3, `(3 * m, 3 * m, 3 * m, 5 * m)` specialization. -/
theorem isMultiDpColorable_starThree_3m (m : ℕ) :
    (starGraph (3 : Fin 4)).IsMultiDpColorable
      ![3 * m, 3 * m, 3 * m, 5 * m] (fun _ ↦ 2 * m) := by
  have hf : (![3 * m, 3 * m, 3 * m, 5 * m] : Fin 4 → ℕ) =
      ![7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m), 7 * m - 2 * m] := by
    funext i; fin_cases i <;> simp <;> omega
  rw [hf]
  intro C ℋ hcov
  exact isMultiDpColorable_starThree_fin (a := 7 * m) (b := 2 * m) (by omega) ℋ hcov

end Lemma33

/-! ### Lemma 3.4: Four-Leaf Star (`4star`) -/

section Lemma34

private lemma starFour_leaf_adj_center (i : Fin 4) : (starGraph (4 : Fin 5)).Adj i.castSucc 4 := by
  simp [starGraph_adj, Fin.ext_iff]; omega

private lemma card_matched_eq_starFour {C : Type*}
    (ℋ : DpCover (starGraph (4 : Fin 5)) C) (i : Fin 4) :
    (by classical exact ((ℋ.list i.castSucc).filter fun x ↦ ∃ y ∈ ℋ.list 4, ℋ.graph.Adj x y).card) =
      (by classical exact
        ((ℋ.list 4).filter fun y ↦ ∃ x ∈ ℋ.list i.castSucc, ℋ.graph.Adj x y).card) := by
  classical
  have hadj := starFour_leaf_adj_center i
  refine le_antisymm ?_ ?_
  · refine Finset.card_le_card_of_injOn
      (fun x ↦ if hx : ∃ y ∈ ℋ.list 4, ℋ.graph.Adj x y then hx.choose else x)
      (fun x hx ↦ by
        have h := Finset.mem_filter.mp hx; simp only [h.2, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨h.2.choose_spec.1, x, h.1, h.2.choose_spec.2⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have h₁ := Finset.mem_filter.mp hx₁; have h₂ := Finset.mem_filter.mp hx₂
        simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
        exact ℋ.matching_between hadj.symm h₁.2.choose_spec.1 h₁.1 h₂.1
          h₁.2.choose_spec.2.symm (heq ▸ h₂.2.choose_spec.2.symm))
  · refine Finset.card_le_card_of_injOn
      (fun y ↦ if hy : ∃ x ∈ ℋ.list i.castSucc, ℋ.graph.Adj x y then hy.choose else y)
      (fun y hy ↦ by
        have h := Finset.mem_filter.mp hy; simp only [h.2, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨h.2.choose_spec.1, y, h.1, h.2.choose_spec.2⟩)
      (fun y₁ hy₁ y₂ hy₂ heq ↦ by
        have h₁ := Finset.mem_filter.mp hy₁; have h₂ := Finset.mem_filter.mp hy₂
        simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
        exact ℋ.matching_between hadj h₁.2.choose_spec.1 h₁.1 h₂.1
          h₁.2.choose_spec.2 (heq ▸ h₂.2.choose_spec.2))

private lemma exists_matched_of_mem_M {C : Type*} (ℋ : DpCover (starGraph (4 : Fin 5)) C)
    {i : Fin 4} {y : C} (hy : y ∈ ℋ.list 4) (hex : ∃ x ∈ ℋ.list i.castSucc, ℋ.graph.Adj x y) :
    ∃ x ∈ ℋ.list i.castSucc, ∀ z ∈ ℋ.list 4, ℋ.graph.Adj x z → z = y := by
  obtain ⟨x, hx, hxy⟩ := hex
  exact ⟨x, hx, fun z hz hxz ↦ ℋ.matching_between (starFour_leaf_adj_center i) hx hz hy hxz hxy⟩

private lemma matched_card_le_one {C : Type*}
    (ℋ : DpCover (starGraph (4 : Fin 5)) C) (i : Fin 4) {x : C} (hx : x ∈ ℋ.list i.castSucc) :
    (by classical exact ((ℋ.list 4).filter fun y ↦ ℋ.graph.Adj x y).card) ≤ 1 := by
  classical
  exact Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦
    ℋ.matching_between (starFour_leaf_adj_center i) hx (Finset.mem_filter.mp hy₁).1
      (Finset.mem_filter.mp hy₂).1 (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2

private lemma blocked_card_le_two_of_two_unmatched {C : Type*}
    (ℋ : DpCover (starGraph (4 : Fin 5)) C) (choose : Fin 4 → C)
    (hmem : ∀ i, choose i ∈ ℋ.list i.castSucc) {i₀ i₁ : Fin 4} (hne : i₀ ≠ i₁)
    (hu₀ : ∀ y ∈ ℋ.list 4, ¬ ℋ.graph.Adj (choose i₀) y)
    (hu₁ : ∀ y ∈ ℋ.list 4, ¬ ℋ.graph.Adj (choose i₁) y) :
    (by classical exact ((ℋ.list 4).filter fun y ↦ ∃ i : Fin 4, ℋ.graph.Adj (choose i) y).card) ≤
      2 := by
  classical
  let B : Fin 4 → Finset C := fun i ↦ (ℋ.list 4).filter fun y ↦ ℋ.graph.Adj (choose i) y
  let R : Finset (Fin 4) := (Finset.univ.erase i₀).erase i₁
  have hRcard : R.card ≤ 2 := by
    have h₁ : i₀ ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ i₀
    have h₂ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
    simp [R, Finset.card_erase_of_mem h₁, Finset.card_erase_of_mem h₂]
  have hsub : ((ℋ.list 4).filter fun y ↦ ∃ i : Fin 4, ℋ.graph.Adj (choose i) y) ⊆ R.biUnion B :=
    fun y hy ↦ by
      obtain ⟨hy4, i, hxy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨fun h ↦ hu₁ y hy4 (h ▸ hxy),
        Finset.mem_erase.mpr ⟨fun h ↦ hu₀ y hy4 (h ▸ hxy), Finset.mem_univ i⟩⟩,
        Finset.mem_filter.mpr ⟨hy4, hxy⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ i ∈ R, (B i).card ≤ ∑ _i ∈ R, 1 :=
        Finset.sum_le_sum fun i _ ↦ by convert matched_card_le_one ℋ i (hmem i)
    _ = R.card := by simp
    _ ≤ 2 := hRcard

private lemma blocked_card_le_two_of_three_at {C : Type*}
    (ℋ : DpCover (starGraph (4 : Fin 5)) C) (choose : Fin 4 → C)
    (hmem : ∀ i, choose i ∈ ℋ.list i.castSucc) (k : Fin 4) (y₀ : C)
    (hother : ∀ i : Fin 4, i ≠ k → ∀ z ∈ ℋ.list 4, ℋ.graph.Adj (choose i) z → z = y₀) :
    (by classical exact ((ℋ.list 4).filter fun y ↦ ∃ i : Fin 4, ℋ.graph.Adj (choose i) y).card) ≤
      2 := by
  classical
  let Bk : Finset C := (ℋ.list 4).filter fun y ↦ ℋ.graph.Adj (choose k) y
  have hsub : ((ℋ.list 4).filter fun y ↦ ∃ i : Fin 4, ℋ.graph.Adj (choose i) y) ⊆
      insert y₀ Bk := fun y hy ↦ by
    obtain ⟨hy4, i, hxy⟩ := Finset.mem_filter.mp hy
    by_cases hik : i = k
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy4, hik ▸ hxy⟩)
    · rw [hother i hik y hy4 hxy]; exact Finset.mem_insert_self _ _
  have hBk : Bk.card ≤ 1 := by convert matched_card_le_one ℋ k (hmem k)
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le y₀ Bk).trans (by omega))

private lemma blocked_card_le_two_of_two_pairs {C : Type*}
    (ℋ : DpCover (starGraph (4 : Fin 5)) C) (choose : Fin 4 → C) (y₀ y₁ : C)
    (hall : ∀ i : Fin 4, ∀ z ∈ ℋ.list 4, ℋ.graph.Adj (choose i) z → z = y₀ ∨ z = y₁) :
    (by classical exact ((ℋ.list 4).filter fun y ↦ ∃ i : Fin 4, ℋ.graph.Adj (choose i) y).card) ≤
      2 := by
  classical
  refine (Finset.card_le_card (t := ({y₀, y₁} : Finset C)) fun y hy ↦ ?_).trans Finset.card_le_two
  obtain ⟨hy4, i, hxy⟩ := Finset.mem_filter.mp hy
  simpa using hall i y hy4 hxy

private lemma starFour_exists_good_choice {C : Type*}
    (ℋ : DpCover (starGraph (4 : Fin 5)) C) {s : ℕ} (hs : 1 ≤ s)
    (hcov : ℋ.IsCoverSize ![s, s, s, s, 2 * s]) :
    ∃ choose : Fin 4 → C, (∀ i : Fin 4, choose i ∈ ℋ.list i.castSucc) ∧
      (by classical exact
        ((ℋ.list 4).filter fun y ↦ ∃ i : Fin 4, ℋ.graph.Adj (choose i) y).card) ≤ 2 := by
  classical
  let M : Fin 4 → Finset C := fun i ↦
    (ℋ.list 4).filter fun y ↦ ∃ x ∈ ℋ.list i.castSucc, ℋ.graph.Adj x y
  let U : Fin 4 → Finset C := fun i ↦
    (ℋ.list i.castSucc).filter fun x ↦ ∀ y ∈ ℋ.list 4, ¬ ℋ.graph.Adj x y
  have hlist_card : ∀ i : Fin 4, (ℋ.list i.castSucc).card = s := fun i ↦ by
    fin_cases i <;> exact hcov _
  have hMU : ∀ i : Fin 4, (M i).card + (U i).card = s := fun i ↦ by
    have hsum := Finset.card_filter_add_card_filter_not (s := ℋ.list i.castSucc)
      (p := fun x ↦ ∃ y ∈ ℋ.list 4, ℋ.graph.Adj x y)
    have hUeq : (ℋ.list i.castSucc).filter (fun x ↦ ¬ ∃ y ∈ ℋ.list 4, ℋ.graph.Adj x y) = U i := by
      ext x; simp [U]
    have hMeq := card_matched_eq_starFour ℋ i
    change ((ℋ.list i.castSucc).filter fun x ↦ ∃ y ∈ ℋ.list 4, ℋ.graph.Adj x y).card =
      (M i).card at hMeq
    rw [hMeq, hUeq, hlist_card i] at hsum; exact hsum
  have hex_def : ∀ i : Fin 4, ∃ x : C, x ∈ ℋ.list i.castSucc := fun i ↦
    Finset.card_pos.mp (by rw [hlist_card i]; exact hs)
  by_cases h2 : ∃ i₀ i₁ : Fin 4, i₀ ≠ i₁ ∧ (U i₀).Nonempty ∧ (U i₁).Nonempty
  · obtain ⟨i₀, i₁, hne, hu₀, hu₁⟩ := h2
    let choose : Fin 4 → C := fun i ↦
      if hi : (U i).Nonempty then hi.choose else (hex_def i).choose
    have hmem : ∀ i : Fin 4, choose i ∈ ℋ.list i.castSucc := fun i ↦ by
      dsimp [choose]; split_ifs with hi
      exacts [(Finset.mem_filter.mp hi.choose_spec).1, (hex_def i).choose_spec]
    exact ⟨choose, hmem, blocked_card_le_two_of_two_unmatched ℋ choose hmem hne
      (fun y hy ↦ by simpa [choose, hu₀] using (Finset.mem_filter.mp hu₀.choose_spec).2 y hy)
      (fun y hy ↦ by simpa [choose, hu₁] using (Finset.mem_filter.mp hu₁.choose_spec).2 y hy)⟩
  · push Not at h2
    by_cases h1 : ∃ i₀ : Fin 4, (U i₀).Nonempty
    · obtain ⟨i₀, hu₀⟩ := h1
      have hM_card : ∀ j : Fin 4, j ≠ i₀ → (M j).card = s := fun j hji ↦ by
        have h := hMU j; rw [h2 i₀ j hji.symm hu₀, Finset.card_empty] at h; omega
      have hex_pair : ∃ j₀ j₁ : Fin 4, j₀ ≠ i₀ ∧ j₁ ≠ i₀ ∧ j₀ ≠ j₁ ∧
          ¬ Disjoint (M j₀) (M j₁) := by
        by_contra hdisj; push Not at hdisj
        let R := Finset.univ.erase i₀
        have hR_sub : R.biUnion M ⊆ ℋ.list 4 :=
          Finset.biUnion_subset.mpr fun j _ ↦ Finset.filter_subset _ _
        have hR_disj : Set.Pairwise (R : Set (Fin 4)) fun a b ↦ Disjoint (M a) (M b) :=
          fun a ha b hb hab ↦ hdisj a b (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 hab
        have hR_card : (R.biUnion M).card = 3 * s := by
          rw [Finset.card_biUnion hR_disj,
            Finset.sum_congr rfl fun j hj ↦ hM_card j (Finset.mem_erase.mp hj).1,
            Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin]
        have h4 : (ℋ.list 4).card = 2 * s := hcov 4
        have hle := (Finset.card_le_card hR_sub).trans_eq h4; omega
      obtain ⟨j₀, j₁, hj0, hj1, hj, hndisj⟩ := hex_pair
      obtain ⟨y₀, hy₀0, hy₀1⟩ := Finset.not_disjoint_iff.mp hndisj
      have hy₀4 : y₀ ∈ ℋ.list 4 := (Finset.mem_filter.mp hy₀0).1
      obtain ⟨x₀, hx₀, hx₀u⟩ := exists_matched_of_mem_M ℋ hy₀4 (Finset.mem_filter.mp hy₀0).2
      obtain ⟨x₁, hx₁, hx₁u⟩ := exists_matched_of_mem_M ℋ hy₀4 (Finset.mem_filter.mp hy₀1).2
      have h3card : ({i₀, j₀, j₁} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hj0.symm, hj1.symm]), Finset.card_pair hj]
      have hk_eq : (Finset.univ \ ({i₀, j₀, j₁} : Finset (Fin 4))).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, h3card]
      obtain ⟨k, hk_sing⟩ := Finset.card_eq_one.mp hk_eq
      have huniq : ∀ i : Fin 4, i ≠ i₀ → i ≠ j₀ → i ≠ j₁ → i = k := fun i ha hb hc ↦ by
        have hi_mem : i ∈ Finset.univ \ ({i₀, j₀, j₁} : Finset (Fin 4)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [ha, hb, hc]⟩
        rwa [hk_sing, Finset.mem_singleton] at hi_mem
      let choose : Fin 4 → C := fun i ↦
        if i = i₀ then hu₀.choose
        else if i = j₀ then x₀ else if i = j₁ then x₁ else (hex_def k).choose
      have hmem : ∀ i : Fin 4, choose i ∈ ℋ.list i.castSucc := fun i ↦ by
        dsimp only [choose]; split_ifs with ha hb hc
        exacts [ha ▸ (Finset.mem_filter.mp hu₀.choose_spec).1, hb ▸ hx₀, hc ▸ hx₁,
          (huniq i ha hb hc) ▸ (hex_def k).choose_spec]
      refine ⟨choose, hmem, blocked_card_le_two_of_three_at ℋ choose hmem k y₀
        fun i hik z hz hadj ↦ ?_⟩
      dsimp only [choose] at hadj; split_ifs at hadj with ha hb hc
      · exact absurd hadj ((Finset.mem_filter.mp hu₀.choose_spec).2 z hz)
      · exact hx₀u z hz hadj
      · exact hx₁u z hz hadj
      · exact absurd (huniq i ha hb hc) hik
    · push Not at h1
      have hM_card : ∀ i : Fin 4, (M i).card = s := fun i ↦ by
        have h := hMU i; rw [h1 i, Finset.card_empty] at h; omega
      have hM_sub : ∀ i, M i ⊆ ℋ.list 4 := fun _ ↦ Finset.filter_subset _ _
      have h4 : (ℋ.list 4).card = 2 * s := hcov 4
      let deg : C → ℕ := fun y ↦ (Finset.univ.filter fun i : Fin 4 ↦ y ∈ M i).card
      have hsum_deg : ∑ y ∈ ℋ.list 4, deg y = 4 * s := by
        have h1d : ∀ y, deg y = ∑ i : Fin 4, if y ∈ M i then 1 else 0 := fun y ↦ by
          dsimp only [deg]; rw [Finset.card_filter]
        simp_rw [h1d]; rw [Finset.sum_comm]
        have h2d : ∀ i : Fin 4, (∑ y ∈ ℋ.list 4, if y ∈ M i then 1 else 0) = (M i).card :=
          fun i ↦ by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
              (hM_sub i)]
        simp_rw [h2d, hM_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      by_cases hdeg3 : ∃ y₀ ∈ ℋ.list 4, 3 ≤ deg y₀
      · obtain ⟨y₀, hy₀4, hy₀3⟩ := hdeg3
        let S : Finset (Fin 4) := Finset.univ.filter fun i ↦ y₀ ∈ M i
        have hd_ex : ∃ d : Fin 4, ∀ i : Fin 4, i ≠ d → y₀ ∈ M i := by
          by_cases hS4 : S.card = 4
          · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS4)
            exact ⟨0, fun i _ ↦
              have hiS : i ∈ S := hSu ▸ Finset.mem_univ i
              (Finset.mem_filter.mp hiS).2⟩
          · have hSc3 : S.card = 3 := by
              have hge : 3 ≤ S.card := hy₀3
              have hle : S.card ≤ 4 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 4)
              omega
            have hcomp : (Finset.univ \ S).card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
                Fintype.card_fin, hSc3]
            obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcomp
            refine ⟨d, fun i hid ↦ ?_⟩
            by_contra hnot
            have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
              fun hiS ↦ hnot (Finset.mem_filter.mp hiS).2⟩
            rw [hd, Finset.mem_singleton] at hi_mem
            exact hid hi_mem
        obtain ⟨d, hd⟩ := hd_ex
        have hmatch : ∀ i : Fin 4, i ≠ d →
            ∃ x ∈ ℋ.list i.castSucc, ∀ z ∈ ℋ.list 4, ℋ.graph.Adj x z → z = y₀ := fun i hi ↦
          exists_matched_of_mem_M ℋ hy₀4 (Finset.mem_filter.mp (hd i hi)).2
        let choose : Fin 4 → C := fun i ↦
          if hi : i = d then (hex_def d).choose else (hmatch i hi).choose
        have hmem : ∀ i : Fin 4, choose i ∈ ℋ.list i.castSucc := fun i ↦ by
          dsimp only [choose]; split_ifs with hi
          exacts [hi ▸ (hex_def d).choose_spec, (hmatch i hi).choose_spec.1]
        refine ⟨choose, hmem, blocked_card_le_two_of_three_at ℋ choose hmem d y₀
          fun i hid z hz hadj ↦ ?_⟩
        dsimp only [choose] at hadj; rw [dite_eq_right hid] at hadj
        exact (hmatch i hid).choose_spec.2 z hz hadj
      · push Not at hdeg3
        have hle2 : ∀ y ∈ ℋ.list 4, deg y ≤ 2 := fun y hy ↦ Nat.lt_succ_iff.mp (hdeg3 y hy)
        have hdeg2 : ∀ y ∈ ℋ.list 4, deg y = 2 := fun y hy ↦ by
          have hsum0 : ∑ z ∈ ℋ.list 4, (2 - deg z) = 0 := by
            have hadd : ∑ z ∈ ℋ.list 4, (2 - deg z) + ∑ z ∈ ℋ.list 4, deg z =
                ∑ z ∈ ℋ.list 4, (2 - deg z + deg z) := Finset.sum_add_distrib.symm
            have hconst : ∑ z ∈ ℋ.list 4, (2 - deg z + deg z) = ∑ _z ∈ ℋ.list 4, 2 :=
              Finset.sum_congr rfl fun z hz ↦ Nat.sub_add_cancel (hle2 z hz)
            rw [hconst, Finset.sum_const, smul_eq_mul, h4, hsum_deg] at hadd; omega
          have hz0 := (Finset.sum_eq_zero_iff.mp hsum0) y hy
          have hle := hle2 y hy; omega
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by rw [hM_card 0]; exact hs)
        have hy₀4 : y₀ ∈ ℋ.list 4 := hM_sub 0 hy₀
        have hS_card : ((Finset.univ.filter fun i : Fin 4 ↦ y₀ ∈ M i).erase 0).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hy₀⟩)]
          exact congrArg (· - 1) (hdeg2 y₀ hy₀4)
        obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp (by rw [hS_card]; omega)
        have hj : j ≠ 0 := (Finset.mem_erase.mp hj_mem).1
        have hy₀j : y₀ ∈ M j := (Finset.mem_filter.mp (Finset.mem_erase.mp hj_mem).2).2
        have hkl_card : (Finset.univ \ ({0, j} : Finset (Fin 4))).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hj.symm]
        obtain ⟨k, l, hkl, hkl_eq⟩ := Finset.card_eq_two.mp hkl_card
        have hk0 : k ≠ 0 := fun h ↦ by
          have := Finset.mem_sdiff.mp (hkl_eq ▸ Finset.mem_insert_self k {l}); simp [h] at this
        have hkj : k ≠ j := fun h ↦ by
          have := Finset.mem_sdiff.mp (hkl_eq ▸ Finset.mem_insert_self k {l}); simp [h] at this
        have hl0 : l ≠ 0 := fun h ↦ by
          have := Finset.mem_sdiff.mp
            (hkl_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l)); simp [h] at this
        have hlj : l ≠ j := fun h ↦ by
          have := Finset.mem_sdiff.mp
            (hkl_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l)); simp [h] at this
        have hndisj : ¬ Disjoint (M k) (M l) := by
          intro hdisj
          have hUnion : M k ∪ M l = ℋ.list 4 := Finset.eq_of_subset_of_card_le
            (Finset.union_subset (hM_sub k) (hM_sub l))
            (by rw [Finset.card_union_of_disjoint hdisj, hM_card k, hM_card l, h4]; omega)
          have h3le : ∀ m ∈ ({k, l} : Finset (Fin 4)), y₀ ∈ M m → m ≠ 0 → m ≠ j → False := by
            intro m _ hm hm0 hmj
            have hsub3 : ({0, j, m} : Finset (Fin 4)) ⊆ Finset.univ.filter fun i ↦ y₀ ∈ M i := by
              intro i hi; rcases by simpa using hi with rfl | rfl | rfl <;>
                simp [hy₀, hy₀j, hm]
            have h3 : ({0, j, m} : Finset (Fin 4)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hj.symm, hm0.symm]),
                Finset.card_pair hmj.symm]
            have hle := (Finset.card_le_card hsub3).trans_eq (hdeg2 y₀ hy₀4); omega
          rcases Finset.mem_union.mp (hUnion ▸ hy₀4) with hk_m | hl_m
          exacts [h3le k (by simp) hk_m hk0 hkj, h3le l (by simp) hl_m hl0 hlj]
        obtain ⟨y₁, hy₁k, hy₁l⟩ := Finset.not_disjoint_iff.mp hndisj
        obtain ⟨x0, hx0, hx0u⟩ := exists_matched_of_mem_M ℋ hy₀4 (Finset.mem_filter.mp hy₀).2
        obtain ⟨xj, hxj, hxju⟩ := exists_matched_of_mem_M ℋ hy₀4 (Finset.mem_filter.mp hy₀j).2
        obtain ⟨xk, hxk, hxku⟩ :=
          exists_matched_of_mem_M ℋ (hM_sub k hy₁k) (Finset.mem_filter.mp hy₁k).2
        obtain ⟨xl, hxl, hxlu⟩ :=
          exists_matched_of_mem_M ℋ (hM_sub l hy₁l) (Finset.mem_filter.mp hy₁l).2
        let choose : Fin 4 → C := fun i ↦
          if i = 0 then x0 else if i = j then xj else if i = k then xk else xl
        have hmem : ∀ i : Fin 4, choose i ∈ ℋ.list i.castSucc := fun i ↦ by
          dsimp only [choose]; split_ifs with ha hb hc
          exacts [ha ▸ hx0, hb ▸ hxj, hc ▸ hxk, by
            have hil : i = l := by
              have : i ∈ Finset.univ \ ({0, j} : Finset (Fin 4)) := by simp [ha, hb]
              rw [hkl_eq] at this
              rcases by simpa using this with rfl | rfl
              · exact absurd rfl hc
              · rfl
            exact hil ▸ hxl]
        refine ⟨choose, hmem, blocked_card_le_two_of_two_pairs ℋ choose y₀ y₁
          fun i z hz hadj ↦ ?_⟩
        dsimp only [choose] at hadj; split_ifs at hadj with ha hb hc
        exacts [Or.inl (hx0u z hz hadj), Or.inl (hxju z hz hadj), Or.inr (hxku z hz hadj),
          Or.inr (hxlu z hz hadj)]

/-- Generalized Lemma 3.4: for `r ≤ s` and `t ≤ 2 * (s - r)`, `starGraph 4`
is `(![s, s, s, s, 2 * s], ![r, r, r, r, t])`-DP-colorable. -/
theorem isMultiDpColorable_starFour_gen :
    ∀ (r t s : ℕ), r ≤ s → t ≤ 2 * (s - r) →
      (starGraph (4 : Fin 5)).IsMultiDpColorable ![s, s, s, s, 2 * s] ![r, r, r, r, t] := by
  intro r
  induction r with
  | zero =>
    intro t s _ ht C ℋ hcov
    classical
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (ht.trans_eq (hcov 4).symm)
    refine ⟨S, DpCover.isColoring_iff.mpr ⟨fun x hx y hy _ ↦ ⟨4, hSsub hx, hSsub hy⟩, fun v ↦ ?_⟩⟩
    by_cases hv4 : v = 4
    · subst v; rw [Finset.inter_eq_left.mpr hSsub, hScard]; rfl
    · have hEmp : S ∩ ℋ.list v = ∅ := Finset.eq_empty_of_forall_notMem fun c hc ↦
        Finset.disjoint_left.mp (ℋ.pairwise_disjoint (Ne.symm hv4))
          (hSsub (Finset.mem_inter.mp hc).1) (Finset.mem_inter.mp hc).2
      rw [hEmp, Finset.card_empty]
      fin_cases v <;> simp_all
  | succ r ih =>
    intro t s hrs ht C ℋ hcov
    classical
    obtain ⟨choose, hchoose, hBcard⟩ := starFour_exists_good_choice ℋ (by omega) hcov
    let A : Fin 5 → Finset C := fun v ↦
      if hv : v.1 < 4 then {choose ⟨v.1, hv⟩} else ∅
    have hAsub : ∀ v : Fin 5, A v ⊆ ℋ.list v := fun v ↦ by
      dsimp [A]; split_ifs with hv
      exacts [Finset.singleton_subset_iff.mpr (hchoose ⟨v.1, hv⟩), Finset.empty_subset _]
    have hA_eq : ∀ i : Fin 4, A i.castSucc = {choose i} := fun i ↦ by simp [A, i.isLt]
    have hA4 : A 4 = ∅ := by simp [A]
    let K := crossBlockSet ℋ A
    let ℋ' := ℋ.subcover K
    have hlist_leaf : ∀ i : Fin 4, s - 1 ≤ (ℋ'.list i.castSucc).card := fun i ↦ by
      have hcard := card_subcover_crossBlockSet_ge ℋ A hAsub i.castSucc
      have hsum0 : ∑ u ∈ (starGraph (4 : Fin 5)).neighborFinset i.castSucc, (A u).card = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hadj := (mem_neighborFinset (starGraph (4 : Fin 5)) i.castSucc u).mp hu
          have hne4 : i.castSucc ≠ (4 : Fin 5) := by simp [Fin.ext_iff]; omega
          simp only [starGraph_adj, hne4, false_or] at hadj
          rw [hadj.2, hA4, Finset.card_empty]
      have hli : (ℋ.list i.castSucc).card = s := by fin_cases i <;> exact hcov _
      rw [hli, hA_eq i, Finset.card_singleton, hsum0, add_zero] at hcard
      exact hcard
    have hlist_center : 2 * (s - 1) ≤ (ℋ'.list 4).card := by
      have hbij : (ℋ'.list 4).card = ((ℋ.list 4).filter (· ∉ K)).card :=
        Finset.card_bij (fun y _ ↦ y.1)
          (fun y hy ↦ Finset.mem_filter.mpr ⟨DpCover.mem_subcover_list_iff.mp hy, y.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun c hc ↦ let hc' := Finset.mem_filter.mp hc
            ⟨⟨c, hc'.2⟩, DpCover.mem_subcover_list_iff.mpr hc'.1, rfl⟩)
      have hsum := Finset.card_filter_add_card_filter_not (s := ℋ.list 4) (p := (· ∈ K))
      have hK_sub : (ℋ.list 4).filter (· ∈ K) ⊆
          (ℋ.list 4).filter fun y ↦ ∃ i : Fin 4, ℋ.graph.Adj (choose i) y := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hy4, hyK⟩
        rcases mem_crossBlockSet_iff.mp hyK with hyA | ⟨u, _, x, hxA, hxy⟩
        · rw [DpCover.partOf_eq_iff.mpr hy4, hA4] at hyA; exact (Finset.notMem_empty y hyA).elim
        · have hu4 : u.1 < 4 := by
            by_contra hu_ge
            have hu_eq : u = 4 := Fin.ext (by omega)
            rw [hu_eq, hA4] at hxA; exact Finset.notMem_empty x hxA
          simp only [A, hu4, ↓reduceDIte, Finset.mem_singleton] at hxA
          exact Finset.mem_filter.mpr ⟨hy4, ⟨u.1, hu4⟩, hxA ▸ hxy⟩
      have hK_le := (Finset.card_le_card hK_sub).trans hBcard
      have h4 : (ℋ.list 4).card = 2 * s := hcov 4
      rw [hbij]; omega
    have hih : (starGraph (4 : Fin 5)).IsMultiDpColorable
        ![s - 1, s - 1, s - 1, s - 1, 2 * (s - 1)] ![r, r, r, r, t] :=
      ih t (s - 1) (by omega) (by omega)
    have hred : (starGraph (4 : Fin 5)).IsMultiDpColorable
        (fun v ↦ (ℋ'.list v).card) ![r, r, r, r, t] :=
      hih.mono_left fun v ↦ by
        fin_cases v
        exacts [hlist_leaf 0, hlist_leaf 1, hlist_leaf 2, hlist_leaf 3, hlist_center]
    obtain ⟨ψ', hψ'⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp (hred ℋ' (fun _ ↦ rfl))
    let lift : Fin 5 → Finset C := fun v ↦ (ψ' v).map ⟨Subtype.val, Subtype.val_injective⟩
    let φ : Fin 5 → Finset C := fun v ↦ A v ∪ lift v
    have hdisj : ∀ v, Disjoint (A v) (lift v) := fun v ↦ Finset.disjoint_left.mpr fun c hcA hcl ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hcl
      exact y.2 (mem_crossBlockSet_iff.mpr
        (Or.inl ((DpCover.partOf_eq_iff.mpr (hAsub v hcA)) ▸ hcA)))
    refine DpCover.IsVertexColoring.toIsColorable (φ := φ)
      (DpCover.isVertexColoring_iff.mpr ⟨fun v ↦ Finset.union_subset (hAsub v) fun c hc ↦ ?_,
        fun v ↦ ?_, fun u v huv x hx y hy ↦ ?_⟩)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hc
      exact DpCover.mem_subcover_list_iff.mp (hψ'.1 v hy)
    · rw [Finset.card_union_of_disjoint (hdisj v), Finset.card_map, hψ'.2.1 v]
      fin_cases v <;> simp [A, add_comm]
    · rcases Finset.mem_union.mp hx with hxA | hxL <;> rcases Finset.mem_union.mp hy with hyA | hyL
      · simp only [starGraph_adj] at huv
        rcases huv.2 with rfl | rfl <;> simp [A] at hxA hyA
      · obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyL
        have hpart : ℋ.partOf y'.1 = v :=
          DpCover.partOf_eq_iff.mpr (DpCover.mem_subcover_list_iff.mp (hψ'.1 v hy'))
        exact fun hxy ↦ y'.2 (mem_crossBlockSet_iff.mpr
          (Or.inr ⟨u, hpart ▸ huv.ne.symm, x, hxA, hxy⟩))
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxL
        have hpart : ℋ.partOf x'.1 = u :=
          DpCover.partOf_eq_iff.mpr (DpCover.mem_subcover_list_iff.mp (hψ'.1 u hx'))
        exact fun hxy ↦ x'.2 (mem_crossBlockSet_iff.mpr
          (Or.inr ⟨v, hpart ▸ huv.ne, y, hyA, hxy.symm⟩))
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxL
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyL
        exact hψ'.2.2 huv x' hx' y' hy'

/-- Lemma 3.4, `(2 * c, ..., 4 * c)` / `(c, ..., 2 * c)` form on
`starGraph (4 : Fin 5)`. -/
theorem isMultiDpColorable_starFour_fin :
    ∀ (c : ℕ), (starGraph (4 : Fin 5)).IsMultiDpColorable
      ![2 * c, 2 * c, 2 * c, 2 * c, 4 * c] ![c, c, c, c, 2 * c] := by
  intro c
  have hf : (![2 * c, 2 * c, 2 * c, 2 * c, 4 * c] : Fin 5 → ℕ) =
      ![2 * c, 2 * c, 2 * c, 2 * c, 2 * (2 * c)] := by
    funext i; fin_cases i <;> simp; omega
  rw [hf]
  intro C ℋ hcov
  exact isMultiDpColorable_starFour_gen c (2 * c) (2 * c) (by omega) (by omega) ℋ hcov

/-- Lemma 3.4 on any 5-vertex star `starGraph r`. -/
theorem isMultiDpColorable_starFour {V : Type*} [Finite V] {r : V} (hcard : Nat.card V = 5)
    (c : ℕ) {f g : V → ℕ} (hf_c : 4 * c ≤ f r) (hf_l : ∀ v, v ≠ r → 2 * c ≤ f v)
    (hg_c : g r ≤ 2 * c) (hg_l : ∀ v, v ≠ r → g v ≤ c) :
    (starGraph r).IsMultiDpColorable f g := by
  classical
  have := Fintype.ofFinite V
  have hfc : Fintype.card V = 5 := by rwa [← Nat.card_eq_fintype_card]
  let e : starGraph (4 : Fin 5) ≃g starGraph r := starGraphIsoFinAux hfc
  have her : e 4 = r := starGraphIsoFinAux_apply_last r hfc
  have hIso : (starGraph r).IsMultiDpColorable
      (![2 * c, 2 * c, 2 * c, 2 * c, 4 * c] ∘ e.symm) (![c, c, c, c, 2 * c] ∘ e.symm) :=
    (SimpleGraph.Iso.isMultiDpColorable_iff e.symm).mpr (isMultiDpColorable_starFour_fin c)
  have hvec (x y : ℕ) (k : Fin 5) : ![x, x, x, x, y] k = if k = 4 then y else x := by
    fin_cases k <;> rfl
  have hf_le : ![2 * c, 2 * c, 2 * c, 2 * c, 4 * c] ∘ e.symm ≤ f := fun v ↦ by
    change ![2 * c, 2 * c, 2 * c, 2 * c, 4 * c] (e.symm v) ≤ f v
    rw [hvec]; split_ifs with hv
    · have hvr : v = r := her ▸ e.symm_apply_eq.mp hv; exact hvr ▸ hf_c
    · exact hf_l v fun hvr ↦ hv (e.symm_apply_eq.mpr (hvr.symm ▸ her.symm))
  have hg_le : g ≤ ![c, c, c, c, 2 * c] ∘ e.symm := fun v ↦ by
    change g v ≤ ![c, c, c, c, 2 * c] (e.symm v)
    rw [hvec]; split_ifs with hv
    · have hvr : v = r := her ▸ e.symm_apply_eq.mp hv; exact hvr ▸ hg_c
    · exact hg_l v fun hvr ↦ hv (e.symm_apply_eq.mpr (hvr.symm ▸ her.symm))
  intro C ℋ hcov
  exact isMultiDpColorable_mono_both hf_le hg_le hIso ℋ hcov

/-- Lemma 3.4, `(2 * m, 2 * m, 2 * m, 2 * m, 4 * m)` / `(m, m, m, m, 2 * m)`
specialization. -/
theorem isMultiDpColorable_starFour_3m (m : ℕ) :
    (starGraph (4 : Fin 5)).IsMultiDpColorable
      ![2 * m, 2 * m, 2 * m, 2 * m, 4 * m] ![m, m, m, m, 2 * m] :=
  isMultiDpColorable_starFour_fin m

end Lemma34

/-! ### Counterexample to Line 552 of Lemma 3.4 -/

section Lemma34Counterexample

private def lem34PartFn (x : Fin 24) : Fin 5 :=
  if hx : x.1 < 16 then ⟨x.1 / 4, by omega⟩ else 4

private def lem34Mate4 (n : ℕ) : ℕ :=
  if n < 4 then n + 16 else if n = 4 then 16 else if n < 8 then n + 15 else n + 8

private def lem34CoverGraph : SimpleGraph (Fin 24) where
  Adj x y := (x ≠ y ∧ lem34PartFn x = lem34PartFn y) ∨
    (x.1 < 16 ∧ y.1 = lem34Mate4 x.1) ∨ (y.1 < 16 ∧ x.1 = lem34Mate4 y.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, heq⟩ | h | h
    exacts [Or.inl ⟨hne.symm, heq.symm⟩, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hne, _⟩ | ⟨_, hx⟩ | ⟨_, hx⟩
    · exact hne rfl
    all_goals dsimp only [lem34Mate4] at hx; split_ifs at hx <;> omega⟩

private lemma lem34PartFn_lt16 {x : Fin 24} (hx : x.1 < 16) :
    lem34PartFn x = ⟨x.1 / 4, by omega⟩ := dite_eq_left hx

private lemma lem34PartFn_ge16 {x : Fin 24} (hx : 16 ≤ x.1) : lem34PartFn x = 4 :=
  dite_eq_right (by omega)

private lemma lem34Adj_lt16_ge16 {x y : Fin 24} (hx : x.1 < 16) (hy : 16 ≤ y.1) :
    lem34CoverGraph.Adj x y ↔ y.1 = lem34Mate4 x.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨hx, h⟩)⟩
  rcases h with ⟨_, heq⟩ | ⟨_, h⟩ | ⟨hy16, _⟩
  · rw [lem34PartFn_lt16 hx, lem34PartFn_ge16 hy] at heq
    have := congrArg Fin.val heq; simp at this; omega
  · exact h
  · omega

private def lem34List (v : Fin 5) : Finset (Fin 24) :=
  Finset.univ.filter fun x ↦ lem34PartFn x = v

private def lem34Cover : DpCover (starGraph (4 : Fin 5)) (Fin 24) where
  graph := lem34CoverGraph
  list := lem34List
  existsUnique_mem x :=
    ⟨lem34PartFn x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩,
      fun v hv ↦ (Finset.mem_filter.mp hv).2.symm⟩
  adj_imp {x y u v} hxy hxu hyv := by
    have hxu' := (Finset.mem_filter.mp hxu).2; have hyv' := (Finset.mem_filter.mp hyv).2
    rcases hxy with ⟨_, heq⟩ | ⟨hx16, hy⟩ | ⟨hy16, hx⟩
    · exact Or.inl (hxu'.symm.trans (heq.trans hyv'))
    · have hy16 : 16 ≤ y.1 := by dsimp [lem34Mate4] at hy; split_ifs at hy <;> omega
      have hu4 : u ≠ 4 := fun h ↦ by
        rw [lem34PartFn_lt16 hx16, h] at hxu'
        have := congrArg Fin.val hxu'; simp at this; omega
      have hv4 : v = 4 := hyv'.symm.trans (lem34PartFn_ge16 hy16)
      exact Or.inr (by simp [starGraph_adj, hv4, hu4])
    · have hx16 : 16 ≤ x.1 := by dsimp [lem34Mate4] at hx; split_ifs at hx <;> omega
      have hv4 : v ≠ 4 := fun h ↦ by
        rw [lem34PartFn_lt16 hy16, h] at hyv'
        have := congrArg Fin.val hyv'; simp at this; omega
      have hu4 : u = 4 := hxu'.symm.trans (lem34PartFn_ge16 hx16)
      exact Or.inr (by simp [starGraph_adj, hu4, hv4.symm])
  complete_part u x y hxu hyu hne :=
    Or.inl ⟨hne, (Finset.mem_filter.mp hxu).2.trans (Finset.mem_filter.mp hyu).2.symm⟩
  matching_between {u v} huv x y₁ y₂ hxu hy₁ hy₂ hx₁ hx₂ := by
    have hxu' := (Finset.mem_filter.mp hxu).2
    have hy₁' := (Finset.mem_filter.mp hy₁).2; have hy₂' := (Finset.mem_filter.mp hy₂).2
    have h1 : ∀ {a b : Fin 24}, lem34PartFn a ≠ lem34PartFn b → lem34CoverGraph.Adj a b →
        (a.1 < 16 ∧ b.1 = lem34Mate4 a.1) ∨ (b.1 < 16 ∧ a.1 = lem34Mate4 b.1) := by
      intro a b hne h; rcases h with ⟨_, heq⟩ | h | h; exacts [absurd heq hne, Or.inl h, Or.inr h]
    rcases h1 (by rw [hxu', hy₁']; exact huv.ne) hx₁ with ⟨_, hy1m⟩ | ⟨hy1_16, hxm1⟩ <;>
      rcases h1 (by rw [hxu', hy₂']; exact huv.ne) hx₂ with ⟨_, hy2m⟩ | ⟨hy2_16, hxm2⟩
    · exact Fin.ext (hy1m.trans hy2m.symm)
    · dsimp [lem34Mate4] at hy1m hxm2; split_ifs at hy1m hxm2 <;> omega
    · dsimp [lem34Mate4] at hy2m hxm1; split_ifs at hy2m hxm1 <;> omega
    · have hdiv : y₁.1 / 4 = y₂.1 / 4 := by
        rw [lem34PartFn_lt16 hy1_16] at hy₁'; rw [lem34PartFn_lt16 hy2_16] at hy₂'
        exact congrArg Fin.val (hy₁'.trans hy₂'.symm)
      dsimp [lem34Mate4] at hxm1 hxm2; split_ifs at hxm1 hxm2 <;> exact Fin.ext (by omega)

private lemma lem34_K_iff {φ₀ φ₁ : Finset (Fin 24)} (h0 : φ₀ = {0}) (h1 : φ₁ = {4})
    (y : Fin 24) :
    y ∈ ({y : Fin 24 | y ∈ φ₀ ∪ φ₁ ∨ ∃ x ∈ φ₀ ∪ φ₁, lem34Cover.graph.Adj x y} : Set (Fin 24)) ↔
      y.1 < 8 ∨ y = 16 := by
  change (y ∈ φ₀ ∪ φ₁ ∨ ∃ x ∈ φ₀ ∪ φ₁, lem34CoverGraph.Adj x y) ↔ y.1 < 8 ∨ y = 16
  subst h0 h1
  constructor
  · rintro (hy | ⟨x, hx, hxy⟩)
    · rcases by simpa using hy with rfl | rfl <;> simp
    · rcases by simpa using hx with rfl | rfl <;>
        rcases hxy with ⟨_, heq⟩ | ⟨_, hy⟩ | ⟨hy16, hx⟩
      · left; by_cases hy16 : y.1 < 16
        · rw [lem34PartFn_lt16 (by omega), lem34PartFn_lt16 hy16] at heq
          have := congrArg Fin.val heq; simp at this; omega
        · rw [lem34PartFn_lt16 (by omega), lem34PartFn_ge16 (by omega)] at heq
          have := congrArg Fin.val heq; simp at this
      · right; dsimp [lem34Mate4] at hy; exact Fin.ext (by omega)
      · dsimp [lem34Mate4] at hx; split_ifs at hx
      · left; by_cases hy16 : y.1 < 16
        · rw [lem34PartFn_lt16 (by omega), lem34PartFn_lt16 hy16] at heq
          have := congrArg Fin.val heq; simp at this; omega
        · rw [lem34PartFn_lt16 (by omega), lem34PartFn_ge16 (by omega)] at heq
          have := congrArg Fin.val heq; simp at this
      · right; dsimp [lem34Mate4] at hy; exact Fin.ext (by omega)
      · dsimp [lem34Mate4] at hx; split_ifs at hx <;> omega
  · rintro (hy8 | rfl)
    · by_cases hy0 : y = 0; · exact Or.inl (by simp [hy0])
      by_cases hy4 : y = 4; · exact Or.inl (by simp [hy4])
      by_cases hy4' : y.1 < 4
      · exact Or.inr ⟨0, by simp, Or.inl ⟨Ne.symm hy0, by
          rw [lem34PartFn_lt16 (by omega), lem34PartFn_lt16 (by omega)]
          exact Fin.ext (by simp; omega)⟩⟩
      · exact Or.inr ⟨4, by simp, Or.inl ⟨Ne.symm hy4, by
          rw [lem34PartFn_lt16 (by omega), lem34PartFn_lt16 (by omega)]
          exact Fin.ext (by simp; omega)⟩⟩
    · exact Or.inr ⟨0, by simp, Or.inr (Or.inl ⟨by omega, by simp [lem34Mate4]⟩)⟩

private lemma lem34_subcover_props {K : Set (Fin 24)}
    (hK : ∀ y : Fin 24, y ∈ K ↔ y.1 < 8 ∨ y = 16) :
    let ℋ₁ := lem34Cover.subcover K
    (ℋ₁.list 4).card = 7 ∧ (ℋ₁.list 2).card = 4 ∧ (ℋ₁.list 3).card = 4 ∧
      (by
        classical
        exact ((ℋ₁.list 4).filter fun y ↦
          (∃ x ∈ ℋ₁.list 2, ℋ₁.graph.Adj x y) ∧ (∃ x ∈ ℋ₁.list 3, ℋ₁.graph.Adj x y))) = ∅ := by
  classical
  have hcov : lem34Cover.IsCoverSize ![4, 4, 4, 4, 8] := fun v ↦ by
    dsimp [lem34Cover, lem34List]; fin_cases v <;> decide
  have h4 : ((lem34Cover.subcover K).list 4).card = 7 := by
    have hbij : ((lem34Cover.subcover K).list 4).card = (lem34Cover.list 4 \ {16}).card :=
      Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ Finset.mem_sdiff.mpr ⟨DpCover.mem_subcover_list_iff.mp hy, fun hy16 ↦
          y.2 ((hK y.1).mpr (Or.inr (Finset.mem_singleton.mp hy16)))⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun c hc ↦ by
          obtain ⟨hc4, hc16⟩ := Finset.mem_sdiff.mp hc
          have hc' := (Finset.mem_filter.mp hc4).2
          have h16 : 16 ≤ c.1 := by
            by_contra hlt
            rw [lem34PartFn_lt16 (by omega)] at hc'
            have := congrArg Fin.val hc'; simp at this; omega
          refine ⟨⟨c, fun hKc ↦ ?_⟩, DpCover.mem_subcover_list_iff.mpr hc4, rfl⟩
          rcases (hK c).mp hKc with h8 | rfl <;> [omega; exact hc16 (Finset.mem_singleton_self _)])
    rw [hbij, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (by decide)), hcov 4]
    decide
  have hcard23 : ∀ v : Fin 5, v = 2 ∨ v = 3 → ((lem34Cover.subcover K).list v).card = 4 := by
    intro v hv
    have hbij : ((lem34Cover.subcover K).list v).card = (lem34Cover.list v).card :=
      Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ DpCover.mem_subcover_list_iff.mp hy)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun c hc ↦ by
          have hc' := (Finset.mem_filter.mp hc).2
          have hc16 : c.1 < 16 := by
            by_contra hge
            rw [lem34PartFn_ge16 (by omega)] at hc'
            rcases hv with rfl | rfl <;> cases Fin.ext_iff.mp hc'
          rw [lem34PartFn_lt16 hc16] at hc'
          have hdiv := congrArg Fin.val hc'; simp at hdiv
          refine ⟨⟨c, fun hKc ↦ ?_⟩, DpCover.mem_subcover_list_iff.mpr hc, rfl⟩
          rcases (hK c).mp hKc with h8 | rfl <;> rcases hv with rfl | rfl <;>
            simp at hdiv <;> omega)
    rw [hbij]; rcases hv with rfl | rfl <;> exact hcov _
  refine ⟨h4, hcard23 2 (Or.inl rfl), hcard23 3 (Or.inr rfl), ?_⟩
  refine Finset.eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨hy4, ⟨x₂, hx₂, hxy₂⟩, ⟨x₃, hx₃, hxy₃⟩⟩ := Finset.mem_filter.mp hy
  have hy4' := (Finset.mem_filter.mp (DpCover.mem_subcover_list_iff.mp hy4)).2
  have hx₂' := (Finset.mem_filter.mp (DpCover.mem_subcover_list_iff.mp hx₂)).2
  have hx₃' := (Finset.mem_filter.mp (DpCover.mem_subcover_list_iff.mp hx₃)).2
  have hy16 : 16 ≤ y.1.1 := by
    by_contra hlt; rw [lem34PartFn_lt16 (by omega)] at hy4'
    have := congrArg Fin.val hy4'; simp at this; omega
  have hx2_lt : x₂.1.1 < 16 := by
    by_contra hge; rw [lem34PartFn_ge16 (by omega)] at hx₂'; cases Fin.ext_iff.mp hx₂'
  have hx3_lt : x₃.1.1 < 16 := by
    by_contra hge; rw [lem34PartFn_ge16 (by omega)] at hx₃'; cases Fin.ext_iff.mp hx₃'
  rw [lem34PartFn_lt16 hx2_lt] at hx₂'; rw [lem34PartFn_lt16 hx3_lt] at hx₃'
  have hx2_val := congrArg Fin.val hx₂'
  have hx3_val := congrArg Fin.val hx₃'
  simp at hx2_val hx3_val
  rw [DpCover.subcover_adj] at hxy₂ hxy₃
  change lem34CoverGraph.Adj _ _ at hxy₂
  change lem34CoverGraph.Adj _ _ at hxy₃
  rw [lem34Adj_lt16_ge16 hx2_lt hy16] at hxy₂
  rw [lem34Adj_lt16_ge16 hx3_lt hy16] at hxy₃
  have hy_ne16 : y.1.1 ≠ 16 := fun h ↦ y.2 ((hK y.1).mpr (Or.inr (Fin.ext h)))
  dsimp [lem34Mate4] at hxy₂ hxy₃; split_ifs at hxy₂ hxy₃ <;> omega

/-- Counterexample to the intermediate claim at line 552 of Lemma 3.4 for
`m = 2, k = 1` (even under Convention 1, where every leaf color is matched into `L(4)`): after
choosing `S₁ = {16}` in `N_H(L(0)) ∩ N_H(L(1)) ∩ L(4)` and removing `N_H[φ(0) ∪ φ(1)]`, the
remaining list `L₁(4)` satisfies `L₁(4) ∩ N_{H₁}(L₁(2)) ∩ N_{H₁}(L₁(3)) = ∅`. -/
theorem not_lem34_step552_starFour :
    ∃ (ℋ : DpCover (starGraph (4 : Fin 5)) (Fin 24)) (S₁ : Finset (Fin 24)),
      let A₀₁ : Finset (Fin 24) := by
        classical
        exact (ℋ.list 4).filter fun y ↦
          (∃ x ∈ ℋ.list 0, ℋ.graph.Adj x y) ∧ (∃ x ∈ ℋ.list 1, ℋ.graph.Adj x y)
      let k := min A₀₁.card 2
      let φ₀ : Finset (Fin 24) := by
        classical exact (ℋ.list 0).filter fun x ↦ ∃ y ∈ S₁, ℋ.graph.Adj x y
      let φ₁ : Finset (Fin 24) := by
        classical exact (ℋ.list 1).filter fun x ↦ ∃ y ∈ S₁, ℋ.graph.Adj x y
      let K : Set (Fin 24) := {y : Fin 24 | y ∈ φ₀ ∪ φ₁ ∨ ∃ x ∈ φ₀ ∪ φ₁, ℋ.graph.Adj x y}
      let ℋ₁ := ℋ.subcover K
      let A₂₃ : Finset {c : Fin 24 // c ∉ K} := by
        classical
        exact (ℋ₁.list 4).filter fun y ↦
          (∃ x ∈ ℋ₁.list 2, ℋ₁.graph.Adj x y) ∧ (∃ x ∈ ℋ₁.list 3, ℋ₁.graph.Adj x y)
      ℋ.IsCoverSize ![4, 4, 4, 4, 8] ∧
        (∀ v : Fin 5, v ≠ 4 → ∀ x ∈ ℋ.list v, ∃ y ∈ ℋ.list 4, ℋ.graph.Adj x y) ∧
        A₀₁.card < 2 ∧ S₁ ⊆ A₀₁ ∧ S₁.card = k ∧
        (ℋ₁.list 4).card = 8 - k ∧ (ℋ₁.list 2).card = 4 ∧ (ℋ₁.list 3).card = 4 ∧
        A₂₃ = ∅ ∧ A₂₃.card < k := by
  classical
  refine ⟨lem34Cover, {16}, ?_⟩
  dsimp only
  have hcov : lem34Cover.IsCoverSize ![4, 4, 4, 4, 8] := fun v ↦ by
    dsimp [lem34Cover, lem34List]; fin_cases v <;> decide
  have hsat : ∀ v : Fin 5, v ≠ 4 → ∀ x ∈ lem34Cover.list v,
      ∃ y ∈ lem34Cover.list 4, lem34Cover.graph.Adj x y := by
    intro v hv x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hx16 : x.1 < 16 := by
      by_contra hge
      rw [lem34PartFn_ge16 (by omega)] at hx'
      exact hv hx'.symm
    have hm16 : 16 ≤ lem34Mate4 x.1 ∧ lem34Mate4 x.1 < 24 := by
      dsimp [lem34Mate4]; split_ifs <;> omega
    refine ⟨⟨lem34Mate4 x.1, hm16.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Or.inr (Or.inl ⟨hx16, rfl⟩)⟩
    exact lem34PartFn_ge16 hm16.1
  have hA₀₁ : ((lem34Cover.list 4).filter fun y ↦
      (∃ x ∈ lem34Cover.list 0, lem34Cover.graph.Adj x y) ∧
        (∃ x ∈ lem34Cover.list 1, lem34Cover.graph.Adj x y)) = {16} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy4, ⟨x₀, hx₀, hxy₀⟩, ⟨x₁, hx₁, hxy₁⟩⟩
      have hy4' := (Finset.mem_filter.mp hy4).2
      have hx₀' := (Finset.mem_filter.mp hx₀).2; have hx₁' := (Finset.mem_filter.mp hx₁).2
      have hy16 : 16 ≤ y.1 := by
        by_contra hlt; rw [lem34PartFn_lt16 (by omega)] at hy4'
        have := congrArg Fin.val hy4'; simp at this; omega
      have hx0_lt : x₀.1 < 4 := by
        by_contra hge
        by_cases h16 : x₀.1 < 16
        · rw [lem34PartFn_lt16 h16] at hx₀'; have := congrArg Fin.val hx₀'; simp at this; omega
        · rw [lem34PartFn_ge16 (by omega)] at hx₀'; cases Fin.ext_iff.mp hx₀'
      have hx1_lt : 4 ≤ x₁.1 ∧ x₁.1 < 8 := by
        by_cases h16 : x₁.1 < 16
        · rw [lem34PartFn_lt16 h16] at hx₁'; have := congrArg Fin.val hx₁'; simp at this; omega
        · rw [lem34PartFn_ge16 (by omega)] at hx₁'; cases Fin.ext_iff.mp hx₁'
      rw [show lem34Cover.graph = lem34CoverGraph from rfl,
        lem34Adj_lt16_ge16 (by omega) hy16] at hxy₀ hxy₁
      dsimp [lem34Mate4] at hxy₀ hxy₁; split_ifs at hxy₀ hxy₁ <;> exact Fin.ext (by omega)
    · rintro rfl; refine ⟨by decide, ⟨0, by decide, ?_⟩, ⟨4, by decide, ?_⟩⟩ <;>
        exact Or.inr (Or.inl ⟨by omega, by simp [lem34Mate4]⟩)
  have hφ₀ : ((lem34Cover.list 0).filter fun x ↦
      ∃ y ∈ ({16} : Finset (Fin 24)), lem34Cover.graph.Adj x y) = {0} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hx0, hxy⟩
      have hx0' := (Finset.mem_filter.mp hx0).2
      have hx0_lt : x.1 < 4 := by
        by_cases h16 : x.1 < 16
        · rw [lem34PartFn_lt16 h16] at hx0'; have := congrArg Fin.val hx0'; simp at this; omega
        · rw [lem34PartFn_ge16 (by omega)] at hx0'; cases Fin.ext_iff.mp hx0'
      rw [show lem34Cover.graph = lem34CoverGraph from rfl,
        lem34Adj_lt16_ge16 (by omega) (by omega)] at hxy
      dsimp [lem34Mate4] at hxy; split_ifs at hxy; exact Fin.ext (by omega)
    · rintro rfl; exact ⟨by decide, Or.inr (Or.inl ⟨by omega, by simp [lem34Mate4]⟩)⟩
  have hφ₁ : ((lem34Cover.list 1).filter fun x ↦
      ∃ y ∈ ({16} : Finset (Fin 24)), lem34Cover.graph.Adj x y) = {4} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hx1, hxy⟩
      have hx1' := (Finset.mem_filter.mp hx1).2
      have hx1_lt : 4 ≤ x.1 ∧ x.1 < 8 := by
        by_cases h16 : x.1 < 16
        · rw [lem34PartFn_lt16 h16] at hx1'; have := congrArg Fin.val hx1'; simp at this; omega
        · rw [lem34PartFn_ge16 (by omega)] at hx1'; cases Fin.ext_iff.mp hx1'
      rw [show lem34Cover.graph = lem34CoverGraph from rfl,
        lem34Adj_lt16_ge16 (by omega) (by omega)] at hxy
      dsimp [lem34Mate4] at hxy; split_ifs at hxy <;> exact Fin.ext (by omega)
    · rintro rfl; exact ⟨by decide, Or.inr (Or.inl ⟨by omega, by simp [lem34Mate4]⟩)⟩
  have hA₀₁_c : ((lem34Cover.list 4).filter fun y ↦
      (∃ x ∈ lem34Cover.list 0, lem34Cover.graph.Adj x y) ∧
        (∃ x ∈ lem34Cover.list 1, lem34Cover.graph.Adj x y)).card = 1 := by
    rw [hA₀₁, Finset.card_singleton]
  have hk_val : min ((lem34Cover.list 4).filter fun y ↦
      (∃ x ∈ lem34Cover.list 0, lem34Cover.graph.Adj x y) ∧
        (∃ x ∈ lem34Cover.list 1, lem34Cover.graph.Adj x y)).card 2 = 1 := by
    rw [hA₀₁_c]; rfl
  have hsub := lem34_subcover_props (lem34_K_iff hφ₀ hφ₁)
  refine ⟨hcov, hsat, by omega, by rw [hA₀₁], by rw [hk_val, Finset.card_singleton],
    by rw [hk_val]; exact hsub.1, hsub.2.1, hsub.2.2.1, ?_, ?_⟩
  · convert hsub.2.2.2
  · rw [hk_val]
    calc
      _ = 0 := by convert (congrArg Finset.card hsub.2.2.2).trans Finset.card_empty
      _ < 1 := Nat.one_pos

end Lemma34Counterexample

/-! ### Corollary 3.5: Four-Cycle Gadget (`cor-4c+2`) -/

section Corollary35

/-- Six-vertex graph from Figure 1 (`4-face.png`) with edges
`0–5, 5–1, 1–4, 4–0, 4–2, 4–3` (`0 ↦ v₁, 1 ↦ v₂, 2 ↦ v₃, 3 ↦ v₄, 4 ↦ v₅, 5 ↦ v₆`). -/
def cor4c2Graph : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 5) ∨ s(u, v) = s(5, 1) ∨ s(u, v) = s(1, 4) ∨
    s(u, v) = s(4, 0) ∨ s(u, v) = s(4, 2) ∨ s(u, v) = s(4, 3)
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := v) (b := u)]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem cor4c2Graph_adj (u v : Fin 6) :
    cor4c2Graph.Adj u v ↔ s(u, v) = s(0, 5) ∨ s(u, v) = s(5, 1) ∨ s(u, v) = s(1, 4) ∨
      s(u, v) = s(4, 0) ∨ s(u, v) = s(4, 2) ∨ s(u, v) = s(4, 3) :=
  Iff.rfl

instance instDecidableRelCor4c2GraphAdj : DecidableRel cor4c2Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (cor4c2Graph_adj u v).symm

/-- Corollary 3.5, unified `(a, b)` form: for `7 * b ≤ 2 * a`, `cor4c2Graph`
is `(![a - 2 * b, a - 2 * b, a - 2 * b, a - 2 * b, a, a - b], fun _ ↦ b)`-DP-colorable. -/
theorem isMultiDpColorable_cor4c2 {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    cor4c2Graph.IsMultiDpColorable
      ![a - 2 * b, a - 2 * b, a - 2 * b, a - 2 * b, a, a - b] (fun _ ↦ b) := by
  classical
  let f : Fin 6 → ℕ := ![a - 2 * b, a - 2 * b, a - 2 * b, a - 2 * b, a, a - b]
  let g : Fin 6 → ℕ := fun _ ↦ b
  let h : Fin 6 → ℕ := fun v ↦ if v = 0 ∨ v = 1 then b / 2 else 0
  let X : Set (Fin 6) := {0, 1}
  let V₁ : Set (Fin 6) := {0, 5, 1}
  let V₂ : Set (Fin 6) := {0, 1, 2, 3, 4}
  have hsep : IsCutSeparation cor4c2Graph X V₁ V₂ := by
    refine IsCutSeparation.of_not_adj_sdiff ?_ ?_ fun u v hu hv ↦ ?_
    · ext x; fin_cases x <;> simp [V₁, V₂]
    · ext x; fin_cases x <;> simp [X, V₁, V₂]
    · have hu5 : u = 5 := by fin_cases u <;> simp_all [X, V₁]
      subst hu5
      fin_cases v <;> simp [X, V₂] at hv <;> decide
  have hSE : StronglyExtendable (cor4c2Graph.induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h u.1) :=
    stronglyExtendable_induce_threePath_mid_one (G := cor4c2Graph) (v₁ := 0) (v₂ := 5) (v₃ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hab
      rfl rfl rfl rfl rfl rfl (by simp [h]) (by simp [h]) (by simp [h])
  intro C ℋ hcov
  refine (stronglyExtendable_cut_dpColorable hsep
    (fun v _ ↦ by dsimp [h, g]; split_ifs <;> omega) hSE ?_) ℋ hcov
  let G₂ := cor4c2Graph.induce V₂
  let f₂ : V₂ → ℕ := fun u ↦ cutReducedListSize cor4c2Graph X V₂ f h u.1
  let g₂ : V₂ → ℕ := fun u ↦ cutReducedTargetSize X g h u.1
  let v₀ : V₂ := ⟨0, by simp [V₂]⟩; let v₁ : V₂ := ⟨1, by simp [V₂]⟩
  let v₂ : V₂ := ⟨2, by simp [V₂]⟩; let v₃ : V₂ := ⟨3, by simp [V₂]⟩
  let v₄ : V₂ := ⟨4, by simp [V₂]⟩
  have hnb4 : (cor4c2Graph.neighborFinset 4).filter (· ∈ X) = {0, 1} := by
    ext x; fin_cases x <;> simp [X, mem_neighborFinset]
  have hnb_03 : ∀ w : Fin 6, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 →
      (cor4c2Graph.neighborFinset w).filter (· ∈ X) = ∅ := fun w hw ↦ by
    ext x; rcases hw with rfl | rfl | rfl | rfl <;> fin_cases x <;>
      simp [X, mem_neighborFinset]
  have hf₂_val : ∀ u : V₂, f₂ u = if u = v₄ then a - 2 * (b / 2)
      else if u = v₀ ∨ u = v₁ then a - 2 * b - b / 2 else a - 2 * b := by
    intro ⟨u, hu⟩
    have hsum4 : ∑ x ∈ (cor4c2Graph.neighborFinset 4).filter (· ∈ X), h x = 2 * (b / 2) := by
      rw [hnb4, Finset.sum_pair (by decide)]; simp [h]; omega
    have hsum03 : ∀ w, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 →
        ∑ x ∈ (cor4c2Graph.neighborFinset w).filter (· ∈ X), h x = 0 := fun w hw ↦ by
      rw [hnb_03 w hw, Finset.sum_empty]
    dsimp only [f₂]
    rw [cutReducedListSize_of_mem hu]
    rcases (by simpa [V₂] using hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
      rfl | rfl | rfl | rfl | rfl
    · rw [hsum03 0 (Or.inl rfl)]; simp [X, f, h, v₀, v₄, Subtype.ext_iff]
    · rw [hsum03 1 (Or.inr (Or.inl rfl))]; simp [X, f, h, v₀, v₁, v₄, Subtype.ext_iff]
    · rw [hsum03 2 (Or.inr (Or.inr (Or.inl rfl)))]; simp [X, f, h, v₀, v₁, v₄, Subtype.ext_iff]
    · rw [hsum03 3 (Or.inr (Or.inr (Or.inr rfl)))]; simp [X, f, h, v₀, v₁, v₄, Subtype.ext_iff]
    · rw [hsum4]; simp [X, f, v₄]
  have hg₂_val : ∀ u : V₂, g₂ u = if u = v₀ ∨ u = v₁ then b - b / 2 else b := by
    intro ⟨u, hu⟩
    dsimp only [g₂]
    rcases (by simpa [V₂] using hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      simp [X, g, h, v₀, v₁, Subtype.ext_iff]
  intro C₂ ℋ₂ hcov₂
  refine (isMultiDpColorable_of_threePath_reduce (G := G₂) (v₁ := v₂) (v₂ := v₄) (v₃ := v₃)
    (by simp [v₂, v₄, Subtype.ext_iff]) (by simp [v₄, v₃, Subtype.ext_iff])
    (by simp [v₂, v₃, Subtype.ext_iff]) (by simp [G₂, v₂, v₄]) (by simp [G₂, v₄, v₃])
    (by simp [G₂, v₂, v₃]) (k := b / 2) (f := f₂) (g := g₂)
    (by rw [hg₂_val]; simp [v₂, v₀, v₁, Subtype.ext_iff]; omega)
    (by rw [hg₂_val]; simp [v₃, v₀, v₁, Subtype.ext_iff]; omega)
    (fun u ↦ by
      rcases u with ⟨u, hu⟩; rw [hf₂_val, hg₂_val]
      rcases (by simpa [V₂] using hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
        simp [v₀, v₁, v₄, Subtype.ext_iff] <;> omega)
    (by rw [hf₂_val, hf₂_val, hf₂_val]; simp [v₂, v₃, v₄, v₀, v₁, Subtype.ext_iff]; omega)
    ?_) ℋ₂ hcov₂
  have hG₂ : G₂ = starGraph v₄ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    rcases (by simpa [V₂] using hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      rcases (by simpa [V₂] using hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      simp [G₂, starGraph_adj, v₄, Subtype.ext_iff]
  let e₅ : Fin 5 ≃ V₂ :=
    { toFun := fun i ↦ ⟨i.castSucc, by fin_cases i <;> simp [V₂]⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u.1, by fin_cases u <;> simp [V₂] at hu ⊢⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  have hcard : Nat.card V₂ = 5 := by rw [Nat.card_congr e₅.symm, Nat.card_fin]
  rw [hG₂]
  let c := b - b / 2
  intro C₃ ℋ₃ hcov₃
  refine isMultiDpColorable_starFour hcard c (r := v₄) ?_ ?_ ?_ ?_ ℋ₃ hcov₃
  · rw [threePathReduceListSize_mid, hf₂_val]; simp [v₄, c]; omega
  · intro ⟨u, hu⟩ hne
    have hu4 : (⟨u, hu⟩ : V₂) ≠ v₄ := hne
    rw [threePathReduceListSize_of_ne_mid hu4, hf₂_val]
    have hun4 : u ≠ 4 := fun h ↦ hu4 (Subtype.ext h)
    rcases (by simpa [V₂] using hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
      rfl | rfl | rfl | rfl | rfl
    · simp [v₀, v₁, v₂, v₃, v₄, Subtype.ext_iff, c]; omega
    · simp [v₀, v₁, v₂, v₃, v₄, Subtype.ext_iff, c]; omega
    · simp [v₀, v₁, v₂, v₃, v₄, Subtype.ext_iff, c]; omega
    · simp [v₀, v₁, v₂, v₃, v₄, Subtype.ext_iff, c]; omega
    · exact absurd rfl hun4
  · rw [threePathReduceTargetSize_of_ne (by simp [v₄, v₂, Subtype.ext_iff])
      (by simp [v₄, v₃, Subtype.ext_iff]), hg₂_val]
    simp [v₄, v₀, v₁, Subtype.ext_iff, c]; omega
  · intro ⟨u, hu⟩ hne
    have hun4 : u ≠ 4 := fun h ↦ hne (Subtype.ext h)
    rcases (by simpa [V₂] using hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
      rfl | rfl | rfl | rfl | rfl
    · simp [hg₂_val, v₀, v₁, v₂, v₃, Subtype.ext_iff, c]
    · simp [hg₂_val, v₀, v₁, v₂, v₃, Subtype.ext_iff, c]
    · simp [hg₂_val, v₀, v₁, v₂, v₃, Subtype.ext_iff, c]
    · simp [hg₂_val, v₀, v₁, v₂, v₃, Subtype.ext_iff, c]
    · exact absurd rfl hun4

/-- Corollary 3.5, `(3 * m, 3 * m, 3 * m, 3 * m, 7 * m, 5 * m)`
specialization. -/
theorem isMultiDpColorable_cor4c2_3m (m : ℕ) :
    cor4c2Graph.IsMultiDpColorable
      ![3 * m, 3 * m, 3 * m, 3 * m, 7 * m, 5 * m] (fun _ ↦ 2 * m) := by
  have hf : (![3 * m, 3 * m, 3 * m, 3 * m, 7 * m, 5 * m] : Fin 6 → ℕ) =
      ![7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m), 7 * m - 2 * (2 * m),
        7 * m, 7 * m - 2 * m] := by
    funext i; fin_cases i <;> simp <;> omega
  rw [hf]
  intro C ℋ hcov
  exact isMultiDpColorable_cor4c2 (a := 7 * m) (b := 2 * m) (by omega) ℋ hcov

end Corollary35

end Papers.arxiv_2201_12028
