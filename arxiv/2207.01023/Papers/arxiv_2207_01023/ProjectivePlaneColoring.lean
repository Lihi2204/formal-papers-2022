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

public import Papers.arxiv_2207_01023.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Projective Plane Matrix Construction for `arXiv:2207.01023`

Formalization of the finite projective plane construction of row-complete matrices and the
resulting lower bound on $\mathrm{achr}(K_{r^2 + r + 1} \square K_{(r + 1)s})$ from Mirko Horňák,
*"On the achromatic number of the Cartesian product of two complete graphs"* (`arXiv:2207.01023`),
together with the order lower bound $2 \le r$ and the Fano plane witness for $r = 2$ recalled from
`PaperLib.Combinatorics.Configuration.MOLS`.

## Main declarations

- `Papers.arxiv_2207_01023.two_le_of_isProjectivePlaneOrder`: every finite projective plane has
  order $r \ge 2$.
- `Papers.arxiv_2207_01023.fano_isProjectivePlaneOrder`: the Fano plane witnesses
  `IsProjectivePlaneOrder 2`.
- `Papers.arxiv_2207_01023.lemma_fppl_part1_of_card`: existence of a row-complete box matrix in
  $\mathcal{M}^*(r^2 + r + 1, (r + 1)s, \gamma)$ for any color type $\gamma$ of cardinality
  $(r^2 + r + 1)s$ when $s \ge r + 1$.
- `Papers.arxiv_2207_01023.lemma_fppl_part1_fin`: canonical `Fin`-colored version of the
  projective plane matrix construction.
- `Papers.arxiv_2207_01023.lemma_fppl_part1`: existence of a natural-number color set $C$ of
  size $(r^2 + r + 1)s$ with $\mathcal{M}^*(r^2 + r + 1, (r + 1)s, C) \neq \emptyset$.
- `Papers.arxiv_2207_01023.lemma_fppl_part2`: lower bound
  $\mathrm{achr}(K_{r^2 + r + 1} \square K_{(r + 1)s}) \ge (r^2 + r + 1)s$.
- `Papers.arxiv_2207_01023.lemma_fppl`: combined projective plane matrix and achromatic number
  lower bound.

## Source correspondence

Corresponds to `main.tex`:
- `\label{fppl}`: `Papers.arxiv_2207_01023.lemma_fppl_part1`,
  `Papers.arxiv_2207_01023.lemma_fppl_part2`, and `Papers.arxiv_2207_01023.lemma_fppl`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 1. Basic Order Bounds and Fano Plane Witness -/

/-- Every finite projective plane order satisfies `2 ≤ r`. -/
theorem two_le_of_isProjectivePlaneOrder {r : ℕ} (hr : IsProjectivePlaneOrder r) : 2 ≤ r := by
  by_contra hlt
  exact Configuration.not_existsFiniteProjectivePlane_of_lt_two (by omega) hr

/-- Existence of a finite projective plane of order `2` (the Fano plane). -/
theorem fano_isProjectivePlaneOrder : IsProjectivePlaneOrder 2 :=
  Configuration.existsFiniteProjectivePlane_two

/-! ### 2. Modular Arithmetic Helpers -/

private lemma mod_lt_two_mul {x s : ℕ} (hx : x < 2 * s) :
    x % s = if x < s then x else x - s := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hsx : s ≤ x := Nat.le_of_not_lt h
    rw [Nat.mod_eq_sub_mod hsx, Nat.mod_eq_of_lt (by omega)]

private lemma mod_add_right_inj {s a t₁ t₂ : ℕ} (ht₁ : t₁ < s) (ht₂ : t₂ < s)
    (h : (a + t₁) % s = (a + t₂) % s) : t₁ = t₂ := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le t₁) ht₁
  have ha : a % s < s := Nat.mod_lt a hs
  have h1 : (a % s + t₁) % s = (a % s + t₂) % s := by
    simpa [Nat.add_mod] using h
  have hL : (a % s + t₁) % s = if a % s + t₁ < s then a % s + t₁ else a % s + t₁ - s :=
    mod_lt_two_mul (by omega)
  have hR : (a % s + t₂) % s = if a % s + t₂ < s then a % s + t₂ else a % s + t₂ - s :=
    mod_lt_two_mul (by omega)
  rw [hL, hR] at h1
  split_ifs at h1 <;> omega

private lemma mod_add_left_inj {s a₁ a₂ t : ℕ} (ha₁ : a₁ < s) (ha₂ : a₂ < s)
    (h : (a₁ + t) % s = (a₂ + t) % s) : a₁ = a₂ := by
  rw [Nat.add_comm a₁ t, Nat.add_comm a₂ t] at h
  exact mod_add_right_inj ha₁ ha₂ h

private lemma exists_fin_add_mod_eq {s : ℕ} (hs : 0 < s) (a : ℕ) (t : Fin s) :
    ∃ u : Fin s, (a + u.1) % s = t.1 := by
  refine ⟨⟨(s - a % s + t.1) % s, Nat.mod_lt _ hs⟩, ?_⟩
  have ha : a % s < s := Nat.mod_lt a hs
  calc
    (a + (s - a % s + t.1) % s) % s
      = (a % s + (s - a % s + t.1) % s % s) % s := Nat.add_mod _ _ _
    _ = (a % s + (s - a % s + t.1) % s) % s := by rw [Nat.mod_mod]
    _ = (a % s % s + (s - a % s + t.1) % s) % s := by rw [Nat.mod_mod]
    _ = (a % s + (s - a % s + t.1)) % s := (Nat.add_mod _ _ _).symm
    _ = (s + t.1) % s := by rw [show a % s + (s - a % s + t.1) = s + t.1 by omega]
    _ = t.1 % s := Nat.add_mod_left _ _
    _ = t.1 := Nat.mod_eq_of_lt t.2

/-! ### 3. Direct Projective Plane Matrix Construction -/

private def projPlaneMatrix {P L : Type} [Membership P L] {r s : ℕ} (hs : 0 < s)
    (rowPt : ∀ l : L, Fin (r + 1) ≃ {p : P // p ∈ l})
    (colLine : ∀ p : P, {l : L // p ∈ l} ≃ Fin (r + 1))
    (l : L) (jt : Fin (r + 1) × Fin s) : P × Fin s :=
  let p := (rowPt l jt.1).1
  let idx := colLine p ⟨l, (rowPt l jt.1).2⟩
  (p, ⟨(idx.1 + jt.2.1) % s, Nat.mod_lt _ hs⟩)

private lemma subtype_line_eq_of_colLine_eq {P L : Type} [Membership P L] {r : ℕ}
    (colLine : ∀ p : P, {l : L // p ∈ l} ≃ Fin (r + 1))
    {p₁ p₂ : P} (hp : p₁ = p₂) {l₁ l₂ : L} (h₁ : p₁ ∈ l₁) (h₂ : p₂ ∈ l₂)
    (hidx : (colLine p₁ ⟨l₁, h₁⟩).1 = (colLine p₂ ⟨l₂, h₂⟩).1) : l₁ = l₂ := by
  subst hp
  have hsub : (⟨l₁, h₁⟩ : {l : L // p₁ ∈ l}) = ⟨l₂, h₂⟩ :=
    (colLine p₁).injective (Fin.ext hidx)
  exact congrArg Subtype.val hsub

private lemma exists_col_projPlaneMatrix {P L : Type} [Membership P L] {r s : ℕ} (hs : 0 < s)
    (rowPt : ∀ l : L, Fin (r + 1) ≃ {p : P // p ∈ l})
    (colLine : ∀ p : P, {l : L // p ∈ l} ≃ Fin (r + 1))
    {l : L} {p : P} (hp : p ∈ l) (t : Fin s) :
    ∃ jt : Fin (r + 1) × Fin s, projPlaneMatrix hs rowPt colLine l jt = (p, t) := by
  let j := (rowPt l).symm ⟨p, hp⟩
  have hj : rowPt l j = ⟨p, hp⟩ := (rowPt l).apply_symm_apply ⟨p, hp⟩
  have hq : (rowPt l j).1 = p := congrArg Subtype.val hj
  let idx := colLine (rowPt l j).1 ⟨l, (rowPt l j).2⟩
  obtain ⟨u, hu⟩ := exists_fin_add_mod_eq hs idx.1 t
  exact ⟨(j, u), Prod.ext hq (Fin.ext hu)⟩

private lemma isRowComplete_projPlaneMatrix {P L : Type} [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L] {r s : ℕ}
    (hord : Configuration.ProjectivePlane.order P L = r) (hs : r + 1 ≤ s) :
    ∃ N : L → Fin (r + 1) × Fin s → P × Fin s,
      SimpleGraph.IsRowCompleteBoxMatrix N := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hs_pos : 0 < s := by omega
  have hcard_pt : ∀ l : L, Fintype.card {p : P // p ∈ l} = r + 1 := by
    intro l
    rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount,
      Configuration.ProjectivePlane.pointCount_eq P l, hord]
  have hcard_ln : ∀ p : P, Fintype.card {l : L // p ∈ l} = r + 1 := by
    intro p
    rw [← Nat.card_eq_fintype_card, ← Configuration.lineCount,
      Configuration.ProjectivePlane.lineCount_eq L p, hord]
  let rowPt : ∀ l : L, Fin (r + 1) ≃ {p : P // p ∈ l} :=
    fun l ↦ (Fintype.equivFinOfCardEq (hcard_pt l)).symm
  let colLine : ∀ p : P, {l : L // p ∈ l} ≃ Fin (r + 1) :=
    fun p ↦ Fintype.equivFinOfCardEq (hcard_ln p)
  let N := projPlaneMatrix hs_pos rowPt colLine
  obtain ⟨p₀, -, -, l₀, -⟩ := Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  have : Nonempty L := ⟨l₀⟩
  have : Nonempty (Fin (r + 1) × Fin s) := ⟨⟨⟨0, Nat.succ_pos r⟩, ⟨0, hs_pos⟩⟩⟩
  refine ⟨N, (SimpleGraph.isRowCompleteBoxMatrix_iff_forall_ne_of_nonempty N).mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro l ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ heq
    have hfst : (rowPt l j₁).1 = (rowPt l j₂).1 := congrArg Prod.fst heq
    have hj : j₁ = j₂ := (rowPt l).injective (Subtype.ext hfst)
    subst hj
    have hsnd :
        ((colLine (rowPt l j₁).1 ⟨l, (rowPt l j₁).2⟩).1 + t₁.1) % s =
          ((colLine (rowPt l j₁).1 ⟨l, (rowPt l j₁).2⟩).1 + t₂.1) % s :=
      congrArg (fun x : P × Fin s ↦ x.2.1) heq
    exact Prod.ext rfl (Fin.ext (mod_add_right_inj t₁.2 t₂.2 hsnd))
  · intro ⟨j, t⟩ l₁ l₂ heq
    have hfst : (rowPt l₁ j).1 = (rowPt l₂ j).1 := congrArg Prod.fst heq
    let idx₁ := colLine (rowPt l₁ j).1 ⟨l₁, (rowPt l₁ j).2⟩
    let idx₂ := colLine (rowPt l₂ j).1 ⟨l₂, (rowPt l₂ j).2⟩
    have hsnd : (idx₁.1 + t.1) % s = (idx₂.1 + t.1) % s :=
      congrArg (fun x : P × Fin s ↦ x.2.1) heq
    have hidx : idx₁.1 = idx₂.1 :=
      mod_add_left_inj (Nat.lt_of_lt_of_le idx₁.2 hs) (Nat.lt_of_lt_of_le idx₂.2 hs) hsnd
    exact subtype_line_eq_of_colLine_eq colLine hfst (rowPt l₁ j).2 (rowPt l₂ j).2 hidx
  · rintro ⟨p₁, t₁⟩ ⟨p₂, t₂⟩ _
    by_cases hp : p₁ = p₂
    · subst hp
      have hpos_ln : 0 < Fintype.card {l : L // p₁ ∈ l} := by
        rw [hcard_ln p₁]
        exact Nat.succ_pos r
      obtain ⟨⟨l, hl⟩⟩ := Fintype.card_pos_iff.mp hpos_ln
      obtain ⟨jt₁, h1⟩ := exists_col_projPlaneMatrix hs_pos rowPt colLine hl t₁
      obtain ⟨jt₂, h2⟩ := exists_col_projPlaneMatrix hs_pos rowPt colLine hl t₂
      exact ⟨l, jt₁, jt₂, h1, h2⟩
    · obtain ⟨l, ⟨hl₁, hl₂⟩, _⟩ := Configuration.HasLines.existsUnique_line P L p₁ p₂ hp
      obtain ⟨jt₁, h1⟩ := exists_col_projPlaneMatrix hs_pos rowPt colLine hl₁ t₁
      obtain ⟨jt₂, h2⟩ := exists_col_projPlaneMatrix hs_pos rowPt colLine hl₂ t₂
      exact ⟨l, jt₁, jt₂, h1, h2⟩

private lemma isRowComplete_reindexed {α β δ α' β' δ' : Type*}
    {N : α → β → δ} (hN : SimpleGraph.IsRowCompleteBoxMatrix N)
    (eRow : α' ≃ α) (eCol : β' ≃ β) (eVal : δ ≃ δ') :
    SimpleGraph.IsRowCompleteBoxMatrix (fun i j ↦ eVal (N (eRow i) (eCol j))) := by
  refine ⟨⟨fun i j₁ j₂ h ↦ eCol.injective (hN.1.1 (eRow i) (eVal.injective h)),
    fun j i₁ i₂ h ↦ eRow.injective (hN.1.2 (eCol j) (eVal.injective h))⟩, ?_, ?_⟩
  · intro d'
    obtain ⟨⟨a, b⟩, hab⟩ := hN.2.1 (eVal.symm d')
    change N a b = eVal.symm d' at hab
    exact ⟨(eRow.symm a, eCol.symm b), by simp [hab]⟩
  · intro d₁' d₂' hne
    have hne' : eVal.symm d₁' ≠ eVal.symm d₂' := fun h ↦ hne (eVal.symm.injective h)
    obtain ⟨a, b₁, b₂, h1, h2⟩ := hN.2.2 (eVal.symm d₁') (eVal.symm d₂') hne'
    exact ⟨eRow.symm a, eCol.symm b₁, eCol.symm b₂, by simp [h1], by simp [h2]⟩

private lemma exists_isRowCompleteBoxMatrix_fin {r s : ℕ}
    (hr : IsProjectivePlaneOrder r) (hs : r + 1 ≤ s) :
    ∃ M : Fin (r ^ 2 + r + 1) → Fin ((r + 1) * s) → Fin ((r ^ 2 + r + 1) * s),
      SimpleGraph.IsRowCompleteBoxMatrix M := by
  obtain ⟨P, L, _, _, _, _, hord⟩ := (isProjectivePlaneOrder_iff r).mp hr
  cases nonempty_fintype P
  cases nonempty_fintype L
  obtain ⟨N, hN⟩ := isRowComplete_projPlaneMatrix hord hs
  have hcardP : Fintype.card P = r ^ 2 + r + 1 := by
    rw [Configuration.ProjectivePlane.card_points P L, hord]
  have hcardL : Fintype.card L = r ^ 2 + r + 1 := by
    rw [Configuration.ProjectivePlane.card_lines P L, hord]
  let eRow : Fin (r ^ 2 + r + 1) ≃ L := (Fintype.equivFinOfCardEq hcardL).symm
  let eCol : Fin ((r + 1) * s) ≃ Fin (r + 1) × Fin s := finProdFinEquiv.symm
  let eVal : P × Fin s ≃ Fin ((r ^ 2 + r + 1) * s) :=
    ((Fintype.equivFinOfCardEq hcardP).prodCongr (Equiv.refl (Fin s))).trans finProdFinEquiv
  exact ⟨_, isRowComplete_reindexed hN eRow eCol eVal⟩

/-! ### 4. Projective Plane Matrix Class and Achromatic Lower Bound -/

/-- For any finite projective plane order `r`, `s ≥ r + 1`, and finite color type `γ` of
cardinality `(r ^ 2 + r + 1) * s`, the class
`MatStarClass (r ^ 2 + r + 1) ((r + 1) * s) (Finset.univ : Finset γ)` is nonempty. -/
theorem lemma_fppl_part1_of_card {r s : ℕ} {γ : Type*} [Fintype γ]
    (hr : IsProjectivePlaneOrder r) (hs : r + 1 ≤ s)
    (hγ : Fintype.card γ = (r ^ 2 + r + 1) * s) :
    (MatStarClass (r ^ 2 + r + 1) ((r + 1) * s) (Finset.univ : Finset γ)).Nonempty := by
  obtain ⟨M₀, hM₀⟩ := exists_isRowCompleteBoxMatrix_fin hr hs
  let e : Fin ((r ^ 2 + r + 1) * s) ≃ γ := (Fintype.equivFinOfCardEq hγ).symm
  let M : Fin (r ^ 2 + r + 1) → Fin ((r + 1) * s) → γ := fun i j ↦ e (M₀ i j)
  have hM : SimpleGraph.IsRowCompleteBoxMatrix M :=
    isRowComplete_reindexed hM₀ (Equiv.refl _) (Equiv.refl _) e
  refine ⟨M, mem_matStarClass_iff.mpr ⟨mem_matClass_iff.mpr
    ⟨fun _ _ ↦ Finset.mem_univ _, hM.1, fun c₁ _ c₂ _ hne ↦ Or.inl (hM.2.2 c₁ c₂ hne)⟩,
    fun c₁ _ c₂ _ hne ↦ hM.2.2 c₁ c₂ hne⟩⟩

/-- Canonical `Fin`-colored version of the projective plane matrix construction. -/
theorem lemma_fppl_part1_fin {r s : ℕ} (hr : IsProjectivePlaneOrder r) (hs : r + 1 ≤ s) :
    (MatStarClass (r ^ 2 + r + 1) ((r + 1) * s)
      (Finset.univ : Finset (Fin ((r ^ 2 + r + 1) * s)))).Nonempty :=
  lemma_fppl_part1_of_card hr hs (Fintype.card_fin _)

/-- If `r` is a finite projective plane order and `r + 1 ≤ s`, there exists a color set
`C : Finset ℕ` of size `(r ^ 2 + r + 1) * s` such that
`MatStarClass (r ^ 2 + r + 1) ((r + 1) * s) C` is nonempty. -/
theorem lemma_fppl_part1 {r s : ℕ} (hr : IsProjectivePlaneOrder r) (hs : r + 1 ≤ s) :
    ∃ C : Finset ℕ, C.card = (r ^ 2 + r + 1) * s ∧
      (MatStarClass (r ^ 2 + r + 1) ((r + 1) * s) C).Nonempty := by
  obtain ⟨M₀, hM₀⟩ := exists_isRowCompleteBoxMatrix_fin hr hs
  let n := (r ^ 2 + r + 1) * s
  let C : Finset ℕ := (Finset.univ : Finset (Fin n)).image Fin.val
  let M : Fin (r ^ 2 + r + 1) → Fin ((r + 1) * s) → ℕ := fun i j ↦ (M₀ i j).1
  have hC : C.card = n := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ, Fintype.card_fin]
  have hprop : SimpleGraph.IsProperBoxMatrix M :=
    ⟨fun i j₁ j₂ h ↦ hM₀.1.1 i (Fin.ext h), fun j i₁ i₂ h ↦ hM₀.1.2 j (Fin.ext h)⟩
  have hrow : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg Fin.val h)
    obtain ⟨i, j₁, j₂, h1, h2⟩ := hM₀.2.2 x₁ x₂ hx
    exact ⟨i, j₁, j₂, congrArg Fin.val h1, congrArg Fin.val h2⟩
  refine ⟨C, hC, M, mem_matStarClass_iff.mpr ⟨mem_matClass_iff.mpr
    ⟨fun i j ↦ Finset.mem_image_of_mem Fin.val (Finset.mem_univ (M₀ i j)), hprop,
      fun c₁ hc₁ c₂ hc₂ hne ↦ Or.inl (hrow c₁ hc₁ c₂ hc₂ hne)⟩, hrow⟩⟩

/-- If `r` is a finite projective plane order and `r + 1 ≤ s`, then
`(r ^ 2 + r + 1) * s ≤ achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s)`. -/
theorem lemma_fppl_part2 {r s : ℕ} (hr : IsProjectivePlaneOrder r) (hs : r + 1 ≤ s) :
    (r ^ 2 + r + 1) * s ≤ achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s) := by
  obtain ⟨M, hM⟩ := exists_isRowCompleteBoxMatrix_fin hr hs
  have hcol : (completeGraphBoxProd (r ^ 2 + r + 1) ((r + 1) * s)).CompleteColorable
      ((r ^ 2 + r + 1) * s) :=
    (SimpleGraph.completeColorable_completeGraph_boxProd_iff
      (Fin (r ^ 2 + r + 1)) (Fin ((r + 1) * s)) ((r ^ 2 + r + 1) * s)).mpr
      ⟨M, hM.isCompleteBoxMatrix⟩
  have hle : (((r ^ 2 + r + 1) * s : ℕ) : ℕ∞) ≤
      (achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s) : ℕ∞) := by
    rw [natCast_achrCompleteProd]
    exact hcol.le_achromaticNumber
  exact Nat.cast_le.mp hle

/-- Combined projective plane matrix construction and achromatic number lower bound for
`K_{r^2 + r + 1} □ K_{(r + 1)s}` when `r + 1 ≤ s`. -/
theorem lemma_fppl {r s : ℕ} (hr : IsProjectivePlaneOrder r) (hs : r + 1 ≤ s) :
    (∃ C : Finset ℕ, C.card = (r ^ 2 + r + 1) * s ∧
      (MatStarClass (r ^ 2 + r + 1) ((r + 1) * s) C).Nonempty) ∧
    (r ^ 2 + r + 1) * s ≤ achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s) :=
  ⟨lemma_fppl_part1 hr hs, lemma_fppl_part2 hr hs⟩

end Papers.arxiv_2207_01023
