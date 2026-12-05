module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Cooperative Colorings of
   Forests", arXiv:2204.10968, https://arxiv.org/abs/2204.10968, DOI:
   https://doi.org/10.37236/11461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_10968.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cooperative Colorings of Forests: Lower Bound for Star Forests

Recursive edge-colored star-forest construction $(G_t, \varphi_t)$ and the lower bound
$m_{\mathcal{F}}(d) \ge m_{\mathcal{S}}(d) \ge (1 + o(1)) \frac{\log d}{\log \log d}$ from
Peter Bradshaw, *Cooperative colorings of forests* (`arXiv:2204.10968`,
*The Electronic Journal of Combinatorics*, 2023, `CC.tex`).

## Main declarations

All declarations live in `Papers.«arxiv-2204.10968»`:

- **Recursive construction**: `lbVertex`, `lbFamily`, `lbGraph`, `lbColoring`,
  `monoSubgraph_lbGraph_eq_lbFamily`.
- **Star-forest and non-adaptability properties**: `lbFamily_isStarForest`,
  `not_exists_isAdaptedSimpleColoring_lbGraph`, `not_hasCooperativeColoring_lbFamily`.
- **Vertex count and monochromatic degree bounds**: `lbCard`, `lbMaxDeg`,
  `card_lbVertex`, `lbFamily_hasMaxDegreeLe`,
  `lbCard_eq_sum_div_factorial`, `lbCard_div_factorial_tendsto_exp`,
  `lbMaxDeg_div_factorial_tendsto_exp`, `two_mul_factorial_le_lbCard`,
  `lbCard_lt_three_mul_factorial`.
- **Finite and asymptotic lower bounds**:
  `lt_coopColoringNum_starForestClass_of_lbMaxDeg_le`,
  `coopColoringNum_starForestClass_lower_bound`,
  `coopColoringNum_forestClass_lower_bound`.

## Source correspondence

Corresponds to `CC.tex` Section 2 (lines 109–148,
`\label{thm:LB}`).
-/

@[expose] public section

namespace Papers.arxiv_2204_10968

open SimpleGraph

/-! ### 1. Recursive Construction of `(G_t, φ_t)` -/

section Construction

/-- Recursive vertex set `V(G_{n+1})` for the star-forest lower-bound construction:
`V(G_1) = Fin 2`, and `V(G_{n+2})` adjoins a new apex `none` to `n + 2` copies of `V(G_{n+1})`. -/
abbrev lbVertex : ℕ → Type
  | 0 => Fin 2
  | n + 1 => Option (Fin (n + 2) × lbVertex n)

lemma lbVertex_zero_def : lbVertex 0 = Fin 2 := rfl

lemma lbVertex_succ_def (n : ℕ) : lbVertex (n + 1) = Option (Fin (n + 2) × lbVertex n) := rfl

/-- `Fintype` instance on `lbVertex n`. -/
scoped instance instFintypeLbVertex : ∀ n : ℕ, Fintype (lbVertex n)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | n + 1 =>
    let _ := instFintypeLbVertex n
    inferInstanceAs (Fintype (Option (Fin (n + 2) × lbVertex n)))

/-- `DecidableEq` instance on `lbVertex n`. -/
scoped instance instDecidableEqLbVertex : ∀ n : ℕ, DecidableEq (lbVertex n)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | n + 1 =>
    let _ := instDecidableEqLbVertex n
    inferInstanceAs (DecidableEq (Option (Fin (n + 2) × lbVertex n)))

/-- Monochromatic graph family `𝒢_{n+1} : Fin (n + 1) → SimpleGraph (lbVertex n)`.
At `n = 0`, the unique color graph is `K_2 = ⊤`. At `n + 1`, color `i` connects the new apex
`none` to all vertices in copy `i`, and inside each copy `j` embeds color `k` whenever
`j.succAbove k = i` (corresponding to the shift function `ψ_j`). -/
def lbFamily : ∀ n : ℕ, Fin (n + 1) → SimpleGraph (lbVertex n)
  | 0, _ => ⊤
  | n + 1, i =>
    { Adj := fun u v ↦ match u, v with
        | none, none => False
        | none, some (j, _) => j = i
        | some (j, _), none => j = i
        | some (j₁, u'), some (j₂, v') =>
            j₁ = j₂ ∧ ∃ k : Fin (n + 1), j₁.succAbove k = i ∧ (lbFamily n k).Adj u' v'
      symm := ⟨by
        rintro (_ | ⟨j₁, u'⟩) (_ | ⟨j₂, v'⟩) h
        · exact h
        · exact h
        · exact h
        · rcases h with ⟨rfl, k, hk, hadj⟩
          exact ⟨rfl, k, hk, hadj.symm⟩⟩
      loopless := ⟨by
        rintro (_ | ⟨j, u'⟩) h
        · exact h
        · rcases h with ⟨_, k, _, hadj⟩
          exact (lbFamily n k).loopless.irrefl u' hadj⟩ }

lemma lbFamily_zero_def (i : Fin 1) : lbFamily 0 i = ⊤ := rfl

@[simp, grind =]
lemma lbFamily_zero_adj (i : Fin 1) (u v : Fin 2) : (lbFamily 0 i).Adj u v ↔ u ≠ v := Iff.rfl

@[grind =]
lemma lbFamily_succ_adj_none_none (n : ℕ) (i : Fin (n + 2)) :
    (lbFamily (n + 1) i).Adj none none ↔ False := Iff.rfl

@[simp, grind =]
lemma lbFamily_succ_adj_none_some (n : ℕ) (i j : Fin (n + 2)) (u : lbVertex n) :
    (lbFamily (n + 1) i).Adj none (some (j, u)) ↔ j = i := Iff.rfl

@[simp, grind =]
lemma lbFamily_succ_adj_some_none (n : ℕ) (i j : Fin (n + 2)) (u : lbVertex n) :
    (lbFamily (n + 1) i).Adj (some (j, u)) none ↔ j = i := Iff.rfl

@[simp, grind =]
lemma lbFamily_succ_adj_some_some (n : ℕ) (i j₁ j₂ : Fin (n + 2)) (u v : lbVertex n) :
    (lbFamily (n + 1) i).Adj (some (j₁, u)) (some (j₂, v)) ↔
      j₁ = j₂ ∧ ∃ k : Fin (n + 1), j₁.succAbove k = i ∧ (lbFamily n k).Adj u v := Iff.rfl

/-- Distinct monochromatic subgraphs in `lbFamily n` are edge-disjoint. -/
theorem lbFamily_edge_disjoint :
    ∀ (n : ℕ) {i₁ i₂ : Fin (n + 1)} {u v : lbVertex n},
      (lbFamily n i₁).Adj u v → (lbFamily n i₂).Adj u v → i₁ = i₂
  | 0, _, _, _, _, _, _ => Fin.ext (by omega)
  | n + 1, _, _, none, none, h₁, _ => h₁.elim
  | n + 1, _, _, none, some (_, _), h₁, h₂ => by
    rw [lbFamily_succ_adj_none_some] at h₁ h₂
    exact h₁.symm.trans h₂
  | n + 1, _, _, some (_, _), none, h₁, h₂ => by
    rw [lbFamily_succ_adj_some_none] at h₁ h₂
    exact h₁.symm.trans h₂
  | n + 1, _, _, some (_, _), some (_, _), h₁, h₂ => by
    rcases h₁ with ⟨rfl, k₁, hk₁, hadj₁⟩
    rcases h₂ with ⟨_, k₂, hk₂, hadj₂⟩
    have hk : k₁ = k₂ := lbFamily_edge_disjoint n hadj₁ hadj₂
    rw [← hk₁, ← hk₂, hk]

/-- The underlying simple graph `G_{n+1}` obtained as the union of the monochromatic graphs in
`lbFamily n`. -/
def lbGraph (n : ℕ) : SimpleGraph (lbVertex n) :=
  ⨆ i : Fin (n + 1), lbFamily n i

lemma lbGraph_def (n : ℕ) : lbGraph n = ⨆ i : Fin (n + 1), lbFamily n i := rfl

@[simp, grind =]
lemma lbGraph_adj (n : ℕ) (u v : lbVertex n) :
    (lbGraph n).Adj u v ↔ ∃ i : Fin (n + 1), (lbFamily n i).Adj u v := by
  rw [lbGraph_def, iSup_adj]

/-- Every edge of `lbGraph n` belongs to some monochromatic subgraph `lbFamily n i`. -/
lemma exists_lbFamily_mem_edgeSet (n : ℕ) (e : (lbGraph n).edgeSet) :
    ∃ i : Fin (n + 1), e.1 ∈ (lbFamily n i).edgeSet := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, lbGraph_adj] at he
    obtain ⟨i, hi⟩ := he
    exact ⟨i, hi⟩

/-- The canonical edge coloring `φ_{n+1} : E(G_{n+1}) → Fin (n + 1)` assigning each edge its
unique color in `lbFamily n`. -/
noncomputable def lbColoring (n : ℕ) (e : (lbGraph n).edgeSet) : Fin (n + 1) :=
  (exists_lbFamily_mem_edgeSet n e).choose

lemma lbColoring_def (n : ℕ) (e : (lbGraph n).edgeSet) :
    lbColoring n e = (exists_lbFamily_mem_edgeSet n e).choose := rfl

lemma lbColoring_mem_edgeSet (n : ℕ) (e : (lbGraph n).edgeSet) :
    e.1 ∈ (lbFamily n (lbColoring n e)).edgeSet :=
  (exists_lbFamily_mem_edgeSet n e).choose_spec

@[simp]
lemma lbColoring_eq_iff (n : ℕ) {u v : lbVertex n} (h : (lbGraph n).Adj u v)
    (i : Fin (n + 1)) :
    lbColoring n ⟨s(u, v), h⟩ = i ↔ (lbFamily n i).Adj u v := by
  constructor
  · intro heq
    have hmem : (lbFamily n (lbColoring n ⟨s(u, v), h⟩)).Adj u v :=
      lbColoring_mem_edgeSet n ⟨s(u, v), h⟩
    rwa [heq] at hmem
  · intro hi
    exact lbFamily_edge_disjoint n (lbColoring_mem_edgeSet n ⟨s(u, v), h⟩) hi

/-- The monochromatic subgraphs of `(lbGraph n, lbColoring n)` coincide with `lbFamily n`. -/
theorem monoSubgraph_lbGraph_eq_lbFamily (n : ℕ) :
    monoSubgraph (lbGraph n) (lbColoring n) = lbFamily n := by
  funext i
  ext u v
  rw [monoSubgraph_adj]
  constructor
  · rintro ⟨h, hi⟩
    exact (lbColoring_eq_iff n h i).mp hi
  · intro hi
    have h : (lbGraph n).Adj u v := (lbGraph_adj n u v).mpr ⟨i, hi⟩
    exact ⟨h, (lbColoring_eq_iff n h i).mpr hi⟩

end Construction

/-! ### 2. Star-Forest Structure and Non-Adaptability -/

section StructureAndNonAdaptability

private lemma lbFamily_succ_reachable_none_aux (n : ℕ) (i : Fin (n + 2)) :
    ∀ {x y : lbVertex (n + 1)}, (lbFamily (n + 1) i).Walk x y →
      (x = none ∨ ∃ u : lbVertex n, x = some (i, u)) →
      y = none ∨ ∃ v : lbVertex n, y = some (i, v)
  | _, _, Walk.nil, hx => hx
  | _, _, Walk.cons (v := b) hab p, hx => by
    apply lbFamily_succ_reachable_none_aux n i p
    rcases hx with rfl | ⟨u, rfl⟩
    · cases b with
      | none => exact hab.elim
      | some jv =>
        rcases jv with ⟨j, v⟩
        have hji : j = i := hab
        subst hji
        exact Or.inr ⟨v, rfl⟩
    · cases b with
      | none => exact Or.inl rfl
      | some jv =>
        rcases jv with ⟨j, v⟩
        rcases hab with ⟨_, k, hk, _⟩
        exact (Fin.succAbove_ne i k hk).elim

private lemma lbFamily_succ_walk_copy_ne (n : ℕ) {i j : Fin (n + 2)} (hji : j ≠ i)
    {k : Fin (n + 1)} (hk : j.succAbove k = i) {x y : lbVertex (n + 1)}
    (p : (lbFamily (n + 1) i).Walk x y) :
    ∀ u : lbVertex n, x = some (j, u) →
      ∃ v : lbVertex n, y = some (j, v) ∧ (lbFamily n k).Reachable u v := by
  induction p with
  | nil =>
    intro u hx
    exact ⟨u, hx, Reachable.refl u⟩
  | @cons _ b _ hab _ ih =>
    intro u hx
    subst hx
    cases b with
    | none => exact (hji hab).elim
    | some jw =>
      rcases jw with ⟨j', w⟩
      rcases hab with ⟨rfl, k', hk', huw⟩
      have hkk' : k' = k := Fin.succAbove_right_injective (hk'.trans hk.symm)
      subst hkk'
      obtain ⟨v, hy, hwv⟩ := ih w rfl
      exact ⟨v, hy, (Adj.reachable huw).trans hwv⟩

private lemma lbFamily_succ_isStar_none_comp (n : ℕ) (i : Fin (n + 2)) :
    ((lbFamily (n + 1) i).induce
      ((lbFamily (n + 1) i).connectedComponentMk none).supp).IsStar := by
  rw [isStar_iff_exists_center_adj_iff]
  refine ⟨⟨none, rfl⟩, fun u v ↦ ?_⟩
  have hmem : ∀ z : ((lbFamily (n + 1) i).connectedComponentMk none).supp,
      z.1 = none ∨ ∃ w : lbVertex n, z.1 = some (i, w) := fun z ↦ by
    obtain ⟨p⟩ := ConnectedComponent.exact z.2
    exact lbFamily_succ_reachable_none_aux n i p.reverse (Or.inl rfl)
  rcases hmem u with hu | ⟨wu, hu⟩ <;> rcases hmem v with hv | ⟨wv, hv⟩
  · have heq : u = v := Subtype.ext (hu.trans hv.symm)
    subst heq
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    exact ((lbFamily (n + 1) i).induce _).loopless.irrefl u
  · have huctr : u = ⟨none, rfl⟩ := Subtype.ext hu
    have hne : u ≠ v := fun h ↦ by
      have := congrArg Subtype.val h; rw [hu, hv] at this; cases this
    change (lbFamily (n + 1) i).Adj u.1 v.1 ↔ _
    rw [hu, hv, lbFamily_succ_adj_none_some]
    exact ⟨fun _ ↦ ⟨hne, Or.inl huctr⟩, fun _ ↦ rfl⟩
  · have hvctr : v = ⟨none, rfl⟩ := Subtype.ext hv
    have hne : u ≠ v := fun h ↦ by
      have := congrArg Subtype.val h; rw [hu, hv] at this; cases this
    change (lbFamily (n + 1) i).Adj u.1 v.1 ↔ _
    rw [hu, hv, lbFamily_succ_adj_some_none]
    exact ⟨fun _ ↦ ⟨hne, Or.inr hvctr⟩, fun _ ↦ rfl⟩
  · change (lbFamily (n + 1) i).Adj u.1 v.1 ↔ _
    rw [hu, hv, lbFamily_succ_adj_some_some]
    have hu' : u ≠ ⟨none, rfl⟩ := fun h ↦ by
      have := congrArg Subtype.val h; rw [hu] at this; cases this
    have hv' : v ≠ ⟨none, rfl⟩ := fun h ↦ by
      have := congrArg Subtype.val h; rw [hv] at this; cases this
    simp only [true_and, ne_eq, hu', hv', or_self, and_false, iff_false, not_exists, not_and]
    intro k hk _
    exact Fin.succAbove_ne i k hk

/-- Every monochromatic subgraph `lbFamily n i` is a star forest. -/
theorem lbFamily_isStarForest :
    ∀ (n : ℕ) (i : Fin (n + 1)), IsStarForest (lbFamily n i)
  | 0, _ => by
    have hstar : (⊤ : SimpleGraph (Fin 2)).IsStar := by
      rw [isStar_iff_exists_center_adj_iff]
      exact ⟨0, fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
    exact IsStar.isStarForest hstar
  | n + 1, i => by
    rw [isStarForest_iff]
    intro c
    obtain ⟨x, rfl⟩ := c.exists_rep
    cases x with
    | none => exact lbFamily_succ_isStar_none_comp n i
    | some ju =>
      rcases ju with ⟨j, u⟩
      by_cases hji : j = i
      · subst hji
        have hcomp : (lbFamily (n + 1) j).connectedComponentMk (some (j, u)) =
            (lbFamily (n + 1) j).connectedComponentMk none :=
          ConnectedComponent.sound (Adj.reachable (by simp))
        change ((lbFamily (n + 1) j).induce
          ((lbFamily (n + 1) j).connectedComponentMk (some (j, u))).supp).IsStar
        rw [hcomp]
        exact lbFamily_succ_isStar_none_comp n j
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hji)
        have hih := (isStarForest_iff _).mp (lbFamily_isStarForest n k)
          ((lbFamily n k).connectedComponentMk u)
        rw [isStar_iff_exists_center_adj_iff] at hih ⊢
        obtain ⟨ctr, hctr⟩ := hih
        let embedHom : (lbFamily n k) →g (lbFamily (n + 1) i) :=
          { toFun := fun w ↦ some (j, w)
            map_rel' := fun {_ _} hadj ↦ ⟨rfl, k, hk, hadj⟩ }
        have hctr_mem : some (j, ctr.1) ∈
            ((lbFamily (n + 1) i).connectedComponentMk (some (j, u))).supp := by
          obtain ⟨p⟩ := ConnectedComponent.exact ctr.2
          exact ConnectedComponent.sound ⟨p.map embedHom⟩
        refine ⟨⟨some (j, ctr.1), hctr_mem⟩, fun a b ↦ ?_⟩
        have hex : ∀ z : ((lbFamily (n + 1) i).connectedComponentMk (some (j, u))).supp,
            ∃ w : ((lbFamily n k).connectedComponentMk u).supp, z.1 = some (j, w.1) := fun z ↦ by
          obtain ⟨p⟩ := ConnectedComponent.exact z.2
          obtain ⟨w, hzw, huw⟩ := lbFamily_succ_walk_copy_ne n hji hk p.reverse u rfl
          exact ⟨⟨w, ConnectedComponent.sound huw.symm⟩, hzw⟩
        obtain ⟨wa, ha⟩ := hex a
        obtain ⟨wb, hb⟩ := hex b
        change (lbFamily (n + 1) i).Adj a.1 b.1 ↔ _
        rw [ha, hb, lbFamily_succ_adj_some_some]
        have hiff := hctr wa wb
        change (lbFamily n k).Adj wa.1 wb.1 ↔ _ at hiff
        have hstep : (j = j ∧ ∃ k' : Fin (n + 1), j.succAbove k' = i ∧
            (lbFamily n k').Adj wa.1 wb.1) ↔ (lbFamily n k).Adj wa.1 wb.1 := by
          constructor
          · rintro ⟨_, k', hk', hadj⟩
            have hkk' : k' = k := Fin.succAbove_right_injective (hk'.trans hk.symm)
            exact hkk' ▸ hadj
          · intro hadj
            exact ⟨rfl, k, hk, hadj⟩
        rw [hstep, hiff]
        have ha_eq : a = ⟨some (j, ctr.1), hctr_mem⟩ ↔ wa = ctr := by
          rw [Subtype.ext_iff, Subtype.ext_iff, ha, Option.some.injEq, Prod.mk.injEq]
          simp
        have hb_eq : b = ⟨some (j, ctr.1), hctr_mem⟩ ↔ wb = ctr := by
          rw [Subtype.ext_iff, Subtype.ext_iff, hb, Option.some.injEq, Prod.mk.injEq]
          simp
        have hab_eq : a = b ↔ wa = wb := by
          rw [Subtype.ext_iff, Subtype.ext_iff, ha, hb, Option.some.injEq, Prod.mk.injEq]
          simp
        simp only [ne_eq, hab_eq, ha_eq, hb_eq]

/-- `(lbGraph n, lbColoring n)` admits no adapted coloring with `n + 1` colors. -/
theorem not_exists_isAdaptedSimpleColoring_lbGraph :
    ∀ n : ℕ, ¬ ∃ σ : lbVertex n → Fin (n + 1),
      IsAdaptedSimpleColoring (lbGraph n) (lbColoring n) σ
  | 0 => by
    rintro ⟨σ, hσ⟩
    have hadj : (lbGraph 0).Adj (0 : Fin 2) (1 : Fin 2) := by
      rw [lbGraph_adj]
      exact ⟨0, by rw [lbFamily_zero_adj]; decide⟩
    exact hσ hadj ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  | n + 1 => by
    rintro ⟨σ, hσ⟩
    have hcopy : ∀ i : Fin (n + 2), ∃ u : lbVertex n, σ (some (i, u)) = i := by
      intro i
      by_contra hnone
      push Not at hnone
      have hex : ∀ u : lbVertex n, ∃ k : Fin (n + 1), i.succAbove k = σ (some (i, u)) :=
        fun u ↦ Fin.exists_succAbove_eq (hnone u)
      let σ' : lbVertex n → Fin (n + 1) := fun u ↦ (hex u).choose
      have hσ'_spec : ∀ u, i.succAbove (σ' u) = σ (some (i, u)) := fun u ↦ (hex u).choose_spec
      apply not_exists_isAdaptedSimpleColoring_lbGraph n
      refine ⟨σ', fun u v huv ⟨hu, hv⟩ ↦ ?_⟩
      set k := lbColoring n ⟨s(u, v), huv⟩
      have hfam : (lbFamily n k).Adj u v := (lbColoring_eq_iff n huv k).mp rfl
      have hfam' : (lbFamily (n + 1) (i.succAbove k)).Adj (some (i, u)) (some (i, v)) :=
        ⟨rfl, k, rfl, hfam⟩
      have huv' : (lbGraph (n + 1)).Adj (some (i, u)) (some (i, v)) :=
        (lbGraph_adj (n + 1) _ _).mpr ⟨i.succAbove k, hfam'⟩
      have hcol : lbColoring (n + 1) ⟨s(some (i, u), some (i, v)), huv'⟩ = i.succAbove k :=
        (lbColoring_eq_iff (n + 1) huv' (i.succAbove k)).mpr hfam'
      exact hσ huv' ⟨hcol.trans (by rw [hu, hσ'_spec u]), hcol.trans (by rw [hv, hσ'_spec v])⟩
    obtain ⟨u, hu⟩ := hcopy (σ none)
    have hfam : (lbFamily (n + 1) (σ none)).Adj none (some (σ none, u)) := rfl
    have hadj : (lbGraph (n + 1)).Adj none (some (σ none, u)) :=
      (lbGraph_adj (n + 1) _ _).mpr ⟨σ none, hfam⟩
    have hcol : lbColoring (n + 1) ⟨s(none, some (σ none, u)), hadj⟩ = σ none :=
      (lbColoring_eq_iff (n + 1) hadj (σ none)).mpr hfam
    exact hσ hadj ⟨hcol, hcol.trans hu.symm⟩

/-- The star-forest family `lbFamily n` admits no cooperative coloring. -/
theorem not_hasCooperativeColoring_lbFamily (n : ℕ) :
    ¬ HasCooperativeColoring (lbFamily n) := by
  rw [← monoSubgraph_lbGraph_eq_lbFamily n,
    ← exists_isAdaptedSimpleColoring_iff_hasCooperativeColoring]
  exact not_exists_isAdaptedSimpleColoring_lbGraph n

end StructureAndNonAdaptability

/-! ### 3. Vertex Count `V_t`, Monochromatic Max Degree `Δ_t`, and Factorial Asymptotics -/

section CountingAndBounds

/-- Vertex count `V_{n+1} = |V(G_{n+1})|`: `V_1 = 2`, `V_{n+2} = (n + 2) * V_{n+1} + 1`. -/
def lbCard : ℕ → ℕ
  | 0 => 2
  | n + 1 => (n + 2) * lbCard n + 1

lemma lbCard_zero_def : lbCard 0 = 2 := rfl

lemma lbCard_succ_def (n : ℕ) : lbCard (n + 1) = (n + 2) * lbCard n + 1 := rfl

@[simp, grind =]
lemma lbCard_zero : lbCard 0 = 2 := rfl

@[simp, grind =]
lemma lbCard_succ (n : ℕ) : lbCard (n + 1) = (n + 2) * lbCard n + 1 := rfl

/-- Monochromatic maximum degree bound `Δ_{n+1}`: `Δ_1 = 1`, `Δ_{n+2} = V_{n+1}`. -/
def lbMaxDeg : ℕ → ℕ
  | 0 => 1
  | n + 1 => lbCard n

lemma lbMaxDeg_zero_def : lbMaxDeg 0 = 1 := rfl

lemma lbMaxDeg_succ_def (n : ℕ) : lbMaxDeg (n + 1) = lbCard n := rfl

@[simp, grind =]
lemma lbMaxDeg_zero : lbMaxDeg 0 = 1 := rfl

@[simp, grind =]
lemma lbMaxDeg_succ (n : ℕ) : lbMaxDeg (n + 1) = lbCard n := rfl

/-- Exact vertex count of `lbVertex n`. -/
theorem card_lbVertex : ∀ n : ℕ, Fintype.card (lbVertex n) = lbCard n
  | 0 => by
    change Fintype.card (Fin 2) = 2
    simp
  | n + 1 => by
    change Fintype.card (Option (Fin (n + 2) × lbVertex n)) = (n + 2) * lbCard n + 1
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, card_lbVertex n]

lemma one_le_lbCard (n : ℕ) : 1 ≤ lbCard n := by
  induction n with
  | zero => decide
  | succ n _ => rw [lbCard_succ]; omega

lemma lbMaxDeg_le_lbCard (n : ℕ) : lbMaxDeg n ≤ lbCard n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [lbMaxDeg_succ, lbCard_succ]
    have := one_le_lbCard n
    nlinarith

lemma lbCard_strictMono : StrictMono lbCard := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [lbCard_succ]
  have := one_le_lbCard n
  nlinarith

lemma lbMaxDeg_strictMono : StrictMono lbMaxDeg := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => decide
  | succ n =>
    rw [lbMaxDeg_succ, lbMaxDeg_succ]
    exact lbCard_strictMono (Nat.lt_succ_self n)

/-- Every monochromatic subgraph `lbFamily n i` has maximum degree at most `lbMaxDeg n`. -/
theorem lbFamily_hasMaxDegreeLe :
    ∀ (n : ℕ) (i : Fin (n + 1)), HasMaxDegreeLe (lbFamily n i) (lbMaxDeg n)
  | 0, _ => by
    change HasMaxDegreeLe (⊤ : SimpleGraph (Fin 2)) 1
    rw [hasMaxDegreeLe_iff_forall_degree_le]
    intro v
    fin_cases v <;> decide
  | n + 1, i => by
    rw [hasMaxDegreeLe_iff]
    rintro (_ | ⟨j, u⟩)
    · have hsub : (lbFamily (n + 1) i).neighborSet none =
          Set.range (fun u : lbVertex n ↦ (some (i, u) : lbVertex (n + 1))) := by
        ext z
        cases z with
        | none => simp
        | some ju =>
          rcases ju with ⟨j', u'⟩
          simp [eq_comm]
      have hinj : Function.Injective (fun u : lbVertex n ↦ (some (i, u) : lbVertex (n + 1))) :=
        fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2
      rw [hsub, ← Set.image_univ, hinj.encard_image, Set.encard_univ,
        ENat.card_eq_coe_fintype_card, card_lbVertex n, lbMaxDeg_succ]
    · by_cases hji : j = i
      · subst hji
        have hsub : (lbFamily (n + 1) j).neighborSet (some (j, u)) = {none} := by
          ext z
          cases z with
          | none => simp
          | some jv =>
            rcases jv with ⟨j', v⟩
            simp only [mem_neighborSet, lbFamily_succ_adj_some_some, Set.mem_singleton_iff,
              reduceCtorEq, iff_false, not_and, not_exists]
            intro _ k hk _
            exact Fin.succAbove_ne j k hk
        rw [hsub, Set.encard_singleton, lbMaxDeg_succ]
        exact_mod_cast one_le_lbCard n
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hji)
        let f : lbVertex n → lbVertex (n + 1) := fun v ↦ some (j, v)
        have hinj : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2
        have himg : (lbFamily (n + 1) i).neighborSet (some (j, u)) =
            f '' (lbFamily n k).neighborSet u := by
          ext z
          cases z with
          | none =>
            simp only [mem_neighborSet, lbFamily_succ_adj_some_none, Set.mem_image, f,
              reduceCtorEq, and_false, exists_false, iff_false]
            exact hji
          | some jv =>
            rcases jv with ⟨j', v⟩
            simp only [mem_neighborSet, lbFamily_succ_adj_some_some, Set.mem_image, f,
              Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, k', hk', huv⟩
              have hkk' : k' = k := Fin.succAbove_right_injective (hk'.trans hk.symm)
              exact ⟨v, hkk' ▸ huv, rfl, rfl⟩
            · rintro ⟨w, huw, rfl, rfl⟩
              exact ⟨rfl, k, hk, huw⟩
        rw [himg, hinj.encard_image, lbMaxDeg_succ]
        exact ((hasMaxDegreeLe_iff _ _).mp (lbFamily_hasMaxDegreeLe n k) u).trans
          (Nat.cast_le.mpr (lbMaxDeg_le_lbCard n))

/-- Exact closed form for `V_{n+1}` in terms of factorial quotients:
`lbCard n = ∑ k ∈ Finset.range (n + 2), (n + 1)! / k!`. -/
theorem lbCard_eq_sum_div_factorial :
    ∀ n : ℕ, lbCard n = ∑ k ∈ Finset.range (n + 2), (n + 1).factorial / k.factorial
  | 0 => by decide
  | n + 1 => by
    calc lbCard (n + 1)
        = (n + 2) * lbCard n + 1 := lbCard_succ n
      _ = (n + 2) * (∑ k ∈ Finset.range (n + 2), (n + 1).factorial / k.factorial) + 1 := by
          rw [lbCard_eq_sum_div_factorial n]
      _ = (∑ k ∈ Finset.range (n + 2), (n + 2).factorial / k.factorial) + 1 := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.factorial_succ (n + 1), Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hkle)]
      _ = ∑ k ∈ Finset.range (n + 3), (n + 2).factorial / k.factorial := by
          rw [Finset.sum_range_succ _ (n + 2), Nat.div_self (Nat.factorial_pos _)]

/-- Exact real-valued identity `V_{n+1} / (n + 1)! = ∑_{k=0}^{n+1} 1 / k!`. -/
theorem lbCard_div_factorial_eq_sum (n : ℕ) :
    (lbCard n : ℝ) / ((n + 1).factorial : ℝ) =
      ∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (k.factorial : ℝ) := by
  have hfac_ne : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hfac_ne, Finset.sum_mul, lbCard_eq_sum_div_factorial n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdvd : k.factorial ∣ (n + 1).factorial := Nat.factorial_dvd_factorial hkle
  rw [Nat.cast_div hdvd (by positivity), one_div, inv_mul_eq_div]

private lemma hasSum_one_div_factorial :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (k.factorial : ℝ)) (Real.exp 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa [one_pow] using h

/-- `V_t = (e + o(1)) t!`, i.e., `lbCard n / (n + 1)! → exp 1` as `n → ∞`. -/
theorem lbCard_div_factorial_tendsto_exp :
    Filter.Tendsto (fun n : ℕ ↦ (lbCard n : ℝ) / ((n + 1).factorial : ℝ))
      Filter.atTop (nhds (Real.exp 1)) := by
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (1 : ℝ) / (k.factorial : ℝ))
      Filter.atTop (nhds (Real.exp 1)) := hasSum_one_div_factorial.tendsto_sum_nat
  have hshift := htend.comp (Filter.tendsto_add_atTop_nat 2)
  exact hshift.congr fun n ↦ (lbCard_div_factorial_eq_sum n).symm

/-- `Δ_t = (e + o(1)) (t - 1)!`, i.e., `lbMaxDeg n / n! → exp 1` as `n → ∞`. -/
theorem lbMaxDeg_div_factorial_tendsto_exp :
    Filter.Tendsto (fun n : ℕ ↦ (lbMaxDeg n : ℝ) / (n.factorial : ℝ))
      Filter.atTop (nhds (Real.exp 1)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simpa [lbMaxDeg_succ] using lbCard_div_factorial_tendsto_exp

/-- Lower bound `2 * (n + 1)! ≤ V_{n+1}`. -/
theorem two_mul_factorial_le_lbCard (n : ℕ) : 2 * (n + 1).factorial ≤ lbCard n := by
  rw [lbCard_eq_sum_div_factorial n]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp
  have hsum := Finset.sum_le_sum_of_subset (f := fun k ↦ (n + 1).factorial / k.factorial) hsub
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Nat.factorial_zero, Nat.factorial_one,
    Nat.div_one] at hsum
  omega

/-- Upper bound `V_{n+1} < 3 * (n + 1)!` (following from `∑_{k=0}^{n+1} 1 / k! < e < 3`). -/
theorem lbCard_lt_three_mul_factorial (n : ℕ) : lbCard n < 3 * (n + 1).factorial := by
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hsum_le : (lbCard n : ℝ) / ((n + 1).factorial : ℝ) ≤ Real.exp 1 := by
    rw [lbCard_div_factorial_eq_sum n, ← hasSum_one_div_factorial.tsum_eq]
    exact hasSum_one_div_factorial.summable.sum_le_tsum (Finset.range (n + 2))
      (fun _ _ ↦ by positivity)
  have hlt : (lbCard n : ℝ) / ((n + 1).factorial : ℝ) < 3 :=
    lt_of_le_of_lt hsum_le (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlt' : (lbCard n : ℝ) < 3 * ((n + 1).factorial : ℝ) := (div_lt_iff₀ hfac_pos).mp hlt
  exact_mod_cast hlt'

end CountingAndBounds

/-! ### 4. Finite and Asymptotic Lower Bounds -/

section LowerBound

/-- Finite lower bound: whenever `Δ_{n+1} ≤ d`, we have `n + 1 < m_{\mathcal{S}}(d)`
(equivalently, `n + 2 ≤ m_{\mathcal{S}}(d)`). -/
theorem lt_coopColoringNum_starForestClass_of_lbMaxDeg_le {n d : ℕ} (hd : lbMaxDeg n ≤ d) :
    n + 1 < coopColoringNum starForestClass d := by
  refine Nat.lt_of_succ_le (le_coopColoringNum_of_not_bound fun hbound ↦ ?_)
  have hcc := hbound (lbVertex n) (Fin (n + 1)) (lbFamily n) (by simp)
    (fun i ↦ (starForestClass_apply _).mpr (lbFamily_isStarForest n i))
    (fun i ↦ HasMaxDegreeLe.mono (lbFamily_hasMaxDegreeLe n i) hd)
  exact not_hasCooperativeColoring_lbFamily n hcc

private lemma exists_max_lbMaxDeg_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ n : ℕ, lbMaxDeg n ≤ d ∧ d < lbMaxDeg (n + 1) := by
  have hex : ∃ m : ℕ, d < lbMaxDeg m := ⟨d + 1, lt_of_lt_of_le (Nat.lt_succ_self d)
    (lbMaxDeg_strictMono.id_le (d + 1))⟩
  let m := Nat.find hex
  have hm : d < lbMaxDeg m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    have : d < 1 := by simpa [h0] using hm
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · have hlt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.zero_lt_one
    have hnot := Nat.find_min hex hlt
    omega
  · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)]

/-- Main lower bound for star forests: for every `ε > 0`, eventually as `d → ∞`,
`(1 - ε) * (log d / log (log d)) ≤ m_{\mathcal{S}}(d)`. -/
theorem coopColoringNum_starForestClass_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop,
      (1 - ε) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
        (coopColoringNum starForestClass d : ℝ) := by
  intro ε hε
  let D : ℕ := Nat.ceil (max (Real.exp (Real.exp 1)) (Real.exp (Real.log 3 / ε))) + 1
  rw [Filter.eventually_atTop]
  refine ⟨D, fun d hd ↦ ?_⟩
  have hD_ge1 : Real.exp (Real.exp 1) < (d : ℝ) := by
    have h1 : Real.exp (Real.exp 1) ≤ (Nat.ceil (max (Real.exp (Real.exp 1))
        (Real.exp (Real.log 3 / ε))) : ℝ) :=
      le_trans (le_max_left _ _) (Nat.le_ceil _)
    have h2 : (D : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    push_cast [D] at h2
    linarith
  have hD_ge2 : Real.exp (Real.log 3 / ε) < (d : ℝ) := by
    have h1 : Real.exp (Real.log 3 / ε) ≤ (Nat.ceil (max (Real.exp (Real.exp 1))
        (Real.exp (Real.log 3 / ε))) : ℝ) :=
      le_trans (le_max_right _ _) (Nat.le_ceil _)
    have h2 : (D : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    push_cast [D] at h2
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans (Real.exp_pos _) hD_ge1
  have hd_one : 1 ≤ d := by
    have h1 : (1 : ℝ) < (d : ℝ) :=
      lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hD_ge1
    exact_mod_cast h1.le
  have hlogd_gt_e : Real.exp 1 < Real.log (d : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hD_ge1
    rwa [Real.log_exp] at this
  have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans (Real.exp_pos 1) hlogd_gt_e
  have hloglogd_gt_one : 1 < Real.log (Real.log (d : ℝ)) := by
    have := Real.log_lt_log (Real.exp_pos 1) hlogd_gt_e
    rwa [Real.log_exp] at this
  have hloglogd_pos : 0 < Real.log (Real.log (d : ℝ)) := lt_trans zero_lt_one hloglogd_gt_one
  have hlogd_gt_div : Real.log 3 / ε < Real.log (d : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hD_ge2
    rwa [Real.log_exp] at this
  have hlog3_lt : Real.log 3 < ε * Real.log (d : ℝ) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hlogd_gt_div
  obtain ⟨n, hnd, hd_lt⟩ := exists_max_lbMaxDeg_le hd_one
  have hcoop : n + 1 < coopColoringNum starForestClass d :=
    lt_coopColoringNum_starForestClass_of_lbMaxDeg_le hnd
  set t : ℕ := n + 1
  have ht_pos : 0 < t := Nat.succ_pos n
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have ht_le_coop : (t : ℝ) ≤ (coopColoringNum starForestClass d : ℝ) := by
    exact_mod_cast hcoop.le
  suffices h : (1 - ε) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤ (t : ℝ) from
    h.trans ht_le_coop
  by_contra hlt
  push Not at hlt
  have hdt : (d : ℝ) < 3 * (t : ℝ) ^ t := by
    have h1 : d < 3 * t.factorial := lt_trans hd_lt (lbCard_lt_three_mul_factorial n)
    have h2 : t.factorial ≤ t ^ t := Nat.factorial_le_pow t
    have h3 : d < 3 * t ^ t := lt_of_lt_of_le h1 (Nat.mul_le_mul_left 3 h2)
    exact_mod_cast h3
  have hlog_ineq : Real.log (d : ℝ) < Real.log 3 + (t : ℝ) * Real.log (t : ℝ) := by
    have h1 := Real.log_lt_log hd_pos hdt
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    exact h1
  have ht_le_logd : (t : ℝ) ≤ Real.log (d : ℝ) := by
    have hfrac : Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) :=
      div_le_self hlogd_pos.le hloglogd_gt_one.le
    have h1m : (1 - ε) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
        Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) := by
      nlinarith [div_pos hlogd_pos hloglogd_pos]
    exact le_trans hlt.le (h1m.trans hfrac)
  have hlogt_le : Real.log (t : ℝ) ≤ Real.log (Real.log (d : ℝ)) :=
    Real.log_le_log ht_real_pos ht_le_logd
  have hmul_le : (t : ℝ) * Real.log (t : ℝ) ≤ (1 - ε) * Real.log (d : ℝ) := by
    have h1 : (t : ℝ) * Real.log (t : ℝ) ≤ (t : ℝ) * Real.log (Real.log (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogt_le ht_real_pos.le
    have h2 : (t : ℝ) * Real.log (Real.log (d : ℝ)) ≤
        (1 - ε) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) *
          Real.log (Real.log (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hlt.le hloglogd_pos.le
    have h3 : (1 - ε) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) *
        Real.log (Real.log (d : ℝ)) = (1 - ε) * Real.log (d : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hloglogd_pos.ne']
    exact (h1.trans h2).trans h3.le
  linarith

/-- Lower bound for forests: for every `ε > 0`, eventually as `d → ∞`,
`(1 - ε) * (log d / log (log d)) ≤ m_{\mathcal{F}}(d)`. -/
theorem coopColoringNum_forestClass_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop,
      (1 - ε) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
        (coopColoringNum forestClass d : ℝ) := by
  intro ε hε
  filter_upwards [coopColoringNum_starForestClass_lower_bound ε hε] with d hd
  exact hd.trans (Nat.cast_le.mpr
    (coopColoringNum_mono_class starForestClass_subset_forestClass d))

end LowerBound

end Papers.arxiv_2204_10968
