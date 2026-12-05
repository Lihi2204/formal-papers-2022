module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Kingsley Nosa Onaiwu, and Deborah Olayide Ajayi, "Hamiltonian Complete Number of
   Some Variants of Caterpillar Graphs", arXiv:2209.04204, https://arxiv.org/abs/2209.04204.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import Papers.arxiv_2209_04204.LinearForest

/-!
# Linear-Forest Decomposition of Parameterized Caterpillars

Reduces `maxLinearForestEdges (caterpillarGraph p)` to a discrete optimization over spine-edge
selections `s : Fin n → Bool`:
- Every `s` realizes a spanning linear forest `caterpillarLinearForest p s ≤ caterpillarGraph p`
  with `caterpillarLinearForestScore p s` edges.
- Conversely, every spanning linear forest `F ≤ caterpillarGraph p` induces a spine-edge selection
  `s` with `|E(F)| ≤ caterpillarLinearForestScore p s`.

## Main declarations

- `Papers.arxiv_2209_04204.spineAdjCount`: spine degree at spine vertex `i` induced by `s`.
- `Papers.arxiv_2209_04204.activeSpineEdges`: number of active spine edges in `s`.
- `Papers.arxiv_2209_04204.caterpillarLinearForestScore`: optimal edge score for selection `s`.
- `Papers.arxiv_2209_04204.caterpillarLinearForest`: explicit spanning linear forest realizing
  `caterpillarLinearForestScore p s`.
- `Papers.arxiv_2209_04204.caterpillarLinearForestScore_le_maxLinearForestEdges`: lower bound on
  `maxLinearForestEdges (caterpillarGraph p)`.
- `Papers.arxiv_2209_04204.maxLinearForestEdges_caterpillarGraph_le`: universal upper bound on
  `maxLinearForestEdges (caterpillarGraph p)`.
- `Papers.arxiv_2209_04204.sum_spineAdjCount`: spine-degree sum identity.

## Source correspondence

Internal linear-forest engine for Sections 3–4 of `main.tex`
(`arXiv:2209.04204v2`).
-/

public section

namespace Papers.arxiv_2209_04204

open SimpleGraph

/-- For a spine-edge selection `s : Fin n → Bool` (where `s i = true` with `i.val + 1 < n` means
the spine edge `(i, i + 1)` is included), the spine degree contributed to spine vertex `i` is
`1` for an active left edge `(i - 1, i)` plus `1` for an active right edge `(i, i + 1)`. -/
def spineAdjCount {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℕ :=
  (if _h : 0 < i.val then if s ⟨i.val - 1, by omega⟩ then 1 else 0 else 0) +
  (if _h : i.val + 1 < n then if s i then 1 else 0 else 0)

lemma spineAdjCount_def {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    spineAdjCount s i =
      (if _h : 0 < i.val then if s ⟨i.val - 1, by omega⟩ then 1 else 0 else 0) +
      (if _h : i.val + 1 < n then if s i then 1 else 0 else 0) := by
  unfold spineAdjCount; rfl

/-- `spineAdjCount s i` is always at most `2`. -/
lemma spineAdjCount_le_two {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    spineAdjCount s i ≤ 2 := by
  rw [spineAdjCount_def]
  split_ifs <;> omega

/-- Number of active spine edges in selection `s : Fin n → Bool`. -/
def activeSpineEdges {n : ℕ} (s : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if i.val + 1 < n ∧ s i then 1 else 0

lemma activeSpineEdges_def {n : ℕ} (s : Fin n → Bool) :
    activeSpineEdges s = ∑ i : Fin n, if i.val + 1 < n ∧ s i then 1 else 0 := by
  unfold activeSpineEdges; rfl

/-- Maximum number of edges of a spanning linear forest of `caterpillarGraph p` whose spine edges
are precisely those selected by `s : Fin n → Bool`. -/
def caterpillarLinearForestScore {n : ℕ} (p : Fin n → ℕ) (s : Fin n → Bool) : ℕ :=
  activeSpineEdges s + ∑ i : Fin n, min (p i) (2 - spineAdjCount s i)

lemma caterpillarLinearForestScore_def {n : ℕ} (p : Fin n → ℕ) (s : Fin n → Bool) :
    caterpillarLinearForestScore p s =
      activeSpineEdges s + ∑ i : Fin n, min (p i) (2 - spineAdjCount s i) := by
  unfold caterpillarLinearForestScore; rfl

/-- Constructive spanning linear forest of `caterpillarGraph p` realizing the score
`caterpillarLinearForestScore p s` for any spine-edge selection `s : Fin n → Bool`. -/
def caterpillarLinearForest {n : ℕ} (p : Fin n → ℕ) (s : Fin n → Bool) :
    SimpleGraph (Fin n ⊕ (Σ i : Fin n, Fin (p i))) where
  Adj
    | .inl i, .inl j =>
      (i.val + 1 = j.val ∧ s i = true) ∨ (j.val + 1 = i.val ∧ s j = true)
    | .inl i, .inr ⟨j, k⟩ => i = j ∧ k.val < 2 - spineAdjCount s i
    | .inr ⟨i, k⟩, .inl j => i = j ∧ k.val < 2 - spineAdjCount s j
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr ⟨_, _⟩ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩
    | .inr ⟨_, _⟩, .inl _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1.symm ▸ h2⟩
    | .inr _, .inr _ => fun h ↦ h
  loopless.irrefl
    | .inl i => by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    | .inr _ => False.elim

lemma caterpillarLinearForest_adj_inl_inl {n : ℕ} {p : Fin n → ℕ} {s : Fin n → Bool}
    {i j : Fin n} :
    (caterpillarLinearForest p s).Adj (.inl i) (.inl j) ↔
      (i.val + 1 = j.val ∧ s i = true) ∨ (j.val + 1 = i.val ∧ s j = true) := by
  unfold caterpillarLinearForest; rfl

lemma caterpillarLinearForest_adj_inl_inr {n : ℕ} {p : Fin n → ℕ} {s : Fin n → Bool}
    {i : Fin n} {j : Fin n} {k : Fin (p j)} :
    (caterpillarLinearForest p s).Adj (.inl i) (.inr ⟨j, k⟩) ↔
      i = j ∧ k.val < 2 - spineAdjCount s i := by
  unfold caterpillarLinearForest; rfl

lemma caterpillarLinearForest_adj_inr_inl {n : ℕ} {p : Fin n → ℕ} {s : Fin n → Bool}
    {i : Fin n} {k : Fin (p i)} {j : Fin n} :
    (caterpillarLinearForest p s).Adj (.inr ⟨i, k⟩) (.inl j) ↔
      i = j ∧ k.val < 2 - spineAdjCount s j := by
  unfold caterpillarLinearForest; rfl

lemma caterpillarLinearForest_adj_inr_inr {n : ℕ} {p : Fin n → ℕ} {s : Fin n → Bool}
    {x y : Σ i : Fin n, Fin (p i)} :
    (caterpillarLinearForest p s).Adj (.inr x) (.inr y) ↔ False := by
  unfold caterpillarLinearForest; rfl

lemma caterpillarLinearForest_le {n : ℕ} (p : Fin n → ℕ) (s : Fin n → Bool) :
    caterpillarLinearForest p s ≤ caterpillarGraph p := by
  rintro (i | ⟨i, k⟩) (j | ⟨j, l⟩) h
  · rw [caterpillarLinearForest_adj_inl_inl] at h
    simp only [caterpillarGraph_adj_inl_inl, pathGraph_adj]
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rw [caterpillarLinearForest_adj_inl_inr] at h
    exact h.1
  · rw [caterpillarLinearForest_adj_inr_inl] at h
    exact h.1
  · rw [caterpillarLinearForest_adj_inr_inr] at h
    exact False.elim h

private lemma spineNb_ncard_eq {n : ℕ} {p : Fin n → ℕ}
    {F : SimpleGraph (Fin n ⊕ (Σ i : Fin n, Fin (p i)))} (hFG : F ≤ caterpillarGraph p)
    (s : Fin n → Bool) (i : Fin n)
    (hR_iff : ∀ h : i.val + 1 < n, F.Adj (.inl i) (.inl ⟨i.val + 1, h⟩) ↔ s i = true)
    (hL_iff : ∀ h : 0 < i.val, F.Adj (.inl i) (.inl ⟨i.val - 1, by omega⟩) ↔
      s ⟨i.val - 1, by omega⟩ = true) :
    (F.neighborSet (.inl i) ∩ Set.range Sum.inl).ncard = spineAdjCount s i := by
  let L : Set (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
    if _h : 0 < i.val then
      if s ⟨i.val - 1, by omega⟩ then {.inl ⟨i.val - 1, by omega⟩} else ∅
    else ∅
  let R : Set (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
    if h : i.val + 1 < n then
      if s i then {.inl ⟨i.val + 1, h⟩} else ∅
    else ∅
  have hLR : (F.neighborSet (.inl i) ∩ Set.range Sum.inl) = L ∪ R := by
    ext (j | x)
    · simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_range, Sum.inl.injEq,
        exists_eq, and_true, Set.mem_union]
      constructor
      · intro hadj
        have hadjG := hFG hadj
        rw [caterpillarGraph_adj_inl_inl, pathGraph_adj] at hadjG
        rcases hadjG with h1 | h1
        · right
          have hilt : i.val + 1 < n := by omega
          have hj : j = ⟨i.val + 1, hilt⟩ := Fin.ext h1.symm
          have hs : s i = true := (hR_iff hilt).mp (hj ▸ hadj)
          simp [R, hilt, hs, hj]
        · left
          have hi0 : 0 < i.val := by omega
          have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hs : s ⟨i.val - 1, by omega⟩ = true := (hL_iff hi0).mp (hj ▸ hadj)
          simp [L, hi0, hs, hj]
      · rintro (hL | hR)
        · simp only [L] at hL
          split_ifs at hL with hi0 hsL
          · rw [Set.mem_singleton_iff, Sum.inl.injEq] at hL
            subst hL
            exact (hL_iff hi0).mpr hsL
          · exact False.elim hL
          · exact False.elim hL
        · simp only [R] at hR
          split_ifs at hR with hilt hsR
          · rw [Set.mem_singleton_iff, Sum.inl.injEq] at hR
            subst hR
            exact (hR_iff hilt).mpr hsR
          · exact False.elim hR
          · exact False.elim hR
    · simp only [Set.mem_inter_iff, Set.mem_range, reduceCtorEq, exists_false,
        and_false, Set.mem_union, false_iff, not_or]
      constructor
      · simp only [L]; split_ifs <;> simp
      · simp only [R]; split_ifs <;> simp
  have hdisjLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro v hvL hvR
    simp only [L] at hvL
    simp only [R] at hvR
    split_ifs at hvL with hi0 hsL
    · split_ifs at hvR with hilt hsR
      · rw [Set.mem_singleton_iff] at hvL hvR
        have hEq := hvL.symm.trans hvR
        simp only [Sum.inl.injEq, Fin.mk.injEq] at hEq
        omega
      · exact False.elim hvR
      · exact False.elim hvR
    · exact False.elim hvL
    · exact False.elim hvL
  rw [hLR, Set.ncard_union_eq hdisjLR (Set.toFinite _) (Set.toFinite _), spineAdjCount_def]
  congr 1
  · simp only [L]; split_ifs <;> simp
  · simp only [R]; split_ifs <;> simp

lemma isLinearForest_caterpillarLinearForest {n : ℕ} (p : Fin n → ℕ) (s : Fin n → Bool) :
    (caterpillarLinearForest p s).IsLinearForest := by
  refine (isLinearForest_iff_forall_degree_le_two_of_isAcyclic
    (isAcyclic_caterpillarGraph p) (caterpillarLinearForest_le p s)).mpr ?_
  rintro (i | ⟨i, k⟩)
  · classical
    let spineNb : Set (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
      (caterpillarLinearForest p s).neighborSet (.inl i) ∩ Set.range Sum.inl
    let leafNb : Set (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
      (caterpillarLinearForest p s).neighborSet (.inl i) ∩ Set.range Sum.inr
    have hunion : (caterpillarLinearForest p s).neighborSet (.inl i) = spineNb ∪ leafNb := by
      ext (j | x) <;> simp [spineNb, leafNb]
    have hdisj : Disjoint spineNb leafNb :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    have hspine_card : spineNb.ncard = spineAdjCount s i := by
      refine spineNb_ncard_eq (caterpillarLinearForest_le p s) s i (fun h ↦ ?_) (fun h ↦ ?_)
      · rw [caterpillarLinearForest_adj_inl_inl]
        constructor
        · rintro (⟨_, hs⟩ | ⟨h1, _⟩)
          · exact hs
          · dsimp at h1; omega
        · intro hs; exact Or.inl ⟨rfl, hs⟩
      · rw [caterpillarLinearForest_adj_inl_inl]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, hs⟩)
          · dsimp at h1; omega
          · exact hs
        · intro hs; exact Or.inr ⟨by dsimp; omega, hs⟩
    have hleaf_card : leafNb.ncard = min (p i) (2 - spineAdjCount s i) := by
      let f : Fin (min (p i) (2 - spineAdjCount s i)) →
          Fin n ⊕ (Σ j : Fin n, Fin (p j)) :=
        fun k ↦ .inr ⟨i, ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩⟩
      have hinj : Function.Injective f := by
        intro a b hab
        have h1 := Sigma.mk.inj_iff.mp (Sum.inr.inj hab)
        have h2 := eq_of_heq h1.2
        exact Fin.ext (Fin.mk.inj h2)
      have hrange : leafNb = Set.range f := by
        ext (j | ⟨j, k⟩)
        · simp [leafNb, f]
        · simp only [leafNb, Set.mem_inter_iff, mem_neighborSet,
            caterpillarLinearForest_adj_inl_inr, Set.mem_range, Sum.inr.injEq,
            exists_eq, and_true, f]
          constructor
          · rintro ⟨rfl, hk⟩
            exact ⟨⟨k.val, lt_min k.isLt hk⟩, rfl⟩
          · rintro ⟨m, hm⟩
            obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.mp hm
            have hk' : k = ⟨m.val, lt_of_lt_of_le m.isLt (min_le_left _ _)⟩ := (eq_of_heq hk).symm
            rw [hk']
            exact ⟨rfl, lt_of_lt_of_le m.isLt (min_le_right _ _)⟩
      rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      hspine_card, hleaf_card]
    have := spineAdjCount_le_two s i
    omega
  · have hsub : (caterpillarLinearForest p s).neighborSet (.inr ⟨i, k⟩) ⊆ {.inl i} := by
      intro w hw
      have hwG := caterpillarLinearForest_le p s hw
      rcases w with j | x
      · simp only [caterpillarGraph_adj_inr_inl] at hwG
        subst hwG; rfl
      · exact False.elim hwG
    exact (Set.ncard_le_ncard hsub).trans (by simp)

/-- Edge count of `caterpillarLinearForest p s` equals `caterpillarLinearForestScore p s`. -/
theorem ncard_edgeSet_caterpillarLinearForest {n : ℕ} (p : Fin n → ℕ) (s : Fin n → Bool) :
    (caterpillarLinearForest p s).edgeSet.ncard = caterpillarLinearForestScore p s := by
  classical
  let spineE : Set (Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j)))) :=
    (caterpillarLinearForest p s).edgeSet ∩
      {e | ∃ i j : Fin n, e = s(.inl i, .inl j)}
  let leafE : Set (Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j)))) :=
    (caterpillarLinearForest p s).edgeSet ∩
      {e | ∃ (i : Fin n) (x : Σ j : Fin n, Fin (p j)), e = s(.inl i, .inr x)}
  have hunion : (caterpillarLinearForest p s).edgeSet = spineE ∪ leafE := by
    ext e
    induction e using Sym2.ind with | h a b =>
      simp only [spineE, leafE, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro he
        rcases a with i | x <;> rcases b with j | y
        · exact Or.inl ⟨he, i, j, rfl⟩
        · exact Or.inr ⟨he, i, y, rfl⟩
        · exact Or.inr ⟨he, j, x, Sym2.eq_swap⟩
        · rw [mem_edgeSet, caterpillarLinearForest_adj_inr_inr] at he
          exact False.elim he
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj : Disjoint spineE leafE := by
    rw [Set.disjoint_left]
    rintro e ⟨_, i, j, rfl⟩ ⟨_, a, x, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
  have hspineE_card : spineE.ncard = activeSpineEdges s := by
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n ∧ s i = true)
    have hact : activeSpineEdges s = S.card := by
      rw [activeSpineEdges_def, Finset.card_filter]
    rw [hact]
    let g : {i : Fin n // i ∈ S} → Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
      fun i ↦ s(.inl i.1, .inl ⟨i.1.val + 1, (Finset.mem_filter.mp i.2).2.1⟩)
    have hinj : Function.Injective g := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Sum.inl.inj h1)
      · have h1' := congrArg Fin.val (Sum.inl.inj h1)
        have h2' := congrArg Fin.val (Sum.inl.inj h2)
        dsimp at h1' h2'
        omega
    have hrange : spineE = Set.range g := by
      ext e
      induction e using Sym2.ind with | h a b =>
        constructor
        · rintro ⟨he, i, j, hEq⟩
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rw [mem_edgeSet, caterpillarLinearForest_adj_inl_inl] at he
          · rcases he with ⟨h1, hs⟩ | ⟨h1, hs⟩
            · have hilt : i.val + 1 < n := by omega
              have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, hs⟩
              refine ⟨⟨i, hiS⟩, ?_⟩
              have hj : (⟨i.val + 1, hilt⟩ : Fin n) = j := Fin.ext h1
              dsimp [g]; rw [hj]
            · have hjlt : j.val + 1 < n := by omega
              have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hs⟩
              refine ⟨⟨j, hjS⟩, ?_⟩
              have hi : (⟨j.val + 1, hjlt⟩ : Fin n) = i := Fin.ext h1
              dsimp [g]; rw [hi, Sym2.eq_swap]
          · rcases he with ⟨h1, hs⟩ | ⟨h1, hs⟩
            · have hjlt : j.val + 1 < n := by omega
              have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hs⟩
              refine ⟨⟨j, hjS⟩, ?_⟩
              have hi : (⟨j.val + 1, hjlt⟩ : Fin n) = i := Fin.ext h1
              dsimp [g]; rw [hi]
            · have hilt : i.val + 1 < n := by omega
              have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, hs⟩
              refine ⟨⟨i, hiS⟩, ?_⟩
              have hj : (⟨i.val + 1, hilt⟩ : Fin n) = j := Fin.ext h1
              dsimp [g]; rw [hj, Sym2.eq_swap]
        · rintro ⟨⟨i, hiS⟩, hEq⟩
          rw [← hEq]
          have hmem := (Finset.mem_filter.mp hiS).2
          refine ⟨?_, i, ⟨i.val + 1, hmem.1⟩, rfl⟩
          rw [mem_edgeSet, caterpillarLinearForest_adj_inl_inl]
          exact Or.inl ⟨rfl, hmem.2⟩
    rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have hleafE_card : leafE.ncard = ∑ i : Fin n, min (p i) (2 - spineAdjCount s i) := by
    let g : (Σ i : Fin n, Fin (min (p i) (2 - spineAdjCount s i))) →
        Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
      fun ⟨i, k⟩ ↦ s(.inl i, .inr ⟨i, ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩⟩)
    have hinj : Function.Injective g := by
      rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain rfl : i₁ = i₂ := Sum.inl.inj h1
        have h2' := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2
        have hk : k₁ = k₂ := Fin.ext (Fin.mk.inj h2')
        subst hk; rfl
      · exact (Sum.inl_ne_inr h1).elim
    have hrange : leafE = Set.range g := by
      ext e
      induction e using Sym2.ind with | h a b =>
        constructor
        · rintro ⟨he, i, ⟨j, k⟩, hEq⟩
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [mem_edgeSet, caterpillarLinearForest_adj_inl_inr] at he
            obtain ⟨rfl, hk⟩ := he
            exact ⟨⟨i, ⟨k.val, lt_min k.isLt hk⟩⟩, rfl⟩
          · rw [mem_edgeSet, caterpillarLinearForest_adj_inr_inl] at he
            obtain ⟨rfl, hk⟩ := he
            exact ⟨⟨j, ⟨k.val, lt_min k.isLt hk⟩⟩, Sym2.eq_swap⟩
        · rintro ⟨⟨i, k⟩, hEq⟩
          rw [← hEq]
          exact ⟨caterpillarLinearForest_adj_inl_inr.mpr
            ⟨rfl, lt_of_lt_of_le k.isLt (min_le_right _ _)⟩,
            i, ⟨i, ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩⟩, rfl⟩
    rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [Fintype.card_fin]
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hspineE_card, hleafE_card, caterpillarLinearForestScore_def]

/-- Lower bound on `maxLinearForestEdges (caterpillarGraph p)` from any spine-edge selection `s`. -/
theorem caterpillarLinearForestScore_le_maxLinearForestEdges {n : ℕ} (p : Fin n → ℕ)
    (s : Fin n → Bool) :
    caterpillarLinearForestScore p s ≤ maxLinearForestEdges (caterpillarGraph p) :=
  (ncard_edgeSet_caterpillarLinearForest p s) ▸
    le_maxLinearForestEdges (caterpillarLinearForest_le p s)
      (isLinearForest_caterpillarLinearForest p s)

/-- Upper bound: every spanning linear forest `F ≤ caterpillarGraph p` induces a spine-edge
selection `s : Fin n → Bool` with `|E(F)| ≤ caterpillarLinearForestScore p s`. -/
theorem exists_spineSelection_ge_edgeSet_ncard {n : ℕ} (p : Fin n → ℕ)
    {F : SimpleGraph (Fin n ⊕ (Σ i : Fin n, Fin (p i)))}
    (hFG : F ≤ caterpillarGraph p) (hF : F.IsLinearForest) :
    ∃ s : Fin n → Bool, F.edgeSet.ncard ≤ caterpillarLinearForestScore p s := by
  classical
  let s : Fin n → Bool := fun i ↦
    if h : i.val + 1 < n then decide (F.Adj (.inl i) (.inl ⟨i.val + 1, h⟩)) else false
  refine ⟨s, ?_⟩
  let spineE : Set (Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j)))) :=
    F.edgeSet ∩ {e | ∃ i j : Fin n, e = s(.inl i, .inl j)}
  let leafE : Set (Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j)))) :=
    F.edgeSet ∩ {e | ∃ (i : Fin n) (x : Σ j : Fin n, Fin (p j)), e = s(.inl i, .inr x)}
  have hunion : F.edgeSet = spineE ∪ leafE := by
    ext e
    induction e using Sym2.ind with | h a b =>
      simp only [spineE, leafE, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro he
        have heG := hFG he
        rcases a with i | x <;> rcases b with j | y
        · exact Or.inl ⟨he, i, j, rfl⟩
        · exact Or.inr ⟨he, i, y, rfl⟩
        · exact Or.inr ⟨he, j, x, Sym2.eq_swap⟩
        · exact False.elim heG
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj : Disjoint spineE leafE := by
    rw [Set.disjoint_left]
    rintro e ⟨_, i, j, rfl⟩ ⟨_, a, x, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
  have hspineE_eq : spineE.ncard = activeSpineEdges s := by
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n ∧ s i = true)
    have hact : activeSpineEdges s = S.card := by
      rw [activeSpineEdges_def, Finset.card_filter]
    rw [hact]
    let g : {i : Fin n // i ∈ S} → Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
      fun i ↦ s(.inl i.1, .inl ⟨i.1.val + 1, (Finset.mem_filter.mp i.2).2.1⟩)
    have hinj : Function.Injective g := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Sum.inl.inj h1)
      · have h1' := congrArg Fin.val (Sum.inl.inj h1)
        have h2' := congrArg Fin.val (Sum.inl.inj h2)
        dsimp at h1' h2'
        omega
    have hrange : spineE = Set.range g := by
      ext e
      induction e using Sym2.ind with | h a b =>
        constructor
        · rintro ⟨he, i, j, hEq⟩
          have heG := hFG he
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rw [caterpillarGraph_adj_inl_inl, pathGraph_adj] at heG
          · rcases heG with h1 | h1
            · have hilt : i.val + 1 < n := by omega
              have hj : j = ⟨i.val + 1, hilt⟩ := Fin.ext h1.symm
              have hs : s i = true := by
                simp only [s, hilt, ↓reduceDIte, decide_eq_true_eq]; exact hj ▸ he
              refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, hs⟩⟩, ?_⟩
              dsimp [g]; rw [hj]
            · have hjlt : j.val + 1 < n := by omega
              have hi : i = ⟨j.val + 1, hjlt⟩ := Fin.ext h1.symm
              have hs : s j = true := by
                simp only [s, hjlt, ↓reduceDIte, decide_eq_true_eq]; exact hi ▸ he.symm
              refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hs⟩⟩, ?_⟩
              dsimp [g]; rw [hi, Sym2.eq_swap]
          · rcases heG with h1 | h1
            · have hjlt : j.val + 1 < n := by omega
              have hi : i = ⟨j.val + 1, hjlt⟩ := Fin.ext h1.symm
              have hs : s j = true := by
                simp only [s, hjlt, ↓reduceDIte, decide_eq_true_eq]; exact hi ▸ he
              refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hs⟩⟩, ?_⟩
              dsimp [g]; rw [hi]
            · have hilt : i.val + 1 < n := by omega
              have hj : j = ⟨i.val + 1, hilt⟩ := Fin.ext h1.symm
              have hs : s i = true := by
                simp only [s, hilt, ↓reduceDIte, decide_eq_true_eq]; exact hj ▸ he.symm
              refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, hs⟩⟩, ?_⟩
              dsimp [g]; rw [hj, Sym2.eq_swap]
        · rintro ⟨⟨i, hiS⟩, hEq⟩
          rw [← hEq]
          have hmem := (Finset.mem_filter.mp hiS).2
          have hadj : F.Adj (.inl i) (.inl ⟨i.val + 1, hmem.1⟩) := by
            have hs := hmem.2
            simp only [s, hmem.1, ↓reduceDIte, decide_eq_true_eq] at hs
            exact hs
          exact ⟨hadj, i, ⟨i.val + 1, hmem.1⟩, rfl⟩
    rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  let leafEi : Fin n → Set (Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j)))) := fun i ↦
    {e ∈ F.edgeSet | ∃ k : Fin (p i), e = s(.inl i, .inr ⟨i, k⟩)}
  have hleafE_union : leafE = ⋃ i : Fin n, leafEi i := by
    ext e
    induction e using Sym2.ind with | h a b =>
      simp only [leafE, leafEi, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨he, i, ⟨j, k⟩, hEq⟩
        have heG := hFG he
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain rfl : i = j := heG
          exact ⟨i, he, k, rfl⟩
        · obtain rfl : j = i := heG
          exact ⟨j, he, k, Sym2.eq_swap⟩
      · rintro ⟨i, he, k, hEq⟩
        exact ⟨he, i, ⟨i, k⟩, hEq⟩
  have hleafE_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) leafEi := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    rintro e ⟨_, k₁, rfl⟩ ⟨_, k₂, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hij (Sum.inl.inj h1)
    · exact Sum.inl_ne_inr h1
  have hleafEi_le : ∀ i : Fin n, (leafEi i).ncard ≤ min (p i) (2 - spineAdjCount s i) := by
    intro i
    let leafNb_i : Set (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
      F.neighborSet (.inl i) ∩ Set.range Sum.inr
    let spineNb_i : Set (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
      F.neighborSet (.inl i) ∩ Set.range Sum.inl
    have hcard_leafEi : (leafEi i).ncard = leafNb_i.ncard := by
      let f : (Fin n ⊕ (Σ j : Fin n, Fin (p j))) →
          Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j))) := fun w ↦ s(.inl i, w)
      have himg : leafEi i = f '' leafNb_i := by
        ext e
        induction e using Sym2.ind with | h a b =>
          constructor
          · rintro ⟨he, k, hEq⟩
            have hadj : F.Adj (.inl i) (.inr ⟨i, k⟩) := by
              rw [← mem_edgeSet, ← hEq]; exact he
            exact ⟨.inr ⟨i, k⟩, ⟨hadj, ⟨i, k⟩, rfl⟩, hEq.symm⟩
          · rintro ⟨w, ⟨hadj, x, rfl⟩, hEq⟩
            have hix : i = x.1 := hFG hadj
            rcases x with ⟨j, k⟩
            dsimp at hix; subst hix
            exact ⟨hEq ▸ hadj, k, hEq.symm⟩
      have hinj : Set.InjOn f leafNb_i := by
        intro x hx y hy hxy
        rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨_, h2⟩
        · rfl
        · exact (F.ne_of_adj hx.1 h2.symm).elim
      rw [himg, hinj.ncard_image]
    have hspineNb_eq : spineNb_i.ncard = spineAdjCount s i := by
      refine spineNb_ncard_eq hFG s i (fun h ↦ ?_) (fun h ↦ ?_)
      · simp only [s, h, ↓reduceDIte, decide_eq_true_eq]
      · have hlt : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
        have hiEq : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hlt⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        simp only [s, hlt, ↓reduceDIte, decide_eq_true_eq, hiEq]
        exact adj_comm F (.inl i) (.inl ⟨i.val - 1, by omega⟩)
    have hdeg_split : spineNb_i.ncard + leafNb_i.ncard = (F.neighborSet (.inl i)).ncard := by
      have hu : F.neighborSet (.inl i) = spineNb_i ∪ leafNb_i := by
        ext (j | x) <;> simp [spineNb_i, leafNb_i]
      have hd : Disjoint spineNb_i leafNb_i :=
        Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
      rw [hu, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    have hle_cap : leafNb_i.ncard ≤ 2 - spineAdjCount s i := by
      have h2 := ((isLinearForest_iff_of_finite F).mp hF).2 (.inl i)
      omega
    have hle_pi : leafNb_i.ncard ≤ p i := by
      have hsub : leafNb_i ⊆ Set.range (fun k : Fin (p i) ↦
          (Sum.inr ⟨i, k⟩ : Fin n ⊕ (Σ j : Fin n, Fin (p j)))) := by
        rintro _ ⟨hadj, ⟨j, k⟩, rfl⟩
        have hEq : i = j := hFG hadj
        subst hEq
        exact ⟨k, rfl⟩
      have hinj : Function.Injective (fun k : Fin (p i) ↦
          (Sum.inr ⟨i, k⟩ : Fin n ⊕ (Σ j : Fin n, Fin (p j)))) :=
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
      calc leafNb_i.ncard
          ≤ (Set.range (fun k : Fin (p i) ↦
              (Sum.inr ⟨i, k⟩ : Fin n ⊕ (Σ j : Fin n, Fin (p j))))).ncard :=
            Set.ncard_le_ncard hsub
        _ = p i := by
            rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
              Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hcard_leafEi]
    exact le_min hle_pi hle_cap
  have hleafE_le : leafE.ncard ≤ ∑ i : Fin n, min (p i) (2 - spineAdjCount s i) := by
    have hcoe : (Finset.univ.biUnion (fun i : Fin n ↦ (leafEi i).toFinset)) = leafE.toFinset := by
      ext e
      simp [hleafE_union]
    rw [Set.ncard_eq_toFinset_card', ← hcoe, Finset.card_biUnion]
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Set.ncard_eq_toFinset_card']
      exact hleafEi_le i
    · intro i _ j _ hij
      exact Set.disjoint_toFinset.mpr (hleafE_disj (Set.mem_univ i) (Set.mem_univ j) hij)
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hspineE_eq,
    caterpillarLinearForestScore_def]
  exact Nat.add_le_add_left hleafE_le _

/-- Universal upper bound on `maxLinearForestEdges (caterpillarGraph p)`: if every spine-edge
selection `s` has score at most `M`, then `maxLinearForestEdges (caterpillarGraph p) ≤ M`. -/
theorem maxLinearForestEdges_caterpillarGraph_le {n : ℕ} (p : Fin n → ℕ) {M : ℕ}
    (hM : ∀ s : Fin n → Bool, caterpillarLinearForestScore p s ≤ M) :
    maxLinearForestEdges (caterpillarGraph p) ≤ M := by
  obtain ⟨F, hFG, hF, hFcard⟩ := exists_linearForest_eq_maxLinearForestEdges (caterpillarGraph p)
  obtain ⟨s, hs⟩ := exists_spineSelection_ge_edgeSet_ncard p hFG hF
  exact hFcard ▸ hs.trans (hM s)

/-- Handy spine-degree sum identity: `∑ i, spineAdjCount s i = 2 * activeSpineEdges s`. -/
theorem sum_spineAdjCount {n : ℕ} (s : Fin n → Bool) :
    ∑ i : Fin n, spineAdjCount s i = 2 * activeSpineEdges s := by
  have hL : ∑ i : Fin n, (if _h : 0 < i.val then if s ⟨i.val - 1, by omega⟩ then 1 else 0 else 0) =
      activeSpineEdges s := by
    rw [activeSpineEdges_def]
    refine Finset.sum_bij_ne_zero (fun i _ _ ↦ ⟨i.val - 1, by omega⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ h₁ i₂ _ h₂ hEq ↦ by
        have hpos1 : 0 < i₁.val := by by_contra hc; simp [hc] at h₁
        have hpos2 : 0 < i₂.val := by by_contra hc; simp [hc] at h₂
        have hv := congrArg Fin.val hEq
        dsimp at hv
        exact Fin.ext (by omega))
      (fun j _ hj ↦ by
        have hjlt : j.val + 1 < n := by by_contra hc; simp [hc] at hj
        have hjs : s j = true := by by_contra hc; simp [hc] at hj
        refine ⟨⟨j.val + 1, hjlt⟩, Finset.mem_univ _, ?_, Fin.ext (by simp)⟩
        have hpos : 0 < (⟨j.val + 1, hjlt⟩ : Fin n).val := by simp
        have hsub : (⟨(⟨j.val + 1, hjlt⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j :=
          Fin.ext (by simp)
        simp only [hpos, ↓reduceDIte]
        rw [hsub]
        simp [hjs])
      (fun i _ hi ↦ by
        have hpos : 0 < i.val := by by_contra hc; simp [hc] at hi
        have hs : s ⟨i.val - 1, by omega⟩ = true := by by_contra hc; simp [hpos, hc] at hi
        have hlt : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
        simp [hpos, hs, hlt])
  have hR : ∑ i : Fin n, (if _h : i.val + 1 < n then if s i then 1 else 0 else 0) =
      activeSpineEdges s := by
    rw [activeSpineEdges_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : i.val + 1 < n <;> by_cases h2 : s i = true <;> simp [h1, h2]
  simp only [spineAdjCount_def, Finset.sum_add_distrib, hL, hR, two_mul]

end Papers.arxiv_2209_04204
