module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.Defs
public import Papers.arxiv_2207_06925.Facets

/-!
# Semiorder Network Structure, Acyclicity, Reducedness, and Degrees

Formalization of the first half of Section 9.3 of Jean-Paul Doignon and Kota Saito, *Adjacencies on
random ordering polytopes and flow polytopes* (`arXiv:2207.06925v1`), constructing the semiorder
node carrier `SONode C`, queue operations, the acyclic reduced semiorder network
$\mathcal{D}_{SO}^C$, the `Fin 2` benchmark verification (`fig_semiorder_fin2`), and the
reduced degree formulas (`lem_SO_degrees`).

## Main declarations

- `Papers.«arxiv-2207.06925».SONode`, `Papers.«arxiv-2207.06925».soDigraph`,
  `Papers.«arxiv-2207.06925».soSource`, `Papers.«arxiv-2207.06925».soSink`,
  `Papers.«arxiv-2207.06925».soAppend`, `Papers.«arxiv-2207.06925».soRemove`,
  `Papers.«arxiv-2207.06925».soPrepend`, `Papers.«arxiv-2207.06925».soPopLast`:
  semiorder network nodes $(X, Y, L)$ with $Y \subseteq X \subseteq C$ and linear order $L$ on
  $X \setminus Y$, queue operations, and the semiorder digraph $\mathcal{D}_{SO}^C$.
- `Papers.«arxiv-2207.06925».soDigraph_isAcyclic`,
  `Papers.«arxiv-2207.06925».length_walk_soDigraph`,
  `Papers.«arxiv-2207.06925».isReduced_soDigraph`: acyclicity, uniform `s`–`t` walk length
  `2 * |C|`, and reducedness for `Nonempty C`.
- `Papers.«arxiv-2207.06925».lem_SO_degrees`: reduced out- and in-degree formulas.
- `Papers.«arxiv-2207.06925».fig_semiorder_fin2`: $\mathcal{D}_{SO}^{\mathrm{Fin}\;2}$ has `10`
  nodes, `12` arcs, and flow polytope dimension `3`.

## Source correspondence

- Semiorder network definition and path length (`FIG_semiorder`): `SONode`, `soDigraph`,
  `soDigraph_isAcyclic`, `length_walk_soDigraph`, `isReduced_soDigraph`, `fig_semiorder_fin2`.
- `LEM_SO_degrees`: `lem_SO_degrees`.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Semiorder network carrier and queue operations -/

section SemiorderCarrier

variable {C : Type*}

/-- `j` is the minimum element of `v.X \ v.Y` under `v.rel`. -/
def soIsFirst (v : SONode C) (j : C) : Prop :=
  j ∈ v.X ∧ j ∉ v.Y ∧ ∀ b ∈ v.X, b ∉ v.Y → v.rel j b

lemma soIsFirst_def (v : SONode C) (j : C) :
    soIsFirst v j = (j ∈ v.X ∧ j ∉ v.Y ∧ ∀ b ∈ v.X, b ∉ v.Y → v.rel j b) := rfl

/-- `i` is the maximum element of `v.X \ v.Y` under `v.rel`. -/
def soIsLast (v : SONode C) (i : C) : Prop :=
  i ∈ v.X ∧ i ∉ v.Y ∧ ∀ a ∈ v.X, a ∉ v.Y → v.rel a i

lemma soIsLast_def (v : SONode C) (i : C) :
    soIsLast v i = (i ∈ v.X ∧ i ∉ v.Y ∧ ∀ a ∈ v.X, a ∉ v.Y → v.rel a i) := rfl

lemma soNode_rel_refl (v : SONode C) {a : C} (haX : a ∈ v.X) (haY : a ∉ v.Y) : v.rel a a :=
  let _ := v.isLinear
  Std.Refl.refl (r := fun x y : {c : C // c ∈ v.X ∧ c ∉ v.Y} ↦ v.rel x.1 y.1) ⟨a, haX, haY⟩

lemma soNode_rel_trans (v : SONode C) {a b c : C} (hab : v.rel a b) (hbc : v.rel b c) :
    v.rel a c :=
  let _ := v.isLinear
  have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b hab
  have ⟨_, _, hcX, hcY⟩ := v.rel_mem b c hbc
  IsTrans.trans (r := fun x y : {z : C // z ∈ v.X ∧ z ∉ v.Y} ↦ v.rel x.1 y.1)
    ⟨a, haX, haY⟩ ⟨b, hbX, hbY⟩ ⟨c, hcX, hcY⟩ hab hbc

lemma soNode_rel_antisymm (v : SONode C) {a b : C} (hab : v.rel a b) (hba : v.rel b a) : a = b :=
  let _ := v.isLinear
  have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b hab
  congrArg Subtype.val (Std.Antisymm.antisymm
    (r := fun x y : {z : C // z ∈ v.X ∧ z ∉ v.Y} ↦ v.rel x.1 y.1) ⟨a, haX, haY⟩ ⟨b, hbX, hbY⟩
    hab hba)

lemma soNode_rel_total (v : SONode C) {a b : C}
    (haX : a ∈ v.X) (haY : a ∉ v.Y) (hbX : b ∈ v.X) (hbY : b ∉ v.Y) : v.rel a b ∨ v.rel b a :=
  let _ := v.isLinear
  Std.Total.total (r := fun x y : {z : C // z ∈ v.X ∧ z ∉ v.Y} ↦ v.rel x.1 y.1)
    ⟨a, haX, haY⟩ ⟨b, hbX, hbY⟩

private lemma exists_min_of_isLinearOrder {α : Type*} {r : α → α → Prop}
    (S : Finset α) (hS : S.Nonempty) (htot : ∀ a ∈ S, ∀ b ∈ S, r a b ∨ r b a)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c) (hrefl : ∀ a ∈ S, r a a) :
    ∃ m ∈ S, ∀ x ∈ S, r m x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_insert_self a ∅, fun x hx ↦ (Finset.mem_insert.mp hx).elim
        (· ▸ hrefl a (Finset.mem_insert_self a ∅)) (Finset.notMem_empty x · |>.elim)⟩
    · obtain ⟨m, hm, hmin⟩ := ih hs
        (fun x hx y hy ↦ htot x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
        (fun x hx y hy z hz ↦ htrans x (Finset.mem_insert_of_mem hx)
          y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz))
        (fun x hx ↦ hrefl x (Finset.mem_insert_of_mem hx))
      rcases htot a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) with ham | hma
      · exact ⟨a, Finset.mem_insert_self a s, fun x hx ↦ (Finset.mem_insert.mp hx).elim
          (· ▸ hrefl a (Finset.mem_insert_self a s)) (fun hxs ↦ htrans a
            (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm)
            x (Finset.mem_insert_of_mem hxs) ham (hmin x hxs))⟩
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ (Finset.mem_insert.mp hx).elim
          (· ▸ hma) (fun hxs ↦ hmin x hxs)⟩

lemma soIsFirst_unique {v : SONode C} {j₁ j₂ : C} (h1 : soIsFirst v j₁) (h2 : soIsFirst v j₂) :
    j₁ = j₂ := soNode_rel_antisymm v (h1.2.2 j₂ h2.1 h2.2.1) (h2.2.2 j₁ h1.1 h1.2.1)

lemma soIsLast_unique {v : SONode C} {i₁ i₂ : C} (h1 : soIsLast v i₁) (h2 : soIsLast v i₂) :
    i₁ = i₂ := soNode_rel_antisymm v (h2.2.2 i₁ h1.1 h1.2.1) (h1.2.2 i₂ h2.1 h2.2.1)

private lemma exists_sdiff_of_ne {v : SONode C} (hne : v.X ≠ v.Y) : ∃ a, a ∈ v.X ∧ a ∉ v.Y := by
  by_contra hall; push Not at hall; exact hne (Finset.Subset.antisymm hall v.sub)

lemma exists_soIsFirst {v : SONode C} (hne : v.X ≠ v.Y) : ∃ j : C, soIsFirst v j := by
  classical
  obtain ⟨a, haX, haY⟩ := exists_sdiff_of_ne hne
  obtain ⟨m, hmS, hmin⟩ := exists_min_of_isLinearOrder (r := v.rel) (v.X.filter (· ∉ v.Y))
    ⟨a, Finset.mem_filter.mpr ⟨haX, haY⟩⟩
    (fun x hx y hy ↦ soNode_rel_total v (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
    (fun _ _ _ _ _ _ ↦ soNode_rel_trans v)
    (fun x hx ↦ soNode_rel_refl v (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  exact ⟨m, (Finset.mem_filter.mp hmS).1, (Finset.mem_filter.mp hmS).2,
    fun b hbX hbY ↦ hmin b (Finset.mem_filter.mpr ⟨hbX, hbY⟩)⟩

lemma exists_soIsLast {v : SONode C} (hne : v.X ≠ v.Y) : ∃ i : C, soIsLast v i := by
  classical
  obtain ⟨a, haX, haY⟩ := exists_sdiff_of_ne hne
  obtain ⟨m, hmS, hmax⟩ := exists_min_of_isLinearOrder (r := fun x y ↦ v.rel y x)
    (v.X.filter (· ∉ v.Y)) ⟨a, Finset.mem_filter.mpr ⟨haX, haY⟩⟩
    (fun x hx y hy ↦ (soNode_rel_total v (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).symm)
    (fun _ _ _ _ _ _ hxy hyz ↦ soNode_rel_trans v hyz hxy)
    (fun x hx ↦ soNode_rel_refl v (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  exact ⟨m, (Finset.mem_filter.mp hmS).1, (Finset.mem_filter.mp hmS).2,
    fun a haX haY ↦ hmax a (Finset.mem_filter.mpr ⟨haX, haY⟩)⟩

/-- Source node `(∅, ∅, ⊥)` of $\mathcal{D}_{SO}^C$. -/
def soSource (C : Type*) : SONode C where
  X := ∅; Y := ∅; sub := Finset.Subset.refl _; rel _ _ := False; rel_mem _ _ h := h.elim
  isLinear :=
    { refl := fun a ↦ (Finset.notMem_empty a.1 a.2.1).elim
      trans := fun a ↦ (Finset.notMem_empty a.1 a.2.1).elim
      antisymm := fun a ↦ (Finset.notMem_empty a.1 a.2.1).elim
      total := fun a ↦ (Finset.notMem_empty a.1 a.2.1).elim }

/-- Sink node `(Finset.univ, Finset.univ, ⊥)` of $\mathcal{D}_{SO}^C$. -/
def soSink (C : Type*) [Fintype C] : SONode C where
  X := Finset.univ; Y := Finset.univ; sub := Finset.Subset.refl _; rel _ _ := False
  rel_mem _ _ h := h.elim
  isLinear :=
    { refl := fun a ↦ (a.2.2 (Finset.mem_univ a.1)).elim
      trans := fun a ↦ (a.2.2 (Finset.mem_univ a.1)).elim
      antisymm := fun a ↦ (a.2.2 (Finset.mem_univ a.1)).elim
      total := fun a ↦ (a.2.2 (Finset.mem_univ a.1)).elim }

lemma soNode_rel_eq_bot_of_eq {v : SONode C} (hxy : v.X = v.Y) (a b : C) : ¬ v.rel a b :=
  fun h ↦ let ⟨haX, haY, _⟩ := v.rel_mem a b h; haY (hxy ▸ haX)

lemma eq_soSource_iff {v : SONode C} : v = soSource C ↔ v.X = ∅ := by
  refine ⟨(· ▸ rfl), fun hX ↦ ?_⟩
  have hY : v.Y = ∅ := Finset.subset_empty.mp (hX ▸ v.sub)
  ext a b
  · simp [soSource, hX]
  · simp [soSource, hY]
  · exact ⟨fun h ↦ (soNode_rel_eq_bot_of_eq (hX.trans hY.symm) a b h).elim, False.elim⟩

lemma eq_soSink_iff [Fintype C] {v : SONode C} :
    v = soSink C ↔ v.X = Finset.univ ∧ v.Y = Finset.univ := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hX, hY⟩ ↦ ?_⟩
  ext a b
  · simp [soSink, hX]
  · simp [soSink, hY]
  · exact ⟨fun h ↦ (soNode_rel_eq_bot_of_eq (hX.trans hY.symm) a b h).elim, False.elim⟩

lemma soSource_ne_soSink [Fintype C] [Nonempty C] : soSource C ≠ soSink C := fun h ↦ by
  have hc := congrArg (fun v : SONode C ↦ v.X.card) h
  simp only [soSource, soSink, Finset.card_empty, Finset.card_univ] at hc
  exact Fintype.card_ne_zero hc.symm

lemma isLinearOrder_soRestrict (v : SONode C) (X Y : Finset C) (k : C)
    (hsub : ∀ a, a ∈ X ∧ a ∉ Y → a ∈ v.X ∧ a ∉ v.Y ∧ a ≠ k) :
    IsLinearOrder {a : C // a ∈ X ∧ a ∉ Y} (fun a b ↦ v.rel a.1 b.1 ∧ a.1 ≠ k ∧ b.1 ≠ k) where
  refl x := let hx := hsub x.1 x.2; ⟨soNode_rel_refl v hx.1 hx.2.1, hx.2.2, hx.2.2⟩
  trans _ _ _ h1 h2 := ⟨soNode_rel_trans v h1.1 h2.1, h1.2.1, h2.2.2⟩
  antisymm _ _ h1 h2 := Subtype.ext (soNode_rel_antisymm v h1.1 h2.1)
  total x y := let hx := hsub x.1 x.2; let hy := hsub y.1 y.2
    (soNode_rel_total v hx.1 hx.2.1 hy.1 hy.2.1).imp
      (fun h ↦ ⟨h, hx.2.2, hy.2.2⟩) (fun h ↦ ⟨h, hy.2.2, hx.2.2⟩)

/-- Appends `i ∉ v.X` to the end of `v`'s queue `L`, yielding `(X ∪ {i}, Y, L + i)`. -/
def soAppend (v : SONode C) (i : C) (hi : i ∉ v.X) : SONode C where
  X := Finset.cons i v.X hi; Y := v.Y; sub := v.sub.trans (Finset.subset_cons _)
  rel a b := v.rel a b ∨ ((a ∈ v.X ∧ a ∉ v.Y) ∧ b = i) ∨ (a = i ∧ b = i)
  rel_mem a b h := by
    rcases h with h | ⟨⟨haX, haY⟩, rfl⟩ | ⟨rfl, rfl⟩
    · have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b h
      exact ⟨Finset.mem_cons_of_mem haX, haY, Finset.mem_cons_of_mem hbX, hbY⟩
    · exact ⟨Finset.mem_cons_of_mem haX, haY, Finset.mem_cons_self _ _, (hi <| v.sub ·)⟩
    · exact ⟨Finset.mem_cons_self _ _, (hi <| v.sub ·),
        Finset.mem_cons_self _ _, (hi <| v.sub ·)⟩
  isLinear :=
    { refl := by
        rintro ⟨a, haX, haY⟩
        exact (Finset.mem_cons.mp haX).elim
          (fun h ↦ Or.inr (Or.inr ⟨h, h⟩)) (fun h ↦ Or.inl (soNode_rel_refl v h haY))
      trans := by
        rintro ⟨a, haX, haY⟩ ⟨b, _⟩ ⟨c, _⟩ hab hbc; dsimp only at hab hbc ⊢
        rcases Finset.mem_cons.mp haX with ha | haX'
        · rcases hab with hab | ⟨⟨h1, _⟩, _⟩ | ⟨_, hbi⟩
          · exact absurd (ha ▸ (v.rel_mem a b hab).1) hi
          · exact absurd (ha ▸ h1) hi
          · rcases hbc with hbc | ⟨⟨h2, _⟩, _⟩ | ⟨_, hci⟩
            · exact absurd (hbi ▸ (v.rel_mem b c hbc).1) hi
            · exact absurd (hbi ▸ h2) hi
            · exact Or.inr (Or.inr ⟨ha, hci⟩)
        · rcases hbc with hbc | ⟨_, hc⟩ | ⟨hbi, hc⟩
          · rcases hab with hab | ⟨_, hbi⟩ | ⟨hai, _⟩
            · exact Or.inl (soNode_rel_trans v hab hbc)
            · exact absurd (hbi ▸ (v.rel_mem b c hbc).1) hi
            · exact absurd (hai ▸ haX') hi
          · exact Or.inr (Or.inl ⟨⟨haX', haY⟩, hc⟩)
          · rcases hab with hab | ⟨_, _⟩ | ⟨hai, _⟩
            · exact absurd (hbi ▸ (v.rel_mem a b hab).2.2.1) hi
            · exact Or.inr (Or.inl ⟨⟨haX', haY⟩, hc⟩)
            · exact absurd (hai ▸ haX') hi
      antisymm := by
        rintro ⟨a, _⟩ ⟨b, _⟩ hab hba; dsimp only at hab hba; refine Subtype.ext ?_
        rcases hab with hab | ⟨⟨haX, _⟩, hbi⟩ | ⟨hai, hbi⟩
        · rcases hba with hba | ⟨_, hai⟩ | ⟨hbi, _⟩
          · exact soNode_rel_antisymm v hab hba
          · exact absurd (hai ▸ (v.rel_mem a b hab).1) hi
          · exact absurd (hbi ▸ (v.rel_mem a b hab).2.2.1) hi
        · rcases hba with hba | ⟨_, hai⟩ | ⟨_, ha2⟩
          · exact absurd (hbi ▸ (v.rel_mem b a hba).1) hi
          · exact absurd (hai ▸ haX) hi
          · exact ha2.trans hbi.symm
        · rcases hba with hba | ⟨_, _⟩ | ⟨hb2, _⟩
          · exact absurd (hbi ▸ (v.rel_mem b a hba).1) hi
          · exact hai.trans hbi.symm
          · exact hai.trans hb2.symm
      total := by
        rintro ⟨a, haX, haY⟩ ⟨b, hbX, hbY⟩; dsimp only
        rcases Finset.mem_cons.mp haX with ha | haX' <;>
          rcases Finset.mem_cons.mp hbX with hb | hbX'
        · exact Or.inl (Or.inr (Or.inr ⟨ha, hb⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨⟨hbX', hbY⟩, ha⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨⟨haX', haY⟩, hb⟩))
        · exact (soNode_rel_total v haX' haY hbX' hbY).imp Or.inl Or.inl }

@[simp] lemma mem_soAppend_X (v : SONode C) (i : C) (hi : i ∉ v.X) (a : C) :
    a ∈ (soAppend v i hi).X ↔ a = i ∨ a ∈ v.X := by dsimp only [soAppend]; exact Finset.mem_cons

@[simp] lemma soAppend_X_card (v : SONode C) (i : C) (hi : i ∉ v.X) :
    (soAppend v i hi).X.card = v.X.card + 1 := Finset.card_cons hi

@[simp] lemma soAppend_Y (v : SONode C) (i : C) (hi : i ∉ v.X) : (soAppend v i hi).Y = v.Y := rfl

lemma soAppend_rel_iff (v : SONode C) (i : C) (hi : i ∉ v.X) (a b : C) :
    (soAppend v i hi).rel a b ↔
      v.rel a b ∨ ((a ∈ v.X ∧ a ∉ v.Y) ∧ b = i) ∨ (a = i ∧ b = i) := Iff.rfl

lemma soIsLast_soAppend (v : SONode C) (i : C) (hi : i ∉ v.X) : soIsLast (soAppend v i hi) i :=
  ⟨(mem_soAppend_X v i hi i).mpr (Or.inl rfl), (hi <| v.sub ·), fun a haX haY ↦
    ((mem_soAppend_X v i hi a).mp haX).elim (fun h ↦ Or.inr (Or.inr ⟨h, rfl⟩))
      (fun h ↦ Or.inr (Or.inl ⟨⟨h, haY⟩, rfl⟩))⟩

/-- Removes `j` from `v.X \ v.Y` and inserts `j` into `v.Y` when `j ∈ v.X` (`L - j`). -/
noncomputable def soRemove (v : SONode C) (j : C) : SONode C :=
  let _ : DecidableEq C := Classical.decEq C
  { X := v.X, Y := if j ∈ v.X then insert j v.Y else v.Y
    sub := by
      split_ifs with hj
      · exact Finset.insert_subset_iff.mpr ⟨hj, v.sub⟩
      · exact v.sub
    rel := fun a b ↦ v.rel a b ∧ a ≠ j ∧ b ≠ j
    rel_mem := fun a b ⟨hab, haj, hbj⟩ ↦ by
      have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b hab
      refine ⟨haX, ?_, hbX, ?_⟩ <;> split_ifs <;> simp_all
    isLinear := isLinearOrder_soRestrict v _ _ j fun a ⟨haX, haY⟩ ↦ by
      split_ifs at haY with hj
      · exact ⟨haX, (haY <| Finset.mem_insert_of_mem ·), (haY <| · ▸ Finset.mem_insert_self j v.Y)⟩
      · exact ⟨haX, haY, (hj <| · ▸ haX)⟩ }

@[simp] lemma soRemove_X (v : SONode C) (j : C) : (soRemove v j).X = v.X := rfl

lemma mem_soRemove_Y (v : SONode C) {j : C} (hj : j ∈ v.X) (a : C) :
    a ∈ (soRemove v j).Y ↔ a = j ∨ a ∈ v.Y := by
  let _ : DecidableEq C := Classical.decEq C
  dsimp only [soRemove]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]; exact Finset.mem_insert

lemma soRemove_Y_card (v : SONode C) {j : C} (hjX : j ∈ v.X) (hjY : j ∉ v.Y) :
    (soRemove v j).Y.card = v.Y.card + 1 := by
  classical
  have hY : (soRemove v j).Y = insert j v.Y := by
    ext a; rw [mem_soRemove_Y v hjX, Finset.mem_insert]
  rw [hY, Finset.card_insert_of_notMem hjY]

lemma soRemove_rel_iff (v : SONode C) (j a b : C) :
    (soRemove v j).rel a b ↔ v.rel a b ∧ a ≠ j ∧ b ≠ j := Iff.rfl

/-- Prepends `j ∈ v.Y` at the front of `v`'s queue `L` and removes `j` from `v.Y`. -/
noncomputable def soPrepend (v : SONode C) (j : C) : SONode C :=
  let _ : DecidableEq C := Classical.decEq C
  { X := v.X, Y := v.Y.erase j, sub := (Finset.erase_subset _ _).trans v.sub
    rel := fun a b ↦
      if j ∈ v.Y then v.rel a b ∨ (a = j ∧ (b ∈ v.X ∧ b ∉ v.Y)) ∨ (a = j ∧ b = j) else v.rel a b
    rel_mem := fun a b h ↦ by
      split_ifs at h with hj
      · rcases h with h | ⟨rfl, hbX, hbY⟩ | ⟨rfl, rfl⟩
        · have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b h
          exact ⟨haX, (haY <| Finset.erase_subset _ _ ·), hbX, (hbY <| Finset.erase_subset _ _ ·)⟩
        · exact ⟨v.sub hj, Finset.notMem_erase _ _, hbX, (hbY <| Finset.erase_subset _ _ ·)⟩
        · exact ⟨v.sub hj, Finset.notMem_erase _ _, v.sub hj, Finset.notMem_erase _ _⟩
      · have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b h
        exact ⟨haX, (haY <| Finset.erase_subset _ _ ·), hbX, (hbY <| Finset.erase_subset _ _ ·)⟩
    isLinear :=
      { refl := by
          rintro ⟨a, haX, haY⟩; dsimp only; split_ifs with hj
          · by_cases haj : a = j
            · exact Or.inr (Or.inr ⟨haj, haj⟩)
            · exact Or.inl (soNode_rel_refl v haX (fun h ↦ haY (Finset.mem_erase.mpr ⟨haj, h⟩)))
          · exact soNode_rel_refl v haX
              (fun h ↦ haY (Finset.mem_erase.mpr ⟨fun h' ↦ hj (h' ▸ h), h⟩))
        trans := by
          rintro ⟨a, _, _⟩ ⟨b, _, _⟩ ⟨c, _, _⟩ hab hbc; dsimp only at hab hbc ⊢
          split_ifs at hab hbc ⊢ with hj
          · rcases hab with hab | ⟨ha, _⟩ | ⟨ha, hbj⟩
            · rcases hbc with hbc | ⟨hbj, _⟩ | ⟨hbj, _⟩
              · exact Or.inl (soNode_rel_trans v hab hbc)
              · exact absurd (hbj ▸ hj) (v.rel_mem a b hab).2.2.2
              · exact absurd (hbj ▸ hj) (v.rel_mem a b hab).2.2.2
            · rcases hbc with hbc | ⟨_, hc⟩ | ⟨_, hcj⟩
              · exact Or.inr (Or.inl ⟨ha, (v.rel_mem b c hbc).2.2.1, (v.rel_mem b c hbc).2.2.2⟩)
              · exact Or.inr (Or.inl ⟨ha, hc⟩)
              · exact Or.inr (Or.inr ⟨ha, hcj⟩)
            · rcases hbc with hbc | ⟨_, hc⟩ | ⟨_, hcj⟩
              · exact absurd (hbj ▸ hj) (v.rel_mem b c hbc).2.1
              · exact Or.inr (Or.inl ⟨ha, hc⟩)
              · exact Or.inr (Or.inr ⟨ha, hcj⟩)
          · exact soNode_rel_trans v hab hbc
        antisymm := by
          rintro ⟨a, _⟩ ⟨b, _⟩ hab hba; dsimp only at hab hba; refine Subtype.ext ?_
          split_ifs at hab hba with hj
          · rcases hab with hab | ⟨ha, _, _⟩ | ⟨ha, hb⟩
            · rcases hba with hba | ⟨hb, _⟩ | ⟨hb, _⟩
              · exact soNode_rel_antisymm v hab hba
              · exact absurd (hb ▸ hj) (v.rel_mem a b hab).2.2.2
              · exact absurd (hb ▸ hj) (v.rel_mem a b hab).2.2.2
            · rcases hba with hba | ⟨_, _, haY⟩ | ⟨hb, _⟩
              · exact absurd (ha ▸ hj) (v.rel_mem b a hba).2.2.2
              · exact absurd (ha ▸ hj) haY
              · exact ha.trans hb.symm
            · exact ha.trans hb.symm
          · exact soNode_rel_antisymm v hab hba
        total := by
          rintro ⟨a, haX, haY⟩ ⟨b, hbX, hbY⟩; dsimp only; split_ifs with hj
          · by_cases haj : a = j <;> by_cases hbj : b = j
            · exact Or.inl (Or.inr (Or.inr ⟨haj, hbj⟩))
            · exact Or.inl (Or.inr (Or.inl ⟨haj, hbX, fun h ↦ hbY (Finset.mem_erase.mpr ⟨hbj, h⟩)⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hbj, haX, fun h ↦ haY (Finset.mem_erase.mpr ⟨haj, h⟩)⟩))
            · exact (soNode_rel_total v haX (fun h ↦ haY (Finset.mem_erase.mpr ⟨haj, h⟩))
                hbX (fun h ↦ hbY (Finset.mem_erase.mpr ⟨hbj, h⟩))).imp Or.inl Or.inl
          · exact soNode_rel_total v haX
              (fun h ↦ haY (Finset.mem_erase.mpr ⟨fun h' ↦ hj (h' ▸ h), h⟩))
              hbX (fun h ↦ hbY (Finset.mem_erase.mpr ⟨fun h' ↦ hj (h' ▸ h), h⟩)) } }

@[simp] lemma soPrepend_X (v : SONode C) (j : C) : (soPrepend v j).X = v.X := rfl

lemma mem_soPrepend_Y (v : SONode C) (j a : C) : a ∈ (soPrepend v j).Y ↔ a ≠ j ∧ a ∈ v.Y := by
  classical exact Finset.mem_erase

lemma soPrepend_Y_card (v : SONode C) {j : C} (hj : j ∈ v.Y) :
    (soPrepend v j).Y.card + 1 = v.Y.card := by
  classical
  have hY : (soPrepend v j).Y = v.Y.erase j := by ext a; rw [mem_soPrepend_Y, Finset.mem_erase]
  rw [hY, Finset.card_erase_add_one hj]

lemma soIsFirst_soPrepend (v : SONode C) {j : C} (hj : j ∈ v.Y) : soIsFirst (soPrepend v j) j := by
  let _ : DecidableEq C := Classical.decEq C
  refine ⟨v.sub hj, (mem_soPrepend_Y v j j).not.mpr (·.1 rfl), fun b hbX hbY ↦ ?_⟩
  dsimp only [soPrepend]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  by_cases hbj : b = j
  · subst hbj; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, hbX, (hbY <| (mem_soPrepend_Y v j b).mpr ⟨hbj, ·⟩)⟩)

lemma soRemove_soPrepend (v : SONode C) {j : C} (hj : j ∈ v.Y) :
    soRemove (soPrepend v j) j = v := by
  let _ : DecidableEq C := Classical.decEq C
  ext a b
  · rfl
  · rw [mem_soRemove_Y (soPrepend v j) (show j ∈ (soPrepend v j).X from v.sub hj), mem_soPrepend_Y]
    exact ⟨fun h ↦ h.elim (· ▸ hj) (·.2), fun h ↦ by by_cases haj : a = j <;> simp [haj, h]⟩
  · simp only [soRemove_rel_iff, soPrepend]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    refine ⟨fun ⟨h, haj, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h
      · exact absurd rfl haj
      · exact absurd rfl haj
    · have ⟨_, haY, _, hbY⟩ := v.rel_mem a b h
      exact ⟨Or.inl h, (haY <| · ▸ hj), (hbY <| · ▸ hj)⟩

lemma soPrepend_soRemove (v : SONode C) {j : C} (hj : soIsFirst v j) :
    soPrepend (soRemove v j) j = v := by
  let _ : DecidableEq C := Classical.decEq C
  ext a b
  · rfl
  · rw [mem_soPrepend_Y, mem_soRemove_Y v hj.1]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun ha ↦ ⟨(hj.2.1 <| · ▸ ha), Or.inr ha⟩⟩
  · have hjY : j ∈ (soRemove v j).Y := (mem_soRemove_Y v hj.1 j).mpr (Or.inl rfl)
    dsimp only [soPrepend]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjY h)]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨h, _⟩ | ⟨rfl, hbX, hbY⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact hj.2.2 b hbX (hbY <| (mem_soRemove_Y v hj.1 b).mpr <| Or.inr ·)
      · exact soNode_rel_refl v hj.1 hj.2.1
    · have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b h
      by_cases haj : a = j <;> by_cases hbj : b = j
      · exact Or.inr (Or.inr ⟨haj, hbj⟩)
      · subst haj; exact Or.inr (Or.inl ⟨rfl, hbX, fun h' ↦
          ((mem_soRemove_Y v hj.1 b).mp h').elim hbj hbY⟩)
      · subst hbj; exact absurd (soNode_rel_antisymm v h (hj.2.2 a haX haY)) haj
      · exact Or.inl ⟨h, haj, hbj⟩

/-- Pops the last element `i` from `v.X \ v.Y` (inverse of `soAppend` on `soIsLast v i`). -/
noncomputable def soPopLast (v : SONode C) (i : C) : SONode C :=
  let _ : DecidableEq C := Classical.decEq C
  { X := if i ∈ v.X ∧ i ∉ v.Y then v.X.erase i else v.X, Y := v.Y
    sub := by
      split_ifs with hi
      · exact Finset.subset_erase.mpr ⟨v.sub, hi.2⟩
      · exact v.sub
    rel := fun a b ↦ v.rel a b ∧ a ≠ i ∧ b ≠ i
    rel_mem := fun a b ⟨hab, hai, hbi⟩ ↦ by
      have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b hab
      refine ⟨?_, haY, ?_, hbY⟩ <;> split_ifs <;> simp_all [Finset.mem_erase]
    isLinear := isLinearOrder_soRestrict v _ _ i fun a ⟨haX, haY⟩ ↦ by
      split_ifs at haX with hi
      · exact ⟨Finset.mem_of_mem_erase haX, haY, Finset.ne_of_mem_erase haX⟩
      · exact ⟨haX, haY, fun h ↦ hi ⟨h ▸ haX, h ▸ haY⟩⟩ }

lemma mem_soPopLast_X (v : SONode C) {i : C} (hiX : i ∈ v.X) (hiY : i ∉ v.Y) (a : C) :
    a ∈ (soPopLast v i).X ↔ a ≠ i ∧ a ∈ v.X := by
  let _ : DecidableEq C := Classical.decEq C
  dsimp only [soPopLast]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hiX, hiY⟩ h)]
  exact Finset.mem_erase

lemma notMem_soPopLast_X (v : SONode C) {i : C} (hiX : i ∈ v.X) (hiY : i ∉ v.Y) :
    i ∉ (soPopLast v i).X := fun h ↦ ((mem_soPopLast_X v hiX hiY i).mp h).1 rfl

@[simp] lemma soPopLast_Y (v : SONode C) (i : C) : (soPopLast v i).Y = v.Y := rfl

lemma soPopLast_X_card (v : SONode C) {i : C} (hiX : i ∈ v.X) (hiY : i ∉ v.Y) :
    (soPopLast v i).X.card + 1 = v.X.card := by
  classical
  have hX : (soPopLast v i).X = v.X.erase i := by
    ext a; rw [mem_soPopLast_X v hiX hiY, Finset.mem_erase]
  rw [hX, Finset.card_erase_add_one hiX]

lemma soPopLast_soAppend (v : SONode C) (i : C) (hi : i ∉ v.X) :
    soPopLast (soAppend v i hi) i = v := by
  classical
  have hi_mem : i ∈ (soAppend v i hi).X ∧ i ∉ (soAppend v i hi).Y :=
    ⟨(mem_soAppend_X v i hi i).mpr (Or.inl rfl), (hi <| v.sub ·)⟩
  ext a b
  · rw [mem_soPopLast_X _ hi_mem.1 hi_mem.2, mem_soAppend_X]
    exact ⟨fun ⟨hai, h⟩ ↦ h.resolve_left hai, fun ha ↦ ⟨(hi <| · ▸ ha), Or.inr ha⟩⟩
  · rfl
  · dsimp only [soPopLast]; rw [soAppend_rel_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨h | ⟨_, rfl⟩ | ⟨rfl, _⟩, hai, hbi⟩
      · exact h
      · exact absurd rfl hbi
      · exact absurd rfl hai
    · have ⟨haX, _, hbX, _⟩ := v.rel_mem a b h
      exact ⟨Or.inl h, (hi <| · ▸ haX), (hi <| · ▸ hbX)⟩

lemma soAppend_soPopLast (v : SONode C) {i : C} (hi : soIsLast v i) :
    soAppend (soPopLast v i) i (notMem_soPopLast_X v hi.1 hi.2.1) = v := by
  classical
  ext a b
  · rw [mem_soAppend_X, mem_soPopLast_X v hi.1 hi.2.1]
    exact ⟨fun h ↦ h.elim (· ▸ hi.1) (·.2), fun ha ↦ by by_cases hai : a = i <;> simp [hai, ha]⟩
  · rfl
  · rw [soAppend_rel_iff, mem_soPopLast_X v hi.1 hi.2.1]; dsimp only [soPopLast]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨h, _⟩ | ⟨⟨⟨_, haX⟩, haY⟩, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact hi.2.2 a haX haY
      · exact soNode_rel_refl v hi.1 hi.2.1
    · have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b h
      by_cases hai : a = i <;> by_cases hbi : b = i
      · exact Or.inr (Or.inr ⟨hai, hbi⟩)
      · subst hai; exact absurd (soNode_rel_antisymm v (hi.2.2 b hbX hbY) h) hbi
      · subst hbi; exact Or.inr (Or.inl ⟨⟨⟨hai, haX⟩, haY⟩, rfl⟩)
      · exact Or.inl ⟨h, hai, hbi⟩

lemma finite_soNode [Finite C] : Finite (SONode C) :=
  Finite.of_injective (fun v : SONode C ↦ ((v.X : Set C), (v.Y : Set C), v.rel)) fun _ _ h ↦ by
    ext a b
    · exact eq_iff_iff.mp (congrArg (fun S ↦ a ∈ S.1) h)
    · exact eq_iff_iff.mp (congrArg (fun S ↦ a ∈ S.2.1) h)
    · exact eq_iff_iff.mp (congrArg (fun S ↦ S.2.2 a b) h)

/-- Finite type instance on `SONode C` whenever `[Fintype C]`. -/
noncomputable instance instFintypeSONode [Fintype C] : Fintype (SONode C) := by
  classical have : Finite (SONode C) := finite_soNode; exact Fintype.ofFinite _

end SemiorderCarrier

/-! ### The semiorder network $\mathcal{D}_{SO}^C$, acyclicity, reducedness, and degrees -/

section SemiorderNetwork

variable {C : Type*}

/-- The semiorder digraph $\mathcal{D}_{SO}^C$ (`soDigraph C`) on `SONode C`. -/
def soDigraph (C : Type*) : Digraph (SONode C) where
  Adj u v := (∃ (i : C) (hi : i ∉ u.X), v = soAppend u i hi) ∨
    (∃ j : C, soIsFirst u j ∧ v = soRemove u j)

lemma soDigraph_def (C : Type*) :
    soDigraph C = ⟨fun u v ↦ (∃ (i : C) (hi : i ∉ u.X), v = soAppend u i hi) ∨
      (∃ j : C, soIsFirst u j ∧ v = soRemove u j)⟩ := rfl

@[simp, grind =] theorem soDigraph_adj (u v : SONode C) :
    (soDigraph C).Adj u v ↔ (∃ (i : C) (hi : i ∉ u.X), v = soAppend u i hi) ∨
      (∃ j : C, soIsFirst u j ∧ v = soRemove u j) := Iff.rfl

noncomputable instance instDecidableRelSoDigraphAdj (C : Type*) :
    DecidableRel (soDigraph C).Adj := Classical.decRel _

noncomputable instance instFintypeArcSoDigraph [Fintype C] : Fintype (Arc (soDigraph C)) := by
  classical exact Fintype.ofFinite _

lemma soDigraph_adj_card_eq {u v : SONode C} (h : (soDigraph C).Adj u v) :
    u.X.card + u.Y.card + 1 = v.X.card + v.Y.card := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · simp only [soAppend_X_card, soAppend_Y]; omega
  · simp only [soRemove_X, soRemove_Y_card u hj.1 hj.2.1]; omega

/-- $\mathcal{D}_{SO}^C$ is acyclic for any set of alternatives `C`. -/
theorem soDigraph_isAcyclic (C : Type*) : (soDigraph C).IsAcyclic := by
  have hlt : ∀ {u v : SONode C}, Relation.TransGen (soDigraph C).Adj u v →
      u.X.card + u.Y.card < v.X.card + v.Y.card := fun huv ↦ by
    induction huv with
    | single h => have := soDigraph_adj_card_eq h; omega
    | tail _ h ih => have := soDigraph_adj_card_eq h; omega
  exact fun v hv ↦ lt_irrefl _ (hlt hv)

lemma length_walk_soDigraph_between {u v : SONode C}
    (p : ArrowWalk (soDigraph C).AdjHom u v) :
    u.X.card + u.Y.card + p.length = v.X.card + v.Y.card := by
  induction p with
  | nil =>
    dsimp only [ArrowWalk.length, ArrowWalk.nil]
    rw [@Quiver.Path.length_nil (SONode C) ⟨(soDigraph C).AdjHom⟩, add_zero]
  | @cons w z q e ih =>
    have hadj := soDigraph_adj_card_eq e.down
    dsimp only [ArrowWalk.length, ArrowWalk.cons] at ih ⊢
    rw [@Quiver.Path.length_cons (SONode C) ⟨(soDigraph C).AdjHom⟩]; omega

/-- Every `s`–`t` walk in $\mathcal{D}_{SO}^C$ has length `2 * Fintype.card C`. -/
theorem length_walk_soDigraph [Fintype C]
    (p : ArrowWalk (soDigraph C).AdjHom (soSource C) (soSink C)) :
    p.length = 2 * Fintype.card C := by
  have h := length_walk_soDigraph_between p
  change (∅ : Finset C).card + (∅ : Finset C).card + p.length =
    (Finset.univ : Finset C).card + (Finset.univ : Finset C).card at h
  simp only [Finset.card_empty, Finset.card_univ] at h; omega

private lemma arcSetOfWalk_finite {N : Type*} {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) : (arcSetOfWalk p).Finite := by
  induction p with
  | nil => rw [arcSetOfWalk_nil]; exact Set.finite_empty
  | @cons _ _ q _ ih => rw [arcSetOfWalk_cons]; exact ih.insert _

private lemma ncard_arcSetOfWalk_eq_length {N : Type*} {D : Digraph N} (hD : D.IsAcyclic)
    {u v : N} (p : ArrowWalk D.AdjHom u v) : (arcSetOfWalk p).ncard = p.length := by
  induction p with
  | nil =>
    dsimp only [ArrowWalk.length, ArrowWalk.nil]
    rw [arcSetOfWalk_nil, Set.ncard_empty, @Quiver.Path.length_nil N ⟨D.AdjHom⟩]
  | @cons w z q e ih =>
    have hnodup : (ArrowWalk.cons q e).arrows.Nodup :=
      (hD.isPath_arrowWalk (ArrowWalk.cons q e)).nodup_arrows
    rw [ArrowWalk.arrows_cons, List.nodup_append] at hnodup
    have hnot : ⟨(w, z), e.down⟩ ∉ arcSetOfWalk q := fun hm ↦
      hnodup.2.2 ⟨w, z, e⟩ hm ⟨w, z, e⟩ (List.mem_singleton.mpr rfl) rfl
    dsimp only [ArrowWalk.length, ArrowWalk.cons] at ih ⊢
    rw [arcSetOfWalk_cons, Set.ncard_insert_of_notMem hnot (arcSetOfWalk_finite q), ih,
      @Quiver.Path.length_cons N ⟨D.AdjHom⟩]

/-- Every `s`–`t` path in $\mathcal{D}_{SO}^C$ contains `2 * Fintype.card C` arcs. -/
theorem ncard_isSTPath_soDigraph [Fintype C] {P : Set (Arc (soDigraph C))}
    (hP : IsSTPath (soDigraph C) (soSource C) (soSink C) P) : P.ncard = 2 * Fintype.card C := by
  obtain ⟨p, _, _, rfl⟩ := hP
  rw [ncard_arcSetOfWalk_eq_length (soDigraph_isAcyclic C) p, length_walk_soDigraph p]

lemma nonempty_walk_from_soSource (u : SONode C) :
    Nonempty (ArrowWalk (soDigraph C).AdjHom (soSource C) u) := by
  have hgen : ∀ k : ℕ, ∀ v : SONode C, v.X.card + v.Y.card = k →
      Nonempty (ArrowWalk (soDigraph C).AdjHom (soSource C) v) := by
    intro k; induction k with
    | zero =>
      intro v hv
      have h : v = soSource C := eq_soSource_iff.mpr (Finset.card_eq_zero.mp (by omega))
      subst h; exact ⟨ArrowWalk.nil _⟩
    | succ m ih =>
      intro v hv; by_cases hY : v.Y.Nonempty
      · obtain ⟨j, hj⟩ := hY; have := soPrepend_Y_card v hj
        obtain ⟨q⟩ := ih (soPrepend v j) (by change v.X.card + (soPrepend v j).Y.card = m; omega)
        exact ⟨q.cons ⟨Or.inr ⟨j, soIsFirst_soPrepend v hj, (soRemove_soPrepend v hj).symm⟩⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hY
        have hne : v.X ≠ v.Y := fun h ↦ by rw [h, hY, Finset.card_empty] at hv; omega
        obtain ⟨i, hi⟩ := exists_soIsLast hne; have := soPopLast_X_card v hi.1 hi.2.1
        obtain ⟨q⟩ := ih (soPopLast v i) (by change (soPopLast v i).X.card + v.Y.card = m; omega)
        exact ⟨q.cons ⟨Or.inl ⟨i, notMem_soPopLast_X v hi.1 hi.2.1,
          (soAppend_soPopLast v hi).symm⟩⟩⟩
  exact hgen (u.X.card + u.Y.card) u rfl

lemma nonempty_walk_to_soSink [Fintype C] (u : SONode C) :
    Nonempty (ArrowWalk (soDigraph C).AdjHom u (soSink C)) := by
  have hgen : ∀ k : ℕ, ∀ v : SONode C, 2 * Fintype.card C - (v.X.card + v.Y.card) = k →
      Nonempty (ArrowWalk (soDigraph C).AdjHom v (soSink C)) := by
    intro k; induction k with
    | zero =>
      intro v hv; have := Finset.card_le_univ v.X; have := Finset.card_le_univ v.Y
      have h : v = soSink C := eq_soSink_iff.mpr
        ⟨Finset.eq_univ_of_card v.X (by omega), Finset.eq_univ_of_card v.Y (by omega)⟩
      subst h; exact ⟨ArrowWalk.nil _⟩
    | succ m ih =>
      intro v hv; have := Finset.card_le_univ v.X; have := Finset.card_le_univ v.Y
      by_cases hxy : v.X = v.Y
      · have hXeq : v.X.card = v.Y.card := congrArg Finset.card hxy
        obtain ⟨i, hi⟩ : ∃ i : C, i ∉ v.X := by
          by_contra hall; push Not at hall
          have hcard : v.X.card = Fintype.card C := by
            rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ]
          omega
        obtain ⟨q⟩ := ih (soAppend v i hi) (by simp only [soAppend_X_card, soAppend_Y]; omega)
        exact ⟨((ArrowWalk.nil v).cons ⟨Or.inl ⟨i, hi, rfl⟩⟩).comp q⟩
      · obtain ⟨j, hj⟩ := exists_soIsFirst hxy
        obtain ⟨q⟩ := ih (soRemove v j)
          (by simp only [soRemove_X, soRemove_Y_card v hj.1 hj.2.1]; omega)
        exact ⟨((ArrowWalk.nil v).cons ⟨Or.inr ⟨j, hj, rfl⟩⟩).comp q⟩
  exact hgen (2 * Fintype.card C - (u.X.card + u.Y.card)) u rfl

/-- When `Nonempty C`, the semiorder network `(soDigraph C, soSource C, soSink C)` is reduced. -/
theorem isReduced_soDigraph [Fintype C] [Nonempty C] :
    IsReduced (soDigraph C) (soSource C) (soSink C) := by
  have hst : soSource C ≠ soSink C := soSource_ne_soSink
  have ha_red : ∀ a : Arc (soDigraph C), a ∈ redArcs (soDigraph C) (soSource C) (soSink C) := by
    intro a; obtain ⟨p₁⟩ := nonempty_walk_from_soSource a.1.1
    obtain ⟨p₂⟩ := nonempty_walk_to_soSink a.1.2
    refine ⟨arcSetOfWalk ((p₁.cons ⟨a.2⟩).comp p₂),
      isSTPath_arcSetOfWalk (soDigraph_isAcyclic C) hst _, ?_⟩
    rw [arcSetOfWalk_comp, arcSetOfWalk_cons]; exact Or.inl (Set.mem_insert _ _)
  refine ⟨fun u ↦ ?_, ha_red⟩
  obtain ⟨p₁⟩ := nonempty_walk_from_soSource u; obtain ⟨p₂⟩ := nonempty_walk_to_soSink u
  cases p₁ with
  | @cons w _ _ e => exact ⟨⟨(w, u), e.down⟩, ha_red ⟨(w, u), e.down⟩, Or.inr rfl⟩
  | nil =>
    obtain ⟨x, y, e', _, hxs, _⟩ :=
      ArrowWalk.exists_mem_arrows_source_mem_target_notMem p₂ (Set.mem_singleton (soSource C))
        (by simpa [Set.mem_singleton_iff] using hst.symm)
    rw [Set.mem_singleton_iff] at hxs; exact ⟨⟨(x, y), e'.down⟩, ha_red _, Or.inl hxs⟩

private lemma redOutDeg_eq_outDegree_of_isReduced [Fintype C] {D : Digraph (SONode C)}
    {s t : SONode C} (hred : IsReduced D s t) (u : SONode C) :
    redOutDeg D s t u = D.outDegree u := by
  rw [redOutDeg_def, D.outDegree_def]
  exact Set.ncard_congr (fun a _ ↦ a.1.2) (fun a ⟨_, hau⟩ ↦ by simpa [hau] using a.2)
    (fun a₁ a₂ ⟨_, ha₁⟩ ⟨_, ha₂⟩ heq ↦ Subtype.ext (Prod.ext (ha₁.trans ha₂.symm) heq))
    (fun v hv ↦ ⟨⟨(u, v), hv⟩, ⟨hred.2 _, rfl⟩, rfl⟩)

private lemma redInDeg_eq_inDegree_of_isReduced [Fintype C] {D : Digraph (SONode C)}
    {s t : SONode C} (hred : IsReduced D s t) (u : SONode C) :
    redInDeg D s t u = D.inDegree u := by
  rw [redInDeg_def, D.inDegree_def]
  exact Set.ncard_congr (fun a _ ↦ a.1.1) (fun a ⟨_, hau⟩ ↦ by simpa [hau] using a.2)
    (fun a₁ a₂ ⟨_, ha₁⟩ ⟨_, ha₂⟩ heq ↦ Subtype.ext (Prod.ext heq (ha₁.trans ha₂.symm)))
    (fun v hv ↦ ⟨⟨(v, u), hv⟩, ⟨hred.2 _, rfl⟩, rfl⟩)

lemma soDigraph_outDegree [Fintype C] (u : SONode C) :
    (soDigraph C).outDegree u =
      @ite ℕ (u.X = u.Y) (Classical.propDecidable _)
        (Fintype.card C - u.X.card) (Fintype.card C - u.X.card + 1) := by
  classical
  rw [Digraph.outDegree_def]
  let A : Set (SONode C) := {v | ∃ (i : C) (hi : i ∉ u.X), v = soAppend u i hi}
  have hA_card : A.ncard = Fintype.card C - u.X.card := by
    have h1 : ({i : C | i ∉ u.X}).ncard = A.ncard :=
      Set.ncard_congr (s := {i : C | i ∉ u.X}) (t := A)
        (fun i (hi : i ∉ u.X) ↦ soAppend u i hi) (fun i hi ↦ ⟨i, hi, rfl⟩)
        (fun i₁ i₂ hi₁ hi₂ heq ↦ ((mem_soAppend_X u i₂ hi₂ i₁).mp
          (heq ▸ ((mem_soAppend_X u i₁ hi₁ i₁).mpr (Or.inl rfl)))).resolve_right hi₁)
        (fun v ⟨i, hi, hv⟩ ↦ ⟨i, hi, hv.symm⟩)
    rw [← h1, show ({i : C | i ∉ u.X} : Set C) = ↑(Finset.univ \ u.X) from by ext i; simp,
      Set.ncard_coe_finset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  by_cases hxy : u.X = u.Y
  · rw [@ite_eq_left_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd hxy h)]
    have hset : (soDigraph C).outNeighborSet u = A := by
      ext v; simp only [Digraph.mem_outNeighborSet_iff, soDigraph_adj, A, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim id (fun ⟨_, hj, _⟩ ↦ (hj.2.1 (hxy ▸ hj.1)).elim), Or.inl⟩
    rw [hset, hA_card]
  · rw [@ite_eq_right_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd h hxy)]
    obtain ⟨j₀, hj₀⟩ := exists_soIsFirst hxy
    have hnot : soRemove u j₀ ∉ A := fun ⟨i, hi, heq⟩ ↦ by
      have hc := congrArg (fun x : SONode C ↦ x.X.card) heq
      simp only [soRemove_X, soAppend_X_card] at hc; omega
    have hset : (soDigraph C).outNeighborSet u = insert (soRemove u j₀) A := by
      ext v; simp only [Digraph.mem_outNeighborSet_iff, soDigraph_adj, Set.mem_insert_iff, A,
        Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h.elim Or.inr (fun ⟨j, hj, hv⟩ ↦ ?_),
        fun h ↦ h.elim (fun hv ↦ Or.inr ⟨j₀, hj₀, hv⟩) Or.inl⟩
      rw [soIsFirst_unique hj hj₀] at hv; exact Or.inl hv
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _), hA_card]

lemma soDigraph_inDegree [Fintype C] (u : SONode C) :
    (soDigraph C).inDegree u =
      @ite ℕ (u.X = u.Y) (Classical.propDecidable _) u.Y.card (u.Y.card + 1) := by
  classical
  rw [Digraph.inDegree_def]
  let B : Set (SONode C) := {w | ∃ j ∈ u.Y, w = soPrepend u j}
  have hB_card : B.ncard = u.Y.card := by
    have h1 : ({j : C | j ∈ u.Y}).ncard = B.ncard := by
      refine Set.ncard_congr (s := {j : C | j ∈ u.Y}) (t := B)
        (fun j _ ↦ soPrepend u j) (fun j hj ↦ ⟨j, hj, rfl⟩) (fun j₁ j₂ hj₁ hj₂ heq ↦ ?_)
        (fun w ⟨j, hj, hw⟩ ↦ ⟨j, hj, hw.symm⟩)
      have hnot : j₁ ∉ (soPrepend u j₂).Y := by rw [← heq, mem_soPrepend_Y]; exact (·.1 rfl)
      rw [mem_soPrepend_Y] at hnot; by_contra hne; exact hnot ⟨hne, hj₁⟩
    rw [← h1, show ({j : C | j ∈ u.Y} : Set C) = ↑u.Y from rfl, Set.ncard_coe_finset]
  by_cases hxy : u.X = u.Y
  · rw [@ite_eq_left_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd hxy h)]
    have hset : (soDigraph C).inNeighborSet u = B := by
      ext w; simp only [Digraph.mem_inNeighborSet_iff, soDigraph_adj, B, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨i, hi, hu⟩ | ⟨j, hj, rfl⟩)
        · exfalso; have hiX : i ∈ u.X := hu ▸ ((mem_soAppend_X w i hi i).mpr (Or.inl rfl))
          have hiY : i ∉ u.Y := fun h ↦ by rw [hu, soAppend_Y] at h; exact hi (w.sub h)
          exact hiY (hxy ▸ hiX)
        · exact ⟨j, (mem_soRemove_Y w hj.1 j).mpr (Or.inl rfl), (soPrepend_soRemove w hj).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact Or.inr ⟨j, soIsFirst_soPrepend u hj, (soRemove_soPrepend u hj).symm⟩
    rw [hset, hB_card]
  · rw [@ite_eq_right_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd h hxy)]
    obtain ⟨i₀, hi₀⟩ := exists_soIsLast hxy
    have hnot : soPopLast u i₀ ∉ B := fun ⟨j, hj, heq⟩ ↦ by
      have hc := congrArg (fun x : SONode C ↦ x.Y.card) heq
      rw [soPopLast_Y] at hc; have hcard := soPrepend_Y_card u hj; omega
    have hset : (soDigraph C).inNeighborSet u = insert (soPopLast u i₀) B := by
      ext w; simp only [Digraph.mem_inNeighborSet_iff, soDigraph_adj, Set.mem_insert_iff, B,
        Set.mem_ofPred_eq]
      constructor
      · rintro (⟨i, hi, hu⟩ | ⟨j, hj, hu⟩)
        · left; subst hu; obtain rfl := soIsLast_unique (soIsLast_soAppend w i hi) hi₀
          exact (soPopLast_soAppend w i hi).symm
        · right; subst hu; exact ⟨j, (mem_soRemove_Y w hj.1 j).mpr (Or.inl rfl),
            (soPrepend_soRemove w hj).symm⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact Or.inl ⟨i₀, notMem_soPopLast_X u hi₀.1 hi₀.2.1, (soAppend_soPopLast u hi₀).symm⟩
        · exact Or.inr ⟨j, soIsFirst_soPrepend u hj, (soRemove_soPrepend u hj).symm⟩
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _), hB_card]

/-- Reduced out-degree and in-degree formulas at every node `u` of $\mathcal{D}_{SO}^C$. -/
theorem lem_SO_degrees [Fintype C] (u : SONode C) :
    redOutDeg (soDigraph C) (soSource C) (soSink C) u =
      @ite ℕ (u.X = u.Y) (Classical.propDecidable _)
        (Fintype.card C - u.X.card) (Fintype.card C - u.X.card + 1) ∧
    redInDeg (soDigraph C) (soSource C) (soSink C) u =
      @ite ℕ (u.X = u.Y) (Classical.propDecidable _) u.Y.card (u.Y.card + 1) := by
  classical
  by_cases hC : Nonempty C
  · have hred := isReduced_soDigraph (C := C)
    rw [redOutDeg_eq_outDegree_of_isReduced hred, redInDeg_eq_inDegree_of_isReduced hred]
    exact ⟨soDigraph_outDegree u, soDigraph_inDegree u⟩
  · have hempty : IsEmpty C := not_nonempty_iff.mp hC
    have huX : u.X = ∅ := Finset.eq_empty_of_isEmpty _
    have huY : u.Y = ∅ := Finset.eq_empty_of_isEmpty _
    have hno : redArcs (soDigraph C) (soSource C) (soSink C) = ∅ := by
      ext a; simp only [mem_redArcs_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hP, _⟩
      exact isSTPath_ne hP (by ext x y <;> simp [soSource, soSink, Finset.eq_empty_of_isEmpty])
    have hro : redOutDeg (soDigraph C) (soSource C) (soSink C) u = 0 := by
      simp [redOutDeg_def, hno]
    have hri : redInDeg (soDigraph C) (soSource C) (soSink C) u = 0 := by
      simp [redInDeg_def, hno]
    have hxy : u.X = u.Y := huX.trans huY.symm
    rw [hro, hri,
      @ite_eq_left_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd hxy h),
      @ite_eq_left_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd hxy h),
      @Fintype.card_eq_zero C _ hempty, huX, huY, Finset.card_empty]
    exact ⟨rfl, rfl⟩

lemma redOutDeg_soDigraph_of_eq [Fintype C] {u : SONode C} (hxy : u.X = u.Y) :
    redOutDeg (soDigraph C) (soSource C) (soSink C) u = Fintype.card C - u.X.card := by
  have h := (lem_SO_degrees u).1
  rwa [@ite_eq_left_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun hn ↦ absurd hxy hn)] at h

lemma redOutDeg_soDigraph_of_ne [Fintype C] {u : SONode C} (hxy : u.X ≠ u.Y) :
    redOutDeg (soDigraph C) (soSource C) (soSink C) u = Fintype.card C - u.X.card + 1 := by
  have h := (lem_SO_degrees u).1
  rwa [@ite_eq_right_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun he ↦ absurd he hxy)] at h

lemma redInDeg_soDigraph_of_eq [Fintype C] {u : SONode C} (hxy : u.X = u.Y) :
    redInDeg (soDigraph C) (soSource C) (soSink C) u = u.Y.card := by
  have h := (lem_SO_degrees u).2
  rwa [@ite_eq_left_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun hn ↦ absurd hxy hn)] at h

lemma redInDeg_soDigraph_of_ne [Fintype C] {u : SONode C} (hxy : u.X ≠ u.Y) :
    redInDeg (soDigraph C) (soSource C) (soSink C) u = u.Y.card + 1 := by
  have h := (lem_SO_degrees u).2
  rwa [@ite_eq_right_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun he ↦ absurd he hxy)] at h

end SemiorderNetwork

/-! ### Benchmark network for `Fin 2` (`fig_semiorder`) -/

section Fin2Example

lemma fin_pair_isLinear {k : ℕ} (S : Finset (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (hS : ∀ x, x ∈ S ↔ x = a ∨ x = b) :
    IsLinearOrder {x : Fin k // x ∈ S ∧ x ∉ (∅ : Finset (Fin k))}
      (fun x y ↦ (x.1 ∈ S ∧ x.1 = y.1) ∨ (x.1 = a ∧ y.1 = b)) where
  refl x := Or.inl ⟨x.2.1, rfl⟩
  trans := by
    rintro ⟨x, _⟩ ⟨y, _⟩ ⟨z, _⟩ h1 h2; dsimp only at h1 h2 ⊢
    rcases h1 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · rcases h2 with ⟨_, rfl⟩ | ⟨h2a, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd h2a.symm hab
  antisymm := by
    rintro ⟨x, _⟩ ⟨y, _⟩ h1 h2; dsimp only at h1 h2; refine Subtype.ext ?_
    rcases h1 with ⟨_, h1⟩ | ⟨rfl, rfl⟩
    · exact h1
    · rcases h2 with ⟨_, h2⟩ | ⟨hba, _⟩
      · exact h2.symm
      · exact absurd hba.symm hab
  total x y := by
    rcases (hS x.1).mp x.2.1 with hx | hx <;> rcases (hS y.1).mp y.2.1 with hy | hy
    · exact Or.inl (Or.inl ⟨x.2.1, hx.trans hy.symm⟩)
    · exact Or.inl (Or.inr ⟨hx, hy⟩)
    · exact Or.inr (Or.inr ⟨hy, hx⟩)
    · exact Or.inl (Or.inl ⟨x.2.1, hx.trans hy.symm⟩)

private lemma fin2_sing_isLinear (X Y : Finset (Fin 2)) (c : Fin 2)
    (hXY : ∀ x : Fin 2, x ∈ X ∧ x ∉ Y ↔ x = c) :
    IsLinearOrder {x : Fin 2 // x ∈ X ∧ x ∉ Y} (fun x y ↦ x.1 = c ∧ y.1 = c) where
  refl x := ⟨(hXY x.1).mp x.2, (hXY x.1).mp x.2⟩
  trans _ _ _ h1 h2 := ⟨h1.1, h2.2⟩
  antisymm _ _ h1 h2 := Subtype.ext (h1.1.trans h2.1.symm)
  total x y := Or.inl ⟨(hXY x.1).mp x.2, (hXY y.1).mp y.2⟩

private lemma fin2_eq_isLinear (X : Finset (Fin 2)) :
    IsLinearOrder {x : Fin 2 // x ∈ X ∧ x ∉ X} (fun _ _ ↦ False) where
  refl x := (x.2.2 x.2.1).elim
  trans x := (x.2.2 x.2.1).elim
  antisymm x := (x.2.2 x.2.1).elim
  total x := (x.2.2 x.2.1).elim

private def fin2NodeList : Fin 10 → SONode (Fin 2)
  | 0 => soSource (Fin 2)
  | 1 => ⟨{0}, ∅, Finset.empty_subset _, fun a b ↦ a = 0 ∧ b = 0,
      fun _ _ ⟨ha, hb⟩ ↦ by subst ha; subst hb; simp, fin2_sing_isLinear {0} ∅ 0 (by simp)⟩
  | 2 => ⟨{1}, ∅, Finset.empty_subset _, fun a b ↦ a = 1 ∧ b = 1,
      fun _ _ ⟨ha, hb⟩ ↦ by subst ha; subst hb; simp, fin2_sing_isLinear {1} ∅ 1 (by simp)⟩
  | 3 => ⟨{0}, {0}, Finset.Subset.refl _, fun _ _ ↦ False, fun _ _ h ↦ h.elim, fin2_eq_isLinear {0}⟩
  | 4 => ⟨{1}, {1}, Finset.Subset.refl _, fun _ _ ↦ False, fun _ _ h ↦ h.elim, fin2_eq_isLinear {1}⟩
  | 5 => ⟨{0, 1}, ∅, Finset.empty_subset _,
      fun a b ↦ (a ∈ ({0, 1} : Finset (Fin 2)) ∧ a = b) ∨ (a = 0 ∧ b = 1),
      fun _ _ h ↦ by
        rcases h with ⟨ha, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, Finset.notMem_empty _, ha, Finset.notMem_empty _⟩
        · simp,
      fin_pair_isLinear {0, 1} 0 1 (by decide) (fun x ↦ by fin_cases x <;> decide)⟩
  | 6 => ⟨{0, 1}, ∅, Finset.empty_subset _,
      fun a b ↦ (a ∈ ({0, 1} : Finset (Fin 2)) ∧ a = b) ∨ (a = 1 ∧ b = 0),
      fun _ _ h ↦ by
        rcases h with ⟨ha, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, Finset.notMem_empty _, ha, Finset.notMem_empty _⟩
        · simp,
      fin_pair_isLinear {0, 1} 1 0 (by decide) (fun x ↦ by fin_cases x <;> decide)⟩
  | 7 => ⟨{0, 1}, {0}, by decide, fun a b ↦ a = 1 ∧ b = 1,
      fun _ _ ⟨ha, hb⟩ ↦ by subst ha; subst hb; decide,
      fin2_sing_isLinear {0, 1} {0} 1 (fun x ↦ by fin_cases x <;> decide)⟩
  | 8 => ⟨{0, 1}, {1}, by decide, fun a b ↦ a = 0 ∧ b = 0,
      fun _ _ ⟨ha, hb⟩ ↦ by subst ha; subst hb; decide,
      fin2_sing_isLinear {0, 1} {1} 0 (fun x ↦ by fin_cases x <;> decide)⟩
  | 9 => soSink (Fin 2)

private noncomputable def fin2NodeIndex (v : SONode (Fin 2)) : Fin 10 := by
  classical
  exact if 0 ∈ v.X then
    if 1 ∈ v.X then
      if 0 ∈ v.Y then (if 1 ∈ v.Y then 9 else 7)
      else (if 1 ∈ v.Y then 8 else if v.rel 0 1 then 5 else 6)
    else (if 0 ∈ v.Y then 3 else 1)
  else (if 1 ∈ v.X then (if 1 ∈ v.Y then 4 else 2) else 0)

private lemma fin2_rel_sing (v : SONode (Fin 2)) (X Y : Finset (Fin 2)) (c : Fin 2)
    (hX : v.X = X) (hY : v.Y = Y) (hc : ∀ x : Fin 2, x ∈ X ∧ x ∉ Y ↔ x = c)
    (a b : Fin 2) : v.rel a b ↔ a = c ∧ b = c := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have ⟨haX, haY, hbX, hbY⟩ := v.rel_mem a b h
    exact ⟨(hc a).mp ⟨hX ▸ haX, hY ▸ haY⟩, (hc b).mp ⟨hX ▸ hbX, hY ▸ hbY⟩⟩
  · have hc' := (hc c).mpr rfl; subst ha hb; exact soNode_rel_refl v (hX ▸ hc'.1) (hY ▸ hc'.2)

private lemma fin2_rel_pair (v : SONode (Fin 2)) (hX : v.X = {0, 1}) (hY : v.Y = ∅)
    {c d : Fin 2} (hcd : c ≠ d) (hrel : v.rel c d) (a b : Fin 2) :
    v.rel a b ↔ (a ∈ ({0, 1} : Finset (Fin 2)) ∧ a = b) ∨ (a = c ∧ b = d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hab : a = b
    · exact Or.inl ⟨by fin_cases a <;> decide, hab⟩
    · right
      have hswap : ∀ x y : Fin 2, x ≠ y → (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> fin_cases c <;> fin_cases d <;> simp_all
      rcases hswap a b hab with h1 | ⟨rfl, rfl⟩
      · exact h1
      · exact absurd (soNode_rel_antisymm v hrel h) hcd
  · rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases a <;> exact soNode_rel_refl v (hX ▸ by decide) (hY ▸ by decide)
    · exact hrel

private noncomputable def fin2SONodeEquiv : Fin 10 ≃ SONode (Fin 2) where
  toFun := fin2NodeList
  invFun := fin2NodeIndex
  left_inv k := by
    classical
    fin_cases k <;> dsimp only [fin2NodeIndex, fin2NodeList, soSource, soSink] <;> split_ifs <;>
      simp_all
  right_inv v := by
    classical
    dsimp only [fin2NodeIndex]
    split_ifs with h0X h1X h0Y h1Y h1Y' hrel h0Y' h1X' h1Y''
    · exact (eq_soSink_iff.mpr ⟨by ext x; fin_cases x <;> simp [h0X, h1X],
        by ext x; fin_cases x <;> simp [h0Y, h1Y]⟩).symm
    · have hX : v.X = {0, 1} := by ext x; fin_cases x <;> simp [h0X, h1X]
      have hY : v.Y = {0} := by ext x; fin_cases x <;> simp [h0Y, h1Y]
      exact (SONode.ext hX hY (funext₂ fun a b ↦ propext
        (fin2_rel_sing v {0, 1} {0} 1 hX hY (fun x ↦ by fin_cases x <;> decide) a b))).symm
    · have hX : v.X = {0, 1} := by ext x; fin_cases x <;> simp [h0X, h1X]
      have hY : v.Y = {1} := by ext x; fin_cases x <;> simp [h0Y, h1Y']
      exact (SONode.ext hX hY (funext₂ fun a b ↦ propext
        (fin2_rel_sing v {0, 1} {1} 0 hX hY (fun x ↦ by fin_cases x <;> decide) a b))).symm
    · have hX : v.X = {0, 1} := by ext x; fin_cases x <;> simp [h0X, h1X]
      have hY : v.Y = ∅ := by ext x; fin_cases x <;> simp [h0Y, h1Y']
      exact (SONode.ext hX hY (funext₂ fun a b ↦ propext
        (fin2_rel_pair v hX hY (by decide) hrel a b))).symm
    · have hX : v.X = {0, 1} := by ext x; fin_cases x <;> simp [h0X, h1X]
      have hY : v.Y = ∅ := by ext x; fin_cases x <;> simp [h0Y, h1Y']
      have h10 := (soNode_rel_total v (hX ▸ by decide) (hY ▸ by decide)
        (hX ▸ by decide) (hY ▸ by decide)).resolve_left hrel
      exact (SONode.ext hX hY (funext₂ fun a b ↦ propext
        (fin2_rel_pair v hX hY (by decide) h10 a b))).symm
    · have hX : v.X = {0} := by ext x; fin_cases x <;> simp [h0X, h1X]
      have h1Y : (1 : Fin 2) ∉ v.Y := fun h ↦ h1X (v.sub h)
      have hY : v.Y = {0} := by ext x; fin_cases x <;> simp [h0Y', h1Y]
      exact (SONode.ext hX hY (funext₂ fun a b ↦ propext
        ⟨fun h ↦ (soNode_rel_eq_bot_of_eq (hX.trans hY.symm) a b h).elim, False.elim⟩)).symm
    · have hX : v.X = {0} := by ext x; fin_cases x <;> simp [h0X, h1X]
      have h1Y : (1 : Fin 2) ∉ v.Y := fun h ↦ h1X (v.sub h)
      have hY : v.Y = ∅ := by ext x; fin_cases x <;> simp [h0Y', h1Y]
      exact (SONode.ext hX hY (funext₂ fun a b ↦ propext
        (fin2_rel_sing v {0} ∅ 0 hX hY (by simp) a b))).symm
    · have hX : v.X = {1} := by ext x; fin_cases x <;> simp [h0X, h1X']
      have h0Y : (0 : Fin 2) ∉ v.Y := fun h ↦ h0X (v.sub h)
      have hY : v.Y = {1} := by ext x; fin_cases x <;> simp [h1Y'', h0Y]
      exact (SONode.ext hX hY (funext₂ fun a b ↦ propext
        ⟨fun h ↦ (soNode_rel_eq_bot_of_eq (hX.trans hY.symm) a b h).elim, False.elim⟩)).symm
    · have hX : v.X = {1} := by ext x; fin_cases x <;> simp [h0X, h1X']
      have h0Y : (0 : Fin 2) ∉ v.Y := fun h ↦ h0X (v.sub h)
      have hY : v.Y = ∅ := by ext x; fin_cases x <;> simp [h1Y'', h0Y]
      exact (SONode.ext hX hY (funext₂ fun a b ↦ propext
        (fin2_rel_sing v {1} ∅ 1 hX hY (by simp) a b))).symm
    · exact (eq_soSource_iff.mpr (by ext x; fin_cases x <;> simp [h0X, h1X'])).symm

/-- Verification of the two-alternative semiorder network: `10` nodes, `12` arcs, and flow
polytope dimension `3`. -/
theorem fig_semiorder_fin2 :
    Fintype.card (SONode (Fin 2)) = 10 ∧
    Fintype.card (Arc (soDigraph (Fin 2))) = 12 ∧
    Convex.affineDim (flowPolytope (soDigraph (Fin 2)) (soSource (Fin 2)) (soSink (Fin 2))) =
      3 := by
  classical
  have hnodes : Fintype.card (SONode (Fin 2)) = 10 := by
    simpa [Fintype.card_fin] using (Fintype.card_congr fin2SONodeEquiv).symm
  have harc_count : Fintype.card (Arc (soDigraph (Fin 2))) = (soDigraph (Fin 2)).arcCount := by
    rw [Digraph.arcCount_def, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun a ↦ ⟨a.1, a.2⟩, invFun := fun a ↦ ⟨a.1, a.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hdeg : ∀ k : Fin 10,
      (soDigraph (Fin 2)).outDegree (fin2NodeList k) = ![2, 2, 2, 1, 1, 1, 1, 1, 1, 0] k := by
    intro k; fin_cases k <;> dsimp only [fin2NodeList, soSource, soSink] <;>
      rw [soDigraph_outDegree]
    all_goals first
      | (rw [@ite_eq_left_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd rfl h)];
          decide)
      | (rw [@ite_eq_right_iff ℕ _ (Classical.propDecidable _) _ _ |>.mpr
          (fun h ↦ absurd h (by decide))]; decide)
  have harcs : Fintype.card (Arc (soDigraph (Fin 2))) = 12 := by
    rw [harc_count, ← Digraph.sum_outDegree_eq_arcCount, ← Equiv.sum_comp fin2SONodeEquiv]
    simp_rw [show ∀ k, fin2SONodeEquiv k = fin2NodeList k from fun _ ↦ rfl, hdeg]; decide
  have hred : IsReduced (soDigraph (Fin 2)) (soSource (Fin 2)) (soSink (Fin 2)) :=
    isReduced_soDigraph
  obtain ⟨P, hP⟩ := isSTPath_of_isReduced hred
  have hdim : Convex.affineDim
      (flowPolytope (soDigraph (Fin 2)) (soSource (Fin 2)) (soSink (Fin 2))) = 3 := by
    rw [affineDim_flowPolytope_eq (soDigraph_isAcyclic (Fin 2)) ⟨P, hP⟩]
    have hA : (redArcs (soDigraph (Fin 2)) (soSource (Fin 2)) (soSink (Fin 2))).ncard = 12 := by
      rw [Set.eq_univ_of_forall hred.2, Set.ncard_univ, Nat.card_eq_fintype_card, harcs]
    have hN : (redNodes (soDigraph (Fin 2)) (soSource (Fin 2)) (soSink (Fin 2))).ncard = 10 := by
      rw [Set.eq_univ_of_forall hred.1, Set.ncard_univ, Nat.card_eq_fintype_card, hnodes]
    rw [hA, hN]
  exact ⟨hnodes, harcs, hdim⟩

end Fin2Example

end Papers.arxiv_2207_06925
